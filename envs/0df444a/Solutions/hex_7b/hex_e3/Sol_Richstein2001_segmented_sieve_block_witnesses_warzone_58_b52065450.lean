-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065450
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:03.883138+00:00
-- url     : https://prove2.me/submissions/57622511-80a1-483a-ab9f-b333c7b28923

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065450. Every even n in
[50000270000000, 50000280000000) is p + q with p an odd prime <= 5569 and q a prime certified by Pocklington's
criterion (frame `RSFrame`, kernel-checked by `decide +kernel`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RSFrame

/-! ## Modular powering

`pw6 p a e` is left-to-right base-256 powering with six 8-bit windows, written out (no recursion)
so the kernel evaluates it as a fixed tree of GMP `pow`/`mul`/`mod` steps. `pw` is the recursive
form used only in the proofs; `pw6 p a e = pw p a e 6 1` holds by `rfl`. -/

def pw (p a e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => pw p a e i (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255))) p)

def pw6 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul
    (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 40) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 32) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 24) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw6_eq (p a e : ℕ) : pw6 p a e = pw p a e 6 1 := rfl

/-- three windows, for exponents below `2 ^ 24` -/
def pw3 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw3_eq (p a e : ℕ) : pw3 p a e = pw p a e 3 1 := rfl

theorem digit_eq (e i : ℕ) :
    Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255 = e / 256 ^ i % 256 := by
  have h1 : Nat.shiftRight e (Nat.mul 8 i) = e / 256 ^ i := by
    have := Nat.shiftRight_eq_div_pow e (8 * i)
    rw [pow_mul] at this
    exact this
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (e / 256 ^ i) 8

theorem pw_spec (p a e : ℕ) :
    ∀ n acc, pw p a e n acc ≡ acc ^ (256 ^ n) * a ^ (e % 256 ^ n) [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro acc
    show acc ≡ acc ^ (256 ^ 0) * a ^ (e % 256 ^ 0) [MOD p]
    rw [pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ n ih =>
    intro acc
    have hd := digit_eq e n
    have h := ih ((acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p)
    show pw p a e n (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 n)) 255))) p) ≡ _ [MOD p]
    rw [hd]
    refine h.trans ?_
    have h2 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p ≡ acc ^ 256 * a ^ (e / 256 ^ n % 256) [MOD p] :=
      Nat.mod_modEq _ _
    refine (Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)).trans ?_
    rw [Nat.mod_pow_succ]
    have e1 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) ^ 256 ^ n * a ^ (e % 256 ^ n) =
        acc ^ 256 ^ (n + 1) * a ^ (e % 256 ^ n + 256 ^ n * (e / 256 ^ n % 256)) := by
      ring
    exact congrArg (· % p) e1

theorem pw_pow (p a e n : ℕ) (he : e < 256 ^ n) : pw p a e n 1 ≡ a ^ e [MOD p] := by
  have h := pw_spec p a e n 1
  rw [one_pow, one_mul, Nat.mod_eq_of_lt he] at h
  exact h

theorem e48 : (256 : ℕ) ^ 6 = 281474976710656 := by norm_num

theorem pw6_pow (p a e : ℕ) (he : e < 281474976710656) : pw6 p a e ≡ a ^ e [MOD p] := by
  rw [pw6_eq]
  exact pw_pow p a e 6 (by rw [e48]; exact he)

theorem e24 : (256 : ℕ) ^ 3 = 16777216 := by norm_num

theorem pw3_pow (p a e : ℕ) (he : e < 16777216) : pw3 p a e ≡ a ^ e [MOD p] := by
  rw [pw3_eq]
  exact pw_pow p a e 3 (by rw [e24]; exact he)

/-! ## Pocklington's criterion (the frame's primality theorem)

If `N = R * F + 1` with `R ≥ 1`, `N < (F + 1) ^ 2`, `(a ^ R) ^ F ≡ 1 (mod N)` and, for every prime
`f ∣ F`, `(a ^ R) ^ (F / f) - 1` is a unit mod `N`, then `N` is prime: `b = a ^ R` has order exactly
`F` modulo every prime factor `p` of `N`, so `F ∣ p - 1`, `p > F` and `p ^ 2 > N`. -/

theorem pock (N F R a : ℕ) (hR0 : 0 < R) (hR : R * F + 1 = N) (hlt : N < (F + 1) * (F + 1))
    (h1 : (a ^ R) ^ F ≡ 1 [MOD N])
    (h2 : ∀ f : ℕ, f.Prime → f ∣ F → ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD N] ∧ Nat.Coprime (z + N - 1) N) :
    N.Prime := by
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp at hR; omega
    · exact h
  have hN1 : N ≠ 1 := by
    have : 0 < R * F := Nat.mul_pos hR0 hF
    omega
  have hpp : N.minFac.Prime := Nat.minFac_prime hN1
  set p := N.minFac with hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hcast : ∀ x y : ℕ, x ≡ y [MOD N] → ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
    intro x y h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd hpN)
  have hbF : (((a ^ R : ℕ) : ZMod p)) ^ F = 1 := by
    have := hcast _ _ h1
    push_cast at this ⊢
    exact this
  have hN0 : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hdiv : ∀ f : ℕ, f.Prime → f ∣ F → (((a ^ R : ℕ) : ZMod p)) ^ (F / f) ≠ 1 := by
    intro f hf hfF hb1
    obtain ⟨z, hz, hc⟩ := h2 f hf hfF
    have hz' : ((z : ℕ) : ZMod p) = (((a ^ R : ℕ) : ZMod p)) ^ (F / f) := by
      rw [hcast _ _ hz]
      push_cast
      rfl
    have hle : 1 ≤ z + N := by omega
    have hzero : ((z + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hz', hb1, hN0]
      ring
    have hpz : p ∣ z + N - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hzero
    have hg := Nat.dvd_gcd hpz hpN
    rw [Nat.Coprime] at hc
    rw [hc] at hg
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hg)
  have hord : orderOf (((a ^ R : ℕ) : ZMod p)) = F := orderOf_eq_of_pow_and_pow_div_prime hF hbF hdiv
  have hb0 : (((a ^ R : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hbF
    exact zero_ne_one hbF
  have hdvd := ZMod.orderOf_dvd_card_sub_one hb0
  rw [hord] at hdvd
  have hp2 := hpp.two_le
  have hle : F ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [← hp, pow_two] at hsq
  have : (F + 1) * (F + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Primality of the factors: one gcd against a factorial -/

/-- a number in `[2, B]` coprime to `k!` is prime when `B < (k + 1) ^ 2` -/
theorem prime_of_coprime_fact (k B q : ℕ) (hB : B < (k + 1) * (k + 1)) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q (Nat.factorial k) = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ k := by
    by_contra hc'
    have h1 : k + 1 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hdF : q.minFac ∣ Nat.factorial k := Nat.dvd_factorial hmp.pos hk
  have hd : q.minFac ∣ Nat.gcd q (Nat.factorial k) := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  have := hmp.two_le
  omega

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa using hb) h

/-- the top pool: the product of the primes up to `31622`, as a literal. Nothing assumes what it
is: `PR_ok` checks in the kernel that every `i ∈ [2, 31622]` shares a factor with it. -/
def PR : ℕ := 0x6ce42a43cfcb5915ed5583ea973f79a6af8a6528fc818d18ce8d97a69d0a0e84219237c85ef5d8d76579a89867a4e60cf55a2b2516f8462409a633cb30cabbb812eb9925498a32ece37b5f0d7c8d0235e1c5ce3cb03bd56256e5670e74e39a709ca8552931e2b38aa979414c2508fc6bf6797ca039610d4a49e14f49de52d67fdc1cca2a62ab285a3df0a7605c82a6df785ebbbc1bba8b062b469c4c4fb0734f9a414cb09e5f721b4859550d54f4f62439c4321cd03152ca6c49d284ffe0934639126f90de99e61091502c7120f4e5aac6cf34304ffd6406ec387fd3b00f432b64d9aeebc733147f1aa8932b9f885eb990ac7f6c0554ad4d6b26b220194fe9db16e832a9ca35a68403968df0225c60e41b0c6c1635acf176a8a24fe86f9c1286692a0ee45e61a5d802ef4d4918c5fc945a797a1dfa232a7e27d35de1b0b537592c1b99a0e0cfbb4c51f5916b1c63f1c074e6c7fcb58f998c16d5b0a5497d655099463b456622365bb7aa90799fc15a9f40bd526682e7f15c83262b5a696ce2995277e7d08f8070c02ac5f8a9961343be897e774c33da8d2e92ace0704c15afe251898b5bd2e01d23e5998d88cebcbd355b36ed4bd846eb95ce6f2c329326857215d43b98d076b0750bc0bf9ae88786d02c4635be59d85a48f72adb37fbec94a56a9d80d908a3dedc91e101a488e2caf0754a15e37a8fc26d0e6a571e99e61885ed61854f00e485b6629a5b67b4195d3e2c0448f20a50f2ac6d2044cb53ca645289c4ef21dca8cbccd44d85c08ba0efd83200b547bfcb9f5fed2f8d96d965fca0c882ec9087219becf5484fbc32a4a7d282f020530e5579f8a1ea6d27b599bdae9dca19f4e0d76df7a47fda87e9f3b9462ac109050b05dc30c62970345ea959021d7a76a177f54305e37a5630a7d596ae63901b2230d88ef890307b4f690a98965a0bc1d34c5c92c300802b5eb096598c3c8cd36d16ef11e81dc23e1d2fed2c18234190bc31203a2b932af9cba237c2dca1b304c89971a65547038a44da5852914f4c3478083b78a73f85071961701c019a700cdb022bda90a22b93d1316d3e7a733ee285a2c972557d5d6ca3d9b86c7138056e33f2ec6efee41a5e6b1427899e3dca6b1d9415781fdb2092dedd7695102a38cc52a202230b2c792d27bf65c646f67e9a4c82cf46db4625ff8f1469ac2518db8f5e4a37f20c3cc993e04b8357ad0349b177e8306cad7e396c3b9b5fd9bf495cedf18e90679b36bde60a2cd1b17e8ccf1037236eec86a8c18cb46a835792ed8dbc794c19e0cec08de7dd5a4bbc357ee474b1a08462478128c06400e3eb6c0981b12652c28dcd1b6778dc509d75da49654e3a36493c5c5a47793b0a1156f28d887f2e004fa4fb1a9ac4d8b818ab6102d57b6d6f8724ed123a97a862df0f4ddaec862f3a1c47bbce430729e4e0d848ab212daee2d8f22eaa3efbeb171d601d08d67e822d9db128429e6302684036244b841016ab6a1b912452d84edea230c201d9ffdde3b3e1078774e835a93fa5e039e5981380fe37e1b54c6f8a3ad47efbcb6963be5936a1513b15dd24d0d047c2d5c53f88799a9aae02e167aa3117f2cbcaa76031ec75ee4b415965282caeb7dfb83970dd30006b7ee4a1619fc18526ab3347fcedfaae32b3d56dbb2c62f15efc275e1f9fba32fe85e8a30f3d35b65732fd58531f98a9810f357b8392e8935af8c41adf6d711241defddd595934237f14524895fcc96131820ff03794880b5d02d7743099df39736bbc0b09a368bb6dc6f3a9d56259a354eded3c69e1b0ea12a494e3675e0767e985b77d3cc3cfb6473d479a9f7655503774e376cb0487c25fd733fed6cefcf9635d4d36e60307ebc2c1421ce2bb6e66c09128b0215ce5f9c3b682d37bb487079a268c93227d95bf8ccacc025e3dd14e3e6189eafa963053505da95f77e4404f234938114e90e87fee6ab52202101edc78bf33d58a68e3e1ae21140251c9968c1582bcd145e5a0a0dc06a0b51588d4b19dc0f26e9c34d3acc80152e2362a3c72a72a62a07ad3f7c3a5fa28a6a6db6fcbd45002a0c72bcf0be38b50016e4cda04907a9ed0b4fd7832c463b165483c49ce5f092e89122c6111aa04bdd068324b5565501b34ecabf8a8c11aca9ad01740d3071ac4726d4d51bee7ce217984ac44957fc2d68fe83e80696b5cd98ad187f2aabf2be6de83572d2fd7d1f9145cec8b05fe027c008156111ded4bc850e797a5880abed4176f5d6f607ffc8bccf32287cdbcd55ec7f9f3be5da8723aa148b139d8bd417fee1d83da2fa443f9c058e3cab15f044a08ede9bbac8690bd5e98a884c2fdf28a1f7c036416fd74fd64552900f0f622bf31938e2b0208fc317c6d96df7243557671a986c623eed86537396625e8130e5a7f40cfe2b9bb5562e76f0620f584f6b38d435243998b5e28b3fd30bdc5541d88b5efb7b8e43a855dc318cbf6f000a8c92b37a803a1bd29c402b08b3242d4fc3784f4ad1c18b0f1c37bd3e3c8b9fc549409c074313237ef6435797910de927f432e101ace8308a54ce2ca1296836d8e3f45f159fbff6753e9911a96c7d220496776c99418b82b3e4597659013a8ef16adfa8dda265d55da9977c10cbab15d40e3e31771826b71991d1cc02e6f6480497102abf298c0421de6cce8c541be3bd9e1e52ad7e1b6928537bb261074558bc893024439bad0de3b1795e609e3e42e5f4ef269f69a67824dedf4b43d3696c31837552cecc52b989c47c4a0b1cb1854a83a3ea74f19de449afd36df6b81f3146142b33e84c91139c1b46a2e135d89da7ee5c0e902b273afea5d3deed91233e932531d809cd60bdc5f8edc9c2d15ae6573e7177dd9ec9fd41e1577db6d9a653a43bda59aa9c827cf4e80d0cb04bc22df1d3d172fc71e46b70677f85b114238293a3f01e3422715af69c7374a3e7af5e1a3fcd4f76c41ba361badf0598dd315461bcd2cdeb532738ef835cdcfd2ed2261f093e95f0d1b9b0a2b8fa19e710549ee77d2dbe16a8728e2bd9d875063728ad39ccbe8551ca004fd8ff44d1a855bb07ca758cae807a8cfb50f5eb59fe5db0eb7374e713adb765cbbb12f2b26745c05090fe70e06c092219a1de27ebd7561a6796b27afad76597982df2d775e8ef355f05f744767ed52ce1f2ff94d17a885d87e7e6135857b62b1e3ccf009d52d0e4ba26fa2749ed3cad2b792b63d5b0f9f1cca8859c6daa12bc05896db47d8e33c2a22136a408e26707c126fb6f8a8a8caa97f916743e37bcc76be0168f4490d54951cecc2bb7f91cc3c8f0d0103c32617301752c41a95eab255b1bf4feb77e3e45c8e8b76ac3a87ca91b023b2d1b43d79787e9d83eb797811e81a6c4039d4a119bc58057a177676f35461d39e2f2afb27f399179e80b70d8422b80f8e145ba81d20d5a76b711d55d0380d77568f1bbd45c3a4b885ad96f109b1e2ac3d813b97985f60f38f2fca8edac44df73099417d9cfb1210933cfabbb2fa8932b1bc766292814bf2f80656e367739aa9872ecdbdc0308b181897c470ee926b6ead918db968eb2e3aaa24ee4e54ecd9abee71d94b8d0ce03739e197bd45bea25a92c3eda792afbe8716898843db662a59edefc2ffef39d6baa3feeb6319991bf33dc32f0b8c6e1fa6de240fb2671c001fcd5408b82cf543771cbdba6703a7472b6c7a7a5d18e983a91a0517c781758bad8536957da3129be70a29d6760635da83796f2064d3b078c7827ade2e0d6ea92118dd3cb01693d632cc530a3dcf54ae392c24df2abe4c013c6c08f2dc7b4f1a50c4784133ca2093520a5a16e559a125b0660f8b47b456a68d1ee040d869d938c312b60139dd28d435bc03ad4822030a58219a6b89dd5b138acfa3f3920e59fd2a374fe38b7bb749c0563cce5bb65851f418eaad7a0688c7770648693108951f2235c5dcfcecb2f9ecb0a206768640aabd866589f9ea63fbd47d9b0da24a161db9a8bdbbf5823ec46a951a5896764ee6e42beafebb8fa3b4a569ab87ec145af5b3108274eb27092516e5154d6e355482d0e5c9ed862835ea17947d9e00daf01c33b03614ece95c844d559a30dfa24e126248c70bff241e28a3508c3cfb8855bfc7a20cdfe499541ddc86bfa27a72f08d4d31783969463588e6b179dbf81100793016f6e947901631ff56be5c115df3071073b5d9d74d75c06482c3af2ec0a198ef8779fb75155d68041bccd3011c8fb624a29e002582502a9ea1ac55962395dae660594eef7894ad4c7c5591f27c8d1b15cca8c0907ee13265575169a2371733eeef84e003418d30e545e4877a4ecd9bcb9190e5d85daa592d627b6b04bb0d317a68d11f0e6088a65f2d612b39d26439db8c25a7bc844901fd687c29f513baa20643f3423ba0b0ebaded772f1ab8dec94c92802fb2e480bc3a9200b735126cb60184157e9646bd88610a39d8a8ffb4ada694e387987670c3018c4517f6f2d44cabe0a33d0431b5996e385318d4aaa14fa2b53eb21cf40a598464a5a2d1504aebf68fcd11d9e0123f92edfe80720c16c0f7333924d036cba49abc8f80626670d2e26b0e3e094aa1dcf98dd1c443e697ef1a2debe6c03eb358d5d937de74ce8f052f297594db5516a24ae8e41f6d01dc1338e3fb3e090255a86cf3ee5c2c1879ad3e5ca9ab035a1127b41ddc166cb984c18672aab755a26cd4d9487ea0025e2effecfb310e68d8051ea6a88bbf1ee78fb489216a94dafb2b9436abd9dfc2b961819bbf55b66a55500b34413b06ce843c9fde04e0ccffa580150c3c7309f240dc50bdc7d323f0c6d21f942070812eb319705aa9d2be0d8aa7c009a0823c8b4be5ec105e951ca0fdfcb4bd15a4a98829ba3aed86c379f108f7e7db16f43e3aa5679dbb08ffa3850e31e26a35798f735963a5e180228e57c7890d347f3e7f332c2e6c358de62ad06b2e7f99fc5370749f3b87e230db43ee8deaafa5ea7fff503a2e6a58356fa765b34aa65562e48f86da87a1fff194f4e57a633ac0884dd6c92a292323888e522a49126bc1795f653db625ec2e3b4284526079508e9b67be8a950b5312b9237c274be40af49aa2fa033dc86cc92e8fc3b11807de26044595152ec592343106cf1d02d7ae2190b3769aab8755929111a1217e70626a3c9efc5535c837a619ba0e428bcae3c5780eb7df70a869eed9c2d5fe07833651a8b7aff57431be20d3c46943a90fde0bf6210a01196736cf3bc0ac99fa868b934bc4ef5163ca58d5a4258bb9d5eb95cc1636fa8feb6f0255a980227871fd86abec56e800273bbd2f52e0337a912aa91b875b2c94a95c75699c11c44fdac1661ba25b89373847820815a7664f7a21b76d5d64460f5f5c8d6ac9a7251f30107a4b68be085163fe26b547e929447e494616489d32561312bcccf588680a8c765a5bd94929364576ad34e76a165119de9b04a13232c81e18928696a0999998e16440cbc32b4df811cb954f1d33ceeee83a4b868e498855d2f56e8ff90caa48a1a292dec941ecc74513861bfb83384c69127e377c948315dded0b60840e3c4a76b2c60389d10ec014e1ccc7f3b03e9f30be5698ebe1f6110a6c70af8b0ed6fddfcc93ae68b784919eb64628051903039c6f1a95f6e1610b49151cb9278e9023ae492b9d9f881bc17a4d0c5419bff35b6af57151c61db52917437d6550cb286eecf58b9ed8a16b834731f6c343ddc6422301275759e3f836fb471c2d66e84afe9f951a6357f876a692b3af71270506c062baf5f962891c25bff1d2b7b05f44b535a7c3fc7d1ea8aa1ecb47e8d920b16bfcf5158a77d243a667845ae174788970ba4d16ad3b9755a8caa98d78cd47810cbd5199476308f20f05b37bf2b0f576d247cc547e4aa883296715d55a175a6fbeae05333b838fd3be26fca3dffca3e103afbba8661ff9c4167d553e9461dee62d5612e7c3d3e74063b09b186d63b87c9eb72c9940a37b705cf31acbe1b837ba26377ccceda022c855e4b9694e3be8286c5a0da559e8993af1c9cc815c5e0a15cada0333a064b6829bc9bfd97825c9516e8454aadc1cff002848022a255cf835773512943168bbb1811889dc80e8e7a01d55ea25da2aebea5bb2d919f190e6ad7fb60afd51a8409aa17e5a2444c349bab06d0c57f2f19fb16f4198f97f08bdce69f5b038952fe00e3a8226a6d5e7df22814b173b80d8f90e9babd770bde879902851a8bf15d732d85671779eb298531df8be3ca2e114e6a424556283e67fc983c703fce1fc064a7577c48fe06b26d3f693a5cb3d338791e0b41d3d2d1d8dace9f31bc8144460782b7f57ca53b89236d8b46f2b6953a34098f5e3365b02316d0a101687d9bdc000f93a1ec4d4af40ad5537d8cb3bf73ec18c8159926a068a825c07f8b1f10e10b0514fb92fb7773dbe4f2c7969dc81afff9dd2126a9e74c2059c0ed6e5a3942c8a585463047bd78a03908174642b0effeb3f9936ae869e9645cc3b2da0165a72ab2288a8b6dbb5f72782bff941a3bbb294291c8c2443b8a8576b141013dd48015a673894c4e48532a5f8a07f2375ced245fe077a1c353b071427c84d1dc4ad0464622b94e1af3b12d1ef5b8f3531a684038aa15ac1efc98d5441ff47c5c7abe52192bccab58fa62508437a9dbf550a587f8aaa6d854a9908593237c105d495664f96c161224a910a2ec24169df83e26fcae91bd0b50b52edb4a84b1ab3b67986bdfbce11edee540a5ff295f7bff09ef5e99546ccc972368d36223b8f936f2c21e582baf09df318848137c34a0a590008373f3fb87d6002a77dbc28c1f589752106f18b668aa6abce3b26f17902931030d25f468b7f03e9bee0fb2d80c8df12abc808a035db4bfe02a4963469c90ebfddaa12694cfff73cc776613e2beecaf9f53531498fba9d49d6c6c4c0460704fe177f3f7f4bfd680b210ac44187cda2e8629d353b1d733acf0831f8ce5775ed105324d4c147b1a662ab800faf8f069662973c1de38102bd4abdcbdac72816140668e11d2bb0034e0eb667608a9f150c9289c58098f62ccca7d282a7c45b01b3c27532240ea85ccb169db684eead97a655c4fe9ba160fd4a04413b293dfda94460a5c1b44901e34d51afbd7ba092bc7c1d522f78593c7bce83ad7f9b2a415e0e5b5a563b8abb5f5fe51418eaa4456fb2cdefca0e2fe7753e39776c50e80b03f9cc2b69f3bb9014b00d67fc6b9e3443a8b2f9464550c58aea7e9cc358ef1ef5456c38bdacc4309b47c23558335283105d8c4c728ada3443858a58567d2acd302f80994ca4a79142f82cb0c4d792a611858d2db6da9529870ccbf8a7a6ed627f8c64fff70c0da5a4d7cd1b455bca555f7dfe91c37f038f7a8c8955c5865e5a4c602aeadbf816156fb7fbb7486a0abeee092cdf7e7d1b2c42416e83e27d29dd396531104dc9902b7ab22cffc29743a6846e19c53336eff93c0a4761e1bf7ae6b36f731de8b67883a8e719f38757f5b66db5f268eaeaddd5b94eb83037774431cda571153c202fc61f222ace984e52083f0a7b2fd40528401e3f37e9a5a63f9d2ea0c774f6d96dd68979bdb3c03e7f195589160892b97cb899e48f1acfb002fee57e19cb3a68971d5d94c5ea0a86ee8ee8560efe9bc9b0ac0b7fd02dd115139a34e621f39947f1d68d7d04353700e04fec8883ee377588079b6a1b9cc50b2902ad548954c80e60fd700a8aa53cf1e0034cf2752f6de95ba26ffcb721629c2e454e3930ae6d9a46b83df9e403a1566363b4e6aa33f6ecb97e1b21f92367ac539f9a428f3ee8a178d8419d409e73c1aa4754649d7a57869c3254464e47345959a8dcba02d12120b937b8671188853756049ab5a0b5f29662aef9cf2cbe0ee8143f902ac46b236d6a52bb05c690a7127d9c685880c209c53985efa942b4a7dc2909b04f4dc0681d48848efb6f82c24aa97a4cad5ff68aeaea6abb1203889b5c2d90369e028f13d7fdd27bb53347ee458ac5e1d5979538c1d1e970b8c033a5b1935fef72

/-- `allg P a n d`: every `i ∈ (a, a + n]` has `gcd i P ≠ 1` (binary split; `d` is fuel) -/
def allg (P a n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => cond (Nat.ble n 1) (cond (Nat.beq n 0) true (!(Nat.beq (Nat.gcd (a + 1) P) 1)))
      (allg P a (n / 2) d && allg P (a + n / 2) (n - n / 2) d)

theorem allg_sound : ∀ (d P a n : ℕ), allg P a n d = true →
    ∀ i, a < i → i ≤ a + n → Nat.gcd i P ≠ 1 := by
  intro d
  induction d with
  | zero => intro P a n h; simp [allg] at h
  | succ d ih =>
    intro P a n h i h1 h2
    simp only [allg] at h
    cases hb : Nat.ble n 1
    · rw [hb, cond_false, Bool.and_eq_true] at h
      by_cases hi : i ≤ a + n / 2
      · exact ih P a (n / 2) h.1 i h1 hi
      · exact ih P (a + n / 2) (n - n / 2) h.2 i (by omega) (by omega)
    · have hn := Nat.le_of_ble_eq_true hb
      rw [hb, cond_true] at h
      cases hz : Nat.beq n 0
      · rw [hz, cond_false] at h
        have hn0 : n ≠ 0 := by
          intro h0
          rw [h0] at hz
          exact absurd hz (by decide)
        have hi : i = a + 1 := by omega
        rw [hi]
        intro hg
        rw [hg] at h
        exact absurd h (by decide)
      · have := Nat.eq_of_beq_eq_true hz
        omega

/-- every `i ∈ [2, 31622]` shares a factor with `PR` -/
theorem PR_ok : allg PR 1 31621 20 = true := by decide +kernel

/-- a number in `[2, B]` coprime to `PR` is prime when `B < 31623 ^ 2` -/
theorem prime_of_coprime_PR (B q : ℕ) (hB : B < 31623 * 31623) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q PR = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ 31622 := by
    by_contra hc'
    have h1 : 31623 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hm2 := hmp.two_le
  have hg := allg_sound 20 PR 1 31621 PR_ok q.minFac (by omega) (by omega)
  have hdF : q.minFac ∣ PR := by
    rcases Nat.coprime_or_dvd_of_prime hmp PR with h | h
    · exact absurd h hg
    · exact h
  have hd : q.minFac ∣ Nat.gcd q PR := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- the factor pools: `k!` with `k` below the tier and `(k + 1) ^ 2` above it, then `PR` -/
def fpool (f : ℕ) : ℕ :=
  cond (Nat.blt f 9) (Nat.factorial 2) (cond (Nat.blt f 81) (Nat.factorial 8)
    (cond (Nat.blt f 6561) (Nat.factorial 80) (cond (Nat.blt f 31684) (Nat.factorial 177) PR)))

/-- `f` is prime: `f = 2`, or `2 ≤ f < 31623 ^ 2` and `f` is coprime to its tier's pool -/
def fOK (f : ℕ) : Bool :=
  Nat.beq f 2 || (Nat.ble 2 f && Nat.ble f 1000014128 && Nat.beq (Nat.gcd f (fpool f)) 1)

theorem fOK_prime (f : ℕ) (h : fOK f = true) : f.Prime := by
  unfold fOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    exact Nat.prime_two
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.eq_of_beq_eq_true h3
    unfold fpool at h3'
    by_cases c1 : f < 9
    · rw [blt_t c1, cond_true] at h3'
      exact prime_of_coprime_fact 2 8 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c1, cond_false] at h3'
    by_cases c2 : f < 81
    · rw [blt_t c2, cond_true] at h3'
      exact prime_of_coprime_fact 8 80 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c2, cond_false] at h3'
    by_cases c3 : f < 6561
    · rw [blt_t c3, cond_true] at h3'
      exact prime_of_coprime_fact 80 6560 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c3, cond_false] at h3'
    by_cases c4 : f < 31684
    · rw [blt_t c4, cond_true] at h3'
      exact prime_of_coprime_fact 177 31683 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c4, cond_false] at h3'
    exact prime_of_coprime_PR 1000014128 f (by norm_num) h1' h2' h3'

/-! ## The certificate of one prime `q`

A record gives `a`, `R` and the explicit prime powers `f_i ^ e_i`; then `F = (q - 1) / R` and the last
prime `fr = F / ∏ f_i ^ e_i`. -/

def prodP : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pr :: l => Nat.mul (Nat.pow pr.1 pr.2) (prodP l)

theorem prime_dvd_prodP (f : ℕ) (hf : f.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ pr ∈ l, pr.1.Prime) → f ∣ prodP l → ∃ pr ∈ l, f = pr.1 := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [prodP] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hf.two_le; omega)
  | cons pr l ih =>
    intro hl h
    simp only [prodP] at h
    show _
    rcases (Nat.Prime.dvd_mul hf).1 h with h' | h'
    · have hp1 := hl pr (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hf hp1).1 (hf.dvd_of_dvd_pow h')
      exact ⟨pr, List.mem_cons_self .., this⟩
    · obtain ⟨pr', hm, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h'
      exact ⟨pr', List.mem_cons_of_mem _ hm, he⟩

def zOK (q y F f : ℕ) : Bool := Nat.beq (Nat.gcd (Nat.sub (Nat.add (pw6 q y (Nat.div F f)) q) 1) q) 1

def certOK (q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 R && Nat.blt R 16777216 && Nat.blt q 281474976710656 &&
    Nat.beq (Nat.add (Nat.mul R (Nat.div (Nat.sub q 1) R)) 1) q &&
    Nat.beq (Nat.mul (prodP ps) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps))) (Nat.div (Nat.sub q 1) R) &&
    Nat.blt q (Nat.mul (Nat.add (Nat.div (Nat.sub q 1) R) 1) (Nat.add (Nat.div (Nat.sub q 1) R) 1)) &&
    fOK (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) && ps.all (fun pr => fOK pr.1) &&
    Nat.beq (pw6 q (pw3 q a R) (Nat.div (Nat.sub q 1) R)) 1 &&
    zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) &&
    ps.all (fun pr => zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) pr.1)

theorem certOK_prime (q a R : ℕ) (ps : List (ℕ × ℕ)) (h : certOK q a R ps = true) : q.Prime := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hR24⟩, hq48⟩, hRF⟩, hPF⟩, hlt⟩, hfr⟩, hfs⟩, h1⟩, hzr⟩, hzs⟩ := h
  set F := Nat.div (Nat.sub q 1) R with hFdef
  set P := prodP ps with hPdef
  set fr := Nat.div F P with hfrdef
  set y := pw3 q a R with hydef
  have hR' : 0 < R := Nat.le_of_ble_eq_true hR
  have hq' : q < 281474976710656 := Nat.le_of_ble_eq_true hq48
  have hRF' : R * F + 1 = q := Nat.eq_of_beq_eq_true hRF
  have hPF' : P * fr = F := Nat.eq_of_beq_eq_true hPF
  have hlt' : q < (F + 1) * (F + 1) := Nat.le_of_ble_eq_true hlt
  have hfrp : fr.Prime := fOK_prime fr hfr
  have hpsp : ∀ pr ∈ ps, pr.1.Prime := fun pr hm => fOK_prime pr.1 (hfs pr hm)
  have hF1 : 1 ≤ F := by
    by_contra hc
    have hF0 : F = 0 := by omega
    rw [hF0] at hRF' hlt'
    omega
  have hRq : R < 281474976710656 := by
    have : R ≤ R * F := Nat.le_mul_of_pos_right R hF1
    omega
  have hFq : F < 281474976710656 := by
    have : F ≤ R * F := Nat.le_mul_of_pos_left F hR'
    omega
  have hy : y ≡ a ^ R [MOD q] := pw3_pow q a R (Nat.le_of_ble_eq_true hR24)
  have hpow : ∀ e : ℕ, e < 281474976710656 → pw6 q y e ≡ (a ^ R) ^ e [MOD q] := by
    intro e he
    exact (pw6_pow q y e he).trans (Nat.ModEq.pow _ hy)
  apply pock q F R a hR' hRF' hlt'
  · have := hpow F hFq
    rw [Nat.eq_of_beq_eq_true h1] at this
    exact this.symm
  · intro f hf hfF
    have hFf : F / f < 281474976710656 := lt_of_le_of_lt (Nat.div_le_self _ _) hFq
    have key : ∀ g, zOK q y F g = true → g = f →
        ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD q] ∧ Nat.Coprime (z + q - 1) q := by
      intro g hg hgf
      subst hgf
      exact ⟨pw6 q y (F / g), hpow _ hFf, Nat.eq_of_beq_eq_true hg⟩
    rw [← hPF'] at hfF
    rcases (Nat.Prime.dvd_mul hf).1 hfF with h' | h'
    · obtain ⟨pr, hm, he⟩ := prime_dvd_prodP f hf ps hpsp h'
      exact key pr.1 (hzs pr hm) he.symm
    · exact key fr hzr ((Nat.prime_dvd_prime_iff_eq hf hfrp).1 h').symm

/-! ## Small primes `3 ≤ p ≤ 5569`: the bit mask `SPM` -/

def spOK (i : ℕ) : Bool := Nat.ble 3 i && Nat.ble i 5569 && fOK i

theorem spOK_prime (i : ℕ) (h : spOK i = true) : i.Prime ∧ i ≤ 5569 := by
  simp only [spOK, Bool.and_eq_true] at h
  exact ⟨fOK_prime i h.2, Nat.le_of_ble_eq_true h.1.2⟩

def mkSPM : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => mkSPM i (cond (spOK i) (acc ||| 2 ^ i) acc)

theorem mkSPM_bit : ∀ (n acc j : ℕ), (mkSPM n acc).testBit j = true →
    acc.testBit j = true ∨ spOK j = true := by
  intro n
  induction n with
  | zero => intro acc j h; exact Or.inl h
  | succ n ih =>
    intro acc j h
    simp only [mkSPM] at h
    rcases ih _ j h with h' | h'
    · cases hs : spOK n
      · rw [hs, cond_false] at h'
        exact Or.inl h'
      · rw [hs, cond_true] at h'
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h'
        rcases h' with h'' | h''
        · exact Or.inl h''
        · have : n = j := of_decide_eq_true h''
          subst this
          exact Or.inr hs
    · exact Or.inr h'

/-- the odd primes up to `5569`, shifted down by `3`: bit `i` stands for `p = i + 3` (a literal;
`SPM3_eq` computes it once in the kernel) -/
def SPM3 : ℕ := 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404000400004100014000500500110014110410500000010014500000404404100110400510000004000500400004110010400404400110100500000014104400100100404104010100004410104400100014414004010004404014010510104510410114010004004404000500100000414110100400010000004410100104400104100104414410004110504000014004410404500010114000404110000010000404014414000500100514004100400100500410114410104000014000500004104004014510400100010100100400510400010410404014004014400000510400004010504504400110110104410010100100104514010010510104510004010000404104000000010500114414114000100400414104400404104010100500000410404104510000414014010500504400410104110004104404010110000114400114400100514014004010004404410110410100404010104400504114010014410504100414104010400014004110110100114404110500500404404110410104500410004510004014414104100504510010014500504110414014110004514404110510504114414114515

theorem SPM3_eq : mkSPM 5570 0 >>> 3 = SPM3 := by decide +kernel

theorem SPM3_bit (i : ℕ) (h : SPM3.testBit i = true) : (i + 3).Prime ∧ i + 3 ≤ 5569 := by
  rw [← SPM3_eq] at h
  rw [Nat.testBit_shiftRight] at h
  rcases mkSPM_bit 5570 0 (3 + i) h with h' | h'
  · simp at h'
  · rw [Nat.add_comm]
    exact spOK_prime _ h'

/-! ## Even-position masks -/

def ev : ℕ → ℕ
  | 0 => 1
  | j + 1 => let e := ev j; e ||| (e <<< 2 ^ (j + 1))

theorem ev_bit : ∀ j i : ℕ, i < 2 ^ (j + 1) → i % 2 = 0 → (ev j).testBit i = true := by
  intro j
  induction j with
  | zero =>
    intro i h1 h2
    have : i = 0 := by omega
    subst this
    rfl
  | succ j ih =>
    intro i h1 h2
    simp only [ev]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases hi : i < 2 ^ (j + 1)
    · exact Or.inl (ih i hi h2)
    · right
      have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      have hev : 2 ^ (j + 1) % 2 = 0 := by
        rw [pow_succ]; simp
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih _ (by omega) (by omega)⟩

/-- the even positions `0, 2, ..., 32766` -/
def EV : ℕ := ev 14

/-- the even positions in `[lo, d)` (for `d ≤ 32768`) -/
def emask (d lo : ℕ) : ℕ := ((EV % 2 ^ d) >>> lo) <<< lo

theorem emask_bit (d lo i : ℕ) (hd : d ≤ 32768) (h1 : lo ≤ i) (h2 : i < d) (h3 : i % 2 = 0) :
    (emask d lo).testBit i = true := by
  unfold emask
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  have hEV : EV.testBit i = true := by
    unfold EV
    exact ev_bit 14 i (by norm_num; omega) h3
  have : lo + (i - lo) = i := by omega
  rw [this, hEV]
  simp [h1, h2]

theorem land_bit (M E i : ℕ) (h : Nat.beq (Nat.land M E) E = true) (hE : E.testBit i = true) :
    M.testBit i = true := by
  have h' : M &&& E = E := Nat.eq_of_beq_eq_true h
  have := congrArg (fun x => x.testBit i) h'
  simp only [Nat.testBit_and, hE, Bool.and_true] at this
  exact this

/-! ## The coverage walk

`Cov n`: the even number `n` is `p + q` with `p` an odd prime `≤ 5569` and `q` prime.
State `(pos, M)`: every even `n ∈ [start, pos)` is covered, and bit `i` of `M` means `pos + i` is
covered. A record proves the prime `q = pos + d - 3`, checks that the even positions of `[pos, pos + d)`
at or above `start` are covered by `M`, and moves to `pos + d = q + 3`, adding `q + p` for all `p`. -/

def Cov (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ 5569 ∧ p ≤ n ∧ (n - p).Prime

def Inv (start pos M : ℕ) : Prop :=
  (∀ n, start ≤ n → n < pos → n % 2 = 0 → Cov n) ∧ (∀ i, M.testBit i = true → Cov (pos + i)) ∧
    pos % 2 = 0

def stepOK (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 (Nat.add pos d) && Nat.ble d 32768 &&
    Nat.beq (Nat.land M (emask d (Nat.sub start pos))) (emask d (Nat.sub start pos)) &&
    Nat.beq (Nat.mod q 2) 1 && certOK q a R ps

theorem step_sound (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ))
    (hq : q = Nat.sub (Nat.add pos d) 3)
    (h : stepOK start pos M d q a R ps = true) (hI : Inv start pos M) :
    Inv start (Nat.add pos d) (Nat.lor (Nat.shiftRight M d) SPM3) := by
  simp only [stepOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h3, hd⟩, hm⟩, hodd⟩, hc⟩ := h
  have h3' := Nat.le_of_ble_eq_true h3
  have hd' := Nat.le_of_ble_eq_true hd
  have hodd' : q % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hqp : q.Prime := certOK_prime q a R ps hc
  have hq' : q = pos + d - 3 := hq
  obtain ⟨hI1, hI2, hI3⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn2 hn3
    by_cases hn : n < pos
    · exact hI1 n hn1 hn hn3
    · have hb := emask_bit d (Nat.sub start pos) (n - pos) hd'
        (by show start - pos ≤ n - pos; omega) (by show n - pos < d; change n < pos + d at hn2; omega)
        (by omega)
      have := hI2 (n - pos) (land_bit M _ _ hm hb)
      have e : pos + (n - pos) = n := by omega
      rw [e] at this
      exact this
  · intro i hi
    have e1 : Nat.lor (Nat.shiftRight M d) SPM3 = (M >>> d) ||| SPM3 := rfl
    rw [e1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hi
    rcases hi with hi | hi
    · have := hI2 (d + i) hi
      have e : pos + (d + i) = Nat.add pos d + i := by show _ = pos + d + i; omega
      rw [e] at this
      exact this
    · obtain ⟨hp, hp5⟩ := SPM3_bit i hi
      refine ⟨i + 3, hp, hp5, ?_, ?_⟩
      · show i + 3 ≤ pos + d + i; omega
      · have e : Nat.add pos d + i - (i + 3) = q := by show pos + d + i - (i + 3) = q; omega
        rw [e]
        exact hqp
  · show (pos + d) % 2 = 0
    omega

def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, G => (Nat.land G 8388607, Nat.land (Nat.shiftRight G 23) 31) ::
      pairs k (Nat.shiftRight G 28)

/-- the walk over packed record groups (`G ≤ 1` ends a group; a record is `d` (14 bits), `a - 2`
(1 bit), `k` (2 bits), `R` (23 bits), then `k` pairs `(f, e)` of 23 + 5 bits); `f` is fuel -/
def seg (start pe Me : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | pos, M, [], _ => Nat.beq pos pe && Nat.beq M Me
  | _, _, _ :: _, 0 => false
  | pos, M, G :: l, f + 1 =>
    cond (Nat.ble G 1) (seg start pe Me pos M l f)
      (stepOK start pos M (Nat.land G 16383) (Nat.sub (Nat.add pos (Nat.land G 16383)) 3)
          (Nat.add 2 (Nat.land (Nat.shiftRight G 14) 1)) (Nat.land (Nat.shiftRight G 17) 8388607)
          (pairs (Nat.land (Nat.shiftRight G 15) 3) (Nat.shiftRight G 40)) &&
        seg start pe Me (Nat.add pos (Nat.land G 16383))
          (Nat.lor (Nat.shiftRight M (Nat.land G 16383)) SPM3)
          (Nat.shiftRight (Nat.shiftRight G 40) (Nat.mul 28 (Nat.land (Nat.shiftRight G 15) 3)) :: l) f)

theorem seg_sound (start pe Me : ℕ) :
    ∀ (f pos M : ℕ) (l : List ℕ), seg start pe Me pos M l f = true → Inv start pos M →
      Inv start pe Me := by
  intro f
  induction f with
  | zero =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l => simp [seg] at h
  | succ f ih =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l =>
      simp only [seg] at h
      cases hG : Nat.ble G 1
      · rw [hG, cond_false, Bool.and_eq_true] at h
        exact ih _ _ _ h.2 (step_sound start pos M _ _ _ _ _ rfl h.1 hI)
      · rw [hG, cond_true] at h
        exact ih _ _ _ h hI

/-- the end check: the even positions of `[pos, end)` at or above `start` are covered by `M` -/
def finOK (start fin pos M : ℕ) : Bool :=
  Nat.ble pos fin && Nat.ble (Nat.sub fin pos) 32768 &&
    Nat.beq (Nat.land M (emask (Nat.sub fin pos) (Nat.sub start pos))) (emask (Nat.sub fin pos) (Nat.sub start pos))

theorem fin_sound (start fin pos M : ℕ) (h : finOK start fin pos M = true) (hI : Inv start pos M) :
    ∀ n, start ≤ n → n < fin → n % 2 = 0 → Cov n := by
  simp only [finOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hm⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  obtain ⟨hI1, hI2, hI3⟩ := hI
  intro n hn1 hn2 hn3
  by_cases hn : n < pos
  · exact hI1 n hn1 hn hn3
  · have hb := emask_bit (Nat.sub fin pos) (Nat.sub start pos) (n - pos) h2'
      (by show start - pos ≤ n - pos; omega) (by show n - pos < fin - pos; omega) (by omega)
    have := hI2 (n - pos) (land_bit M _ _ hm hb)
    have e : pos + (n - pos) = n := by omega
    rw [e] at this
    exact this

theorem inv_init (start pos : ℕ) (h : pos ≤ start) (h2 : pos % 2 = 0) : Inv start pos 0 :=
  ⟨fun n h1 h3 _ => by omega, fun i hi => by simp at hi, h2⟩

/-! ## From coverage to the block statement -/

theorem block_of_cov (X Y : ℕ)
    (hcov : ∀ n, X * 1000000 ≤ n → n < Y * 1000000 → n % 2 = 0 → Cov n)
    (b : Nat) (hb : b < 400000001) (hlo : X <= b) (hhi : b < Y) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  intro n hn
  have hn' : n ∈ (Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n) := hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn'
  obtain ⟨⟨h1, h2⟩, he⟩ := hn'
  have hb1 : b * 1000000 ≤ n := le_trans (le_max_right _ _) h1
  have hb2 : n ≤ (b + 1) * 1000000 - 1 := le_trans h2 (min_le_right _ _)
  have hn2 : n % 2 = 0 := Nat.even_iff.mp he
  have hX : X * 1000000 ≤ n := le_trans (Nat.mul_le_mul_right _ hlo) hb1
  have hY : n < Y * 1000000 := by
    have : (b + 1) * 1000000 ≤ Y * 1000000 := Nat.mul_le_mul_right _ hhi
    clear h1 h2 he hn hcov
    omega
  obtain ⟨p, hp, hp5, hpn, hq⟩ := hcov n hX hY hn2
  have hsum : n = p + (n - p) := by clear h1 h2 he hn hcov; omega
  have hlow : b * 1000000 - 5569 ≤ n - p := by clear h1 h2 he hn hcov; omega
  refine ⟨p, ?_, n - p, ?_, hsum⟩
  · show p ∈ (Finset.Icc 2 5569).filter Nat.Prime
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp5⟩, hp⟩
  · show n - p ∈ GoldbachSieve.survivors (b * 1000000 - 5569)
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000
    unfold GoldbachSieve.survivors
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨max_le hq.two_le hlow, le_trans (Nat.sub_le n p) h2⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hrd
    rw [Finset.mem_filter] at hr
    exact hrd.2 ((Nat.prime_dvd_prime_iff_eq hr.2 hq).1 hrd.1)

end RSFrame
namespace RSData

def D0 : List Nat := [
  0x16b2e8002008031a9000e388018080f8650012c8807208058bd00e044804608008a5b13cd8803e0f3c6400b2080042d01828880480800107080015b0a1dd9000c08004eb1228e0801e01d8ec001e0cfd680006665a8400140801c270008b4802a02d6e0001c69f1c8002a08017e1279174805420102400320b1038002e0b69f4002a0233b800500601d8008401d9f00670041fd002cc08024430034b8801892fb780042081643900014c8028200964000608000d306e7d880320803263000d54801cb923ec00300849a2100003c80180801a7b0cea248062023cc80006091c4c0040080037707710c8030080023b3548dc800808002d7121b048034080017f04b7448018a6986c003213bec0001872569000180800043616120801602d53400180818f25000114800c08000df0df05c807a08010a30f9f988034a608f00060080bd71005730962c,
  0x81410d00035080420c0ad41000004801e080d655000250801e083aae100005c802e08006f10f1e78803048cac8000e098c8c00240e73a40070080061100486c803e08016a9002668801604962c000808013810372ec80700800eb10c900c802414481c02840800c6d001684810e0800a630096d0845c0800d690012e880a0080da230007088002086ee990001c480ac0811a1300048c802c1386ec00c405f79c004a08008dd035698803408003f10d020080a2104a84001a3e007800101ff098000889c5b8000a08008cb009a5c8032080163d001060803a02b0d4000c159594005602f7980016080f067002274800e2cbea000220801069001134800e1f6a0001240804bbf01315880d802d6180084027f0001e808012af06cf7085d00801421002e10813c4b75d8001e080198100285c802608415d9000110804c080f9a9000978801a01b13c003cd84cdc0022,
  0xd0055400c0080214907df4c804208003ad007530801e08002ef023c94805404c794000608006650387c0800c04b49800140800503045d00801008002650ccae0803e08019db002b8480280808861000c6c80180801039000f548012080007f0330c0801e08021b3006864801e0800161026e98806e088687f0000d48114080067f38771c82500811bfd00012c807803d3ec00120800b99041a90802c08002ef0632d8807608058b5028104802a0653e8002a08125b900234c801ec9c0180186157dc4017613291001f00801583170fd080545547a8011004044800b408001d30800241010721003602a8a4000608005ab08005cb003ae900340808885001380803c08f14a10000488012047694002a09c3f00014035af800c00767d8045413d4c000200800053080019102d201001c35c0b8008a2a7a4c003208037a301a9f0807608f0751000024807a02aad000e80861ebf00006080120800cf10013ec8026,
  0xb06b800062ba3f4005a081d647000f788018be37b80006a1a9b4008a0800a1f1dc77880180800fa13f2aa8800c03bf40003c08069c100ae488024081813d001e008012097f140014080bb2d001a148078080031344e15481560485f8008203573c00301038b4007a080008b08000e9039941046077d300002c080161b006a888004080005302ee60802a0800b470d5d2c806e0800e2f5e54708040453090000808012d10058a0805203a4c40032080a4630005f8800aa9a034000e083ee370000888082080ee19005f9480380806e93000a1c80dc1d279400240800c5b0211ec803c45971400c208011e734ec38800a09e724001418ab740036105910000a0460ec002403b55c010a0800cbb009e20817408009710c1328835422aa50034837d500005403921800100826a970001f8801408008410e1dd08018080183500986080643948180072,
  0x80455501a274800808003971ae0ac804c086a6c003208015bb00475080fc0932d8002a263e7c001e1c7cd8000a08015cd000e94807e064c38000605c61c000619b180010e080a4230025bc800c5a609c00600801c33004914812e08690710000508670080095901125081500800481004d70802608000c7088804800601a758003408018df01581080440800373ac79f880100818bad001a8880120819c4500009c801a463a30000c2341280004080838f008970803601e9e4000caee6c400300d0fa4002c382024001c0800b2d06a9148030080065b08006650037ed000e0844735000220804808002e7024f10800409e5395000018813a0800233080024b008d5d031e080e9b90003e8861263656c002e76c0c8001408f9cbb0000508018080469d01bf40803608033a300047c809a0800fa72c68e080060815e210003e4803e080332f002558801e0bee4c0004080150502b88480080829840016,
  0x33c000038169c3000220809f530026f48054098698b00000c803001d9ac00780800cb503bb8c809e0801c3d019388804004294800320800e1740213c80a2080f637000f70807208010a5048584848c081ba1300009483b40215840004281a9c0024461874000808637cd00002c804c3c36cc0032343630009c080052f01ad3880347418d00012051b1c002a080860f0109f88006080003d040c14800c08002570d11b480d40cd915f000004802a0a66b8006003f86800760801d390009cc80422c06880006080013799c7bc802a08020ff022d88803208003b30055e480be2e2c18004e08003fb08af0c800208007577bdd08801c034350001816c680004a080011b012e9c80ba909d2801800801d990125f883a815ac180406679674000e41c50000b808002ef00b1f080060800427003e6480060803b9b04075880180800f3104bc1880020856de30000648004,
  0x811d310045fc80300803b5901944c8008088b66f000044801ec2f5d0002208001fd02898c803207553800161c0b0c002c080628d000f4c807808052c300038c804208007db0031d080420ff3ac00be080007f1da150817008001a50097d081c609685e300000c852e080049d06e928801a0803901000b0c801e1fa6c800180802027028808806608006110024f48004080236b00332480380aabcc000a023cd0006c825768000c0806f17001c208012080003d065544803c093ad5f00000c800e0aa0fd10000088084045760002e080034707bf8480e0080085d393b8c80ea6600b000100801471005670804a4b1e440586080058f02e17082540a9e88000abe4904000c080303b045f2480182f3e5c005008023c5062f3c80e4080069d1e7f84802e08029110006d880249fcba00014181418004e081f35d00082c80f0157f6c00dc4208dc0006058f380038117d480004,
  0x80007f1aa7d0802e080051b00d8b4806e4c4f38014e03b07c04f80800de722dab480680627ac0022080028702e36880920800a9f65ca1c807e0800c3105cbd881122a1bb4007808290830001448138085424d00003c800808010f101447c801608051710028c880322db1bc002808009770034bc8008081b4150000ec8066080232700066880480e52f8000605cf8c001608001c9026e808026080353302936c804842160c003608033350006588072918c34002a074e00002808039a7000690803e08004c7003344803c0803853008984804e080cf9b000820805208001610800623016cbd01e8080543500166c80360827ed700034080a60800fa72b16648048080253100068481c80804c2d02b83c85720a13f0001208000671b466c80947ce75c001486a0ac0016080044f05bef0800804f9400034080040f01b1988078080009d288048809001ab38005a1c647c00140807ead0002a4801e38bbb0012a,
  0x32601800586e3e680066093f6c004a132e9800a61a0f04002c01b434000aac25d0006c0800aed03c8288104080062b005fb0812c4fe988014a1922bc01e6093fc49000038802808007e11d1cd8847652b5d40052080b2bd0003a8802642e794005e08002810a9a708018080018505acc0800c03e418000c01c950000c0800599009e2880a8080cedd0015a88042b8ac1c0014084126f0000bc805e136a40005a08039cd000414802a08001077d305880060803bad019a64803c080353b0004ec800c0c7014003c01fbcc000c0c972c0036080148d000ba0800c0ea498000241449400de0809df1000248804e080c0f1000bd4801e10d530007e0800233007e3481aa08079f7000260814e6044f4002c03facc001008000bf08003c706ac8d000e47c3f000340800f0b0076f8801e0800de500b28c8036080aa710055e0802008009f504a1a08048,
  0x8004eb2cc7c0800e046ae4002208072550004e080240800ef90d33f880621a955400c40800fb505ff7c803608793c3000120800650694c006608014b100e268801e081012d000ce48002a09e8800b40803bb70101e080160802e8500411c801e08067c1000cd88092081cbc700024480960801565107638801e0802add01d54c81e0b71c0401b00800c7705878481c20a0e680024080071f2633008088080006b034c508006080020b01368c804e3dcc6800720801c2700788480140801e8f000ac4801014bfd4007a08008e1015ec880ac08fb5f1000030800c7c2468002408256130002d080d4082caad000268829e04e95401460803a6d00520080100802c93002520800e08006650717d48022038280001208002a5aa8764802c080ce2f0011b4806a02463001d60c3e9c001645d66800da080061f09c734816c127ecc003c0800445017f7c800e16430800700d46e8002c080010d8f26008024,
  0x8070f900acc8802408001151f0e0080f80801387274630807008000e5020670801220f2bc0042080049312dc08802c0719f0006405374800320822fb100092c801008001d3080035500bc0500b434fc8c003209f3b800f401a250012e1aaeb401380828ca900097c817a4317500022080079d056034803601ddc0004a02c374001c083c7bb0000b4802c080013900b9a480300800c9503ca2480645a9c24005608070910035688010080151f00382881048473a000f008023f3012ec0805408029d70010d8800a0826bc10001148066027fd8001841a1c80006080010f4c7dcc800c08051c100039c802a08003b300ae9081f40800d8d0019b883481c8f88005808002770405a880120801ef7004e0c801e08029ed00430880180821e0b0000d8803c8a2a60005a0be43400060bd06000480804ed700033080060993ca900002480020800083038e0080040800593030ca8808a0801f8502082c8012,
  0x8001a300a1e0805a08099e500a60480fca0c4e40006056668002e5886cc00180fd7c400ae027e400044085e067000028804637bcfc000c0801a11000ad4802a01fd40004a0800257016b4481c24d2298023e3a287c0078080064d372ec4800c54c27c0194844b8c010608002f50069f08030084ab81000390808c0818901001b388004c19890010a0f130400100800fa31128fc800608005ad00a9b080260811ef3001354803c04ed9c0084080ae5900a924806401ca34000c1bb60400267156d80058080018d009918805c0802a6d000730804008243a30000908038181be00048080535d00047081cc0ffaf800da0800b9321c67c82f80802e01000d5c80080802d3b0296d48018acbb6c00342f98d4001808070ed0021e48048080010d08002a100fb050002ae09b800a2283edc00040804a0301173c812208001b126159881445b0c100124,
  0x802c930009d481d208007f705f4a8800c08000b3c9ccf0801808003372fed40806e0800455531c4c8090080363b034324802e0d1ce800300807807013398801e271c1400602b39d4002c0801d4b027a0c80a80805209000c948034080055dc5733c802008000b58412c4805808140e90025748098081260500046c801c0a0581300000c800c0803059003abc80443e1dc400a8cd832c00ac08049d300060c806c0817abf0000b4801e080043f02adc8803675b2ec01520edcb8000c08826bb0000208024080762100b108819e0800b290270dc823e1c356000f0368c4000380c6950001808005032b4c208004499c9800960806a870037a4805c08854c003003b7d400ee0802f05002c88801e08000175d440480300a867e100000c8074499dcc012a11b56001e00809e6f001f2080149e3d5801740876711000170801c0825d0300013880082a500801124c12d400da0300b000a8,
  0x801b47000ca8802c0800f4f06e5908450cc76900108080026b3e7be08034089e08003c05304000505293a00162080098511da0480520801f1b0ca2d8805c08003f52794008028080336b05be30802413fae8000608054e90009b480148b5794001004be4c003c0b65bc00903dc044000808003d101926480ac5958fc003608071150005b8802c4fcb700196080025f08006cd00746500960800edb2d0468817603c47c02a60801d7104c7c0813608031c3006c84800c080148d07707c80020802db5000a5880a80810327001348802a027064004609416fb000018802c0801b5900473080400800ffd08ab70800c08018550b1498806005f7a800200803b23015268803a080048b81bba4804403139c00642ed8ec00aa0803db505d100805e6bdf54002029c474013c08158c3001cd48080bf87d400180b7d66b00000480820802821011c2881be58864c01543dafdc0284,
  0x815b1d00055c802e0826a9b000078801808011d7037008801e08372eb0000cc809608006650296a0800e16edac002402401c001c4888bc002605caf8004e080298700383c804c09c27c001a08012532adeb0804616cbb4003e080063d0119088024022580055e08030fd03002c80660b547bd0000088360080dde90008d88004080074b03c5d0804206d56c00200800b11009344800a4dadc800020d6a6c006c6b8294003a080ae9b0041b880203999c8000a0801e8f00693c802c0800c0b05caf48046019fb0001e080551b001a34803c3e28b400240804429002ae4800c14d74400560831e2900017080400800293010a1080a808157870003c081ce04f1c401861fc7e800d2061854001e080029505128880080269a80052139c2c0002080a03300610080240800259060748802208001afd15b6c805a0744c0001a10bb5c001208391c30006c88160,
  0x33cd80048321798000e0657dc013e0843b3500008080600800d55002540801696120c008c0808563003cdc801608265cd000510801e080605300024c803c2ee3e4002613add001ae08029110855fc803c08001bb72e37c800208000ad322ce8803a01bf6c002c2dc19c0054502a2c002a08031db0009b080282cfe2000cc08002e7018648823007ce2802d00804f4900e6f882160805689000d9c801632efb0008a329004000c080013302268c80020800527011ec080120800bb90c9b44801c05826c00180259bc00482f11bc0012056100004408001250379d8800c08019970746e08070080163d1b9a8080140800119030038801c08035ef0004208024262068007e506ed401fa0802e9d0051b882aa08266a50007ec84ec0803469001ac4801e08008e9015a80801208002f5019014801802fd84002c1bfa4c00368c1688001e0bacec000c,
  0x100001d4bd3008042080051b5abe6481fe04bc80022e08000710800097050ead0022080640300a1a080b4080fe6300010880141e13d0000a0800e9501667480420801697000fd88036084c7770000548020040f6c004c01cfd4004a10000833aefa0816207aaec01324cd578019e0803983000c14802e0801c55071b20805a080a58500c8ac80420802359033888804e08544ab0002ac803c0802add089ab4806e4c35f800901505c8006415b4f0002408123cb0013f8800c0802d9d07779080020804831002adc802e0803215002070806ea32a6c000408000c5051c248320096134000c08045e3000a84800a0802e25059400809c083998f000438808a9b769c016408055fd0016b4801209c4dc5000008801604f73400141b2824000a0425a000cc022fc8000e080ca4b000134803a0801c27127758805c08004eb00f680837c0b30e801c80807a4b0016f88044786910002a05ddf4003a,
  0x35f740010073a64004e8a0bb8002c091fe57000020802e029e740108082ef3f0000cc82005a6e5c01b408109e7000ec4815208067310011d882bc0800bdd219ab08150cc2610001e0801eef00080480801c1d4c000c0af634005a8eb518006c080253d0029f0802a15cc5c0012188638009405a0f00008c43040000408009253b1b88802476653000865451ac001c2171f4004408013f90077b48042266260003a0800257080d9c827c0800c912d5bd4809008023ad0244ec821c08c31c001a0c47f8001808005bf7c2b9880840803e6502c210801e08018f5005ad480220ed6f00014080d43b0001e8848408001d33050408038039fd0005808060df000a20805c0820dd1000758801c080fde50007b0800e08039410004fc8046041c88000608024a100faec807e94a280000ec83fec005e8b78c8001e08a1b0f00005480b6,
  0x7572c003e6d7d8000cca873b802bc080026b023d9080985869c00522142ed4009a5c3538002a153bdc00081bbef40036ca6118000a08005572a6114805c0804e17001364802805d29400060805cbf0004b0805a0803d9d007b84806c08000473abec4808c08016cf006c04807c1ea56c00320803f7d0031d0808404e71800220800fa307a8a4805403513c00120801297009ee880140816a1b0001908048080006708006b9051d01008e080221b0027cc804208002a5638760808a0802ee7019464801805798400c896d2d408520800f470016e880d25336240010080642b0027b48020028c1c000a08006f104d8508012080033d04be04800608000e3bcbc20805049b700001807a3b0006002e670003ca15498003a0803f3b00e70c800c0d7d240006080001d0800029143701002c0e64280004046da0001a08383f90004b480041b1f8c0038,
  0x139e9c010a08002f505fcc8807e08003e504b64c805808012af0013bc800c02433c01bc9b98d4008c08151ed00014c8040080036d00c35481a426ace4013e08008bf062430802682b10400be0805bb101447882460800a8b674364818801b7cc00060800c5b05896080900841ac100034080102939a0000c19e1c8000e0478fc0006081124f000be0801808b9daf0000b08058080013900c60080020800dff00babc80721cbd280036080239500428c860a19e3d8016e083406300027c8030080046303b8148032080008302aa188064080a7d100165080842a27d8000e90656c002802904c0018084bda50000548066080044f005340801e087426700009c8134080cbb300692c806c03c1cc003a0800859037950801e0d5f240006842238000e0841a6d0003f48006080b6e10005208022080448f005f34805c080e94b0032b480161c024800140cd93000062716fc0004,
  0x2e2f8001c080091da1bbc0804e080017b0b2c44801e01fc6800484cabf800f00804f2d003048804e08018f50110ac805a0e9d7800200865880012080402105460480b80825741000264809e0933997000028804e08030d700744480c40800ce302f4fc803005513400ba0800755001e60863005bd4000786d3470003245cd9400420a6858004215bd94009a080071f028b30803e080040901750c803c038fcc000a0800a850c9f1880320821c0700107c802a099d5af000010801c3e3988004a0ce95c0024081173700076c808e1ae440003c31f3c800d40807a9b002ba080820806c2901da3c81c808002c52fd4ec8152b6b468006601d9fc01cc01d394006837367c0058080059907ad0c8002690f80024008054e900f50080ca02028c00060800a7b007e60802449e3d800264a7844000c080038b01146480180af2ac0004,
  0x800dd527dc7c8028080110b00207c803008008831e84e4803e0800611009320801c080078d558228801e08124750001a480120816fff000138801e0802a4f0050948018080011b1a1834805c0c0c1f5000004813c0800cb903807c80720a0e1800bc080147500c6d0801031ebd0010e0810a7b0003e480de046ed801ac06d54000cc05aa4800601d15380054021f4001d8080729b0017d0819a0cd28c0028078cfc006c063294003c08002e7034ee480140290fc00421ea0100034081385f0019c8800208019ed0649e48028085ebd900009c801a080311901192080400800be100fba08008039ad0009009d0fd500001080367e0b0c0096080406d007438805a1dccb4000c08aac7700008c80820b2cc80062264014040c0281dc032008014e30bf42c804e0820fb1000850805ab0c7d4001602289000120802965075fcc80320829ec70000f8802a0803af300bf8c804e,
  0x800c770053c48072079bf0005c0808ce9000c08803474361000b00837d7b00049083f6080114702eba4813c17f58c000e019f10000c085e369000058802e0805ced0006cc801410daec0004b9504400120804a810003188030080017f024c48800e09a12c00f41ebab4002a0e5fb0005008009354e2d70801e08023f9003c14817ec631680182a8f97c0042cca9f0003008019fd002ff0801c0804f81007d288012081244b0004a480242a60cc00367ccaa000740592a8000a16725c0006176178062005fd88002a0802a25043274800c0e9b04007069eb5c008c0800943009c1c800a0801ff303bb20806e2785dc000608013270220d88018081018900051880040801da5063b40801e0801cb509cc3c804851f6e4006808013070253f4801008000291ffc5c819a63a5b000720800737772abc8114674b3400b808116c300114c8044,
  0x80448300b0d88060081133300245880180804e7900ede880900afb33d00000880580800a972da488833c08045c700798081e6082c14001a08005d57f4180800a41715c0032080159708e648800c080f115000110806408002a1009b8880020814bb7000374801044f994005a08003cb556b30802a0d068c00020801c8d0009288006080626501912c800c098edc00124637f000300807d39001e10804808006fb145640802208068e100072c803038e49400080670fc00660424c0004269d1a4000c0802a1d02b37c80340800cb502d18c8014020af4004e0800b7b004088801e08eed3f00006482640810e1f0039d4811818daf4016a080eb09000250804e08023bf0008ec81b005ef0c0120080b6e30004ac81d2040b900084080048180a8b8804408002393e560080280de1b0004819ef60001eae06b400201b6a040024381de4001e408fa0002e087bdd50000248078,
  0x80766f00338c801c080116f005334800c080085901f8b480c608003c702e7e88030a410d8015608000b3035fac811a080125f000c48808c3a0c300064080070903826880480800ddb008d488018080015b3c409880920cd724008a1ebb10015008005930040308060113fb000d208004e10069c483a00804c2100069c8116051a4000123a265c002a02f4b8000408018430096c0804a08003730867bc80463a1be0001e100009d23982c802a080a6930002d080180800d811edda080b40800de500493880ea0873b4025431820c004c0800655006d74803c08003ad032514806214db1800340800aed005dc080629ffdac00661000049771f5080300800493004af0805208334270001a4808a2f03b8000608419ef0003248042806ad8001e809ea4008608b145b000040801c0437b800320b161c00301723fc00460811629000258803208624b5000064800a6bc4c00044,
  0x8002f901bf1c80120801db30014f882340803e09000c2084f208748b10000f480160801d39017f7080840800f5900196880268cf5b4005a080e3270012e880340803af3013860800c3190c8001a038a0401f80802443006904800a080cbd1000c90800602c22c00360836280018147fd8002a080134f0955748044081a9530001648034083bc6b0004ec80480807d8f0026f4809e449cd800960800e17002c24808208013d931a538807809ce28002c03dfa0000a08000b30986dc800808007c395f1c48076081196b0024908014080033b1f6af8800a08006490a323c8054666a2c003c6c56ac0024084c6cd00029481620afb4800ea080574d00269482b40843ecb00053c808a0e93d80078be03d800480800295063a8882be2087ec00d808006470b220480423257c800f00800161010378804c080008908001330485d1003043a01000369a8b04011a0814ad30004508024a9cba80002,
  0xd9152c003208cea41000070808e0800e4b001cbc80542b1064001e0edc30000e0808fe1006ddc800a0eb1a0000c08017ff030528802c04ad70001e08003fd09b194802e0800827003588801a080f071000154800cafa23c0034083c7b100008480a837de8c00621ff13000660800dc900dd5c80c4af0df400d4080071301b5e4818408428410004448038080119b000de480420800bcb004858806c02e34005e2c6b5fc00ee08001cf080043f00e461001208000a316092c802a60f1980006092937700000c805a08b4b4100001880660809665002724801408e2ba70000148040081908b000894803c160aac0026147b5000421af36c000c080824900b3ec805e0800101023868800608006f10075e48008081c4410002a48034080059f0039e48012080007192943080501c5c1000a01b89d0000208002e32b2f14801e6fc7f0000408010c1004068804208006cd0440ac806e5f1bf8001e,
  0x830bd5000088802e081ee950000fc802a0800e1d02b458823a08024b5006fcc83501ff6b40352564ab0002008004a300bdb080180800821004b4080d2052f0c004650eb300096080038f37b084801e160368003c080011b015990801a0808cb1004114800cd399e4001c040d1c0008080305900072480220803cdf00c4f8800206668c004201fc70009a08007cd0821c4803208001eb0800355010a99005e08004630c987c8284080014b5068b4808206a890002405e878003c08001bbbf7c30800c024b58007a08013c325daac80120800dcd007a80802207d034001a08116f30002a880180801b2301382880300787280058080003d080006b0b6aa900860884e1100005c81a40fb08401a2081e05b000270802608005b30f11bc801208012c102a3408064080d099007d88809808f6ab100002880968f2d0c00160624900024028518003c85c17000d20802d9d0025a4827608016e100a3e08216,
  0x99a5c0020661e74006608067df0002d8801808000fb2a5e58805a0806a87000fc4801008001df02313c80080290e4002808070190005ac803e08a2b5d000088801808003d10190588048b25638000c08008e918611080160abc58900000c809208002cf00be00800c080080f0082e880120800dd50078dc801e081925900200880122914c400160800097d1e908802a0c3e9400600800e3b00bd848048080cca700396c806e04940801663d51a4003c08098cf00084c85520801aff0296d08386082afc0060a8e12c0010170de400680a20a4002408078a1001d14800465916c00200540c40028080a82b000bf4800e08043a900ff58801e0846dc9000284803a02e8480026042bbc000c080152900154c8012033220006c12de5800c002da28000a21915c000c048bdc001e08008f518cc60808c20b658001208377930006a48046080d6310008e88020,
  0x4d3b80038077f180072080321d03af1c803408001c900b154801a08012d1003ae8824c0854b0b0002b0801e080006d08004a902a875003c01a47c0016bd23100066080028d01d58c800c08312230000cc8072080281b018fa8802c080cfef000c1082c4080038f01e3e882fa0800cf70ff13c800a1a538000980c54d0003c08284590002688010333d08002a0451d4000208023c90018a080f008162c500068080940a39c80048080044f080047f003619001a0c7934001208006d306325080105cb65000180800f0b0130e0802416213800180804945011bf880182b1e680002830ec40040080b165000c0c806608003b3008e08800c082243f000150802a4a19e400aa0880eeb000068803a0334bc002a06f4e0004e72fa44005a0802c0f009810815e080bbcf00022480522100f0002c081e707000148803404be1004e0668d900342080037300a0a480627ea568000a,
  0x8006c511d7f4806a08001df080029506aea9001208009490023f48056d6d488019e06baac0304081b7af0014048036080127d433c68802408002f5154380807e0854e4500003c829c0c68b4013c01f7dc00380a7c24005a1d8210004e0802af1013ab4800a08002e76c0000807a08107690000dc8016080585d000c608014080727f007028800c1000071505520804c08010a5047ce880b401c7a00086205f9c00222391900014992d6800f436c3c0001a08018130028248036048a60001c0722b800b40803929002d008066080f80b002d9c80140820c2f0000948150103f6400060414a0006a07e1bc001801effc006035dd74002c080c367000cc4805e080665b0008b882400802e3701b7088362080055101915480ac08006a1029e44803238d1e800769a2b1c00a88cae64013808003590764948026080019107b470803c0801ddb005a98803659ac74000a,
  0x454ec001408007730471f4806003163c001c23b494000e08000a3076f58802808004e100370880b044181800c430d9b001e80800e8f0229408610082f1c10000608056073dfc00940691ec005c0f625c004edad998000c273da00016818f6400080e6104000c0f9bd4005208038e30310c880300aa538004e080279b000a14802608001af0372a0804011e9e0002a06f1740036080236b00576080d46735b80052082451b0009fc8056d2ccf8007008000890e6b68805a08002650061bc80a402f23401e608008291183c084420e3724001e134e80008ac68b14001808053990006b48008087ccf700008c8012113c48000a07679400900e9094000206f9100030090213f000010801c0808ee7000e88804801e3a80006080f04f0009fc806e0877f41000040803608097150092fc8058080011b02d9248044,
  0xe6d38000c0805e730054b080040800935034de8801a08002e301a11c800c08089d10011cc804808028c10433cc80d619f2600126426aa40422080e98300569080e40802285004b0880220ee2cc002a031110004401f46800bed6ca64002004a87c000a037098008c080091d1601808004023478000208ba1ff000014801e080e35f0033b8811201b024000620c538003ec2040400780800ed500194c80b2080e75300223880ea08005a700438c80600400ec00d223a00004b00221a0021c08000fb0730c880267c6724005a0eabd800240800bf50079608042c187840004080570b00467480780805fe7008dfc8032080083fc94e40801c080016721d5a880bc080586f006d10801808001eb09e1a0803008004a340a500802a204b9c004e0b3750003c086755b0000f8800c0808d41000880801008006234b1fe0807a0801c55005a0480280778ec000c,
  0x8009fd0153bc80640800a7500525c8002a2f1c0001c036ca8002a2fdce40066080277f001c68801a081a8690001b4802a049ca000160812547001adc8006092b16500001880ce091f01100001c801c080279d0916bc804208031450030f0815832402000c69ab71c007c080118d0b2914802408013c30265d480083cf92c001808014710098848010080b23f00a284800c367f2c00540800e2700c81c8078080f79f004134800808084e3004b1c8010042fb400a2080005304b0f0800c05af4800f208070790018ac803a03e0a0039006c6c002a808008270b18b0802e080486b0004748044080085f0671a480160800a6f013920801e087f1b90000b4802c08025730d2fa4802808001b100c264805608028670711108004a580880008080010d00f8f8806639d234002e08b470002649700c0064071e5c000e0330a00052056724015c0c3c9c018808085a5011b648036,
  0x3521f0001604d5d4011608008511f1668834e591c8c02da0c9288001808725f90000a880842475900008cad0c0025e0f3c5c000a0bd930001a101bb4001e1fbb80001008001b10acda0802c05c018001c0801fd3015c90802424adb8007210d49c000c0800a3150b224800638568000de0577bc00620801391005f008028080027758d310801408002dd0051b880280468480072080fc9b0018fc8044080fb7d000c34803a3326880030080014b080092b00c2b900fc0800265a956008090194fa000424ca34c00e69500b0014a082154b00010480120801543166198804208303df0000d48004080065b02fe8c800c0803f41005064802a0779a00006080177b00a68c800608008232bcbd880120803143000a74800209a1e39000020800a0720b4000608016db018d80806c406e48005c0a4c9005040800a859f6ba88082035904002c,
  0x560bc8003c079dd0000808ae800012044e340022080017f4b31f88008080568900246880540300a00088026f7001ee08037df06047c80420800581023690800c0834b130000e8800cbc2940000a080599f020fdc805498de64005c0800641031984803cd7ee5c008e080052700529880080da8b8005804243800860278ec002408042cb004304808808023b1005bec80420374100072080083f0048848224081ac290002748088080247902354483f60800c6102b1e8812c0806f2f000b108038080033504b0e0805a0394640034082af7700012c804a0926500036080422f0048f4800c080125f001fcc809a40aaa8000e0c847c00600801ff3029c14813c0826ec7000744800238b2e0000c08003590e35e880180426e8001e06c7cc00340806073003444800ca0b71400f808000e311600c800a0822df900007880024de80400d008004b100a80c8002,
  0x4b8c9800180b5e38003608e99ab00001c817e08000e5018fc08320230c00000408001a33d6ea8800620c184002608001f308005b3016661000c307d18001c08023d5000c908104080474b005af883d01ff96800020805387001504800c03266c00468d030000840800581082c98808c08001a3059720802e5e6bcc001208000f108002f502f6a1002a258c6c001e080010f26df908026935adc00360804fff01feb88006238c0c00100804a5d016bcc805608005510800607006a41000c10cac800a00800d1f0034388042080024100bcdc83ce08129b5001df8800c01d6b0006008018130009b0801610380c00bcc74e9400160800dcd0083a080380203b0008e07911c001208009e3001cb080b067e190006c080089b01acf88010080614b00f5b880c0081f37b000078804808006499efe9880508fedf800a011d7680066514a4c017078a4cc0198080637d0005148322,
  0xb72f00046080037701287c801408f87fb000014807080fb14005a0801c2b07e9a880020807e67001e5c80462cb12800367d25fc00fc9b28b400c00af9a4005a08003c7020160805c0a9ebfd00000880dc084281b000390804e080500301b6e48014050d4c00be07e030008c08058c1023318800608004cf00b4a4805208002690065b8809e81b9cc00700820a41000294805c2c197c0012080059f00d1b08190080085d01d3d0802a08b35bd000024801e0803631000e408024080b46b000df880540810a8f0007b0803006ccf0008c081695b0008488022215514008a08002230800397018181001e080f8050024fc8078080110500ebbc81f21b5490022819d820006202551c007608036d10010508068083d9030003e080340801ac906efe8801801bc1800b008001df00e558803a277d640008080039708003d101480d000c01b584000a08006c5004a288014081136b0029b080ca08a6b40032,
  0x7d80800c0080f38b002a18801e2f87dc009e080035527c700806430bf2800e650caac01185c33f40150ce318400380a2dcc008201e0d800360a839c00742d9b0c001e0855e73000058801c08000e905cd6080080801e89128d108018080098f6b73a0807208ce84000402b284005c0800925013f1c805483c26c000608010f30015e8807c08001cf128df0813a0f9004010632ec500330080040903f1b0805c0800503004be880660815d6300063480c622a9e0017a0812bed003e6c805a081197500174880162802b40006d0ad00001e2a97ec001a09df041000010800608020a10160e4801c089d0c00b00809da500a36480601831ac0144081de4b00113c8072251240004c080027702b0c88006080243d002094803c080007f09d404804827176400260800407089558801c080681101a010811c0809a610007288016080199300f02482ae,
  0x802c0f0048548018a28cc400120800083116f708030199d7000140807b71008c48805408000c508002bd01b281005a03df9400100804121003294801e08013431402b0802a7597d4035c081c45f0002e480b208005cb3e1600803c45ce88001a08013d516befc80a00800fbb08a51c80320808891010c108046080011b080028d01553500085e9fc4002480f114001808182930003448058080006d157b248044364244041a080db000f603b5f4003a1bf270003038b530009808002ab005a408118080632f01b6f0806c08003a10523c8800226ea5c003a08007cf011940807a02abb40186121ac000c4ad6c8801282566e8000a084622f0004d4805408055c90259bc806846b74c000a08042050014b8802403b400000606504c00240800aa9048ef4800c09261f900000c80ce094148000a08119a50000cc80d40405ec005a080ab070033b8803008027190501288298,
  0x6cc7a8003608019810030bc802e08196210020d0805a115a1c004a0a4708700000881200803299006958808a7ecb9c0064953f1c001808003b300993c8012794aa800c008005ad00781880380800d3d0197f8815c91edf0007c08000e5333b5881020800f2500f384810e04198800140832bd9000190804817c3e000640387d8000caee94000960361bc015e080c1c30023988094023e50020604df44018a189f900012164604000808007b504699c801808003fb01575480a808006ad355fe48052080058f121f688062ca48f400ca0823437000ea080a426a6b8016008030850007f882e4080002f080017b2a4131000c0802065001238801012ff78000253aee4000a087b40004a0806cfd0004348012b8fb88004608054eb003dbc804208010c901642880d4087c1bd00005080700248d00200217bd000fa08006fbbe07ac80aa080071f1099288112,
  0x80650b01e6e4801ace4598008208164030001d480361dbae8012e0800977001b7c80221837c802d2080025f03a28c81ae4d6598025a080dd8700137c8078a2508c007e0823f9900114880b4080004304cbe080040800bcb01d7a8801a0807de900e7c4803c0801c8b0014d4801003678c00bc32b0fc013c081cc810003b4800c01db8c0050052e2c008205f46000480801d7b01d13080120803f590012fc801204b2e80014255be0000c080d1bd0005c880dc10d790000c735d68003808090850001a8800403eb8000200812121001fc0802208004079604a48074084f5c014a62858003d82b9c90003c90ffb8000a080047f00aa4c8006081fcd3000918805a08015b50a1094803c09576c008608013f900a6008022aa87c4002a0801a211cba08804e08516cd00027c80788758ec00800800829524edc80827bc5280062080a1ed000d2482be,
  0x801a510c0fe08010080955f003e40809c203dd8002448774000cc08018d7099198807e01ebf4000c08000ad041db480380802bf9000f4c81080802e3f07fbc4844e08006f725ed0880aa6460ac000608018d1000f288378080599f0038488006080063d00580480220800517002b68807808023ad000828805c083bc0b0000508012129b8c00409226140050080035500478c8034080015d08001c90224950018246dbc0056026608001008001f701c90880180802fab002388804e080163900162c805c08003f503f7c4802e08047e10008e880260e605c002a6ce008000a08017f50024cc80f236469000ac0803ffd03f46881085cf71802cc19a1d00562080826f001aac803c5eb96c002a4d26800006080f4c30003fc808608008cb001ca8802e086297700003c802601e4c0005401e878001208001c9069ba4801808004a33e93d48006022bc8008a173f7400340800ed50029048048,
  0x22d4801a206c684002608289190000c8805205a2f4006e080aae90037a88070080b3f9000408801202dbdc00240785c40060080031301212c80560800c2f0fabe0805e82662c00120800623157380802a081279f0000fc80423ef9b8008601ba9c00880801ebb05f76c82243b24d400160800d690e7018809050ebd8001a36fe0c003a0800c5f004ad08048080001708002a515c0c1000e068dd400d60809f91003168800c0808acd0001e080c008023530191a0806605ff94001a237b20000c081e79700026880ba06c3c4008408686c02be343ab000168413d400360359e8003e32c83c00160801c55111a50809c08364ab0000488132037d1c00181196dc001808070e5000324805a08071d1003ea0801ab9b03c00060873063000020801831a8f00048039ee000ae08095e90006bc80040800fd101e4a4800c08052db003f0c8002,
  0x5a6f0400220800aed188be0809208009550096dc810c08044530005ac82fc03b5e401fc025b0c006e0bd6c800185a687800103cf348001e11d5dc002a01d148001a0800199008dec800c1e16e4001608008bf0612c08008b021b00078080f02f001cc08094c012d8003e08d874000a081b4ff0008e8803208003ad01c804800a1f2750002008000d3029c50816e4eb96c009c025a540054080006708004070229c5007212709000a8bdc9a00040080033b080051500c5a100422e1cc401220800773001ec881300880f0900004880e408003ad05a330801204851c00e408008c3001d948020337a0c009607226800302ed06800703a63f80080021e98021c0800a3d22f9a0c03c2ed0c8001008185950002b8809c08012470a81b0805408003f50882d880360808041016ee48068966e0c00f60801c19021800829a1e4d2400d2,
  0x704c402645202e4001a0801343007120800c0451b800a6080017b0a71e48020080023b01668480480694ac005a08018b3039208802408003a90d3b70806a0801a6b16505480120807f43005808805a5eddcc0002084cc1f000040801e09e1bc0022080064d0042c08020ca3f0000300242e0007808016cf05f810803c08044230046a8803c937940005a395fec002a080970f00093880161e0d2c01821193c8008202bbcc002c025534011808130b70000cc807e04aa00025aaa04ec014e08000c507b870801e0808f8300027c80060800755026fe8c02625f784000608012cd03721080060805eaf002ddc80360ce1b800040803ab700d3b080e00811a95000e3080340803635000828824e065bdc006a2e91b800140808885004f10805209df68900000c807a0800a1f00221880120806a6901a71c80240801cb50f8bf4808e0800b9b001950800e021f0400d8,
  0x8003b905337c800802d25c00160803d79004ce0800808000f1250c908048081714f000500805e04f914004a070cf00010028890001408f8b69000058801808054df01311880040800ec304db5080300800125080020911607100320800f6b005014810201f32801da0800b1b006b1480d00827d4f000564802a0b4e40007497fb6800100562f8002c08003cb1b5c20800a08e11ab000024805009b434020a0801a11073a7884140800133018a9080f608001070104b4800ad59d5000122fa27c001808008410041f480060861ab3000030800c08007130eaee88044080089f004f7080240822111000388816601d5bc000216347800280813b1f0004c880060801a6908280c806c0ed0b4001408083350147c480044d649c00204aa5540036080448f01340880340800329d2aaa080360a56c0d00000c813412d03400a60804d05001740803e080044f3a6b14829e08002b333b14882ac08b251d000030808a,
  0x702d580016091d94d00002480ba02cbf8000217735c00340800371009684801a58a99800400806a7b00b98880440802fed001bd080360fd51c01b6109828027602269400340837553000594800e080737f00272880840fef600004080428500172880a408251ff000490800c0bf60800284211e8000c08002dd9fa890801e0806b41000264808a08000c5065b8080182369d0001e5bc3bc011c080045503581c81e60801d95010390824008184e700023080280801733037140802a080b44300018c8030035994003008030ef0050c4801e043f500056080065b00d60c801012cb04003608003cb00ac98800e0808eff002194800aaeaf9800140800745002d208004080006d08000890f95e9007e1bf0fc00240f5f34013e089fd57000048805c08041e70531a08028318db0004425f97800760883c5f00003c812202cb2803340800035080052904e1b1013a08c010d00002c8010,
  0x80096b016bb0802e26928c002a0565e0007208051c101367480860805047002e3080f40810187003f18800c080281b05949080060802cad00a71c80360255d8000e080421f00047c8028080033d31040480240802d9d03d08c808c72dcdc012a08141af0004c883269d753c00c48561c400144412b4001c0806d2b0081fc808008005112b109c818a081429f000150824202926400b209ad58002605bef40006c89d70001e02bae4008a0803acd034280801004f8600014054a1800340802a5f000e10800e080152904ff3c8004065814004a080475d0003b880641760d00008080061700c1c0803a01e60c007808004a9036c84800c0808f530008ac805c0800557005e048636080edd9000fe08058080049d028f50801e5ac6840012049770003608002d73527ac80120801307003c008030080474b00e5e0802a100001f08001510de60d0002080238f00242882500817527001f088038,
  0x800d0f06b46080440805f5d002c388018032a0800360810999001a14805a058528000a0802c69001404801412ea64000a0800d4f074d7880020806f7d006af4800c3e8f4c002a0464f8003602e45c005e08233ab000660803e080098f0a7374809c08012b5040b8c80ca08002ab00c2b88566080018508002830262ad004008000b335dc2481aa08028510128e881f20824a3d00063c803e08007090076b880361a036c003608001613ca90080240800449056968803404c3b00032021304000c020b6c001c0812cf10022ec80300810549000504801e080007108c100806007e0c0000804ead00012022ed4000a5768b8001442a810002a08319090007dc80c45f08bc04a019a20c006004ba6c00060810ab9002c7880049ad160008c0802fe700803880180800d0100621880280800761004e1880300800cf704de68805001cd68001608004cd00ce9480140bb7b402b2,
  0x67860006c29a108000e0802ed300e0a480060dade0002a04817c001608012d10d0fe0804e1944cc000608001d303277880180812dd3000be8807e080298f03273c800c080009502a51c801e0809e9500e44880683f8d2800b4870700005404fe08007e080ae610001b4807e080492b01586080dc0713b8013803ae48017404b270001a40531c0054080029502fd5c804208001a303ef3080303412700010318330000608000650e89a480860800e35120ce880901122e8002201db4404c40842ba100031c804c0689f400501ab324000a08009770352e0805611a82c0018080615b00bb248022080065319bf00801429e3880060035f3800480b9708016008001f7b03f2882220224f4009c080006d03b37c80080bad279000004801c0805cf9018f9c80ae01ed080008080169f0238d880300802197008818805208003370d1f04805a,
  0x3645f400120a784000102c5b60000e080894d000d9480069f6fb800100802e07034a8880a80f544800060b3e4400203dcd54003a0801d99053da8800e5f3e3c0030080e32900247c85d4083ac3d00015c81345e1dd400300ccdebd0000048034178b6c003e080039708005cb004049003a290c34013e0823bb700076880748659a0009618193c002208000fb12e2508042029bd4000627b82000440800137395c48805e080e9830003248002031348008a798194003ab9faf0000e528814007615fbb800a20800cb3007a64800608004551d4e5880cc08003a1049aa080540800ddb0111a880420326640008027ddc00d8a4944c015a080125f00bdc084a038f500011a23a6a4000a080050323a4388086080033d00707c8004a21dac0020045254003a08211a50001b0803c080059900be9880ae0afee4001e,
  0x3e6d803e40800359019910802a080644f0009bc807e4b95c0003408001990560b8800e0229dc00101a2e6c0012027228000e8e8bec00161057b0004208023b1004614800c145f5c00240800e5d037c8c80240289440024081be1b00189c801e01b300006608424d500027c80120f9e7000020800fad02971c80300802203007724801c85e1bc007808003010087e4802a080121d0735f0802008008ef003a1080640800ac17e8aa8802a19490400180820dc500039c8018080015130d9a480020f2dd0007869d18000044a656800240ab2d000b408009d9006fa882400f0348011a1d43e403686d8a3c0202080044f007a40803845f730004e6ebe1c00060803277021cb8803408000a7080024118f241004808025f7006870800c08169d30000d8801820473800205e7d38008e0918ec1000024808a08005db0253c8800808022210031788042,
  0x8010b103bb2c82e8080187f17481c802c7cad04008a1a66c00160138d80004201cefc002c08008e10f2714800a403f50005c25f80800060a132400ae07c9d00148080f63500042080560463c400163310f8005a08145c9000294802a080161304800080020800a99070de480820260b805d20822e9100136480420b4190000c029368005208016390225fc80320326b0004608211b70000e4800e080135d127fd8806a14871c0062080026900afd080160800c9154f774801a08006650403308034049398003008000b51176788014080387d03e62080a008001a3270060811ccbc97801da0801cf901c8d48046080092301d5f8803622b444001e035f40005a080a51100027c802a0800251080048b00ba790036308b2c010a08552a1000248802e0800dab1ed7dc800808009ef00b45c804809ff381000014801c06e4cc000e08104090001a88070080051b00f1f88398,
  0x7a1550002808ad64b00006080b0081fff3000080809a0800aab481a9480a439774403d2080142f0021208012b29a54000c08001eb08002f501de850004080244300306c80c2081979b000518806608002f901705c80220c3768006e140114001008e48b700003c800c0800c2f005814802009c71d700001c80d608e278001808008ad036ac8803006c5e80026125d1c001608000c117e080805a088201500003c810808031c7010ac48320041fbc001209fea8004201f904003408000c70215ac808c16448c000c080153709ce8480ca080f56300013880323d21e400d208012af1f15a080f0080277700a4c0803a080051b023364803c076fec008408026d50018cc8092300bd800e4641ba000528382cc000c1125cc001a174c700004042f48004804e198007e0835f8f0000b4805408020ef0c8d9c80060803af302d168808401cda000b008002ef016c4080e2,
  0x8044a502a49880a405e2a0025e08000fb080012509018501f0024ec40018031d64004a051640000a081b14f0001d48026080006b974e6080a20804a7d0045d4806026341c00280a650a900000c8140603ecc00460800d3d752e808020080645d005b408028080048101dd30802c531ec8005e080ae4f00732c8084080080522617c815607fba800620802a9708375c803c080179b002954808e080446f0347d0808c081f0bb000a1880d008074b100250880200800f29003e788238080016f204978815c080008b08000c102f371009014adb000560c675c700000480643d11cc0084348dd4004e0805fe7000678802003446800900866f8000601bd64001219e2080010081e30d00082880560800eb90031c4800c080024109fe8c800c024d7c001824e9bc00340860cef00003c803c2a1854023c7abc340232080393d037e00801208004690bd9cc802a08000d308001cf031ba900240801c730038408008,
  0x54ca8001408012971b4670802a9b40dc002e0801d9517fca080c802d370020208005d525e09c837e0831dc9000510800208004270038cc800c080232f00ce1480c64e8f1800c00800b7b0666b8808208003e503794480ba1124100048080003b2af4e0803e046e14001608c97f90000188062080f4210006ec80240800a3d0095fc80b429027c004025244400080805b2b001d24803611e678000a08038dd00063c803606c49800ec0658d0006a08013f3030714823009ef2e700001481720343c801560803a790005f4806e08003ad0060b0806612d4d401b4b45604000c080105100a14c8080080b25b0001cc800a08018d9071f70804478a4a8006602fabc0048080642100b2b4813e081fe59000410802a3b8dbc008808008f55350ec803c080410904e99c802a0760200032080319f00ccec80669a7690000a16f08c0024081a2c006e0800095080020b0768090028,
  0x265d1400f608005e7562c28803a0803ffd0021e4813a0809f230005e0800c0b6f9d7000008807c037dd0002a0800371005a3c818e0819e7d000760800408003731525f8804202a5dc002402e5e4002c39161c005439df7c007008003b9036a148012373ba8009e19e344005e08017272c49f080240800551075eb8802608002cf6e5e1c804808037f1003d7c80164c96800050080009702aaa08150b5714000603acd80011802e830005008071830043f0802e01d39401880b6a2c00280800ce50011dc802408000a37a8a34803c08006fd00fb64818209b3f0038808000b3018ae0802408005090bd8b8803618345c002c16a75c004e08001fd116048805e0407c4002c08090170001e48078cb0324009a177fc0007408078a1009c3881ba1694dc0032081c919000c8080662217c40034080748d00060c80600800a990102fc802008bd6fd00001c800a,
  0x2f9960002a0808131000424806405652c003008298c0054130a940066ba5190002c3995d800520ce9dc000208010c90a62d0803c0802dc7069c6880dc08001d30165c0c0200ae98000180800161018050801603ff84004806918c0030514a64002608009d90020988054074b40001008002390082e0809c31c5d8003008006bb0749888002355834033008e926f00001486b80801a23000ec4800e0800c9110e8d880103a91e80008035308003401c20000840807dbd014748805c049b400004080bb6d0004688038a24558002408005175d908080160760bc000608d4761000018803665613c006c0802065000b048008069904002e08001eb017328805001c3a8000a0807fb50001ec80380801693000d3480460432d8004e080357100159c800e021cd0005803e580002601cbdc01a8080025100ef348278,
  0x81784005804e87c005c08ebeb300001c80de08011f50014a8801c08030b9000900800c0800989001818800e05536c00220807051006378801a080079d003074801008047e1000324808005c5040024b49ba40010af851c0056081bb1d000320807808c47dd0000508082081ad8900083480c80c8a8c014a08aa89f00002886ca0896ddf0000548038ba6284001018bab4000c08004490102e480260800abd00b180800a08007c9004c2c80189af98c0008080becf0084f4801608000a308000bf85410100ea080139f00318c80420800fd900292880140873565000080800a0801d410216cc801a083c6490001b8801808065c5006268801220969c00e2081692d000ae080360cb52c004e0800059080010f3621a9000c034b00000c40da78001a5c402c0030080121f001d5c808472eda40058453c540380080e017001b7484f6160770000e394c3c001808012b5002e9c80069d23b8003c,
  0x21b3ac001a08066d1000f6880400800427009d6880426d06a400724b65700026036c0400222a9fc000d81a9730009e0824f53000c5c8028371154004801c674035c08058f1027fec82ca08045ef0028b8834e0556f4001c081dd61000084800e08b269f000088803a08125f50015548002091340000a0f9bf4002a0803c970028f8803c08001a500a7a0800e373a74001e0203a8005408001250a7420800a34be04001e080013908c0d0802408054fd0002e88068080215b001ee880487a3828001008000fb0cd668809884a52800340800419031230803c08012b50034c880060508d40002079e880046080006104efcc80060822ac3000270800c0829849000708800c4f7a60007ec17634015008000bf080058f03315d405a08000610f24f080780800e7100372081e6022524026488e35402a6082f5450003c0808008000497897c08006080006d64a8c4806c,
  0x271680038087e1130001188450080274d001028809c08002a1564500842c0820b1f0005488022080700f0036e4801430980c003c03c86c00580800d850c78e48008442c0c002804bf54000e02d4e80064080006119bc90808a03fd2c00660801597000db0803e080305501e31480643de81c006e2528500012080026508006550095e5003408001b101155c8012080134500bb2080800804e7900eba0800a03537c00180806053005a54805a5e3a2800081061c800700800cf70f85c88062080d18100383c8064080529d002a0c800c51cc24001e1ccae800ba080051b01a004810808178af00063c812805605402264003f804dc0a8080001008109330001e0800e0801d53024974805401b9740084080161b0017d480a2c8f6b00030080026500ac3080220801537001f74803027ebd40032026c0800160801ad5000b4c808a0c655800020802d650012a4801c,
  0x264370004e08047dd0072f4801e080078d002f48806408182e1000d50800808bf6000cc08c25d9000058800a08dec40042080327b000c308140080019179cd90816602af3c00ce03a79800d20802047030e5c83002dd21c003a08001cf2de970806e0e077c00040ed4d4004203b808006e0813a81000514806c06c3ec01060802b97052ff880266533a400ac083db9b00003c80440801115073fc480f4086bfd7000174803c08036af000804802a0801669051228803218249400546219f4004c0804799000fe4811420745c02dc08010bb0051248012080055d0a7580801808004690093908024028ed80048905b08006c2477a0002c0800713148bf8805a09c34400100808e0100029480126312f0001a2f6cbc00581889dc0008038554005a0804789002198800c08001af080036d00c29100240dd75800a204202c0054074ec4000a,
  0x71d3c0006082c4a1000108801a0361dc00126b30e000180808215000590801e2e8b5c0016033e8800620801d9f00093480160810cb7000b2880ae2522dc00141b7ea400f0182a9400a0069b3401400800bf50132d48010080028317bd7c8024080b885009bdc80440800a8100cc148010640c7400e00800e9b00124480607e2d8c004e05aec80006019f6c002e0274e0000802875000169eb64400080afc9c008a08138cd000280809a040a6400fe06a93000d824b1a0008a0f985c01d2108d980200a82f78000c080e58b0006d080100203d0000e0800fe9303404802e08003350800347004819002c704120000c0802abb000608809a080ac3900069c800608015bb005598804208342890007bc806e084108d0001b8805e080136d00a3148102086979f00010882c40800bcf6c20a0801208005e70344dc8054266dcc0002,
  0x8ea6e500003c800e08009f51da8c0801808000e908001f7037c7100400801c33024ff0802023c950001c080036d0286f8801412407000840808b0d005ab8801c046530007e170f7c0066083135500007880840800c61026fa0804e080051100d9448206080a0d9003a2880d80a2301300000880825e398c00860231c80040083e6a50000488002080097700264480400868ac5000054801a090aeed000040822e0674b4009cce969c007c05043c00bc080015b3ee234816c08ebcc000e1bbeb8001e080220f02eccc8006080051110ef808040056d00007288f50c004201eaf8000218d42c001e47b14800fa080628300111c808c080a3402d4033b340018082bcb5000084809208003fb0123b08004080007f08000e30478f900140d23a0007008075bb0003c0812c080392501d4488396d66584010e08003b90bc5e0801a27dc9400180b0e940006084f28f0000b080d6,
  0x80007f410924803a0802b3d01f7b880140800dbd04175084f266705404d402e2d4002a0800a49031850801c05e2180020080b90300027880b2080125300155480120794d0000e08018c7000e0c8028080151f016cd48012080016f08006df00d981009008045ad0004e0801e0801951003fe48012080004308001070b5801003247530400160451b0000e20ba14001808003a100b344800643caa8002e080dd5700654c803c080121d00270c8018084701700045c80740800f4700605c8010116a0c000c08295b70000fc803008071330010a48044367de4000a08000a732c3b8800e080405d0252ac801e08086a500b96080460383ac0024193704005c080021d080029500a58d007802eaa4092e0800b6f06b058810e0801c8101c32c80020800c25022eb88028114bb800025be19c00580782c4003003b13c000217eb40000c266c08001e080e8e10053e48012218df8004c35f2b0002a,
  0x24aa4005a45c180001e6e79cc0062080298309298081a408036ad000728855c080037718df808080158180012615baec000a0800b57007aa080f623871c0054080057701cb548002083c3710004188006080017b01f14480360800d218911908046c121d4007405837c006c0810dd100178c8004024a5c002608e668d00005080820938dc0036021900003c01e5b8001e0bcd2400ae080018d01e27080ea0804c0100032485663fc790006c080b5bb001118805a35c4a4006cbddc9c001e0800577002cb0801811ed80006a08033fd000924803003b214001408007b5bfb2f48010081889f0002dc804e080004308003010bd1f9005a080548f02d4a4807a08005997a9d4080900815c4100166080340801d7500895880320800b9305e574802205b47000361621bc004808032d102cc048044a6e0ac007e08002950058d080220817b0f0005c4801808025930b66948008,
  0x8029a70b06fc806615e4f801aa02218c022e0e5ce80168080483d0003c880160800029062214805a080146f001ab8806608008e9005acc801e0891a6b000030801408000e501b598801c08b650002a01deec004e08034a5001e008020080058f006940805808004cf116bb080300800503002d90802a089e49700003c80e00549c40148409ac400b608057d300aa60807c0802e5b000558800c0447f0002004873000c01f265000b8040020018258a2fc0454080178d0b141480380e5e44002292460000260803707007f6c807c3284c4000608000df04a1f0803e26e72c002e1c4c58007a08000430dc3ac817e1a7fa800840800239007f20801a0800df3005bf4808a1a5da8007e08002c509f0f480820265080008080539f000428800c08003d100601080124541e4002e080d2470020108066080922f00927c8050b3b85c00180800ab503e2e48010,
  0x800d3d002234841408013f300a54c802a252e98003407a4000020080055d12e2408030264b60038229ef140026080bb09004670808408012230098a8802a038d34002e0800883012af88002080134332ac44805868403c002a083ea050000f08012086a9f900009c807405660c0004080bff30006e4803608028510098708008100f40042408018710ada48800c08003f11d8fe0804808003a10374d080240af2a800080814ec70035f8804008481bd00004881703ef78800721691cc00b80800ad900926481fe080e62900040880cc1e37b0001a38c26c0016081e5cb0000f080bc2c12d8001e6f0754000608020291217b08010080089f0020d080d43594f8008208cd6c00120810b790001e0804a08001b17f769c81b60800e2100266081ae8259540042080340100684080680786100046080092f02046c80120800d2b0182408030080340f001560809c08013810046388152,
  0x6541b0045208002ef00c47c803408014e70037bc80140803f370428a4801c080a3d5000384804e44eab8002a09ab3c00080815ac30019948036195ba800064b605c002209c41c100001880420800fad012dec80ae01a028016a69ee6c01e608003fba9d698802a0801e07033c948084c1a8b400a80858d39000094801c0a7184005a0801c4510c4d0800213baf4002e08e11000ec080b6470028e8818c055f00016026e5c001dc0805c050016d8800c08001b10432b0800c08651800a61919ac000e744c50001c08016b5025878802c080f2ef001460807c08000ad2843b8806602781c0030080067f135804804a0800841054ab8805a080021d16495c804603970800120690b4005002137c00040816c870000e4803c08005812cb2b48012080028d1a73008048080378d0033f08026080689f00034c806a038670003c02caa800060821d9700017481f4,
  0x8009f70028ec800808003a90053fc801e0859ce9000230801808002bd00d9c080b201fd6400e4080041946c6d483cc0802f75024e7c80480814ee50001448054230f7c0024080088300294c807460d7a40078300ee40018083e91700020c80d2081f5850000b08078080016701cd208004080026b008058802c082c35f000080804202044c000c1fe9c4005411fec400040800e7d00384c805608005cf1ab988801208062650016cc805a08000e344cd1080100800119083f10807e06e19c008c0801d3f001e74825216e398004608004a900669c812c2def64000c39d9ec00140802e9d00597480300808d2900aa448066080017f0c1688803666f1240058080daf500132c8032080059500c06882ce080cd5b00021c816a08002cf1add48801007eee8006e08001190414dc800c46bbe40012082310d000220806a01f224004e049ef0000203103c000a08007611e1758804e08b25650000248156,
  0x801337014378801c080bc45000f30800c0800851004bd8800806da78004208004cf0ae64480640800445012c24800e080021d08002a1023241000c0812f77001a08801e109b94003a140838001a08006531e958c80880c686400080800fa700881c80120390800022080059f2849048018034344000e20b8b0001e0804bd9010f948010080669b003b04800e08079250114c8803a076e6c0018080042743bfb4802c06794c00361382f0005808024b5002ee0841411614802c008001eb0c9a8880b808070a50002b880bc08000710244f08082080003d4d108480441b0f1400160806629000528801808058df0201a88008123c680010080094d841e4880861cf5ec00b40fa3b40030bbdbcc00300597ec0016446268004a08001bb01508c800a2721f000540800a75004758802a08010690033cc802c0801669000d54804e08008e900494083e8080387d06afb080080825f3d0000a08052,
  0x8175510000cc803808185cb0006c4800a080b2d3004428803248dbbc002e0821157000138807e8435dc001e08035c3000c3080780800a5700a320805c144958007e08008150064f484000ba90c007408005ad016c0c800c081f2c10000dc8016080015108007b500ef41000820ef9000ee040464002408018d7000ccc80bacf19f800a20802a2f003c6c800808011d712c9ec806c088b7e900004c80400803d0300ea848272080c51b002588817414a0a00054080029300e968800a080585b00060c8062115ba0002e080017f02283c80f2080015b014320801c399d9800380818d3d0001a8809a0811fff0001ec801e02b218002a08006b900aa64803208001a51a8c90803c080159b00c32880520808477004b0c8012899e50003c0806443000258805a053afc00800801085048bbc806a08191b90008108068bfe880001642aa04004a0a40c004b4081eb0b00019881923fe4cc0120086361300006c8236,
  0x80170f0014e08010080025100a500800e2126e4004e397b68000c20c1b00022990ef4002c0802987001a3c802e08699c1000228800c0a4e20002008007cf04a12080786fe6f00012b5d0ec001c92634c003208000f1080021d017dd1004008009e3002f10806008074e1016fb0801a080078b03cb5c805e0802e07003300804a0802681000e8c805a080cbdd0001d8802a08070cf0068d480601c6aec010808023d500066480cc10eb3c0252082d3850001a882e008001fd47e8a88002082265b0012ac80a80800e870020fc800c08057b500dad480460800241201a20803008037d500084080181195b000146c2128001c0377d00018080008357bb808006081a3710016bc804416369c005e08001a30f9f30802a9f861c004a07b7a800d228f79c029e080099b00ad288060106758001e08039af0006b4802608004634580e081b0080349d007240800603a87c01a218cc900072,
  0x814afb00095c800608017f5027e68807c081516d0005d0807840fe6000381d0930001e080b11100617c81600628a4002a08000d30800185066de100928e61a4028e08c479f00002081b00816e9b0013408006029c0c000408005c90070148042332c280030081a8f70005b8806008021b304af5880721ba14c003608018f51bdf0880082d00c800d0080124100271880240800a9901b24080185f31f00096081133900183c80ce350338001c0807d3f0003908020080aac500025080240805ea500f4d8800402a000002c57bb58002808370df000498801849fed8001226cab400903489540026090b08007608002590f2bd4837e0550b0014a0803b1100c7bc83660bb1d0006804d780000c081092b000cf8800c03319001682ba68000100ad6a0000e080026b02404c8010022dc4008c179a640046080293f063480802a082a7030003fc8086,
  0x8001eb009b608052080219500c0e480320800e17036ad8802a9612c40094053994000c0802a25007a04803008004ff0079a4802608012bf00b488801008000a308001332af76900120803ec30093cc80c620f6e801b0080055701093880ec080325d044cb080c008000e5135dd081fc0801fe70013f88138081cc8b00052882ee0800eed0535d48014080163300b554800a08092710004b0802a01e86400020800f2506a5c8803a05721c00741ec02c002404f49c00b2080002908003a105805100382e034000060801df50061dc8004080003d0800095641125005c56bc9c000c080673f0042ec8166080637d0002d080500803dcf015a9080701472d0015608019ab0011f480920800a49421e40817201caac01d00801d2100146c808a08019150022e8801c0800043080004f03ac51003e0809a7f00022480100887085000084801e492fd8014008005172addd880ae04ca4401980b746c007c0803455001b54802413fc2c003008019c70cfc84802c,
  0x660cf000500800397057e30802adb7d0c007c07e0fc002c05d604008a080007f021f9880b81843c801e80800df3008c38801008005a702449883f81eac28012c0802f830011b0810c08001af056f28806276915c008a0800eed003380802a08002ab43d17c8016080071353be00803c080009508000df443779003c0807895001470808008013df034670800a02b6ec001e520bc0001809783000d21af76c001e0800139082a10804a080552b01f31c806a080049d0a5558801821517800200800f4d020e1880840332f0006c02bc28007c1000007080003dce1f01010e08029d500555c800e61b998004c08026cb051510868612c4f400d008263b900051c804e13df58003e12dc64026a02f3c8001c0800943070b60800c080032b04d058801e0800527cdac9480020827e9b000068801008004a900550880020800f7f00fba48018153e14001e07dd38009a08024dd02c7fc8032,
  0x3aba8002a08005b30af4dc805a0802291001a108030080016100a710806669fef40018c96f9c0006027618001e0aac7c010a080300d000c58800a08007c90611ac802a080c64f0009308020081e1070002908010630e700054080135d017ec8805a08002d700fa2c80540800115b31a74801e080006b100830801a548504004c14b914000c14601c00d408abbc001c08032c90132fc80a81adaec006223b2c8009c0d55e0006008003771f86a0802237866c00120749b8009802af2800460c57fc001a080059f0d09a8801808002bd00a01880580f523800380800e3500f9e88042080babf00076486fa050640005408021c7000738803c6311a0003008001eb0cf9c08014080fc4f002ee8800c0800b15032c0080120819b6700041c808803f24c002ad8c138002608773e100002c8010030474003008513c70001ec80140800233080085f007aa5000a,
  0x9205a4000e0800d03004ef8801e08b21b70000348010032c94000e08006bb653cf080284665c00062080622700088c801008044fb00051c8014025c04004cc0c0e40042100004f4d2038804e08f44db000024800c0808bd90116ac802c080c1450021c4802255b91800060805f3300b28c803002217c002a24e23800540803481028fe080180af8f0002a1bdb9c006c47709c00d20801e0b05baa0803208127c9000cec81c8080046902bc3480ae841010055602beb40006081a22d000df880720a518f100000c802a1fe1e0005406b6880030499ea8001408067df0011908010571950000c08004bd0125e880180800617031398801864306800200898d1700002880d2080fc590001f4801808023dd000ee4802408086b700391c80ae5d6da0019e083b3ab0000d482e84fb1ac021c08000470571648124080667d00746480141a875c00249057a40016,
  0x8431a500003c800808046010004848004086859d00006c80921546580034021660000e54a7b400240800f47068dbc804636885000300800ae50023d0806605a7bc002a050fd001b003495000720a413c100000c800e02d310002445ed2800786bfd0800400801efd02aca8803882cf4801da08cb6090000948550166ecc003008000a30286a4802a1af8e000260800061626f74802a0502c0004804cd900028029820001208023d500f2c4801a0800281009a58801608022850007bc80023d1368001608004a9072bf480264c32a0001202015c0030080005303f24480ba12ae68007808030230838b8812a11b26c006615382800380787a800784e4508005a023654004608018c71065a8803608015c10069e4800e08047a5013c30801608005f34bb43c811a0a55d000aa0801e25110dec863c01ba340070,
  0x80246b0ac7d08318c5d3c0001e080e1cb00657c8044081e1bb0000ac802a0801a510018888030ac1a2800a2080357d01776480b2080001d080002b09efa1018c08b11450000488018059c880014081234d0003b080060542b400060810f19000848800cceda00003a35c3ac000c0801ba706e82c805012e524007808220670011148024189d34009008018d7015904806a0dbd68007e0800ac112939c81520801763018ec880664744b400ae028ea000701d01000018080129700b19080ea09ddf40144080661d00093c801454a3ac00240806c9100945480240800e57010624807e080023b2b7b40801c0800f2501a3e880022ee014001c0348fc00ce162ef0074e0d9464001410d48c001e0813f250000d0803c056468000a02d54c002c0fcb44003408000710800259028a6500540803a5b02339480240800ed10445d4805a08fac0001808004cd0e9c108006,
  0x57520001c080094f9908b8800820cf1800463927b400843b298c004803ecac00309e9274001e0801387013f3880e6080061f00c5e480040807f61001614801e7be86800680530d8002418d9d0005a3ce9140006d13170005e08003c709e31c80ae08000c5022b18806006e718006e46927402020634f8002c080ac4f0017e0805a0803367000c04800608004eb023120802203a8e4003c6f522c004e08001a510cdb8807a99d72c00782f446c01980800c5b30918482500352a4004208265fd00057080a4036f0800c4449a0001320261fc0036353a30006008002f90119d080128abf34002601d600000a1158b400f801d444002e080002908000355603a1002408018fd007ff8802c124900002e03aaac008a118b3001140808c170001f8813a080588d0189c4803c080267b0008248046,
  0x6df000022080e1bb00051c80860819cdb0009d0801606dbfc02f6084783900003884120227ac00546187740032080201b00c0b880180800cb31dfb888024080017f844d50801e52a284000a0802485029fa0800e0e863c001208001010800185084ee1000c5314b80010087a24b000108803c080006129d8708042080cdf1000b3480184d7aa4000c080035f032f64801e02041801200243a8005c080003b1d501080ee0a90f4700000c802a59268000e0080060770c04080cc01eff8027a081a07b00162c809e08199190003988234144910001e08a9a2d000034806a0802d1f005280802a08231250002c480d20800e350053b880120800e9b007ecc803c03744c00540d47b40054c4610400480813c15001b6c8002d67a28009608014210023fc828605559000240800869934698804a088dc1900001c80060822e8004c0804627000e10804e0801709004be4803c08054f702b974800e,
  0x12f53c0096080010f53add8821408003d1032eb08228080010f08003d702e20101fa0800a9900c91c801608001f3017ca0815c080077944a348802a09423c0086b04178002e42131400120802359007818802c08202670000d0809c300c08002201f86c002408c8a29000024805c095b64009a629c400014080155f0078b8809437ae50004408366e30001b881d40807d33010340820808dfca900003082360802fe700148482521ee5a00018096b80500001080100d5870002c02379800120808d9b000f8c80700801b41002a9c80120800119595470805a03d4dc000e1e380000b808036b9001830800e0800ddb00854c8034a6f1f4000e08018c7079df080ca08063410003fc8018080427d00e63480240800089080010f47726500120d59c0000e11576c00fab9a57000b0b61bf00034081952b0019c88002d8afdc0292180000d30d2c0c01e08008ef041c1c807a01ec700048,
  0x36770052001bc90009e08045c7000d248012080179f029270800a08006535931fc805001bfbc006c63512c0048081b5d700026c800a30000036bfda0801208fd0c005c08001cfc97a5cc08e035088005608010a501558480ac0393b401343b09e400180800cbb3a5e24803415bba4004e0800f7f3ab40880500352d8000c08064f70004d0810c08006850b350882f04b5b780040039048000c082c80002c4768d800064c9564001c080a10f001254800208000970294a0803c02cee8023a297df402341a0b7c01180d93bc000e0adec000160800097080034701aff50054080012503a08c80d2080075700a188801a08b96fb000014801e0826c1b0001b8807008001cd01b5e880a8097e78000e025414002e080010108002ab051811000804df60008210404c000e4d1f80001c080501d0016f8801264368c002ad5a1100116,
  0x80010f0478e0801810b0f0000c29a2e8002a08001df06aee4806608000ef063b58801e08019a900d9d48042080c3c7006888801e080003b04815c80e61076b000a0136410004e0801e4d01fdf480b408206170001ec805a088ae80002c30f8c004808003373e84bc808a08186790005f0801223d1fc0018020c44004808001cf067c6c80420800f5b154258800408018b909fa208108048630034e038fac03e408001012f14bc8026081bf290006a08072af7384007008002b3094fbc8008c183dc000c08034d303be94803c082c4fd0000c480361163500010203bb00006750f6c006e4175f80028049098002008007db646ef88006086ed13000094801e080011b163d3080182974c000640812a73000fa88060082e780032080aa47003e2c806408001f303936c805c080085f001e148012080e197001eb080400371700020085ae570001f08078075b8000a8,
  0xbea94006e1c77880142080013d00fe6484d602ccc8016e29965c011809b478700000c816a080029500dd18800c08046810006508060280db0000c161408001c08012c10137a0800c0ce388002a4297d4005a100003b6546c0802a08001df00a3ec8032082616b0000b8803c080083300571080880801085005a00804e080017f08006df00a435001833d9a400985ce8a4003aa889d00312080139320d2348306080148d2314e0807e0807ced00096c801a0818b150001d0802208006fb59bfec800e0378b0001254d0940030c00cbc000a0806371002868804257aefc001208008db011430804408002f90800943004da900ae1a2abc00244fc93c0198080179500babc80480801eef00530c80a80803a03000a8480360bedc800102cc44800480806b9f0138a8803c080095f75c9c08014543f5801f80800bb713b3c8848c5bd090012484b688004a0d985c000a,
  0x800f0b00d7b48018171ebc0004080019908003a9009da500180801e17000954802a0800805148e908060022a10000e1bc08c0040080ff4d0008f480028b62d000040811ddd00040880560d8e3c00120800a75170ac8804803c3e80040082004d001758800808024f701802881841e717000aa080098901dccc801c08010731280ac80020800257b2e76080960ed9a400c60b8c28000a080023908003df019495034a4c9780001e0806bdb00067c80ea08002ab7e157080fa08027c101251c800608006ad014550802c0abc29100000880f608000a706b7ec800a02cda8005a0c9c84000e08001912239d88088080006108000b3051e29000226dbfc002e080050b394368805408004d5002eb08006080545300978c80d4080330700678480040cdcec00441112bc004c0b7d44002008017c912ddec8078081df89000514807c0804291006ad480cc2a7e9c0024080226305817c803008007c3004b0c8032191198000a,
  0x74a0c000208002b38401e8801e08002e700a85c814a08079ff000fc880c605fe6c027c080006b080079d0302a5012c083c9c10004fc80100bd63c00180800a750201b4802c41223400481699640034080b105009054802a080333500628880ea080510b0009cc80500837d4500005c8138041ce40016080014b070818800608004190104048018080334100171c808008299ad0000dc80160801505048930800603b094001e374a4800ba6eb6d400120800b2301bcf0801208003d1003bc4803008034f1002f7c801e1c6950007eb69b1400a8080091da7369480020801aff000ee0804c291dc8005c156b30002a8d7f940028095e7b500000c801e0abb100056080121d13cedc82e608004cf04fea8817c08008cb011240801e0bde74002e0809949005e0880840805fcf0010e0801e60516c00ae0801795004c088008080d535000998808806a84800e61ff84403f4088273900003c8014,
  0xaf19b00016080003b0a8204801e080285d026ad88038100004314c918806c19ce2000a208046a900134c81da0802a6b009608829e08003a90483fc8102308268004e0a49340026080049308006ad003141002e0800f17002124806201a320003a0803e63007314803c0a2abc00120801ca50008108002d23c1400129104780048040d080046080019101bb34800e080026b00d910800a0800d1f079e0c809c08b8ed100003c800c0800871003d5c80440810543000154814803534c00c00803c0d0004ec83720802dc50669f0800c08003b30481c880449c467000460d91640002306d60009008003df011980801e081ec4f0000ac803401e744011001993403d0080213503c0cc80180800e9b0bd08480200805dd70158b4800408002e30055bc800c08095750030fc8008081b27b0005d4801e080013708b3c08034a45218008c08007db0472c0801e0f8e6c004e0aa95cb00000880780d67f80046,
  0x809cc1000eac804808018b3004be4802c08033f1003a3c801608064db0209b882d8028828009a08064c70002f4801a082b9c300071080400800acf208590804264dc3400180808a0b000414803c423474007a080130d0024b0804608003290198cc805401c2cc003608001910bd810801208007d3029bbc80d40531340208080125f04e6fc80020802e330689b08018db99a000040800f5b34801881e608080db000d1480180800be9039534805c080d0bd00034480180857ae10000a480162026c8008672e46400c637e31002e0081aa5300015081a408051cb001308808c1790b0002a080032908276c801c080002508001753d77e500140248bc0052080815f0017e88014080016126381080ac1a656801563ddf1c000606e64000140badd8004808055d900f868804e0800f9503212c8052086138b0000d88032080094936238c8226686cb800200f86780072025a740048080016f08002f9010b95002a,
  0x802e93039c38801c16ec300014083532d000158807e08827c00600803215001b94803a08003fd00d848802a0d1a24004a0d775001200ca5500016572d24004e536c28001a0800e21039e0c809c08001390354ec806a126b28011663b434005a02150801b017e7d8008208004430078b4802a089c70002a080534100036c8018c3363c007e0802c230058b08078080080f0116a0804e0a1cf40008130d6c004e0805dad0006288034d25910026c08f90800040821d001fe080b999001e54810a081d311000140813016c6e0006201dd7400580ffc6c004408aa35d00001c8004080021d08002ab01431d005092351c000c0800c410028c480120801a3f002b00803c0800f530027e880280806f8f00031880320d41dc002808031a9012bf48002084240300008080240e43b8007808002690c7d08815608022a300286c823a02c7c80046,
  0x916e0f000030806008005b35d1290801e03cec4001408000950207ec8054ce619400540803d75000afc80a20b79580028081bce300043880480801a87006bb881ec3648c000920802dd3003fd480ee070d40007a082d0a900026c80047fb8340092080144d0051e080ee1a8f5c01440805a7702340c82be3b244000ba21a854000c131f94005c08001c1166fdc8030bd1f1c009c689b3c0018080415901973c808880b1ac002008098f90063c480348910e4003808c9b4006a933a08000e080143b013b2c8066542590001808001d309c52080600812e0003617fa7c004e189118002a086ac73000094806a080013d080065500ba91025808000f1016800805005c62000ca03240c00b0025e1400241b7dec00a808001991f2644806008095b1000ae4800a070e0002a21da3340010443b2c000e0807e79000880806c,
  0x1383280052019af4001a255010009c080110b00155881000802653004a88818808006f7025b3880de08004bd00502c83fa048bb8003808007b5031078805e0801e0700192c8084080098504283480e43712a4001a080089b001e68800a103ddc002a021fc000da51661c0084d55d7c0030b6a944001e024b38000c07b4d0000a83de34003cd6563c00360800c891426c8800616416c0020031dcc001208000ad0800185385979001e08017330228bc80820809deb0046c8805a08030a30006cc80d2a15770003206d4fc00180800dd3014e34806408af8a1000024814a080c9df001f20851e088fdc012c0801a2100fe8c807c0800fa300c21c8002112d30010c10000a341ef68802a0a044c002008058d301cf6480421ac420003408059b30170e8803e080065328c9e480121ae7a8004601b42c0036261c6000540395880024,
  0x6ff67802784b9cb802500800d6907687880ba0fdf7401380800a7f202ca48078080e22d00012c800e30ada800c63432a4002a08073e700a62880180808cad0004a88204083b6ed000070800608000434521448016080fc9b0005e8802029f498000a3eb4dc0026081fba1000c38803a68abdc0084d43a540044b59244003601b0e80004080451103768086c6082e4d500015c80120afd7000126b68ec002c9ce8c4005a3d23a000160801541000dec804a0857a970001a0800aaf65e40020080146b2a2dbc8012080512500b0388004081302b000660802608a02f70000dc80660b24ef9000008802e0812b110008dc800e08001af080026b042f71000c080268f0132288082086ea4004e0dc698001408010211efb3080a60800ed100824481da100011505c79080022e051c00540801ae30052cc808208008530225c080e00823dcd000080800c01d25800581ca6580008,
  0x8005ab16a70c8032080170f001fd0802409138800523e781c00cc0800eef0049448008169384003c837a54000c080166f05f494800652f6c0002a1aae54007608017f301428083840335b8000c03ae60015c90409800029539bc006048683c001008000df08002c50659350006080011b00d098802008001075586b8800a09a1c4d00000c804eb24d7801220800a9700b7d480ae2743e800d6054b4c02a809ac24001e080215907ad10800c080010d2d6dd88022080026500b634804ab80c0000220802fdd00054c8278bee6ec01ea0800a313bfec88032080046303c82c801004c644002608a67d70000b8802a3b3b0c000a05dfc00050080120d0078a0801208032cf05f9e480ac0676ec005008014d5001b94802a278590000608021af004094804008605e90000e480660803e09007158801208000c502cf94803808001e7007b44802e08006c50024a88180,
  0x3141100030061390000a080052f0051b4800c080014b01827c801e08147310016f8801e080001d0b8ca480320804e0500e4e8803008029e308f6f8802408000e30529a0800a08015670036fc80865bd900005a0804b13001bc4839c084fd9f0003a4822c080166d14f0ac803c032ea400b00801c81002cbc803c0800a130057ac80240683bc0030dab5bc0016080022d086e9880120800e3b75470480ec0813c0f0001348168080040700518c802e080007f6fcb10806646d58c00300800c890134ac80080800293005dc4801608006b90232f8800c08001c16398d080300278d0006208001fd29483c8174463c6400643f483c009e609ca0005e053694002a080015d0c2610808a080012501248c81a6080149f0014b081260803bf5008c7480fa0806719000c9081884e84a000a808005d10e4fd0806a09726c0042040998001204d82c0122db17f00028042b40000c626088002a,
  0x8080e7002e6880084bed68004c0813f03000db080240802777021b8880c608005db00270c80aa0842a07000088807e080696500ad8c8010172f14004e0800509002cd0808405d5e8014a080026b00945c823c07f87400ac08088ed00039c800e0800fb356ae38807208001bb0b9024800a08004c106d5f0800c080fbf3004ed8805008015bb001828805408038c5008db0806a08004430040a4802c02cc3c002e09dcf8037a09205c0012b3237000340800c770083e8801220cf1c00620803e29004060801e01f414005208000e3102a80806208009430069dc804e45f9a000521f5fcc0012d10c88003c0800aa9004aa0813a080161304c6248148080004308ad2c83180800f07013734805a1f4c88000849743800f00800dc70035488004080002b080009d158401000e2f2c240018478b4c026810ca9401c8113bec001a0800d69153a60805ad91c3c0018080d8550001e48006,
  0xb470000240803c970028e880fa080174100498c80cc080376100ef9480080cfea4005a4b6e7801300e8a2800f8333d7801cc0800b3f03e28080260807fb5008b9c809a0800f310efd008006080035f0adfac806e080188500831880180800bdd1a5598800a082f53700006c800808003970640ac817a2dc85002be08002513fe84c806415c48c003e01b4100094080008b10b4c880020801e0700100c803a0f9db000620800907001d7480220710580062058a74001601efd80026089a1e700001c8198068164003608001e7590db0801c872e08002a9055d400560801087556888806408006df6cb010803211ae54003a056fe80006115584003c080f265001044801e08144e9000108803c4f8d80006008089b3004ec080f8080455500511080b808010c100306080980800ffb001f3080ba0802a7300166c800408006b9542364800e0d5f0800160308f4005a,
  0x6cd88c003a080279d00f618806e0801f1b0017fc806614035000c40800bb981fe28801a12ccd40018080564d0141dc83cc080276b01412c817e08009f5009690806008024410d9ef081dc08032b3005a68801c0f5880003e2d7fb4003c08079cf008ef4801201fa0800d81c35c80048080d7b3000848801c080142f01c7d0806608014b7000bf480620804adb0007a0802e0869c6b00006c802608013070023f88046066c0c002408015bb004e9c8006080062307e648802418b37002342c87b8035608001371ad90480460802bf3000bd0801e08079af01251c801834cb9c0038042104002e23bbd8003808000a708003cb0952b900346140a00008513010002280c0f40038080ad3f0010cc80580804e8503444c81860856fbf0002a08264080006509f0d880140803bd700bb3080167a58fc007a05e1900018029e600024080594b001f2880100233e8003e08dbacf00002c801e,
  0x804bdd036a4080160801bc500e85c80621dc350001003d0b000068c403c007e0801a35015e28804e0800c73002de480ae21bc10015e082de4500077c8148028974003603e02800260800fef374edc80d001b6fc002c0807925000454803c77302c01cc0801c8b0221048030c2043c0012080033dd3cf20803e0808d91000d2481240800b51158f648252080356f001008802a13914c0014080aabf0001f480900802e390112cc803608002954bc650801808008bf00580080120867abf00008c80120db4b8002827f558004a08001cf007fc480fa0c70e00002080291105027c804204f5380004080020b022e908008471640000a0b15ac019a0813b490006c882aad6548c008c0800293080041b00c3d50076030720018c080059304fa58802008e490b000028803c080011b080044300fb9100720814d0b000a248010223e5400e0080132700b09c80760b51a0002408207f50001988086,
  0x8012530145a0809a1316ac0006731d60000c0800ab512c0d880740801b25001420802e8f31540006062b38004e13f26c00b05c19ec025e3bbb40030c080303b045308803008002ab1642588034080014b2f6ca08050080a535000dc0803a080028d0d4a3c804a393418023a12b8c4003021e8b4005e55e4f8008a05b59c0006083810700004880325bdce4001608001cfb709a8800c08045050008a08030080004303cf00804e037434006e082cc9b000328801001dc58009c0800283025ad08036a84e9c00180804e5f000594800c08003d701c7dc8012080020b01f278801a08003051d9654805413313c001087966c04640804ad503e1448024080739f0006ac808a07914800282a1a2800320800b0305c9bc803a080030501cc50803208031d5030d7c80280eaaec00320823cf90001b8817a08000bf01ab0c81120801c8d0ef0a0803808a38cd0000708018,
  0x801ba7047e9c803a088aa45000078803ed727fc004e0801e4d00820080340806a8d000af880560801ab901395480840800a39146d4c831e0800107932618806408006470e35208006080153d00987c804e59bb780012080e6d5003264807802045400300801da7000e34802a0800e35013fb080480828d63000060801e0800dfd0014f4807e08006cd006198803c0800185076ad0809208002099b9f5c8348dbff34002e08127c90014a0807808065710020d080c20463dc0024081b655000dfc801671f058006c1289a00020388b20002808002e362d990801e082ad570000fc801e080046908007eb004db900480853eeb0001388060080c1c300205880089be598004c28f4a000080309b0000617aba4002802aec4000c08093d7000e4c801224889800420801f0f0124ec80600802c23075abc80c00800059080018505a77500061515d8028ac1630c0018081b66d0008a4800608007bb002848802e0804bcb000abc80ce,
  0x8030e5006894803c082de71000174807a0803229000b6880121cf57c002e08007d3889ae880380808cab000e38826e082a7550004d4828a0803121012218812c076ff00006114b74002e080067934e1c880064e4fbc004e0800139840780800208006f100229c8036080269f02f9b080d002565003260802329001f0c8052080008b412080804e089d23700009c801a080159b0012b0805a88ea24006008001b7433424803a244638000c080080500d89080140801499015568807808016d300d778803608009d90ff3dc8064a165d4019811b47c025e08000bf476ad880ce01e52c00040800eef0284048024a80ccc004401eaac00300802fdd004844803005f78c0018ba2bfc000a0e760000620803bad005a64801830b0d400060800511061300804680daa400320497f00022080375d049fa48042bf66e8003e08013d9000c64858e5ea1b00006069d84000c,
  0x1f038004211142c001a673d20002e0803a030004ec8048080020b08004d500a345007a080008b03b000802e8b905c0366209928011a2a2dcc002008038a700400c80880801cb50a5ec4800e080139f0e5bb88018081307f0003888096089dd150000bc802e080047f56f280800e020ee4008807b3fc00e60280a80088080c8cf0003488054d84530001402c7f80006d8b42c002a0800e57004688807608007cf00ddf480da4de25800a6083c4c000e202f4000240341f80046027f3c00ec11bb74001208054a90004f080420b092c0004b490e40038080cf3b001904801c04749c02d8a176c4011808000e308004cd02cf4d031808011d71ce39c80500800469003434801e02bdf000785e4120004c0808fb9001c68800c3f3270004a502f9c001201c6780010031a5800140800923001af08082785574003c,
  0x61a808005c08014e30025d08018081061f00146080609b9f60011a082043700011c800a119328021219c13c01841241ac0278080041901f09c812c2873e40192878780008808005ab00a9b0801808005d5026f40804408c9d390000688006020c6c0004207a5c007408004ff016dcc800a024df800480800593454ae8807208034a5003e7c80320800cf101cab080280802a6d0091808038080035f0a7d50806608006fb00a62480283dc8b4003008028750006cc80a408032cb00e914801208038e1001eb880285f36b801140801a930160b0809202f53c00360800fa1039fa08066080bdeb00512c858e63d0d8002a0800f4f0157c4800a01c8f0005a0337bc007856922c003808046cf00565482aa436218001208072e300300c800208009ad9854c080a208001a30b021c80060800aab006c70800c16ea28000a0800a7fa597d48024042ffc0066080009d096c30800c,
  0x8001b7196e788002022304000c029f24000a080162501c248803207423c00240803f5f04c87480300824c370007848018b9cda4006008025f9003b2c802a0826e4f0001188102b8ba0400220804a87000330808c03f028000c0d1bc0000a080089b15a0ec8008047014003a0800821043878800e2187140010031f74008408014450b89bc820608000c7013da8c04e1241240124080015d6a9974800208003b3080045d003dd1002a0800f0d237f8c80b286e5d8001a24b1c40046080863900385880b6080650b003fac8040081d71f0011dc81d61b7be0041e080007f0800455043e25000c05d3cc007287f768007e0806b930017ac808a08018d100c9d8800e061bc4006c0800647b3167c803c08f9a3700001480480a1d8c000c56d0bc00400690cc00cc10000710886ec80260800035080008938d2e10034a3e25800420c79440042081774f001ad080120808cad00108c8042,
  0x8005db01baf8800c080830b000600804402a69800d208029a7043ae48102712310003404210800ae080020b01140c80cc0801d210045cc80020824b00072080ba07000614804e080031d00eff0811846464001b608000c108000e501ac3501e8231b5c0028a7525400380bf890300000480d614392801aa0805107014ae4801201ce600008080115917b150806c0841ca100003880ae080167500149c802405fa4401ea080025708394080b4080ae670025c8808408002510195f08050080312709ae7080280ba720006e08005e7047b6c80ae080035508eb68803a2d0eac00560b3bd2b000008814a097424002e08003470262088014050990004c0875989000078802c037a800072cb8a840006101dd0004e4a294c0084076b44004c055f140050080138b01165c80480800b8900146c80c4081ee570006b482e808002770671648038080532300d0e4802a083ab770003988028,
  0x80048b0090b0816c080094f009af880066d12bc00620802737003068809c080011b10157080045d36d8002405e20000380811501002ad08054080020b07170880180899d6f0000e8804008059210004988066d472dc003630000035a7900800c01dbc800a4080028701dc20809a2508e40038488d44001c46830c002a171d500024d527a80050080100300408880360801b25000ca4801005e3bc000cd9526400144a677c0052080041b026568801a115814009a0800d210e0310802c02baf800641af79001500806c8f0048f08038080cb7100398080a0080013908001c10279c105360800abd714f74805a08019b100c5e0805403794800520800293112434800203c8500076092bf1b00003c80cc393a2c00ba28c7880054080018d0183908014027058001c0803dc9013ad08008b9f3c0004e08ab44000c08a170b00006480960399e00064,
  0x35a4800300818067000108801e0806983004b84802c185b94004296aa9000a0172ef0008626f56c006c48583c00160800115b4cc0080261759940076617fe800f6098198500002480300c7cbc03f02b875c002a08008f900c88883a8080112d2a26b8801404f2d000160838afd0001a4804a458150006408004190175c8800e32081c00ae32a95000e4cee438003c0e85d0006c080b70d001078800a0809f8f00366c800e05bfd80024080006b04a54080240800295030cb8809a25626c00380330440010085927b00012c804e102768004817cb68000e1d9c5c001e08018fd0010308004091188002408004cf019020806e080a3e50076c4801c0906b8b000024809e08340e1000230805e08048cd03f384809c1db3d4001e036f6000a808004e105121080e007769000de080297500247483d821229c011a,
  0x32af8001e08238a9000194809408849f7000024802008002651727548022084422100027084e808493d9000040803c080118d0083a882ee08c46400060204e0003c023ac8005e0eca2400369489c000140803feb02bdd880167931dc0068025aa4004e06eb000060080f79d0003408010166ce000144d2a48007c0800af3047700800e0822717000ae4800a01b270001e2c789400320c5d10003446cd580006080063d0f9eac80b4080011b45ee448626080b983000f58830c0805d4f00043080300800e75001190803a08026350704f48032081191b000118803c08058a3024f40801c42f6d8001408029d700b7a0802e08002dd6fd884803852ee3c00187d1f34000a080141b077eb0800608d2ac00120350a000ea080f47f00015c803c0802bf304e3e4801e08bce3d000018802623c56c000a08001252e25e880120480b4005a4981e0000c,
  0x8f5f8001205fdfc006625f848000c08000b501926080240800049102408800808670d30000b88054081a8a3000160802808007ed07aa9082ea0807dfb00ea14801808000ad0609d4807007781400600803e65000b7c805a08028bd08f1d8801208000b315ecf4809608003550140b8801a4da884002408181430006f480e819ffa4003808013670be55c800c0801e8f07c75480340806283014e5c807a08018070093c8809011651800180800a8125ec8881fc080008b08000a71725f10224071ee802862070fc01d40801d9f00a0ec800802cd94001e28cbe80066a79b64003403e214006c038a0c002a08023ad000fa8803c0800061091a10801a02989c002808061b502655c80440801b590296ec802e0800e5d00c1688086d2b36c0016087c9f30000f08026080028375e6b4801812d6fc003008d4209000014803a021ba0000c5ffa78000e08066b500745c8006082b5ef0000a08054,
  0x4d05a0009a28a4e400e40800d3f01548c826c080103d001d7480be08001fd0782d0800222399c00be1192500020137330007c022608000602496c00f808018e50198f4801213a678004e08002810064348052080103f012228800208001b70656fc80060806b2300033884e408c820001208019ab00c294800c080035501110c80020801a2f0149e080302f3780000c0800481037658800aa28d2400060800dd303d96880329792dc00288016240056080128f14e4a8801e0953cc006c036adc01422c73f000360801d5d12f05480aa1cf13000f6080325d00aa24813208013f3004240801e08013af00baa4801c04e504002a2a1ea800120c32ac00420800755096d5080e668d9bc00060800dbd0115a880ae08073c1001bf4808208000950e03b884be080b4f7002054800401aa3c000608141ad00046880500800cf1001258801608022e1001464802a,
  0x8009a3002bf480420801b4700c430807208005ad002f5c80900ad62c0076192e4000260802405000664801808000490a489c801c03ba2400865c0500004202770400d01f5e940002080080f0d0e088034080503f00147080020860e21000034802252f1b8003ccf0ab000060e94cc00ba0800c113176d0811a028d6400621a15f8014408c8239000070800a33e48400140804fa9001204800a080051700c960800e2fa55c00780803cc701abac82f433df0c00d6080094f06f6c081dc4e3f5800f008182a500053880820a6c95f00000c802408002c50800805007ced0032033658000c08004071284e080b204ec3c00a2211068000c080003b0494a0801e08dcd7d00002480ce0801d41052648800a08003a13e394c80300808bf700d194803208013ed0013d0800403d458002a08017ff00abb480540809355000a74828407fe5c002408e5740010080ce7d000174800e,
  0x800449007eb4804434d11c004608006472b00808012d932e4004e100002b08000831245c1001e05496c000c0802b97000834801e0800c5f002fd0828e128c64009c1fdb8c01160801efd00187080160802a9d002cc48008080a38700055c802a123c20001e06307403ea08016db061a90822c080aabf004ab880240800b6f1bf510806c4a72b8000851b5a800460833c71000384801e0800047080020b070bc1003605255400060800ac10047b8802c080010d0f10f0801c9b992800020805c39000efc80420d0070003a0800581a601dc801e70c080000257b084007c0800f4300ca748056b0bd78007c2d74a00056325564001e4c65f8000a8344ec00020800c5b00c9a080dc080085f005238808c0946f7b000010800c04a6f800240807e91011350800a2fe7ac00d208001c92f0058817c0803ba7064f0085c20214ec006016bad40030080057779dfdc8014,
  0x4cfd6c000a08002a5080035f00b179001a084b7430001ac8006080065b0338688054d94230015a0d5f9c01ac26f35c001235c6e0003408046270177a88008082ddf9000578801e080025f25d35c80703bf34c028208007ed44a07881640801cf900a000803c0807fed000898810c07f230011a032c1c001e0285000008060530001808004630f7c40802e08007b565ed64804a08008dd278c30801208013eb159f8c809608008e13707808076863e14001818f96c006e0800f5b00ae5880580801147004998803e355acc003008049970017d48040080010f08003f501260d004a0800ec30013e88018080366d0027e8804e0800b5104cb44828e080002f0b6e00835208140d10003548150080855d00102c803c080036d0c69e480c808017270102d4804e080f8b7000298802408002e78c1c508078098f60006020a620001c08000fb1fe888805c080457d0234b0805e096723900000c805003412c006008012970ebec48040,
  0x331a0000700f81600020220a2001020804a5700e95c80f4086d2cb000024801e34b9180014247b7000240808dc5004948801c080e3510035d08048033180000810dd70000408000d33b317880126c852c00d228e7e0004e022b9c0056081c5d100042880041fcf500048080300d0783c0800e080116304c74480360980c8000608cda4001c080184d143ff4805a080c3ad0015c0802a08000c5080010104683d00360804c0700dc80803608005b37cbb94802405bc8c00420e1d08014608050ef019e4c827412932403da08005a70246a0800602ee8c001608032b3004f98802a0810bbf00015c803cbba52c00120806b0f0002e8803808052db0371a8801e08002dd01080480880b811c00560800a7f00ca308018084ff570000e080040801ea1019908808c0805297001b40800a08015c515323480060801a6904eae08006092f8d500003c803008091db004824818639ef58000e,
  0x8006df00eac48018052304004c045a7400781410cc0122388358003c0806f11000230813608002a111727c804804c1c400380803bb901b0dc800a757e9000d248d3bc017c03bb1c007008298b70000b480c80807393000d0c80580804031010b54807a079720003670b8e4003a08006a10fb70080a208002590378e4800608877000361423ec002c0424c400042a630c004e081f33f0008e883fe0804b77012a2480606eb10c0082080028d00712880420801c13000edc800808076df00022c80ca14baa000082e81d0004c448368000208008db003d5480464b82c8002c08001f300809080360806ee3001a0c804c08001fd0228fc802c080094901d4dc805a13fdc0003404729800e613216c00120800a6760d048803408010f34ea200803c08468a1000078805c4e7c1000461eda04006e41c458017a0800c2f53cd34853a,
  0x8016cf086490809c0800fb507e9a8800e081ef170000d48016080854b0098d0801442fc9800160f744c0048081495f000b348024948504004e05506800f00801a8700292880020762dc0034080012505718c80020805437015d28801019b8880044080030107e11080dc08001390504a8802a140d0c003c248844027e085565b00035080be080035f080041901353d000e096f88005a080d951002164800608000170e3bd8803608003df37df14801e584b3000280800035080031315a801003cd3a418001e0db4bc00062fb140000e27775400461ac80803480808dcb000408824c20d87000440800b51390e0880165e6974002c01a6cc00580a930d700000c8014082b37500007480606e6204005208a5e800020837de900016c801208083e7002800802208021c70011ac8026081251d003850800c080028d131f388130081e925001458801e0801e250220a4812208003c701bd8882fa,
  0x8032f300919c802403724c0222080085f6d57588040195138003208000e51190fc8072080903b0001c0800a080114700f48c804e0801615002850800e0828ec70000d4809c0800a67010f7c810608022f70010b0819a86293402280802b99025334807e080100f004970801608086a5006204804208066b5001800801e08043c700beec800c2bb90c00480824f5f0001d4800c0803ffd02078480540837831000174806632cfd0002a083f2f900032480120850c69000078801808007f7064158803ca78470000808056ad0215e08046bd375c007e04bf1800180398b800420863f350000cc802425224c001a080518f0003e8801e141e3c000a080002f08000bf0c6b89006e07f2c400280800e710074f480bc08050c901b3ec8142080001f08002dd09afb1016a1d237c00120809f2f001e2883c00810cd30010b8830008056890061d8801e0803463005584800c0859315000064802a17dd900064682758002408174d10012008078,
  0xeee780020bfa9b8002e087dd400440804b3b00423480ca2af12001fe080074b59e584831e08010c902b9c882b4080009509b000801c0800d87032f5880500815f23000338800620018c011408009073c1d9c8030ac927c000c09f86c001e0801091001f408078080064d068dd0803a0800b9b00366c8050081a4b3000824806a080759700856880240800139045ba0802a08014e700786c806e0822bbf0006b0801e6fd61c001c0800a7f58e1d480a8080490d00cb1c801a09ddbfb0000088028085f7bf000048805a080546d01920c81a40808803000e948042080006508000e903a459004a08082b10037fc830c08001df02bcf4844224112800241af8b0006eafdf5c0018108eb400cc0804bad02a11c8070bf4924003031b4d4000c644de4003208005c95bd8d08034c2ca78001e8092a4000808ba007000064801208036f7000658800c081b6d30019a0801c0800281020e08800c06e370003e,
  0x34f140030080275500096c801a0a44da50000088006548b94004e0e1e00001c6ab91800500552080172080077900c3b4806808029030531f4816609c50a1000018806660f03c0276082136b000cf0810808086750128a0809008054350009c080d2457974000208018430332f8802e01a0f400320802b3d0011a8802a033214007e08063f5002a988034080151f05b0e0800c0807195001ff8804408001c9036100802a080004908001c140099d0096080b61b001e808066080149f00209c806a0800d2100942080c6094cdb500000c82f047b5bc000c11df7c0012085aa67000028805a080307d015e3c804808058d5022e74806a038760005c0a5c5801f60fd02c00dab127b8004e26a6d40064020c64003c02a8940086080101f19bda0808e0abd13d00000c816857a11c000608016bd00bdd880020800a75005a94801c080a8c100030c8020d692ec00060805149003b208004,
  0x800115b299f880442e24d000580801d9901740080548f01180092080110b002bb480f4093d2c01d404cf2c002c340c3c0010080009708000fb201355005a0802d6500ccd8800869383800280802051060fa8810818b71801b6078e4c018e0801bd700ba808036026b84002a0801229009d40800a080052986a5dc80502f819c0006080527302cb0080c05811800076150aa402160a0f9800180821119001368801a228b1400060608d80046473de4019402377401c010d7b40060080049d0417fc803830d5dc009a0800acf00b0a08024083b7bf0000d8802c0805aa301bc408048080396b0043d0803a08045ef009f8482ca08018a7001d5880260ac60c00a8b935040022684fa80002080317f03d394804e080067f380738809602ef6c004e0800125d37a2082164618ac013c042c0c012606ed30003808002090129808022,
  0x802ccf00338c80a60802eb7091b18800203e0d4004ccbf5a400660800125052ad0800c08063b3009cd8805068bf88001008014d50eff2880840801e9504c77080720512dc004a08030e5000e78805a0c1aa40016031128007208043e100242480cc153c9c019e0802173000a8080a80808a6d0020d084260800d4f3b7a5c800201d26000183407f0001608007eb010af4800208003fd004180800c537e780024050e60000402af4800962fadbc0024080002f1c4454809e1c5a1800e20802be7033abc816e08000a30800107210139001408000e5046fa0800c080082717cfd88060808778003c080202d0ce6f080cc039a7800d2080f0790009f4802e08012472fb008803e046a3c00480801445001ae4802402aadc011e0800347024cd88170081708f0001e880420800f2501d7dc802408015c500460480060800ac100e0b0801e04a114000408008cb00ca14800e7ca3f0016c,
  0x801ebb00e6e8801e0802ff50227dc802c0801d891474c4804808030a3007934803a0802cdb0226e0802a081340900011480a808007c300dcec80aa58cb2801f6080074f02193c800608003d700591080021a207c0028082136100018c805608039bf02dc7080360832ae9000464807e0eb31801ba0814413000f3c822a087893100004082b6080103f37d88c807408004cd53ac948054486cac001e0b1a327000008802a0800f0b008494800c08002dd007cb4803abed4a8001e082c4310001a4800209801800640800b99003ba08024080866300055880020801231061a6c8052704b5000f607a214000e080132d00348880b208001370e9bec801818ae54001e0800f25018bb8801208a6d7100002480303c41640050080a8c700841c8012102a9000700802d1d024270804a0801da5024394809c02ea54001e082a5ab000a7881300800de7004e1881a00222b803fa020acc001a85b26000181704b00006,
  0x5491800081a0fa8004826f008004e08002c50895c4803c0800eb100f7f4801c753bf4003e0800aab00151080420801a17000e14800405f094000808001af012d5480b807bfe4002c084b03500004c80180800ac196935c801209d0a80052082ca4000c0805d0b0058ec809e0223600028080089b0033f0800cd564380128906a7800164e77dc000624e6d000502abd5000f00800427018950806608012730049fc80405c7d140102080040f01902080d40201c8002409b2d0005a0800a3d001b44801c64542c00060801733013ed8801e08701f90000fc815c080115f0ab74483120801feb0007e0828a08024c50145cc807016a2ec00680c167c0030081a7470002a4805aaf90e8006608000fb08004ff013b1d008a0797c80012200000561ab9480644b1fa40026180001116523080465d77dc00200395bc001c080081501662c805a,
  0x8003f5004bcc801e795d5001da11ffdc0002025a98000aaedfa4006e080bc6f0029088058080015108002ab06ec890014080958f00943080063ea05c0060080045d008d1c805409847400b808001a314d15c802008013f3014ca480123f3458004c08001e700d59081380804ac3019140804e02553c013a11cc3000428ac994000cbb2ac400400a00bc00a8080397900417c80d40a42ac01f00816f6900021c817c0800047080017f06629d003402db1c007a41b85800600338d800cc082934d00079080940822319000138803816d3d800401516f80030275bc8003e09d52c00a8049c3c00220804e8b000df8805624a8c40022080457d000408800eb4101c00a63da01000080803bc3006b60806406f3a801a408000bf10af7082d808003b905e7e080280a9dd00036080006b6af44c80180808fd50023f483c60842f250004688078,
  0x356a900006226cbc000c08026270fca2c808a3014e800140800481003d90801808001d3011fe0801e239f6c002802d2dc00140805701006c748096379900005e103b5400a208028c1002d0081560800cfb09cb7c803c080135700b1fc800c08042850008dc80440803e8700191c801608028310027f0803804c220009005ee80009608029e30005bc804e21648800300800397040588807c08020470a80608024039288003c04c0e000020800a4908a92c804e028f0000466f3bdc002c080856d00da6c80283b619c0008080011901300c80d0080341b0016bc802ac1f158003e080405d00043c806c080086901c2748166c73f080068607618002405e3300048080010101600081a202e3ec00e047cb0c002e10bc6000d2047964004499e6cc011a080293f0017c083b80291f0002608000170f6f2c800a0397b00012,
  0x80030155b03c845c08002e767398c80140cda3c003c407dec001e09119d3000028803007ca68000a07ef6c0014031814004c08004431a18c480140803fad0022cc800637988000126f5cec00a008009f7124d7c804a083b89f00044881ea09e07c0066040d88000e080448f00040c80820800397420c7880140a6660006608001cf08003d1007f6d000c683efc001601c9b00032080597b0009148022ad6598007e2564dc01f208332ad0001f8815208014991b2dbc8352082bf0d000b40813a10cdb40042085d1a3000118800c08ddf000280800f3101866080025ede3400402e902c000e421cc0001c080b64700070880f20803aa900077c8006080517901a2288040084cacf000378802408024bb001bf0818230008c0030235cb4004e080019900ded080b405fde800040932a000b408051f502b668803008005ad2ac13883b60800d3f05ce64835e,
  0xc35340036c692a0008a065e140050080155f000ab48142643a88018e08d406500006482080807ba90075e4818e0663e000ca08001a305f3ac81203dce240014462344006a7a7ed00008080279b02ed8080ca0800e4b506e5c8036080007f08000a71a2f81001e10fc2c000208008ef055dc0803c080f47f005b188076080010f02424c802c0cebf4001c15c624001e339a500026a9a23c002a03b290001c871b4804da78d32c019e08078e50001f8813e0801d4b00168c8066d4ca00006e1275f40036080307100d1f88066242b240066080e76b0001608078080005308001bb134411001208003050ca1fc8094080025109dd04805608000e302b9d8804608038d504037480bc08050e300316c8010082aeed00066c800c08eba4500003c8002080062f0064b8800a86cbd40038ae650c00a20800b6f0311f0801208029750007c480f4080f4a300027c81f29bc1c00162,
  0x8001d3518e00804601c02c004808000df080049d022c2d0090080015b12ee5c803005f214005007074400a01f3d3402ae6f2a2801aa080d7450029d4816c0405cc01820800269134fd880a808157a50014d8802e080366b069dbc80200800449005b04800c01b46c000a05bb60000207d7ac0042031bc8001605e32c00067891e0003c052f380018139068008a0811db500021c80260803dc10008d8801808051e300a9b8802e08030df00114c8078149c9400180b2a7c008c0801421002494821c5550bc02e214322800700800083025488806c0806efb0010e08068081ae67001c30808a080cc4d001da480dc04ae2c0026080128f078a28813e08127010005a480b4081e44500032c80100800c6d02cf3480246ef33401100804e3d02db1480101d5884005ad0b6a8000203f91c00162ada580042080051b1b47c4801e09a638001e,
  0xd50b0003079103001ec7d6b4802dc0801a17000fe080304a41c0000a12c7740044c05e7c000a0801ad5010590800e080634300ce3c80300800c83522bec80ca05aa80006c080007f08000a3113e990044021020003a0800293080030100ce65000c07838400de339378015e856f34015a02b7e800183a8e88002663bec400160800b1123e2c0802608260ad00026c801c1605b400240800cf1001a64804a08055d900c16082340814a6d0001d8812c06992002b208010fd108d4c81382c372c00240828ac003a08071fb013c5080ae29406c003e08079d5014fd88010080004308000b503dba9000e01d32400540862ce90000c4800401dab40026100001333f4008028cdff50001e08001912c7edc80120800bdd002790800c0800481081a38805c0800653004b808006080024b08542c80b808006fd06027c801e0800b1b3e05c8800c08034ff07041080060a39440152,
  0x410f4001808009fd118cd48006085dc71000030802a3be1c400b4080059900585c801201f170002c089185b0000b88034080020900a29080601794900014082a4870002f8806c08178a30012b080220386c40014189d4c003a0806d2700c5d0800808041bf023c60802808000ad03cab08056080129700b3cc80041ac84400c0080005308765480360859ad90001b0807808001f323568080c80800251191a50804e11a8bc019c08001c91fbdbc84aa3e77c801680818527000138800c080083f00762080d40800d130686388028080016f028ba8809206e164007e22c35800120801091001cf480245bb4e4003408000250921e480fe080079f00335880180802ecd011ba8800c080032903ccd080340801b37001008803808040eb007cb88016d670f4002005e55c000a0801ec1001ae880b40ca830006208264970002e4808408002510748dc806c081c9d300008c80541c804c00280807159004ddc8062,
  0x801ba701514480f01b1ee40008043ff4002e0800eb943c4288008080411500a688800608123bf0001c480400805b7900239480a81577640062080013d00d7a8800c0800107016300803c020be800de31114c009452c25400361c0518006202d28c005208543eb000030821c08082c7001cc8838408002e701593081220800595002b548022080057700f8888168a25988002c080512500062080120f887c002a0bd398001e080add100014c8076080022d00c6c08008080222b000710806a08092ab00039c808a59a978004e021a5c00de0800745058350801a16186c003c08f9e2100005c802a3b91b000360803ae10005e4800608513110000c880640800a8b0f1b308008473ea000400800e751f48e0802008006c50054a08006095ccc008e08030850005588056082665d0001dc81420803491002418806e08005fb1e229c866008005e71cb3c4807e08007d32877708078380000000a,
  0x80305500fff0808a1916dc03a80c732c010e08268cd0001508050191cb00072a5bf24002a08031db002c388030081834d001fd88034081f0bb00069080a40800a8517826881d208000890ad64c801e08016eb045b28800808027c5000da8800410ec90003808ffe000fa080037307ca6481820849199000278802208016d309c8f480561d1f38003a080006508001150c3e1d0008080058108dcd4802a08003550711a0803a083dce50006548032442a780066060bb4004c1f214400de08004450244c8800e080de5b000bec812c26d22c064608002f9080043f015109002a0806a2b003864803808001a302dd7c8010d061ac000e08007e10b79388010080159701c2a880e608001d30089a48024080017b00fadc800c0800a8b00328481363bab1000f808000b5020a8080040800355004c08801a080283f000f64809a08005cb008130800601a70c00020af10000460800649c9690c800c1585a4001e0800c310015608006,
  0x2eb80001c08006bb002688807e0818fdf00114c812608009a900600080d491a1b802be12c36401a208000c108001b11eb74901e8080dea700243880360802e85000bb481500d3b04002ecde96000185180d0001a081b991000a848024081e661000f8c8040080bd710002f48018047a9c0020080300d05eb64802206df8000c80800883050a70802e0fc24c002a0800c950207c0801e11dd2c004208002f929aa80817c0802ce3014c488228133eb800d60800e2711ad748092579ec800b4080285d00460080ae860b0c0004760b0c005a0800a2116cf98801a06041c003a0800265088ec0800808ce2c3000050805808008dd001f8080480df6b00012080d1e3003aa48036080028108004fd00ac21005008001b7080020b016341012a0800e5d04034480860800bc3006520801c08410a10000d880c898a86800d20801f4900137c80dc0802a9d01e39c80080812a510007948034082abe900017480427878c00048,
  0x80020b3bad308012081d15b0000a480e2632598008c6d60d00472689664001e5f81d000802a5cb00012196294016e20b03000040807f1900c4088060049c9800060dfdf40044080082708a3dc808e08007bb631c088036080f58d0001148044080392300485c803a08015c100c030810208000ad01671c802455c7f400ea0b11b00072093e3d30000248044118ec4008a33a8700040028530007408102590002388006166204000a080762d0063a8804a0802b7b014c2481da0800a930069e083d208037a900134c814a019708003622f0dc001e080007103658080220800b6558d844802401ee0400360c3b280174113be000e608002bd36f95c80400fc384013208003710834f0800e080360504bd7c80040803a5b0010bc8006080010d0252c080540800cf72f6298805402e0b0000608019330041ac80560679e8001c0801e490478808080,
  0x80552b000ab8805a08037f10015ac8022976c500036085a30100020480060802f0b0a1088800e080035b504794803c22c7a4007001aa24007e0b353800a433ce000090091ee5300002080780896a93000070811808004630039c0802c083d47b00005881200804bad0003e880300800a3100392880660807dc0004080531d0098ac800801bd6c019608007c31e10c8802c092f60006c0ac5f80016705024003e08407750004a0800a0d545c001a083428000a0803199037bcc8008070ccc02320800223021ed08390c523b00002835c9c00186e285c00405a19d4002a080adff0051d88032059354013008b83c000261e4a00016080016f08fe2c8002025d90009c020788020808016ed0ce298802660e75c00644391c400025573f000c634b374004c1d817c0006cfa9e0003c08036f7000bb8808c,
  0x58a1400240370240006080ada500b06880180db2480046106554006e0a25e0002e080e61b0002948348080010d055e9c8002081c8350002b080602de1100024080107902f7f8801e026a4c003088984c0012080095f002eb88034080058f057240801405e648002a0f680c001208000df04e920804808188a70008b0804008edd6100003082b40800277029ab8806c080a553001570804c0800ae703fe8880380803235044a9880220800dcd004a94806805254c00dc0844e3700024c81800801d1b08724c8012080086901051880320c5d14008a172ee000045fcfb800bc08001b73e7e20815c56a35801120828111000234806e96fbc8008808086ef00418880360800515040bfc805c086926b00003480540809c110003c480780815e990001848016080090707f5308066553cbc0332083180023e083c9a70000cc80260806607017ff88010558528002a05184c000e,
  0x80120d3a9b548020080006d08000f123a49d01a209123cf000018808c08002a1005ed08060080877f0006d0801208001e700efa480100e68ec00181711bc00920802f11017168806a42c42c00323bb84000040807a65000918819e2ea9c40164b377b4019c396f840048080474d00c45c801e0c00f00042080fae700015c80200866df100006480220805e0d00dff881ee74b624019208024050631788138196438014a08011a504129c8094054114000806bd5c002aca8f2800be18a6140012048138000e08196d30002548006080001d08001671927d1000a080108704953c803608004b108006fd004891001e09b449500000c803008002813763748008080033d0d49b48028080f8a1003d74807208001072dd350802a4a51340102081b27d0013688042139a040284cf6364002e0800dc701e7b0806e08004933b7e84802e01af8802f403525000300802e79000570800e29c6140024,
  0x3b0bc8004a462064006a08002f91771e083740800aed4bdad8801c9b99400008080058106de7080b4549688001c080c5470007b080380808acb0002e0800a079d6400560803cbf04bfa082100805ca70020c081743f0728000408aa50000e043214000a03a3200024095568002c080035500fd0080040802923002118800c080003508002a1051a210078c7ebd0012808005db0c1de080c008007f70a57a082880801537001c7080040823fb1000318800e03d51c00100802c7702223c81080802c090013a480fe539cc0017808000e9080020901503100060d943400120800a9f02052080120801837003e1c802a08031090067c8800208004d547b70c8012080013708003a9031f0100101229a0007808003f10075f080542734980032080015b080027703fb0d01d80801169003654814608006bb0021e880ea9901e4018c58c8ac022e020ae0001e54b5ac0088082069b000d448006087245b000168804e,
  0x80637100e72c80280801f390694ec806201bc80001803e570001e957bd400483b7e5c00d80a2278b0000148106080193306efb88026132e1400460800b111b4b30800e080019100ab4480120308b00070c34890016e46b32400301229640020080345500687482c83e814c01a615edc800a80804aed000428811a080015b15c26c80be0800b6f01a598800e080010d027f5c80720827725000068803c0800abd0bab00802e080152b01a574803c68b7f4002a0800b1b2a64f880260bfe87900000480a044499c002c094c7ef00001c809608002e3005be8802e02b014000c02d8ac0066799c38004e08019ed002bd48062080470f044bb88064081e761000420801e080002f107ab4806801dd8c010601c4b800e408004eb00378080f80813d0b0005f0801c08dc17b000018802c0800925029000803423e818026c080541100034080d0080004f08000830bd361000c2ae1180060,
  0x68b5c002a080026500acf8801e04ab8c001408000e31a20848012080065b248f00800c024ce8001231c6dc00900bc0e4006c0800bcf7a51d4804eb7e810003c0800443006a8880d80aca7ab000008859a0800f6b038d1480a208162c70010908004c0a218000808135230004a8804809f4b9d000008805808027d1000d08800633fc24007e0544b0004254e6c4000e0446f000060fd91c00be43e6a8006808006a3002168812c08000a3019b2080e208017b9008d54803c08003fd3654fc802608026dd0ce858800408003d1396db0803808016972b7ea080340800223047ec8804e0f7bcc010808036e900810c80d819b2c4004839d4c4001e08052c9002df0806c080103d1d893883362d1e3c00860800a99070700809c280b6801f2081edf900145c800a0800f5b09b4f080ba080076d002844802c0839e5700007c802e0802b31000a98804401c4600076080011b03483c8050,
  0x8082df01271886180800df3033e3880160808dd9006564804a0800dfd4db178800a1db6ec004a2465c0004c0376c8003c080e7df000150800c080002b08c2f8808626c39c001c6f40a400b608006b901da58800608003f1010874800408008cb8c8704807401defc000a4784e8000c0f27c0009201bb9c000437fa4c007a0811401001060801808006fd267850800c08006470d90a880a0085c5b1000078810804264800ce081411100060480b4c17e24003a3d263007520800c119f4c9c80240df15c000408b755f0000248012080189b0530e8802647a07400420e9a08002e240edc0012080009763c9d8800c080d943002fd0802002095000120ad5ac00041f6ac40030082a8d1000a5c80482eabd4007eb75d18006e082604b0005b4803a1dd9d8000608e07400500686cc00120853f53000148800a0932b3300000c8114,
  0x706b5c006a020760003e08004550076f48042280000720a2208070080001f106800808a47dfb40054022a7c000807d08c0004084fba100008480180b69c4000c67f2b4003605d348003c0804db1000900800808205c3000070804208005db020adc80d6080010f014ac0802663743c0022080cd9f00117080c2082643d000134818008109db0004dc803408022030100148036d3dd180014675cb000dc08214750001c880480800295033a68800c0802429072db0802a1afc6400d286461801d601f7bc023808012530f16ec81aa08003d1019968808454ff60004a08077f3001b34802e08003b3022830803205e7cc008a08012cd028f88813008020630079f8812802c798000c08028970bac70801608009893ed95480080b1904000c0a8ea4001c08004a900792c80326facc000b40801ddb00237880220800ce32dbe5c80120800a1329aff080420803bf500114c804a,
  0x1da7c000c8e295c001e08432670000a0801808014e308d550803aa375bc0006080007f022c50805a1ed25400360800ceb0cc8108080089c1cf00005080340800853001b488012080020b01ad9c806208004cd178a80800c080022307dd98804610179c005008000530c740c8004080137b08ca9c802c04df7400f608013810014b0800a080028700d5b4803c0800b5d27cd5c81ac080e59300011c8358300e4c03cc2ac18c002c252794000a08002c5226b4880e674776c0024080bcff0001cc803a0800d4f036bd08056080972b010e448028d9edbc003c0800b930017dc800e080071f002a408024049378001002ed88005a4bb004003001eb1c00020824e3300014080120800101011b6c80487ba8a4006c081ae5100016c8004082c0f900006c81320421c800560800853242cfc8024080033b019d0c805407567c03120f9718044a13187c001857cb440048,
  0x8022f7001f48801c066f300080080529d034c308060081170000408f748003e3143cc0078075904000c3f7cdc0012080008908001df1dede100040803871000558805420973000a2bd9cb400f8080026b080033d01a5dd00de08000ad01d38080a847f5f0005208eec6f00003c803c08003c7005d84805437e87c009608000a708001670d4c41013a854efc01d805e4ac01ec0800ffd31587c80800800685063efc8112080079d2b17608024404a48000c080009d076440801a0807c67001d6c80060800bf5051f8080b407bb18004008001cf03bb08801e099fe4001a0805293007438803602f97400460800be1129a50804a0573f40052080044500a998800608019db007b848458080142f00187c812a08005ab003e5880c0080a04f000648809261d954000a378150005c0801247006ba8835e0848b410000fc808a22d8c80044057be0000638473c00183b620c0078,
  0x8000532872b0802c080136d000cc88042c61a24006608000c5013ec8811e080016108001a300ddc5014a09da205000018801a08018e503c4b4806c07151c008208016691320d881280d682802c8080341300070880440809fc700698080040800b5701ba6880b6047834000a0803fd300037880ec0800595053660820804a970000c082fa7d0000a8800208002b300836c801808011810380448024081b0770000a48076080833f001bf080980800281015fa080b80801ae318039080ec080e7470019e8816e0813e650035848030439334006a1244e8015e080df3d0025b4806a108858002a08004bd0eaf3c801408006c5002e3c807e57820000240807faf003d588040081bb8001e08004190056c480540800bf5441cb480088a389c004895b6e40046080181301d4d8812808000590eceb88168083f18500021880cc080037714b03080a008029bf007ef0808408016e1000e5882b80801139060a688012147c3c01403e05dc0126,
  0x8624b500013880081d949800104ca1d8001e34f674003c080159721888c80a2080315d075300800e037a74004c3b8314004e08004fd61fef0805c01f2980030314d0803a8080d51f00288882b00f21a800d208006f167371c805a080421f00315080260803e1d002044808208000350ba540815e57a774007208110c50014e08022089c7cd0000848006c962d0000811f740005208044230464dc80ba0813483000348800202a70c004608b82f5000018801e080020b18b01c8038080b3e10025fc801e0196d000060800449080058f00a725008a026ad0003c0801ad70d1e78804c08479ed000180827608006850035f481140c42cc022e0801aa7008730815008004450035d080360800cb30a0b3c8002080115f000e00808a080fd0f00471480f601ed0000d808110e1000290809a080a3d5004bfc8098033f7c001608005114fa340801a3149ec0004089d7d5000084801a24b4d00070,
  0x5bf15800501fdb7800541000053a04800802408006173273c880162d677400981b3a34000a08012cd023c8880440800cb5016b4080ac0800043035c58842c3c8c1000080814521001400801e0800859001e14803c06656c001808ed88f00001c80900843add00005c808e080010d05c76080a808029ed0006f0800e0a6fdc002a3ba820003c079ef800060800cfb04fde4801c3fd5240056082f935000238803a04d34c0008418bc4009008003b308005cb005c55004208002a106b53080ca05709c00b613b130000a080006d080010103e935001802dccc002008005b31cbca48012135238007008009eb1d1e88800808030df03bde880428bc514005edbb958000e077d2c005a081ba150007d8801c0802d7100159080d408d2d9900003882b808024dd0137c883ae03fd04001811090c003c091abc900001c800a404b8000b009e660005e09ec04001e,
  0x16c8a00010080008b080009d021cc100c8d3f010002a05ee5c00fa07e6a8017a80568c001a08024c502eb408012080260500317c80d067faac0108080059501fb9c80061000e0003e08688f1000044801c080ebc1000dd4801e0806c97000690811a083aae1000264803c0807bd3003ec480200807735001ccc80540804b1f00034c80901a7cec003c080164501270c80420b14c0004808033ad013510802a0cd1d3700000480d27c593800fa08000d302a2f483300835303000264805a07cb30003e3e12b4005e08091db00022881040800373013cd08006080b99900051480120d90c0005408005952103c8806a080005335cb4480ce435638001203694c00940a305c00365913f0002602c4c40070080619d001d6480328cc7a0003608232010000748006080093526cb48807808106af000c9880a00729a80068080138705ce2880160801999004c2c8138080ac4f0026648102,
  0x80374500d6f8806808008290021288028039ca80056080047f06838c800c0fcb0c000c080296f046e44803c08006f717c1c480460510d800b60815edd00072481140caf1c009022673c04680750ec004608046a9000a68803008003d70e2ba88080b38ce800240802383000980801208e272900007480240800595d647f480d203bf30008209585c001e080022d03acb0806e080043f01508c802e275b38009c4bd5c000300893bc300006080140800bc3001318801e07e5440022080244109811880c608013f300675c81340cf68c000410a91c004e08003730c0120801e0800aab62297480540801ab10047dc80720803259000e28804a08082610007b480c40800df300446480c008005d5023ba4828e08e01a700006080ae08005a7007a34839849b8fc0004080613900cfcc80080800161010c0c801208007d30f0e18801809c154500000880700804ec10005b880680801f67003428800c9fd3a000c0,
  0x80028100928880081ecf58000a0800841012ad480620807f610004a08004083f5b30001988024080042535ac9080060809f7700018c802408001a3138d8c801203aba8001e1fa64c0050119f0c000a82c098002a080220900335480322d90b00004080031d009ca8808008015f7004d788030431cc8004608147410006cc802c0bb33ab000004804c08006b900db9c8008a951cc0034080049d00ffb480aa080017f080058f00c441004825c73000120897de300006482080800ac143e48c85760800d87001e9080740804111006fc880640e2020007208646d3000024800c08017b300099c80263af858002204295400600801ea1001df4802c0800655060bd4801e5280800024028358000c080025f0073a0803c0800ad900444880040803c71011d6080ba0800a81270d44805a1f7a48004805077800140800be90d654080480801faf000b3080120ac69c003cbebebc002a37a5c00004,
  0x8005770673c881f4080006d08003b903c6a10120b4e6e000169e3a9c009c08028030032dc804407776401ba08007454a3940804408005b314873880460804f1900875480ce08001a30672b0808808017c919320080201f3840002e080489b00600c807a0803457000af08030187150003401e078004e08173d5000fcc818292cd98021a08009590667d4810a084ff31000040811e0809a4b00735c8042081b10f000f0080720315cc005a080468d04a1488014a37fc001fe080009501897480f001bf34008208017cb046da08006080bbb100af1480260802821009328803c0802a25005510803608248b90004b480c408bdb110000548018b064fc0006080080f375ba0800c020328006e9fb2e4004812265c003008278e1000e74853a08044bd000968800a0801dd700117c80ba080fef5000a80808a0808e7f006aec801295b0c8000c080010d53a810800608004090e53d4806028410c002c083fafd00004c8022,
  0x800277019a6480c20804a23005470803a0801445002334804201e22800f60811c71001104833053c67c000e08110bd000110801ea4f74c002206af50000221028c00160800df31afa60801a54101c004608000bf1df5e08068080a757000830803a080035b00c4a4803e0801247002860806408007cf018528806cc31680001420c2b801240801d870230708122080f75100156482be08222830000b080360801241000e3c830608016af00c908800602ad0c0054d5cbe400a208215f30000e0807c08002a1c7045880060ee1f4006008028db0860c48002080bd4100029880284524d8007801a058000603d854003c08007d301f59c80ae0800bcb004ed880744023700064201078000e2b024c0006080844700052080e8405ab0004808003e5312fc080780312300062ad68940064080004908002a50a134d015c19e51c0128708b5c00fa,
]

theorem S0 : RSFrame.seg 52065450000000 52065450997534 0x410400000110500114000114100000414410014410104104104100110044150455504045554504115514515104455455510114554105114511451510545515114105144514114511514554515550514514114554155514514454550115505454514515154114155554454504515505554510514514405514555554510114554515515114450154155514515155514514114514554104514554414555514511505510555554514515515105550511514515515544554155515555555555555555515545555555555555554555555555555545555555515555554555555555554555555155515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555554555555555555555515555555515555555555555555555555555555555555555555555555515555555555555555555555555555555155555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065449991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065450000000 52065451000000 52065450997534 0x410400000110500114000114100000414410014410104104104100110044150455504045554504115514515104455455510114554105114511451510545515114105144514114511514554515550514514114554155514514454550115505454514515154114155554454504515505554510514514405514555554510114554515515114450154155514515155514514114514554104514554414555514511505510555554514515515105550511514515515544554155515555555555555555515545555555555555554555555555555545555555515555554555555555554555555155515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555554555555555555555515555555515555555555555555555555555555555555555555555555515555555555555555555555555555555155555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065450 * 1000000 ≤ n → n < 52065451 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065450000000 52065449991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065450 <= b) (hhi : b < 52065451) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065450 52065451 RSData.cov b hb hlo hhi
