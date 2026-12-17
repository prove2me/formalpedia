-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065484
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:16.402493+00:00
-- url     : https://prove2.me/submissions/8b7c3dfc-7cee-4374-836d-3c613eec8fce

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065484. Every even n in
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
  0x787374002a08005d5315ae0802c0800cbb08acf8805e08000e952bcfc80928818b80096126dfc002e139e6001a008005c908005db002c61003a080de4d000ccc80140800c5b0034dc80609127dc0006080130d00426880184422380028080137b0023e88050172c4800100b9d48004808014e7000df8802ab6811c001e1003f80008080380b0031a8803c0800511033710802a02db3c0006259c70003434ff380024080007108002830207c104ec08000efc65418850605b1cc001c74a35400201430e4000a533df0001a0f0b2c0004080540d015984809e5e45b8001c14ffa000440801763039938803607381c000a5e8a9800aa0ef5ac002403503c00061303900024080adf30012e8802808049030008e8802a0800fd90024b4803233cb20002e080082902a0b48042080016f0273c080120800e272e767c8044080751f001e14960e,
  0x4e2220008002c060005411c018001206617c001e0830ed1000068800c0801445165040802202595c0090080739300078c8056046e5000240802b1300312880a07c22b8047c0800ceb00c610815a1608e4005c95716c00905337740004080010d035dfc802a08000b3018d08803c08008510e727080b6080004703e824807603be98014a08000a7080031305768501024f7160001408000d3636b98802411b51000045079a800500800df31da338805e20d36c00740802fdb004b748024081718b000304802208011a1007cf8803e080005908389c8082080029500ab188044083215f0000b0806008036e900c770803a080b43d0006b4810a9777b8007e04eae4011408023c0028081966f0000b480fe0dda2800b86670c801263c67ec052808012c100f8c4804e0a6ef0001450d3b8004608001cf04248c805408055fd006ef4802608004cf00da68800a,
  0x8544c00843d6be4015c23879400021636e8004c1abad000080800e8f0969a08060080116903f560804010b720001e080028134f53c803c0800b03033774802c10d044003a08001cd187fe08008a2aa9002400809e17001070806a08002a5053f3480f2080102508cea8829408000e301ca9081c83e7260034c08027c5044f2880140c3da0000a080b4770007ec8048038eec000e03a460002840f7d00036080134301b8ac800c0fbcc4001a0800593006518803c08000499498a080460a1b4400180801613009804802408008bd01c854800215da480042081773b000a948048547e640022b841c0000606f504006e82c8c801ea0232bc01220802ba3001f408424019fc8008617a71c012a1717f8000c080000b080050916c801007208967c00066bfeb0003c05aee8000616425c01224e52780034,
  0x1ce5800300800fa30068988036080e87900040c800c08002ab00d4fc800602cd08006cc0c520004c0802a5f0471d881760460e400340dac640080080b9e7000134802a08022e102e36081540800f4d1a9028818e02630c01e41cec840186080125f0058f883442f5fc000060803b89000494802201c3b0003e0804bf7005a8c800a08006f10108608008080577702d850806a08b0891000054803808001072c4b74805e08f689b0000308054080062f00676880380856605000068802e08001910522248018082b9c000e08007db006910805e0e0ea4004408021f10057bc801e0f721000540875bb3000058806c080f4a3002b1081205fdc5000ac0800a9f00781880d453867000ba082fef1000104847402748400400244ec005008002e35fa3dc800a0795c0005a54b1fc00141970cc0040080017f00d68c80481e9eac0018080094d03954c800808000ef0701ec8064,
  0x8007eb1713d880620b9929f000004802e0802e3302f268806618a95c00122ccfe801080800161077f5882603e29480018082b7510006588030080a5770003688268080013302b698803802d728006a0801e1701c32c8072082e56700009080fe01a6b4002a0820e33000280801c08001f7400818800c080008926c370800c081106b004f6880066c9a2c00140806ef3000e5c800c080078d04ad44807808028750424dc802808001fd038e14808608000ad08000ef03bf810030529e20000c0801f4b03a6488082081ff190000e4801a080092b073190800c08003fb7dd718801c031380071c08052bb00bd3882aa117924001e080006d157698801a84212c002a080035f02adf0800a0806c050012fc8026020bd0002408006c50091a8800408000890800095849a810048415f50000c08000df080049d04a32900140800949764a108042080012502659c8042052cb80022084d12b00009c80186e405400120800b2901725080020801f490b38248012,
  0x800c2f27831c802a05cdc000c8042f50000a0800cb500135c80180800a9f00711c80020855c6f0000c8801c0232500002080846500094c801807692400120800b29006238802e0801c2d000b34800202c998000a08003f5004f748098080004f03fc948030080011b0590ec8012080204d00d79080ba080064d03cdc484480834a8d00030c802603376000283db090003e081036300026c801c01af1c019208000d308a6d8800e31f19c00600994e4025871f804009a3f6a980008080576d00753880100808461000a08803c0569100138080193100276080c60815f230010748066080064d00a93880080308c8001822fdd8002a06b8c4005805a0cc00440800101035e94800c0806f830030ec804208011ef00ba20808408009890115588082080151f063eac80d483a85401f20354f800fa4a1a14004a08021b502fb00801073e420000208016d90120ec8052,
  0x25ec00084080a9b1000d38804205c5bc005003424c002807326c003e08017f50365c881d4080006508002dd08ba6104682c7f1000dc08031ff003108800c08007450034808066080195b0024fc80260803635001b5880129d3c9c000601c5880022a1655c004a0800d2b0104208070963a80010408016d30a0cb88010080046990ce28800c08318b5000540806646a9ac00180800f47111ccc809c8a2d9c0024085040500012c804e074cb80036080019108004a9012685001e0846669000180805a0802335012954803c08000c5040be48050176ec4003a0800b89024540805a3109d4004419522c000a0821d910014108002080003d08002593b9da500ca080017b05c178802a029a3c004401ce7c019c1dc37c01280283fc026e024dc8000c080040911d600804e0233c4005c08010930553e480f4080f5950008c480ae080d01f00058882300801d990050d88016080790700618c80e4,
  0x800a81408040845a0800a7b01233c8024084966700018c8054099127300000c8008082202100008c803a0322380048214c38005a08292e500099c80780810ab9002544800208dcdab00002080762a73bc000802ca14002208003df19482080080686f0002208010910cfa14803208031f70224088022023964004a080010f059b90801c0800805008a4880324254dc0034080636700162c801208a4f81000078802008138650005088058080a4750025f8802c0800fd30097a0803015b240000cbbbaa80024080bacb0031608072027724006a080008308001513f40f900e00c3e08017a08002a58e67e4815a0817ef900174082f01d362001ba0801c73000ad4801202a19800721ac52c00682450ec001e0803e5703651880220808cdd00a59c80740e38040078049ed4001801e77c00d008002ab007bfc801208a8455000018807a470b1c008208033c1079b3080360806faf00024c8012,
  0x80006b2dc984803c18c3e4002a781ab8003c08004eb0c61b080480811a3d003180806609174c0060080162501a964809808004b102750c801e01a57800a80b6468001c080114500ea008048080013308007d300ef11002003f6d0006a76236c00240fa8e40054080037103009c802a080002507b31880840801885001dd0807e08001251588a481e608001b11147c8848c08006850047d0808c985d38002ad4c344001208001c108002ef02b4e1005e080c10900057c80260868cab000028804e0806d31003c4c80a00a60b0900000c802008124870008d4800a0c9c48004e080388f05486480180800d3f0032f4803c080074f2d07d480086a1abc006608116510014f880100de8b8012e0800f7f084a6c805406e33c0012080083f16d200804e204cac003c0eb4740016080015b89e8c0807a1366fc010203893800580800a3116a328800c080299b03db00807e0224f4003e080028308002cf00a8e904a4,
  0x27f50001002d1b0001a082deef000a3c800a080ac8b006978819e08000d308001155769cd0006081420000e7c409c000608010fd07a46880a8073358005a21b854000c191c5c0028080004f03af5c8002051548008225f8fc01460650a800a20827293000154801c04c32c00540f699c002408436df00020480d4508214000c0812407002564802801e81c0024039aec002a0d3c2000308645400032080228700074c80060800c5b0133f08012507f74009c080008b167e94836c0800d4f01e05c803008004eb90d894801615f5d000d8038d60002a826c4400f00800b8901ad5480b0080031d004c94847a0868e3f000058801e03fb5c00400801a6b0022d4800e02e780007e42d3b4000a0823d4f000090803201a15c00341f269c002a080026900c5708008080008908000a701e1410046086a2400120800427080074b0058b1001e,
  0x2f107800180801163003948800c0800e9b3ce880810e0800065080041909ae8500e00387bc00a00261b4002632df88004e06764c0072080260b00621880a60801e4f0177b4800c05397c008008027c1000a64807c03fdec00ae0807f19000660800c02d7f8003c08003f5244d70801432e088004642f5f40002080008b035248800607b7fc00160268e0006e267c44006443146c001e0814c5f002580833e08018c7004c7c818001e9bc00e208000c508003770747c10062678884004815b2c400520802fe700478880a805a70801c41a7b90002403cd280004245760003203be4c00c60343f00012039fac002a7030780040d1eb48004e041c7c0102364bd800180b82a8003c080036dd986308012080040f015e1c807e084f74d000150814408078ad00aae8854808039e5000e48801e021f640036,
  0x80b813004844803a080871d000660800c0800ab50ce478800c080267b0005d0803208043cf0043dc804204b0e801ae08c049100006c82120800fbb0079d8807c0a3f50007408042070011188016080084100b4b480020800115080011913a5a900700935e050000188014080064705ae90801008001df68c8b08026080cf19000734806622b2f8000c3b3c2000d29416bc006408061870003cc80500b689c007e0c2a2802820801c4b06ca84807c02541c00060efd30000808008bd063280804008000b5024600805c036dd800fa08000b30e6bec842005bb6c013e0809b51002bf88002085084003a087b5c300012080560801039001274804c0800a971b8e7480440c710c000a1d7fc000380803aa9057910803608000ef079f0c809a075bd000502e3210000c08e126300005880540a9690003608533cb00030481c242262001020800f674162ac81080404cc001008008cb002ea48072,
  0xa9b080004232d28c000a2bc1b80048287718009807458800240800a670ff32080c00803367003c20804c0802e6f0a22e880de080686b0092f4803c08002ef080064d0060cd00a8080015d014a6c80ec0800a3d0023bc8046037260002408078590008e880300802bfd0175f880480e29c80098080349700402880c40f36900098080047f16f940819805a9d001805061700372080f60700027481da080c7c10002c8802ea478f400060802ac5021b108008086776f00008080820804b070009b4802a089061f00007880540803a31003a808018048b100014069008002a08004e100c9f4807008001b1079794800808bbdc0040080323505cf6480421591e0010e0800c9d001be4801e08001f7080021d03b9e9003202d17c003a08000c10169508006d24314000608000c5294d9880660800ef9332bbc806e75065000124607bc002808000352fe46483fe083c8e10003808196080794b004a7c8020,
  0x802eb7005778804a080021d953ad4802a0866851000230810808ec52b000020834c082d8650000d8846a358214003c080014b410f6c803cc10fc4002a07e1d00046080cb0900198c8030080df33000eac806e0ed8f8000acac5e4005c0837529000604800a0800295131028802a08000e3080011b06db6d002608004690032788004b2e4200024080b5ab000258802c0806c7d0006808006080008b08000f10212150028080035f02871c8020080090500b494803a080052700da708018057b40004e47853c0008061db400520800bc30362d0802408006f1b51ce8802408006d92fc5e080120800f25005e14803808042cb01235c80e21ad4c8019407fe2003ea08001eb0135c4800c26b94c002e0efd18002a0800097129e0480840800c6d00870c8030080955d000474803c3344c40266080018d0a7158818a0a72a2b00000c808c03838400280801b73050bd480420fd60800320c5b8f9000004803aaae5c00020,
  0x3d1b18004204298c001608000e9157d5881880800b1b20ff7880040acf20009c08091670051488008080074500ad088010080cbd70017b8800e0800cb900320c804846cedc00a63d7e8000aa080430f0029a4808a0804285000cc880a608008531194e4807408012bf00f26c8184080191524ed9c81a4887e5c038608002a5080064100a6b90082051cfc007208001a3611e20802c1978b800108d34c8001a0800049080006d04d13500a80805f5701054c809c08003b3c64d748058da89ec000813a024005e1fa5b0000875ee60001e126404000c080130d083884801e08071c3000790800a2c7bf4001a0800f4f46abb88028080b309001ba88032082c01100017c80040804327000d2c80fe0813199002bd0801e0801ca50035b4801832c374003c0daa9400485ca3c40028020ff400600803c1704895480b6591020003a080014b17799c80a40d568c001c080138b0fbd84802a,
  0x807159014bf8807a08016d9015b8480a604d5f80078050a7801f40338b000dc0c505800da49e394013c07a99400446cedbc003008001fd7301cc81de04ff680036074214001a080a1ad007e3880600800d3d009658802e080e99500012c80361fd160001a75ff1c00280651e400620828f610003f880040800b230314d081ec080143300bf888062080078d444424806a08382001880805d4701c7f080be080011508001510876cd00e6080017f0d0e0880121618c4000c080732b01903c808a08000bf080033d066339004649281c00fc1182e4001808011ef00bed48026886e58000c080328d00b6e08028081466b001cb08030080010708003970268b10030080149904c5908026088202b00007c84921f082000b80800d2d14c13080482abb20003008001f7496e0080140805701002318806abb6314004a08000a3158ff0801c8b3c380066080025f1bc9b481980806fd70003fc804a,
  0xaf02000aa026d94008a0bec58001202ff8c00100ca8fc006c06f8ac003e08049df0298a081d408002a50d58f8835802fdd801260271bc01280801b910569cc8010019ee4001808000e549787480560815cb9000290803c080eec90000f8808808002ab084288802c0586d00046156ec4000e15243800183edef800dc0801f49085440815008024f5000c60801e0820a2500081c803e086c18b0000288018081572d000428801e85ad44001e38d64000100d7fa0005a03fffc00020ee508001e97871c006008198170020b4805a08137c500092881cc2c7420013a1d4f4c013c15b0ac036c08010f1041ff4800608055270011d0800e0800c77015b5c801e08928e5000068800a08005fb14b0d480240801ab10024cc806c0800a8b002b1481f408017c900244c803c1750c4001807765c00100807991009684802c7ccfe4000a,
  0x804a8701f5c0828472b008005422f370003a0800d810c482480141a075c00220810e47000db080361daad4002408007553336cc800e0820f5f000d608034080017f0bdd08803e05984c00661c0db0003a07206c007a066c58001e0801835004f3c80422c472800280803ebf034ff880624e86fc0024081387d00010c80100851d0300003c803e08146cf000110804c08339470008288048080035f005b68809808040f903fa2883cc1113a000f60801b730724fc800a040ce000300805ea50054c0805a0801b4102aaec800e091ee6d0000108058080092f00bf40805c0806a7b004258801e092c62300003480ee080080f1628d08078080279d025800803c465f78008608003d100fe0c818a44d678002a080134503f08480661f4958003c06b37000446206d8001c01aaf0008c08003d71d8b0880d837ee68003a080048b014d24800808001f35edf44803a080e3750032d08018,
  0x85a19c000208027190261b8802a0800b110016f481a2166c800048080006108000e506db31004a0807303016ccc804c0807dd501520481e80329b4009c5c38dc03ae08002ab2874e08054031cd80036023af40042080dc31001538803a0800a1300471c80f6080033b057348804214829c000608012cd000ca8801e0c3bf4000e0815a570003808004080064700c2b8807e0835ce70001ec801a08000e9010fb8837c08004630056d08006081c9c70002ac80ec026a2c000a1f3368008c0806dc300c640829a0895d6d0000dc807806c1c4005e08003131f06e0802604bb2400a62babc800180201d80012080120d00b07c804e08114dd0032b8801408005950168b080340843405000348801808227f500013880e408006ad3c225080c65fac6c003c080303b01548c80086c8bb400102130fc000e0800059221c00805408009ad002d9880484488c80064080098f8bda00804a08000e50104748556,
  0x23b6a8001c08005173a2ba08036080010d015c9c803008085fd00030c803e2855480010188d18005608002bd0176d4822eb3e5d000e20d10940038079e4402684aefd4000eb8f2b00058087f4530000608050080386f01c54080a677dc3c0032080018d03a330802e048eac0030080040f05c1e4800201eb30013008004ff04995080e608009490525d4800408003d1024384801ed7ca600030080004908003a9186001012e04f16c00060817aef000298808408017bf00479081ea0801b2f1831d4828a099638023e0802ee7011604800e07ddb00016445ee400780b43fc001408023ad070b5c80120800a39480398800c080025f00f550803608024f700847c805e01bb5801940800e1769f7c0806c0801a9304cc4880360802345000be480ee05e9e00002130a8400280800c9104692c805a0e22a8001802ea28003c0393900018080025108008050078c10012,
  0x193e000056080b5670002848178080047f08004ff00b13d003001b63c000c08002d708006a300612d0062022f18001c578cd00026025394000407ba1400c60804aed000ff0804401b20800b805cc580014185350006a075984002c0800fe901670c806c0802ecd000f14812009307400ae08017270296b0820e080277f00062480060800e3b1fdb6881d6d3b82402ec4c6adc000c080112d003d5c805a051528000e086dc21000094804203c548000a124fd400541820ac0024b3802c0050080f7550008cc8028027d8c005a08000714cb630804e0810f5b0002f4803c0800eb1003e34808008004cf03ee7c800a0803023004a88800805bfa8004808023f90586d880168317d40026d941d00054c11cf8005421e500001802e990000c0800175026be880220800d5500504c810a080358100bc60812608271010000a4805226e350008c,
  0x80bd7100491080de0f5a7c0030080d951000e1481d808000c50c057c80440803a2b00070c80061df2d0007e06a03c0010080032b007bfc80140801337002ddc80220800f43004098804e04103400068d92400024080262900193880540800065130110800e0221d401d4082c35f0001548336040b2001cc70ff6800200271a800e2080a651000c6c800c9a0eb4018210f2b800165385cc00801b38e4003407c86c000c0273b40066031890004e019a9400389afaa400480800119080022306f875000a08008cb0cf6c0805a03cf3c000e0acd3000420e6384003a1d1288002a080055d216f248072034ec000420800883009e34802a0800199256938801a08092030026a480cc292bd403289bac6c02b48bc724004c05a27c000c080700f000564800e20c2d800300815ae7000d888082080038f89a5f4805a,
  0x8014a1009aec80540800683149f64800e15cbc800700470b800080535b8001821b6a800340d2840001a08019cf007f94800c038eac000a081603300066080440800f590092188018080033b038b8880187710080036c4334c0060080025702089c8024126eb4003601f4380042080125f00f04c8006080f78700453880dc08231250000f080a8080009709dc8080a4243aa80132037a5c03a20dbbb0014e080094f2071d480200b4b6c00101ce9cc003c08000bf02216480a40800329006974826829a50400b40becbc00540f63840006080675b0034f8802008015bb1fb608802a194684001c084e20900005480122df70800081734e800de607fac001c08023c9004854801e08000ad11d768803eab27dc001e05ff00002808009590357f08008080425b028ca0805a2997f4004c03365401a4083339b0006b4809e,
  0x800119021c488008080013d00cf0880824d3244007816c614015608041ef00562882b808015cd0103988020080080f008c7880160803029007d9480020800a85001b688060080a79300188880222009dc004a0802d1d06938080100440a0001e080378d01d2bc807809d76400082fb22c00280c2184001e080042d080050900e4a9025e080264b0007a480140802329010264800c01f694003c095c3fb000014801808005110098cc8018bba8c4005ea3eee8005007482800280800943001ed881dc029660023208003cb4187dc808c0975f400de4799480048080d50d00671880363d0bd40084080364f0042f48018cbf30c000404b39c001408573e500004c802e0802b9700b3588012080406d00132c80308de3ac000c0801f0f03ccfc8080080013905dbec80120451a8000c080024100b5908028080100f007bc0805a01971c040e08007550062d082ac08032cf01012880c6,
  0x8fdb8005801f48800de08317e90001a484ce2e950001f2080016700a824803208006cd04d9d8803405ea100002b367ac00640800101084d448050081ebc9000ea48012080024b00dac0800c113518003c080011b741d9080160cec4c00144d82c4001e4454e0000a0801e4d00342c805a6344e80018080010700edd8808c04c85000181cc2e000820b8adc003201ca38000a08083210018e4803808000e5080015b08347d0318080092500ae74810c08008dd002d6c8128c9ca9c00d2503b58004e02348c0046213b10005a080134f004ddc80300803cb5002f1c8054080183706e3f4809608000591042c880625d935c000aa14270000c0804b0d000498802c080002f08002393984210036182c8c000608002874dfd58801608003d702e3ec8014080004f030e44805412f6bc00ae081843100167082e66af55401b2204520000429d3480018,
  0x2f784401061f4f700150080092300d3508020507ad0006417e4b8019208006df65f10c804e75dfc8000202c1ec00280532440074024164001e0808acb000350802437d518005e49a01c003e0800eb90cbe30801e128c840036080141b006f28803046ede800107c3c680074080030510c7808268080164516adf0800e10f934047e080004908000a7187c39001a0880f4002a081dc4b000bb0802a8d892c00220802443001128804a44cabc000c0e8504002408003fd03e404802a0803c8500ddf0802a08013df02fe9480720800edb035168800a36093c00320800f9500e080800a034c44003c080240b0110f4805a0800761c839408072080022308004fd00d6a5003c0816ec1000c9c80da110f30004e080277306aa74800a14e08000200341c000b808002c50120f0800e8c5f9c00ca08001d31784a0800c080006108003b902b3f900320b4184004e,
  0x2f7ff000200c3f50001c21a518000c58e4e0005008005770931c0822e08025310045dc800c0804be903415c800a75979800122a2e2c00901af184001a08000532fc5c08016085782f00012c80660809acf000a3880420801471008de4807a0801f49004d3080b2033bac001a083ea7f000128825c08005c901bf00832c0800125536ee8805836169800020346ac00180800ed1018e74801205ce6000ca116b440026d535c0000c0801da701d6388010029ec80012085193500018c8006080b4f7001218806008131dd0003488036b52aa40012080049d00e6b8801e33d3a4006c05742c006e7fa558005808003fb00f018805408005fbad58c0809e08026dd001874801c01bc0c002408004816559d4808c08014451b4eec80c4080ada1002274823012e1d4000c054d9c001e0804bbb001ab0805208508db0001d480a808001bb1963a4803c0804cf10025748224,
  0x80038f913644808a080ca7f000840802ac0c57c001408001d3063fdcc0060817deb0004d8800445d2f0002626209c001006d62c004808000bf080052f0132cd0026080dde90004188034363300004a08000c702f714806a0800eef00160882fc08011a7022760834c1a644800b6151a6c003604057000063201a4002a0814e0900025080160800329368034809001977c00183ff12c0030310c2c01b008009252fefbc815640e0d8001208003554aa65480140a3c94005a0801da50012f8802a08011f5010304803619a518004c49e15000320800eed00176c800a7bf94800cc0800cb550598081080800133080035b05d811037a08008f901149481d8047f1c00740cfa6c0030081f553000304803c0822391000f4c809c239914003a08006fd0469e080080807ce5012bb0802a0834eaf000134801c0804bd900c9cc8084080417b000d44801408089db0015ec81984eb59c003a,
  0x4a350c0018081076900064c8046292590002c080397d007868803408013c301ad3080e0080333501b5f08006096a2400360839f9b0000888022080109d01c70480020802a2f007750805a18b714007c0800c833968ac80983448c401a8c67674018e08003550ebb588066025124002805e404001e080a8b50011108038080051b1207a0801e468c140168095c5402a6080013723ccc880280894027000048803889f548003c080046928d030802808127130042c0805408024dd000d68809c08000adb8b2a08006036c5400d2080031d0672f08086080101f0055c4800408004810116c4803812f184003a08001010527e88032080f4bd00488c83700805617000a74814016285c008808002cf01c65c803e022df801f231f44400ac080064d602b74808c01e8fc013608040db00bbf880180807771013cf8800608008e1097cd48032086f7c9000118805e72945c0012080b107001458802a,
  0xc6b67000da080345500089c83761906b0000204fe5c002a0801079363cc880100800139ca2888802c29ec60003c080055108a6b8802e491124003e0800463010f9080460805e2d00765c801283c22000360800509002e14800888f0cc047e0800095c21168800c0a2c3000a204638c0060080044907ad3c80260803307005240807e7c486c00300813f190019f4813e919da800480811d83003f2880100800653002ec88024023d900012959424000c0806fcd00ce4c800e080139f0042c8802a080013317c53c8046080058104f03880b6080a603003fec806c0803bd7000b54807c068b4400240800c2f00210c807202e6b0015c080009d080011903b47900069fd2fc0068c5280400947ca8bc0090080a3090041f4802c0802b3d00456484c60803a1f01527080e439d7880020080006108000c107ece900183cc188001808008690031b8800a08002e374571c802a080178d1737c0804a,
  0x802629000a8c81880964f4001c0801a2f00111c87260803509000e10804a08051170058dc80127c54880024081b145000310808808019ab1ffd4080260f1a9c0034028e3c000e0806155000470801801c6400006c2d04c0072064f30000a092dad5000024802a33acc8002c023090001e1b0f5c0042080103903d61080040800283c3f288802a08021f1014ba4806c05c5140036080097164cfb0806c08000290800373081df900a4062d1000a608006a30e59d480c0080239500078c81700859c7b0001cc82521fbac00094774498002a085d9c5000174800ec46a9800525e223400080808c4005e08103bb002358804e08018c701bfe481081d738400e6126bc0029a08001fd0525bc802a96af18005a88ec14000ac97410008c0803ed7031348803a08002b316da3c80180d647c000808a54f9000044802808016e5014184808aab6e400018,
  0x8003d70454e88036028c6400400ec13c0084080018d0173f4805c080293f0088348058080004303dd4c80800804db300155c8004cfd05c00240f8154002a0805045038658800e13e074000408098dd0002348042b78f7000448eefc8008201e4d400122796600008080353b005b708004072c48007a050b640036039bd801b4080000b595500824e61631c048c0802dc7000574801806637c0012106aa801ec080e61100016080a80803d43003d90801cb0e188000c062e8000080800cbb0c6490807c0220c80012080243d002c4c800c080016f3c246c802039205c00420802a6b0010b88028022c68001e0800151080028301944d000c7ef45c008008000970684ac80040800de51174ec801e343bf0001808009593043e0806008648eb000060803001a4c000803e8b4000120817dc10004cc80a208001bb06696880ee08001eb0b439c800c,
  0x80c3ad000ae8800408022db00441080320cbd5cb000004804c080115f2208248162342d500552481e0c029a080025f013a88807808824800204946a8002a082a8db00011c801e08001e700a40880060808fe100076c801e08000d301b8f08018066d400018080013306d0308010083d50d0001508060d85310002c0812fcd0003b880600463e8000c0800029080016117ad0100a0080039700894080200837b07000080803608015910124c4800a080009d08c70080020805c2900571c809008018eb000c7c804608007e1003510803816436000be08002c50e7a2c805008001cd047284802a093dedf000010808e0804a8f0019a48080081a17300016c802a080003b08001990ab801001e22985c00900800cb50076b4803465aaa4000e080f9cd0003a080100803ca706720080622409340036a28cf0001e03317c006c0e621c00c611ae3004f808a5c000fc08003f1b86ad88244152640000608010390531fc803e,
  0x2be78c0144088ad7b0000e4809008001eb080031302be3d0002080ee49001930808a16ad2c0046080043f5a4ad0816808024cb000a20812208c5795000034803c9a1efc001c06561c00260b8d60002a0bc23c002aa07a98007eb88c2c003408013c3015cfc80081227ec00062a3cc800466c06fc005a0800493289c08800805bf78003c08001bb0271d0801e0c32ec010c080019186d59480449e128c000a08000a3080059f035281001a045ddc020e188a300276081237f000474818008004c10039cc803c082cd190001ec83de180b1000080868f93000100800c01d48800240806ffd004e2080660800f6701423c80120801ea100203080340809a910059288008285de80012082035d000284805201b990002a080337f01725c801e0800cf7146520806005d120001a087ef7f00005c80785eaf54001e080004f080006b09adc1000a0d0a640026041a200024,
  0x9c080b000018802a0807e4101200c804e148a88002a3298bc004808000e310b804800c08003b918ff6c8012080025f04453880480803a790004c880241860f0002c08040870008c8805808004eb0957d8813208910b700009c8122029e40000613ccf40058080163d00276c802a080704f0122d080a408003b3069b78806084cc5800a608011830e15dc808005c9e401bc0800a21001cc4853208023e3000a808012080085d00e4fc801e080010f4277a0804433b2e80010039a9800126ed50400020996e3b000010801c03f5b8000808003a9615c8880120800b51008fb4807e0934e8019e0e18e400340f8a84004401ac9c00660800e9b002170802820f7600018080098901a8508030681810000c085d4250001f88006080098f00300c803208016ed003c2880b82d523800440a7510015c5237a8006408000bf080017b04ffb1022e0cc1bc00380844ec30004dc8244,
  0x82719f0007a4800c080b5df00018c8008083c3c00524be868001403595000c471329800c808047350020a880de3dd5fc019808005b30179bc803c01c73c003a0800d8b036a808066a33d4c008a0c4620001808001cf080048100ab310008071f2005d408004a308008830041b9007405e07000541d8ee8002e63fec400140377740004166c5c001208050c9002d7880260349ac000468d27c00920f8600008208005a7cb9c6480245f75dc01b2080193312f1f080400563d0007e0804db100435c80e003493c0016080121d003c488080382808002e08093110023ac802c080042d03dcf480f60805c4d0260c88034576660002008001c108004cf0160a100820800355015f9c809c204c9c002008031c302245c8064080083f79118480bc8c121402520828097000bc0824c69c2d8028e1791ec003608000d30bb2e08046080078b004f8c801e,
  0x81241300036080e61ea42c005a080013703cca0800402ee18004408020fb01d6f08004089688001a0233d4000a080001308001671da9c10012080082100342c80ba30460802e80827013000378803e08537cb00033480642cc07c00361005d8001a0818b2700026c808208002bd011a30803647dbc4009c08007d304a22c80264592800372020c9c00be0801b250018608078025e900012023b74000e0807e4300aab08034080096b003eb8801e080783d000444801208039cd01735880aa141394004208029ab045a70803cc592a8000a080005908003b903cb650066080080f0027d8805a08064670008ac8044031304007219bf38000c080016f0928c081b61afe34008808014d5042e4c8146081b09d001d1881720795b4022a0801169003b80825e0800da300145482100800e1704120480123d5680000a0800b511d4804801235d4f8001e08001cd00a52480500769b40004,
  0x8000e905e9c0802214cc34004e1714e0001e08001f3088bb4801a0662f000180801541014cc0801c735bb800021336940016080441700064880540e0190003e0804e3d001fcc81c008001c90abd2c80200a319c00280800101037e24800e080356f0006c88036483634036608050350003108234533d9801cc080cff7001470806601c8b400900800aed5100e48042d363e0004a25ea6c0018080050b00859c80300f58fc000c17854400161208280024080139d011c10802a0641640002b9d7b80004080982f001ad08048080002b05ba4081d6080049d00517c82ce068988009808002b300ee48814a08003f590d15c8012080a5dd0004d080dc08004630373c8802a08000431aa39c806808001330333148360080672701c184802208019cf012b70804e6d095c003608757e10000d8802c08014e703e9f080045a0cd800b0080055d011d9880100de0d80054,
  0x801d89097f14800c0800d55536a9c80320800241014488803c08024d9001b80803c235ac800180800de7001418801c8cb920003008011054c3ec080de0800a63001b3c80260cf878005abf453c00de092066d00003882ce08009eb031d1c803e163610007e0801b41004454801008011a5003edc80320801b470012b080ba0800eb102bd548034080010108da74802008080d700029c8150080195b00ec54805e0802c0900fe28806007825800680800d3f0022a880940817851001200815e080312100055480e20553800090080224b0d4fa08012080d5c7000ec48050080ea43000f14806c081a885000ddc81180801c4f0b484c801a024ee00018044630003c12f9980016080063d00a35c800c0805855001614803e0805441003b98801004d0580096080201b1713e4817608019790fdcc0836408d272d0000188030080107301d628808cb25e800040080808f006600810aa6cf0c0190680fc4027e0801367029fb08048,
  0x8020ed022e24800c0e490c00a8206a6c00066b9790001e08000a302b8848018098d05500000c801a080127101d2d0802e08100330001bc800809398dd000034804808004e103496c805e08005c9a9ffc880180801f51001f98801208054e900030c80300b0a6c001a129f70007c269f8800ec0800af301468081c6081a9a100090c8002080089b007a3081ae06c2dc015e0a3b88005408003053b2ff08096620c0c01980800e3b063604804615f73800740801f67021d608052140a3c001436b474000408bd1b100006c800e0800527004cf0800a598ca400240813a5700039c80601eecf400080801997001c9c80460d7238000c19faa0007208009f715bafc806808030fd001bd48414041bac00de080457d002ee8842a3a0aac0014084fdd7000064804602b200005c0804483000c38800a757644001e0be1e800060800049084cfc8024080035f3e11a48018,
  0x8032ed00b0f480da25217000fc02933801546b3af0001e0800335018024806e24e488001c4d16c0001808005650a5810806c0801b9d0a1388805008034f1000b6880b808005add0f848817a191634001e03c1c80014080dfc300071080e20803a150197dc8002081395d0010b8801c08041b7000ab0802c59ea3800603db2c8018a0801e71000c54831e0800bdd0c5aa880260824acd00055c80420800251021ff88006084f86100006480a219247800a247f54c00461355b80018033f780060080065b0733f880ec01f2700048080399b05bfa0800c6cd3a80040080585b0002888006041c64004a7f18a8000c08003fb0064f08036036ff4000a07e3900050020c300058080012579800080140812c2f0021b8807808db38015408004d5009e4083864448ec01da08260d50003808156080006508002d7123af500a008047bf00254480202c32cc0028,
  0x14aa2c001808005db012e048024101c04004a080290001008356b900039080129bbdac000606b880000e08345e300004c801c08005114de554805a2d9678000c085cf7d00006082720e092400ae84fce000522db01c004e6ef9a0028a40855c01c802b3c400fc080098f04220c800a0817fd10002d0803e0c31fe700000480942934840050080028700d8a48012082da4f0003f880360b15b4003a076db8001801a7a8003608012b5308e5c80840800d01001194800c080044f4f0644806002f9c400780800355019e84804208001d3182a48803c0800da305aa80804e0803d1b0064448008054f4c00461c66c800365bbfcc000610c2f00096bff07c003001a034001a08013ff3add70800a0d584c0006080305b00519080087755e0004008002656fbd60800c4eb5f80054080280700072080a2388254003c,
  0x802077014b30803a084310900003c8008033c74003c0d38d4000a1c7d60004a05faec00580800125047d9c801810b27c010a08000e5080026907c589001c08000950800101053d610908083db0002808000130c33c08018080136d012450801856e920000608043f1019a4c800608002f500c558805a08008a5002634800e080040f120e48804035800800320f9dcc002a026fc0000c213038002a08685c1000044809008010e7023e54802a0800dbd18ef2080280801b83006630804a0801231001ba4802e8183a0003e0253cc000c2992c40004760a04001ac70450001008013df00b1308020080028d00887083ea0804fff00045480720812ef5000268800a080341b01b984806608124970009d8805002046803d80847a6b000038803a0813b790003b481ca08000b3199600801e080045d43e89c801e136f28001c01de50002a2b11b4001208b5a87000048800c0802221010a408072,
  0xacd28c002c8c888c000a0801dc500873080563e1fc4000a08001eb008d3080320805ebb00089c808808000a32f0c4c802c08331070000ac8046248dd8010201ffbc0038080248500cbec822c10074c00ce080019126d8b080b4251f9804c61be66400840960cc002408001eb080038b00765d00080808c2700041c80160811e910011d0803c0800c2f0029b8801202172c001e23e72800900414780020080069d0e1ab8801202f76400580f4d1c005c0888a4700004480060800e8701472080a00293a0003208063410179a4803606f1f0001e0c9d9400e80fef040038080033b36ec8c80640801c1901f46486920804d8d007cb88246039fec00422ff8280016afa73c000670c0e0001403fc98001008021d70261a88030233538001a09274400164b9b280048675ca8000604487400201b385c0066,
  0x2ace6c000c08070ab00332c80220802beb0033c0801408079a3001d988010080690d000438800808001e7016a98804008ab0a1000048801408003710d99c080120919f83000014801e0801297002120805a0807ead00125c803c5956dc004813ca44016019359c0302210320016c08000ef90976881a60800a970021d4801804b6740012080065b0085b8800a0811a4d000b64801a050fe0001802827000420533d4000a063dc8000c0801c99001a40802a0923dc00020800ceb019888803a081205f0000e480480800e95002ab481a4020c7c00e408006f731251c81f456f29c00be05ba100020710a10006c080025700e0a8803a0d569c008c080790700dd2c80780b81b400727209c800300584c8002826236801340800611012b608232080018d0c4df48044c0a634007008055e7009c6c802004a8c4002e114f1800780802cad02f9b88036,
  0x800089080025102fae5000c08101890000e480120801e01000ff08036033b3400120f5b8000080805d0b0014f0802a080092b001e44809c08005ad06676c8018147c8c001c080080f001b6c801e08007d34761c0801e08ed6400660a0ae800140800335015470801c080063d00250881f408007b52016b08070080cae5008a30824211874402520805597019e98816233b9bc001808016bd1167ac80120807a1b001a90806608043b50183048010199e24000c080156522e804803c2a059400ae080046300a128800808039830034b8801c08010c14285b0809008005118f667080440801ce1014e28805804fd5801b003c5b8006c080091db884e08044080186702138880169a5bdc00b6080568d02050080060800a81767c9c8036080472f039b18802472184000640804f0900f798804a080043f00a45c800a08029bf00081080060800329080049300bd3d009c0801b2f0320f482ac407a9c023407c55401f20827f31000bb88026,
  0x802b55006300801a07deb4000422b54c002008001a5080059f00b89d000a08025f9019d70805a082c5310000b480bc062d5c002a08004810919108022080486d0093b4801e050d90005a0a254c0062d508a8001208b844032e0800061320fb882c401eab003d2169af4000e7fa93000122df754001c08004c101dd6c802001c6cc0010a6edec0050508e2c002a080011b02a080801c0803c11048ee8802c08072b30004f0801c282be800140881e65000050801c80cad8003c08000a722ab208068083ee19000250801208012af049d2c803008008330a100c801e08020c500437080240643d8003c080445900043080100800a63178d108098031cc0003c3d476803d00247c80038024818006008012d1059e48805e0808cf3009f54807e08037010021c08068030130034808080db0022a0811801c71000c854cf200022080e329004ee48048,
  0x152484002a0bb530001e08001eb008ebc8014109a8c00402a9a8c006c7b921c031832cb8c02523e19c000ae0bd1bc008c0e90bc000c0804d6501a0d480220802a0100f090803e0801741025a44803603cbf8002e080b0530001a481520ac708005201bfe4000c0a1b05900000c80b60820491000860816214dc4c000408228b900017480140800ceb0190c480064ca020002a080019925b034801e08000ad01cb10802231a85c005a0815127000318801a0801345017c3cc0366ed33800a008000c7413c888104080010d10f3908346080010f0800191016e25026c080062b2cb39c800a080e14f0058c8801208bb94900003c80c6080184d00427880d808005e7856578820c0803a1f04460080900d7560000c82e5c8001c085512d00003080300800cbb009c90802c080bd17000e988022b5500c0014cddd44006a0803cd100394880860823ea300009480360802cef0848e08010,
  0x800aab101374805a07ea30009401dbc8002a080658d00285c80140809bf90092ec80300801b4f00abf481f6458ca0040e08005150ce2d4800e29dae800be01a90402340805afd00cb7c801806cce400060a0cc8002c757a30001062c4f000a42012f8007808012370f783880840801bbf0021d0802408499930001b880540800fad01a020802e08313bd000474801208019b5088020801802c85000380802c410029c0800608139670006dc8024080283d0007e4800a08041bf00133880440803071000c50803601f9f4002e080aea700955880503032380078082c8430003f8802a0804c0d01906480b8080197900090c81820800655c87df08378080019108001eb06404101365e9404000c022fec00080892ee700003480360800a57488ec0801008230f90008a0801a080840500367c804c023244003ed76588003a08384c500021c803267f700006408023ef002aa880260800f172f1c1c8064,
  0x7034400b60811eed000c808226080003b08001753447fd002a06c960004e08003a9203ba4802660b6c8002808023bf000c188036080085d016bcc802602189000a09604b003000800acf00bd3080aa2c3b4c005425a794000c08012470195ec803a11f0280006080011b16dea4805a0802c57000a6880500802f6f0063588066084fe79000154803c0816aff0019b4802808033d3000744806eb79698004608331cd00012c801e080281b00a7d080e02380d000e40801223281618812a09791402a04d6ba4006608003350547f8801e087174002c86341c009c0803ae100289c806c080187105e1a4801e61da98005803ee6800e0083cd8d00006880780803d1f00044881ea08005d5049ca4802c06518c005e08012d1002e80800808135f50028f080be0805d170006cc80621b3430002801b5a0004802fa30000c28f6c800f20800065080006b12207500540801c8d0add148054,
  0xa276800a4030d30005a19f1e40016080178d0063f083aa080183700845c801eb88020001c0352c8002c08006a10800757003e9100040804c8d001a5880480801795000ac880200815d49000148803c610240003a1145f4005452fefc001a082734f000230801e080207d0094fc80c60801d8906d22880520de2c4000208328a90000808048034eb00040051f30003804f3000012080010d0800329076d75000a081122100049880306af6f8004e0801bd900098481fe080017b00c330829009859ab0000108054080306701d5e880244ef8c0000408575cf000228809c01cf8000440800d03009e7880fa08c72d7000054808404235401b80805eaf00041c80cc0b05e4015408002e7049164800208004bd03f778802808000ad08001a51b5f59001408031210286908018080af4f000160802417c708012a02e2b400e00bd962d000004800a08014e7038eb08030080064d008610808c02a9b80166,
  0x5081000067e4f6c00060d7998001008001b100c648807a08004270c9ae480120820efd000640803a02aa74004a1dfd98001e081490f0001c4802a117638007e0d7f3c00ca080006b08000c13e332902cc083c82d000080800c0814c11001f1881bc08017d501ae10802e259d4c003e813308005808000e30365888020080058f27ef1880460800af1c7f3ec806208179b90003e8821a08006fb00348c80b0080098500881c802408000a706205c801e0800c2502b340802a0bd6040064080428500e9c480426c04e0000e343fe4001648481800605ddd88000e0801127095764806a080037708005170045d9002c080004308004930359f1400408011a5008aa88054026d60004e08002ab63ef34800c01f2e40048080d2a3003c24800e931cc000220a163403c0031f8c012c0803899036dd4805c095944002e08000350791d08026035e240066b541b80082080e8db001194804e,
  0x72c5a00080080107901f9a08052080cab5000984808008000bf206494801e08001c9080025f02864100464a8bfc020c0795ac00460801f39000db080560280dc01fe080068504602883f608001e70cd5a480ea16baa8000a081e90d000b94802ca7cf5c001c0802f81000744800cd5a56c003801e22c0018081087d004d7480104c1d0c0036a87440007e0813bb30002dc801e0800b23861138800c0806e750004b08032080629500044c804008007b503108c8044082607d0008148016050a1800d8080025700f8e8802c652030004c063d0800ea0800373012d7480ba08016f7024630825242b6c404aa0eb9f80050cd90a800169cadc40066080024b0737a08002021f4c009408780bb000024808c0819f7f000464800c53f1f400540b646400360a5070001c044ef8002008007db0426b880160908f400120804b130394f88026081b15b00008c8066,
  0x80b963001fec803e10ffb80216080064900c8fc80540809c7f0016fc82ca0d4ef001a2080013d08005b300b695000c080201b098e44800ccb89ec00aa08463c100005880040294c00020080065b07be80c0340800fb5024078819a08034f1001c9480768648b8001208000fb02327482520801d7d0019b08038024c4000164f0ca40062083d5000400804ac30203d080620808b13000c94800a0800b1b2c85a8801e05823c00440236ec001e080060d06c2088124080022d08003ad00f0f10068a934600024d55908001e01ea6400d6087b51d00003082b8080010d0b7fc08008083b09f00017080160800bb702d384803e0800cb5250d1880ac08010c9117e10800e0c062c00160800599003f488032080715f0009c480228b884000440800371006a2880240800455005a10802a9bc8b4005e051a2000140e3bd800540df0300006021f1c0010080013901cc8c8008049e74009a,
  0x8005d10046d08006080fa130001f482529cb4a000be083df9d00009c803c06df1400d801bbac00bc080478901bd54803608096d3002a88817a08c30cb00001480ca089610002a06d854006e08002e71c826080360815a69000634805a0b5840001689f4cc006e0803637000cf8803a30df5c004a09b7a09000010808e094b3db00000c812008001bb0622d4804e080224f00070881ac033920002208420070003b4836803b6a4000602ecc00058056550002a40cf2c0078080024100d6ec813e4600b001c8082c0410000c0801808009430657908042c7d0ac00080d3844000c133934006c080034702fa64800c349384001001d7cc000233a070004208021f500550c802a355e58001e3902ec00480aab34001001c62c00600c6a8c012c0800209080023b00d68d0014081b47500034c80c651e6c00064027bb80042,
  0x8002ef00638480060800bcf004b608036bd084c001a08000ad05828080b401bf68010004b348006e3f587c01c21312580052083e4dd0000548006043368000696d194000e0808639000260808208128dd00239480b011b064010e3dc0a000044db87805840801e25076ed0803c080e159003278803619ce4c003a080658f001b48802408000651ec6f080383251c0001c0800dd3007ea8805608019b1003614800408007270f5cac80b4080e9ef00017480383133c4005a0805d050003888016080151f001464804e0800f4f0033008038083071b000350806408001cf1f5a98800e0800907007c9480ac024edc001808003fb00530480ce0829fa1000a78808208002815985e480440807b2b004f0c80280877f710000e4820c04c94c003a0db42000f8082feb500007081360800053080016113c8fd003c083aba700041480c0085446900003c8096080023900f1e0803c080de190019c8800808064f7002d888024,
  0x80009708002650898850036081761d00277080b808016e505c880800c092383900001880127fbf6c009611dfa800e40802d3b004a1081da14f5d40056080403f000410849205747c005e06123000502a64f0001005c850012c08002f501966880021222c40060080202700359c80043a068c00c00895ec00b02ef144001e0433f000700801529019b30800808010254d6660801c080ca550001f8801e08022e10204fc800c01c67400020804787009cb08048132a0000541c3b680046080fda9001a4c805401e75c000c036a5c0008024e24001e080247f054d4080460800943183d44803c5683a4033edb724003dc08000670902b8800e5f399c003a0802c6902b578802a08023c9000804802c393c7c00280a147cf00000c801e080006b07f5c0801a0801475007d548004080ab4d00077480c80800f4d00606480040800869001ddc8006080004f08001f70c46e1005a,
  0xeb3ac004e08cc19300008080420a2304006a08003552639288030082e2dd000408805008003a10800493005369025008024a10c77b88242080170f00583c81060815ffb000ac88012cb0cac005a0800755008e20800208002f53fdbbc805e08b20a9000060808c0804ed1002a288046082cb4f000bdc8092226988016202b36c0006091c5800f40820a010001208030082253b000180801e080267b00597c8032080046901376080349bacd8001205d9cc005c155ca400b802a96c000e0800107080037703a3f10012082308f00035c801c0a9657300000c80200802bf30484cc80300804d9b000a7c80be0801a05008dd8821e04991c0436080026504545080540b2e18003808001bb08002ef01c3a900061c44c40028085bfb700006c807e0800b291eac80806c08002ab26caa8807a89e93c0052193050013e0323ac000808059e30007848034080014b056a5480620807af90003b8803c080276b018260800604c99c003c,
  0x43da4001c628a7c000c080011948359480128f7438007a4d5dbc004608004e15ef18880120559740084080546b000414805a450f18001208001852d8d54800c6e430c005008005990a57dc800a08051e30006a880140e4a4002b8081958300053080220833f890001bc80bc08016e5086a7481180805e1b001284805a2a7830028814616000b408149c5000138802419b690000608040df02a864802c274ce400420dd108000c154bb0000c09ccc80036c3dde4020e080158300c4b0819e080229d04a3ac807408004d504459483700800c250adc348042080c1e70026e8801402a3a0000a0a887c0044080358100994c805e53c358005c02c1b0006012c7d000d63bd21c00f806da2c003a080020b0a5b4080a823b8300048352e600032157e940096436ed0001809865f3000020800a0a65b40038,
  0x803d43003e4880040a72500072778254001ac4a7f800e208009e3001674801e08017f5005f88804208003df019b54803693b9b800123964ec004208009490118e0800e03622400a60401e80006497afc009208d9195000028801c080059f155250800e30731c007008117f7000b9481643003a4010e13a29005aa04e714017008020e704b65c805e082519f000540803e081e5b100023c800a08538df000030800e7601bc00240805f57004234805e0801a3502e47080546d8d9800740f638000224108440032080c4eb000368805a01f45400160800ae70d9a88800e8bf00c002e080002908003f50da881001e022df40024080041910020c807a068ab800d80807ef1000958813208005bf0066f48474213fbc02040806d7f0002bc800c0800b2d01156480c4080cf9b004e548056c707080012080094d004e648094080071f00c2c4801408072a3001d9c800c,
  0x2fb9a0000a0801c7315fc6c803808022910009d480424545e8000c081c5dd0000808052021f6c003805a604001c913554010e080035500e5988024080102b01809080620801cf30223dc8156b8a4a0001c080068575b148808a10000170c2fc4805a180000b2198a0839808010030d54d083340800aa9005208809e0a6fac0040435f840032d86e38000c080ec21001c3080360812e4003402ca9c008608008210069b0800408001f7008d78804804b258002c9523c0005421c53800221d8ca400200b6be4000408005c900db84801e025a10001e770b2c011ac43ce0006814867000468f232c007208072cb0056a080540801229000c7880ce0a8a54007208277370004a884380801aa700096880a808012412f091882a00809da50001888030080031d08004cf0066590046080005372081c8050080793f0006a480ac019f74000c3bf7b40032,
  0x802fcf000960800e08004b181f27480240805a3b00e614800a08678fb00016880120802113006ef4806008000b5078e1c8096080158f017d48808c032f80010818ce3000f401f12801fa032b9c05220800b7b0b9ab080601849f00034080688000c08085e1001470801208002b300c33c803e03fef0000c13f2c80010136cf80012080018503f7448018080d5f50009b4801408029bf000a248028081579900302480560801bd90022408040179640004202ef74000e08037030008e0800c08016a92f0de8804c08002c5008f708020103c7000160328bc005a080026503b1908050080571f000c50804c01eca8001e0800a1300882c808c200000731586c826e02830801d4082f5bb0003c0828808d330003860c940033c2d8a88006408013df03f60080080809e5f00023080040800241079848805608004cd0489f480040805d65000dec800640ed6800080800cbb0048e8803c,
  0x80110500271880b604faec0058034014025a07d7f804c6081eac900116481287b4a8c0016683a30002c224cf8001e156b140004080dd230023348002080417b002e908036080d88f007744804e16a9d8004e15881c003c1dceb4002a0800a390043c0802e080011b05f034803808026dd03d30480040800bb9002cac80320805cbf006818804c080044f026970801e08001a308bf5c80860c7d7800880369180086080047f0069bc800a08001a50ee428801a080c6f100070c801c253fbc001e08003df6464108084083fe4b000138803008092ad003a38802a6dab2c0006080c29f00052880a40800061053e40883207d10c002a0800239012588800e1c56640006c79be0001008079d5019140806e08023ef01edfc801e0440980036284b94003001bf7c001696bdf0004203537c003c0805c75000474803e1c5c08006a6dfdf400a2,
  0x191f4000140c70d8002884fdc800ea02aec40068138854004cd887e4000e09bfc2f00001080100216300068032980003c0802c17002248814a0802a6d015a948298080139300159c80300804f0900693c815c08000c7080040f0252e5003e0833f41000050802a5fedd4004e89a440005408e3935000038813601d36400b002a54402ce0803dcf028c5080200804d29008890808e0756e4002401d19c00140b825c000408035c30045cc804e7989c00018155550002c08023f302c278802a080013701f07c800c0809b270013cc803008006fb02d44c80160e4b400038080045d080050300643105c80c5ac00074080a59d0038a881180800191080048100d00900060801951000bf4802608004b10880f08018080b413007a208010080048b01ce00809808001c11dda3080160800b8d057dd4801408010bb026dd4801e160f4000280800cb359b1d0801404a9a8000a08007eb0023c48006,
  0x8011a50103d080340441d80138080864d0011e881aa02850c00240800a99002c04804a084b9a7000058804008010b108a348831e0801a21008d54801808062a5027b94801408016f7001f4c805e08029bf002538812e35940400d2080017f08001f7025199009008004c1003ad88012a9600c00420800e5900df90802e05f01c01a00d98dc00480280fc000c56776c001c08003d102582480140801e710008b4806a080020b65539880385d94d800460804d27000e1c803008221b700015c800c0800e2100219c8018082494001406fb7400401de194002a6bab28004408faff10000108232080033d02172c80560b0cc0038e08008c3cc52a4811c19eae401c845714401240c0aec001a080074f0596208022080049d00be7480240ac01400200802db5004114801e080e1ef000208805e0391ec001208016d30024d88042c26c7c00a20800c6100159080445f46880034,
  0x445e2400660800455017148804e02841c0012058ea800180805c47000b28803c080020992d0008038080a6d50013108030146a5000040bed8800620dac8c012c07957c0018b2b364001008001b108001d3036d45000c01ab140012080011903408080300804d2f000ba0808c436a0800240a5a4000ae271304002490b464000a033d08005406012000aa082445d0001e4816e0802405000dd085b0080061701db50806e29b51c000a080004708000491d7ae100200801a7b0369a0801c08025ab0390a8806e080229f00f17c80160800083038fa0800617e71c00241943f40074080259d03212c801cc38b1401f40bbc7c100000480660803bb9008ae8801c080006d73bf00801408041ef00102880060821eab0000a4802e02c970002a08065a50185f4801e0800ef9005e208050080003d0f04c0801016176000021658b4005437c654004e61d0a80024,
  0x800de50b95e080620800595011e7c8004b3346c002c080413b0135bc808e080075700f9608080811520000c0801ad70528288004080035f0e6b80802608e524d00001c800c23dcc4002e08000c708001a3263041006c08027d1016cc8813a28b34403701926e400120802e8502dc3080620960a40042096ea8005e08002950083dc803208005cf00ace8802408003139b32408042083868100026c80ea01c1780288028af8006c094e80005a080144d00e0ec812a24d248000c080a5d9000d20800c0276d8004e084297700003c802603d2e000044147c8002404daf0009608002abcc9fcc802a0806fe3000c308026080138b0b1fdc80160802b3d0072d880260809373000d1c8066073f00007c03b478003019ad18005c021ad0049c75448800540834a6b00081080240800463003798804a4cf91c00b4c3b3bc00cc98a6bc0238080010707af1c8048,
  0x2494c004001ca4c00200800d8514cee4803a08000131cbe5880246aaf100066080060d06390c816808003b9007fbc83680800185080049d01123502945cb47400160800097080077301a0d10024080392900fbb8800e08969590000bc8028081afc500026480320821a2b000148805808001a3018288802a08001fd15b8bc80140800bdd00862c8060865e5c004e0881a9f0001108022080605f022044801e0808065008370808c08000ad08000f1114489002808010e72a90a8807a080188f00e71c809c0802a1d009934801c27f1ec00360820db50000a8803819784800dc0800095080065b02e2310018383160003e10004270631cc8166080048102179880240800043123750801a080630d00983c80ba2ef3d800580800d5504e078820a0800ae503d4dc821e08025cf006ae8807016f06800d2a9b1bc00b0090d1c00b89d5a2c000e080014b080028100f219000a022554002a08013ed15cb10806808010bb023e4080240e3d280052080625100114c823a,
  0x264bc0016808099cb0019f083d80807b550031c081080222b000a608a17d30000cc80ce0801b5901af68803c05bc700004b81fb8000601fa7c000c0a179c0048080d6430005ac8056080401b004718802202496c000803cf4c001eb82718001606537c000608005090de1208048082fc4b0004508030d77d50004a0805b25003004800a08cda9f00004880180804bbf000be8800c080090700654080080805a5b000290805a7c92ac01900800b8d009e4c801e081fedf0002a080140a0226100000880220bc3940032524fb0005803ab6000689cfd70037606075c010204f4a000363af70400380d81cc028c8fa174017c0a94fc0034085824000c084e6b30000548026080040700c068801e4f66fc008408067bd01d5b4805e02008800180803a8700aab8808c080dd5300382080a2080036d02b2d48024036ac400e4,
  0x821c850011048026483380007602475c004e080066501de6880ce08363d10002ec80300806caf000274800a08004270077588008100002517f6388084206ef000160616bc00320801a0300284080a80290b00046b7bbbc0026080074507253880160409bc00320807895000538806408001d30843c0808a08000c725d58c8032072998001601d58c003014d444001808005cb15f3848008083175100004c802e08001b71edaa0802c10c7f800f0084417f0000f88238080ab0d00025884c408072070066d080221ba46400264fe820008e080070900261c8072080024b080025f01c1a10054080041b0800593004069001492e990000cb7cb3800541b2590000464c728007a0801b73000e5c804e265ad80016030c5400120801edd003be8803c778050005c05e2f800280801951023388801e084e40900005480aa0802d89049c18810c08d240004e08436cd0000b48032,
  0x45fda801660800ce30067a4806841bc3c001e02d040004808019ab00fb5080121684b40010390a740078080094900725480ea0800101080034702d0d9005608079d9000a54801eadecc000c00e8e40030ca85cc8015c080aceb0036d08034081d5ff0002588018080065b2887088072080064700e64c802a08018d1002b20808c08001b101551880220806e8900042c803c08a9b31000054802c0800af1029c44800a0238e0001459bcb8005a0828bd70006bc809002a94c00301ee18c000408000c704f02c801208005d10026b880121956cc004e080005908002770b77f9007808045ad038bc8802a08031a9001194806c080029303939c808c08bec400b40813cc900393481a80808a41000b9480d4080e75500095c802208422f9000240805601ea54016c0800a610090b480983fea1c041804047c002c08173ff0004cc802404de9400ba570268002e08000e5080016101c9bd005408036310021cc803c,
  0x8086ef0004808020080006508001914e9ec10058246cf0001ea16c1c0308089d53b00002c802e08004eb028e7880180c78480036550d940030795a2c004e04b090063608001b186daec801e0356e800860721cc001c2dca44005a3e9e5000086c6160000616c0dc0024082f5c900008c803c01f2d4004e1336b800242e2c700004081d827000798800e0a96f40006096ac000100b5e600014111cf80040098afa3000018800c08017f30009608002081acc014a08064db002978801608000f10800119038b7503000803481000a7480320800685035d08804e080205f021b7480180827be3000f048060080014b080047f016cc50048080215b001574801208112910004d88022082584000808222d30002cc8066081e1f3000158800a0804e0b00462c804208091270003c080320a79cc00760850683000090809c0805e2b003ca8820408005f30e9250802008001e70093b0806c,
  0x800c83037da0807a08018df0f4f24811a2c51a800c4080551b019c50802a0d2654015c080b0ed0031d4820a082820b0000f083e69afd2c001608003cb004308802c0b0b0000d8064cd0002203fce4002c79e9f40022034a10009808025f70bbc40809a162b34000602a600001a02d1540066432700001608000df057c848030cdb60c00020802ab9084e5080820292bc00140808d9b006a64803608028d50009688006080489700164c802e02d69000080806ebd001c608016081d6bf00030c80a806d83c00b01f358c021a0800bf5001c50803c0800577c11f28806c0802527001e008140080012530f980846802677000160648fc003c0be1f4007a368f9800240801d7d007c3080227fc4c4001a080634f00a648802a19738c0066080a24700e818803c0800257045dc0800608244150009348034410f64003c080364d00a794802a,
  0x1b45f0007e08003fb0182ac802c0e776c016c0804f910033e4846826f0ac0044081ca47001954808808010bb02d774801202a22802e416c670005808001df08003df0297c1000808020ab0079308048080013700fe6080120842c5f00014c80240804d0f006e24800409ce34900000c80380800b9b064b74800a08342350000a8800e08005cf03d68480100800649185b7480ea45f648003808072d7002188804074f05800501d91c8009081e1f800247581a00010080013300d380809008001b1044220802a656a6c002672f44001680edfb0041a08009eb143ecc8318080025900dcb480340802e190007d4804488fa2c008a0346280064080457f000540802008451db000280800c084ae0d000248800a0818e2100009c80c6080fe9b000348803eb9b2c400a60800d03002100802a270ccc001e08006fd2229f08018139ec000360800c6100a3bc80182b6974002a08007db0d55108018,
  0x8386590000a8801a0390ec00060801bd9098fa8801604e414001a9aa258002a0b9834006606abc800840840cbb0001f0802e03f5340012022350003e080082900d4e4803647b678012c78c650014a0803275001024808808013af04ac04806c080136d00aa04803e0d9aa8007c191ca000e00802719075320839009c40001ce03616c006a08005290045308048080127315450080540800377690b8880080802f4d011b28803c785db00010158cd0000e023bc40028082027f00009c803c080096b3373448048a939d4001808009351766c480d21f21f8000e086aba1000044801609b8e000140800eb90012f88004080e76b005df0802a08031c302b9bc806e080570b0008c080522c48c4009c080524b00974480ae08d84cf00001880121ebe8c0008107b3400360800c0b00ac48802e0800f670136d4805a0804b3b006eb8800cb47bc000a8,
  0x84711c0054080123717ae6481460803b7b00142081ae8bcc2c00423aa340000c01f848001a08011270ed8bc80900803db50004cc80880909655000024802c0802b33004a5c801e1a49d0003c0805029023d08800a12570c000c08069e30008c480240804b0b01ad248036081e583001968800e08001610a31d4802e4d9ca00018080009702f970802c367f5800ca080ecc900014480800800b931b9334812449830c00da0b4e180028028428006c08000250d3860804a1c511c02b82e91a400a80aae6c003c08028bd001a3c80040840a7b0000548020080705100782c80be5c33d0000608001eb0800287008bed001408001b7045fec8016080031d006990803e06634c01300217740042080035528d01080261cd0b40028080a3a500375c80bc0806e9500187480ee033a20029a7bce1c028808003d703f98481140822d1b000c0c807e08007cf00a5488042080001f0ea114804e,
  0x887bbf000138801e0612b400aa0805123005588801e08034bb0005a4806a0829f2f0001988026080a2070059d4800614260000060814033002fec8018080181d185bcc8010191d0c002c0800b1100253c80160800167684de08014550ac8001e12b54c000a233b38000e0800f1700392c802808d86400c63a6e3003b607a81c007608067bd018c1880200806697002138801e91d08c00b408004a9004174803002eb1c00120281500078513d0000100801529226620800808002bd88c4508034080253101e948803c2693d000c63c97140132080003b166e008032080078b55036c80340806ff101953c8036b688a80024c04680000e08098c3007874808a0802fab000670817a08d22bd00001480ea05b5e803120801a0300e3e4801608003730049f8803c01fd40001e080dded00222c801208000ef08005bf018f6100a20e238c0134080275f00517c812ca0c1d40004,
  0x800c5b035a1880aa178334003001c3c4001ca479b40008515c14001608002b3045ab08050080176301ccf0802808001fd053ac0803e08066950023ec80246e81bc0006067c900018117a4000ac05da98002a08017bf011d54800c7e198c000e08000e9080048b040d61001008320570000c080540802287078498800c080001f080013930fc010080080e07b0001008246c411d4043608093ef00cac8800c0801efd1594b0800e01d7ec004c0801a23175a34804e080654b014520801408014d50198288036051eec004e080080501b6708070301cb0004e0f515401f208010c10032d081380800f530010e080200666a0000a0812761000174801a1ff26800ae08000c101b1c48024080019913317480060a48ca70000088004025320003808032f303ae70811e18c57c05b80301d4000801b964004c024b64000e08000d335fc80807e0801f67000f1c80220801181000e408024,
  0x100e9c000603a548006c05fca00018062df000440802f5100d318807638c40c002a080dd0f003b8880189308e800240795900030295c5000720a849e900000c801408111e500019c81960802f0900aa58836008119230012a8806608000a7015a148068c68a940042080091d03a7688058025b78007408032a701b160804699df5c00061d2ff8004e05fc7c014069ffa4002a0800d3d2e21e8804eae6a0400100800065037644801e407a600050265f4000160801b6b000a8c800e080682d00024880424b2abc00f0081136b0000dc8078672dfc00466199c8002c0801591211b40801c080007108004fd071bc9001a0802a6507f144807e4062c8068a080705700020c800a86b8f0000e39fe0c002808018b3082a7c8048159f9c00c6081dd59000df880240fe820005a080025f08004cd0095ad0060c508bc00f048eafc005a,
  0x8003fb007ecc804e0800be1004590812280d31c03d60805a0d018d8083d204fee40006080047f0b2b308060080835d007cb08066c31f4400246735e400060f0d500018075cc000d40800b1104edb8804815b1b8002a04309c0036026c48002402c180001c0808f230002e8801235ac3c003608005b36fe4488008080050b07dae880161c3854001408078590056248030038e0c00124677b000900800cbb00673080049f5ef80038023ae8000a04c9ec005a08000a70b0790804a0809401008ecc841411244400303171bc002a7ee90002040801597143c38823ab9c52400c008767290000dc807854c5a4000a080002b080030525f80100020805761002b7c801c02f01c0036c916c80006152dcc0054113bec0018080024103569480603bae04003c061adc00060806a37000e108012077f1c0024,
  0x805a290003f8804001db9800500c3b78000c0803a6d00c8008016080446f00bbec801a080553d00086080646de9d8000e0808d010002d4801208095570011088054264eb00088080151f1b486080080801f1b0b3ff0802e030b04003008009f50118d4804e489e28005407d0d000080837e250002c0800a080615b0008dc801429a66400be02d91808c008005510066288006112d9c002448be4c0058112f8c000808e13fb000014801c08198f50001ec800e0825caf00016080101c0e000020145dc000640d978800261b662c000a74044800680802b8d0089388010080033b03d5a88066080ffa700029480080805cbd003c4c805208019810062e8804e20364c001808000652b710c801a08009050e0d28800a0d60a4001e099e239000018800c0800a7b008340800c080082303bc888024080109d00306080060800f6b00b49c8006080043f09cf18801408481130000a0800a,
  0xe517c001a080025900712080300802e85034ac0800608005b304129c8030081a9f900014c801c080051700cc9c800e08001a300ad0080582d4710002a238d640086082ebe300007080f401efd8000808145430014c8803627751400100800d7900e0c480b430daf400022bd5000052080008b01fe0c800806d1ec0046080da7d006b40802625dcbc01982ff9bc00dc026c7c029408006bb04853480500801cc900338c807e184628024408002ab080060d00ef4101d602e724006a1babc00030070ce0003e6f9e74000a09aa100062080074b00be6c80060ee100003608002870eef24800aa3f08000600800c6d586440804a6ea9a400469f3ea000420804f19012a748006080327b074310806c05da380020081123f000de8801e08005ad01d63c80a8080c0b5007ed4802a8e370804180add78017c080016133c31080e808016c3005be08374,
  0x82af4d00005881f808007eb06000880e20801f85001704800e0800a81001d488040be7d48001e08012310013bc804e6b00d00068209d80001c08015d7001098802408011270ea900801e0daf9400b40365ac00720802cef00094880ec190ee003b208016250020ac802645e630001201ad7400221ba0c800920800cf1009484802a086270019801f22001ae021bc4001eb750e8000c0800ac116cf50808a08035dd001644801e080006b099660800e090483700001c8018079c7c00a00805b0f0009cc821e0803f3b01e758802808a570700007880320815c8f00026c80166b2b4800b60803d2101d2fc802e0842b650000f08066097c845000024806009e8ec012c1f79f400501f81e400183aee740016080139f0d191080241f37b8002654fa94000a08008698f37a8814c0db0b0041e080027701209c80e008013430024d48046080c311006df880ba,
  0x16cba801fac68f440126080004708001392eb359005a0801ea1087224805e08001b78fede880aa0800b570b2ea4803028927c011a08144770017e08052081b34300053480060800a8b004dd0801208085fd0147b4800c064adc00140802fed01502c8004084cce7000054803c08215050002c48072080283d0d9d888156080089f9da3dc8012080187d001b4880a208084410007bc805008008410792d48022071010003008001fd0093f080b00803805020930806a0571a4008aa99668003008007ed04855884860468e4001a1115680024a3cfa000280800095174210802608030b90007dc800608c5a800120804bb30036a4801637099800320809bb70058dc822208001cf3ed140800c14b0e800a208018ad001844808808000b5a3389c812e06b8e8015622ecac002808000df0a4a54803608018c7004d10800e0e0d140046053ec8000c080d3fd001e3080ae93b70c0020080e6f3000b54819e,
  0x32a0c00127288c800ae0e5bcc00082249b4001c306b6400480801471170d9c805a5c98e00006080266f03c4bc80ba08199cf0002a0802c0b6128000408011d1091740803c0815e9f0003d88062040f24002a0b1cd000581df10000620800aab05519c80ac527844027e0800595004048807c8ccaf000780801a35204c008060080007108003c7020ac1000e0812fb30000f480b2080022d13d94081b00808e630016e080f00809c2b000180805a0801a6b00d974806e08023330008308024083657b000068806408003b3026ee080320801b470050cc802a08001df174b488084080a6df0002e080300800599028b4080180805a6700e690803a36f324001a53a1b800283b79d8001a08046270014ec807814d11c004208040910050f08030080357700e11082ac0387b8001013c2d8000c08052ff004b00805092a5e000041962a80014080198100fc508072080114505d43c81ea,
  0x58e4c0076ae06f0000e3537640010080c2ff00477c800c5e76040020082a0110001dc800402e10400240801c2b00084c803608001a300a680805a084a50700018c803cad80ec007a44a8e000660855b4700034c80d00c8ba4004e08000e901a4d883b008115f10001a88214023b5002fc080c3e90092788024065e700024080771b008458808e080059f04fd4c8074356084002e12859800060fb5a4000e0801a89003c408040087ca110000c08038080157f05f9308018cc24e00004080247f00d4b880200ce9f800040800665279a5080d8032520009e0803d19014d7c80fa100001dd2ca508080080011902323080d008120830006f080ec036bf8002210df64009608011a101930882ae08009d9001ec4844a080051118ca58800a0d20fc00261f6918001208000df01348c801e0257c80028205938001e6b2b24000e080021d4919f08082,
  0x67cbd8020608004630328ac82280800b150049dc80ac13622403f20800373010580802401e4d800120801edd001564802e0f36480104d2cef0003c01c5c80022080091d08b74c80500803983003f4c800608006a39d1918801c7499700024045e2800180801dc5040f98801e095e3f900000c801e080069d0f4320803008256c10003c0805a0800de701ca34802a080021d152da880423b64fc00680914bbd00002c80060800fbb054ba8804c0807f4b0002408014090ba80058080011929ff588060024cd801b801c82803180801d7d0020a880700800683002298801a472f3c000a08001c125572080c00a46a000b408004c10365888044080e7001da080144d001c3c81982d64b4007208066e30179c88004080d7d1002e20807a049624007c0850d170001ec800608010bb0047b8800c080092b006c30800c080017fb3ed888006b83ecc0054063f6c00120800c730c04208032,
  0xa28ebc019e08000ad08000e90c705100500bf530002a082482700060480180d040c009610000250cc8c0805e08042dd00573c807a08685d5000050817a0f9dac02ac03a574017208003d101b360806e080111500d484802a080931f000310800a029d840054080856d0072fc809c0c315c001e4cc800000626a3cc0036390ca8001808008bd033258808c0866c0002e18fce400ec0800ce300170c803a0811bd5001a58801e082f9e700006c800c10101c000801c99c00240369a401800b2f64016eb9281000fa080040700ca8c803817c014028c8b992c018e0800ae725a648801e0820a1100008c806c23f0fc00100805c6f0122c480da08055510317308024083e7170004288022290424002408131a100059480363dd6d0000c080348b0013c8800622770c003208001d302c948809a08001251c83b480087c91cc00340808159008d6c8102,
  0x800c0b0725e4804e03e8a00028642f30000808004bd09458080900800aed0023e0802e08082d500141c8002058700004e08012cd014ecc800408001b101da6c80140565dc001c2e6a9400208d9034001e300b8000160815be10020c480140bc9ad5000004801808002ef0abfbc8004080038f01224c80665eae080008080002f080010138f84900de4293ec003cca1f54001814a9f4000612582800be121a7c000e510a300010634350000e0800125080016f08a56d003408972010000b480720804dfb000a98813a6612a4000c080119b007b5c80b2440e68001a0813bd1002a7c80ea11fe3000fa08000c108001c11b156d00f60830efb00057080380820a89000140814808063ef002e5081b00800329993090804a026b8400be0800241029ac0802c1263e80016080048103807c809008019b100e16c8036080ac9d0032108002080fa2500238c800c0840f1900041c80280800d790043a480fc,
  0x75f3d801be06a81c000c0806c0500be3c803a02cc70003806b6000006bce1fc008e080008b0390188012080ebb7005514809808009d90ae4f4800c082344d00011c80040201e400782f1abc00aa08016db1ddf2080240829cc30002c88100080022d9a012881100800b9300e2e884f808001f7033728807219c0ac000c08003cb1db9c480dc08011a1073dac80540352740008080030501a69c801c0808ab300b9dc8078080122b02565c800805f1dc001608000fb080016f015f1900120a14f1300000c80aa080c1ff0006808034d84de800120801f0105214c812c08000a70800107031fd5002c02864c002e08016930d12c880140801aad03f6408024062c48007e0802e250010548034388a94001e080075515f2b880c60802627020274806c27051c00200812815000154801e080095f0422488094107130008408000b501876883ea08000ef129f5484800800107107394801a0837469000140801e080230900323c8084,
  0x5a990003808001cd065840806a35a1140006080033b017160800c08138c7000b888042080399b01efcc800c08021c7001af48030057b04003e0886300058080475d0374a080b608007f76c091c80120973c6f0000108186103244000c0807a9f0002bc8064080653f00b5a4805c102844010608004cd04eae0806c1ebf580282a7ba1c00360801e130237788002080291104b6f480580e448c0014540f1403240938540204075b5400060800455003da0804c23bd8800080804b49028e68800c3ba560001c080007f080017f022ea900184e45480044085e7ad000050801e05c51c003a03e400000c080096b006c488026081634000a0428b80006084aa5f00033c801e938340001e194e4400b0080622700878c84300802f090098f4815208004c112a160809408008ef00a608804808003fd08005bf00aed9005408000bf03a74080600a0c80000c0803a6d025f688078,
  0xc1b864004a09e09b9000010800c96c5c8003a080232f08568c801e0801247004c08803e084f559000034807e324d30008224f57c01da080010d080018d02fad905000800de5003808801808000d310ac0881bc08614ad0001108024030b08002a188ef4001e0800b23003458809a02676c002408094c30001a4808a08122ad0000d8801a0bd29e5000004802208012fd0010b08032d8edec002412326c00240804c7300dbc4803a79d83800021054b4002806741c0012080016f08002cf072d510068058d20006a080009d090abc802a13fe48001808011fb0111a881140814e5d0023a080020800f1703e93c83540806fe900061c81c20800c5f00a010837808019ed001b408010059ee00024080817f0001f8801e0800c61317b2c80240800755552774806608017330198d8803e40538c00227e27d8003e7c24dc0028080024b065b44800c08000490da97c8006080006d022ab88042159e040012,
  0x8004b1c278c4800e08014bd001730805808002a1033000802a0a66740036068340006e08006b9505c0480e20804e9500162081220816a5900074c82d60800dab232670800a031d94008a08415c70001088054080279d012120803808001f30800295009411005203d2fc004ed6671000420820c3f00105c8008080006508000a744e96d001c08001a32c61548036be4868001a08bdf4d00001480120356e000fc080d261002648801c04941000d8080bb910009c080c20802c3504792481740800d7900a94c848a0801981007140818e2f7de40036acca08001012bad800140af870005404f7a800041ad840003c08002b301be58806e4ea8c4005202a0a8000e08040bd0013cc8028080101f00507c803c080364f00651c80260800e57001738806408001751720b080740a4d68004201abfc00220803b59005a6080d2080534b004adc807a02b9a80028035ef8003c094d40004e,
  0x29e1f40048b24c7c003c0800b7b09d644803e100002b7ddf88804c08000ad08000d3b49d81003c0dccf80008080754d00daf880b804dbf800120b0cac00320804ea1008c0080123f6dc400f608025130041b080240800a8500d4f8800408301fd0000608024056a1800180801c1308b698812608004695d7e6c80980802abb00139c831608005db0304808018a77390002c8cfe7800661278340034231b7c0002080088392cec080ea651fa4003c08036370013e481780800c0700420c8050080124700a8ec812a08017e90058b0802a0f6a7400120803dcf000468802623549c00281083e400123534a8000208021b506c14c80520800d3d0029d0804880f82001b20800c77002144805a338d980024091d8b3000040804ca65f1802425fa724020a65f9f001d40808a85000248800c086cb570000508016080116f00153c803236ff4000280800d690012908012,
  0x13f5fc003c08006fd003b7c805409a4c4023ad3d28000fc5b5a98001e0800aed0aded480303769a4003804c97c006009d1e40006080af2700b950808402a728003441de4001209c1e000422080169700457480180857cc50002ec803a16b648000608028750142a4802c081f2290013b480dc0801d210053f4804408001190440d4800a0809b1d005820802601ed6c00240800287588044800a0800f4307a808801e09d83d500000c801e08000590800233204241001a080123100b5cc800c03ca4c010c0806ae7005d0c81944d07dc01801d8964001608003fb1f38a880260803c97000aac808208003df6148c8805618416c002283977800b001dff80090080ade700141880181402b80246950284004e08000c508003590130f102c8080023b00b4608030081b67d001080805634f76c0004028b0c009601d460007a080052900477480400a461c0048,
  0x8075eb0002dc8072076170002001973000fa0801ca3003cb4803e08103c30004c081d808584230000308074080357d0089a8801834eed8002e07cbb4014002fb840040080078b33369c8116080fb1b00067082e61dcb8c007801b4d40006685e48000208084250043348058256494002c021a7c009c080024108008830072c5007c05b29c004208001c11115e8801e182964001201db0800140957a0006402a888000ebcaddc001205d0e8007208168c5000b8480460800fd3004368803208007b5002c1480b40e83e40058080399100132c800208253db0001a8834e08008270eeb4c80961f3ba000ea2886bc013c0572c400180a7609700000c800860eb9c001c0211ec0030080980b0054b48036080c34900033080321c2574015c060af400f0090165d00001481560c9268001608047e10004148036080103f007d70801e,
  0x8012b9004ec8804e08027530006dc80de081a7f5001010800a0811173001bcc803c080456100069c802408000d3022d94802c08000b3073844810208beb07000080809408003b335d108800e487a5c001c0807019004854800277cb00000ad0ae2c0008042c8c00788a074c028c04b75c000808000e308003d704fba50052862f20016e08069c100fe4c8054138654006e0802be701fc4080220800b57113a8480380a4dd4000a08011d702ee18801401a8f00004081174f000408800208002a1a5c2ec8058466524005402b254042608003a901e0608234354408002c246820002a0646dc00122da868002e080021d027d8c80f20800443003b38804608002cf00594c800e08456c5000100801e678ecc00a81bdcdc002e0801ea10046f88002808964003c0800745004b64802806bf94006c08030df03a31480840bdaec0050084579d0000dc80660800b6f0097008016,
  0x8011810015fc80663f063000183b1a80005009066f100002080460805e750056ac80200cc7f400667c4d280064b9aa80001a16099c000a08011e700b08880de2144f4008a0f6588022a08109401ea1c5b40000c081e17b0001c882fc0806e29013030800608069650012048046080085f1e60d8802c080016708003710180410034080152b05c7d8805021eaf8008402fb30006a08037f100b30480740809b51002204811449271c00642c0e5c001e027fd800140801b4100c3a0801cb4b148002a08000c5080025f01296d004a08048e500110080a008001e708001f700e34100328bd36c004004101c001e080004f08000610c82e10024027be800a808005fb0076c881e82347b8014808065f300064883200800949101078800a50b524007a08966b50000a0806608004254fab9480c60bcae8000a080037703951c80547ef47400a87fe3fc001e08090c1000e40805c,
  0x81002d004ff0802e08002931ecaec8008615a84002a08000f1083c50806c176318001203997c0058080002f08003a9123b35023ac833d001280800a8512b96082882d9310002e0800c5b3fb9948032080017f01ea308006080041b02353480646fed6c004e077220008c08025e1043cb881b00e2348009c10135000222bae5c003c0835b9f00015c808603d6e8002a9c3c04000a0800251188d00800c080189b24c97880020805125003bcc8018080080f0121fc80280801f49006954800c08001eb1a9604806208000df017f1880a6a6ed1400120800fa31219c8806608190930001d480240928ec00d208005ab3935a081b20803ec900791c8418080042d005bd480bc08002ab10b45480660801d0900d34880340801241056460806008026ef000d2080de288fcc01d626cb28000c082ac190002208042080020b3d057c800a76d1a800260800ddb0b7f8c800a08005e76fe77880020855fb500017c8034,
  0x81b7af0000f0800808005c900fb8080220510e400205d13dc00240a0a3c000408005cf003eac804204e1380018080102b005238800e08206f900094480224129f8004e08165050021fc80120802077000978800e3209440034080d2650023f480ba0349e0003c64c878011a080611b00672c80aa08000a70166608016080d01500054c806201f9d0007e080040f691c9c80220979b0006c0800025080029313783900020800a390015ac801c6118a4005c0c1bbc009403d464069e070d80007c088a9d1000108802c0800985309dd080060800ec30013b4802a0801c19010e50805a01fb1c001208472a3000148813c880c80003060846000e609f85c00c4080009582850480fc08012c1002b5c8008080f95f0003148004271df4006c086e36f00003c80181276bc00080202fc000a0251d00014080dfb7000ae881540a74c000120800aa90a19dc8026,
  0x80013d00c694801e0df41800100801d8702644880188c50380092345eec00601e9b1400905777ec005e08111e50005e8802c08047e1019040803a08ad54500003c800e09259c3000010801808001b1038a808066080618b005adc8018060bfc04de026c280216085090f00015c800e08076f1000f8080460803c01000bc48060080127d008f6480305a291c00086c5264006603f99800480800125096718801c1f1b5000060802cff0b952c801408003cb328db4800c08591c000a082a5db0000f080361e1cbc00264cf7d8003407083000080801763080ea080243bcf08004812716800780801085015658816008009e31330c88020080bc8f000778800a08029ed003a2c803c0800a612ea49c8042080e3290016088054080540d002460802c5636a801806a401801562255fc05c808000ad021ccc802c764eb4000c03eabc00164667d00030,
  0x80abd300984c805a0805855008a188032080046308008dd00397d000c080184300bc84800c083517100034c8028028df400a82a36cc0170b5337c00ae0df7d8026456d490007c0809145005fb880a2080017f04c7ac800208002e3006dd0801208001070d5bec803a08128a5000288807a0844c1b00010480dc080090719646480540808ed3000bc4800608005b30e84b8802c0800647006520802841aab00014080b9d10029788018026d38008803c6d801c208001eb00942c83ba87957000182904c0008c0a62f7f00000880242dbce0003c0800a138485b8801e1275bc01540800313b7176481380802cb30026ac80182f562c00320802b8d00070080180812761001330800a082c671000894806803d474000c5ba12c00060818c9b0009888048080011b0259488030080004f0800869043b99000a02a51c00080809ca30001dc800c08c564004e0802beb0a2e00800c0803b2101cb88802818f67800da,
  0x1394f40042080033d0820f8801e08022e50fab84800202b95800d00806f83000468809808001f706d948800405a63000444f40c8001003a0380048080388f018a388032080041b03cdfc800c08038dd0005a487600808ba900021c80129272e800380d8d2800121c525400160808851002388807e08000b3021ad48002081d36b000188800c08000d3080044301c181001006ebe0000c59872800200869e710000888040080263b032ad8802408095e3001d408030038160001e08ac99100009c801e0a0d28001208580bd00021c802607995800100808d7100aea8808a080062f0034d48044080055d004de4815411fa6c045008059e900135c804208032ed00b8b08014080011b1343188036265b94002808056750095ac8140085c12900020c83160559e0007404d3c8002a0ca94f1000004802e0800641017a78801e03ff240024081ac69001f748008080280702afdc803c080ffa90016248010,
  0x1283a0010acea98c007c08030a300054c80aa16b8c0002206c60c00180889303000054804205dfd8005c08024b5019eb081020955b8b00002c81ea08016070182e88014080004f02d590800408049e500592881140801b2f000ae080023db0bc00160801d410cb490802002ce1000607ec7f000300800c5b025af081aa262f54001c02b11c037802fdb4032a080002f08004e10e3d010062083607f00037480180806b9f000ee4802e08010690f1830800e02bae4005228d8b000501b60d0002402f378000c3e2270002802ad2000c008021f1084ea0811c08078d9000818802a1e4a24003a0800059080019128bba10050109a80002e087fe5b00014481ac837cbc043608000f1011760802c3a911800e215b81400120801ab9003120800208052bb029a048012a63d380048cb1e48007c4912b0010a9a0e5c00e47601b40004,
  0x507e0019e08008ad13ba6c8022087d8c70000608042165a7400ba2d2028003009bef800ec0801f510007708064148d88001e051834007808010f301a13c803eb010800174117ae802d0037d7800520822cff000174804494ba34001008102bf000cfc801802253c002442bd0c00060802a550013f88024080003d62c46080360801aab027fb480363b5188003808090430069b8804002f3880048186f7801a60809cd9000efc815008006557030ac806002640401fe0ba8e0006c066a28000a11822400481c5744001408015912cfd2c803a0810a750044888008080008308000c103e69900524c69bc002a0806fa3007ec0803c1aaf48002407bc00000808001750ee9f0801006183000e40805b0f000288804e080023b02d47483600e08a4001e109770001206ec04002608001a5062200803608000b508000bf1a662d00fa,
  0xcb70e40056080abf1002288803a08083d5002a54800c201cb400080474f40016080ca0005008023f9037280801c0818271001c0880cc084fe6d0000308008073d2000e8080e4b5001710800808004450a49c080b2080026502a21cc7ac26a3c4001c1e8304000e0cfd70003c4c4f680006080019100cf1c803c02df8c0036080061703af88804c080013d080047f013831002c080155f038f988004080df37002bb080140b637190000088004a8966000300800241053340801e1de8cc000c0806b2300330c801a0240e800428c839c005e08033ad0673988096083653f0007a480aa080007f0b2d0880720dc27c0028c0b15400840ea414002407220400fc080004912720c824c0800a61001be482b2080059500e1008026100028d00644c802a0841adf00046080360801d09001aec806008626870001048072080f7f100283080d808004c70033e0808a7d146c00a20802485002ff88054,
  0x800c6d2416a8817a080029500ae4c8058036294006674e6680030080124100b238801458193000340abf18002c01b890005e9b208c00fe056bb800f608008e14bf524829a0428a8003ab1fb94008a08016150013b0805a0800233061134800c0803059006bc480420801c2d029820800265575c000c080037100499c801c8209ec001449cb7c000408278e10004a4801e39f660002c1ef9e8002e081a60500042c8014080075104e25c800a0932cf50000308006341a0c004804f23c012802d04c002802c85c006011fc0402ea5bb2600658423630000820942000341d5338004a03bef4000a0c57f0005a4e4a7c001401d32c001008000fb5961e48014080b62f0002a4801c77360400200c00837000004803c0800f47001fc480ba08f408000a57e784005c0312bc0034,
  0x2667f000480800565afbcc081040804efb0060b88160080011503358883180803259002b0880300800eb121c498806001bf78000e05c8e4006608010390052408006080010f180a4c801c1caf7c000c08001c900837c8014080413f002b0c80180c4b340030ba571c001608008e900b7008122981004003a1d6b380008080e33b000208801c182a00003c11a9a8003c33177000140800a63844a98832e0800d03006fe480aa0f6178002e080152501d3f48086211750002aad0314017a104a08044a0805623025bac8004055eb4002407e324002a08030bf000ab08008080004308001b1062d41001603e19c00840800b6500141c800608002ef01fe00800ed1b87400100800c7700bd248084080138b0d4ff480125768b8002c080fd55000ac0809a0800a9f1521e4801a6750c80058082fd1d000588805c030c10008806afe00062080cc1900092c82ca,
  0x800959004f14803c021b94000641646000967b1c8c006208003fb0206b081b00852d001a2080af2700015c811608160f7000460810c080026508a9d8823008021f1006c68807e061ce4006c0c778c00c4119574000c02b7dc001208c5b0006008053230006f080061fcaac00302c01fc0006a61178004297aacc00e4080091d011fac800e38ca10002408002a10085b880d80948c800420801bd90046dc800c02ff8c001e0802acd0030e0801c15a6f80068080241900a5b882d40800e9b3871508212386f24000c113a640016081963700028880080800517121b2880b401a950001e04b2e400de0800ae70033c8802a082ec1f0005e480120800313019de080100801a2d003780804a240484003c302d64004e080d891004f888034086ff7d000150800c0873bcb000048803608012c10301a480062d8d600012019f5c00f6,
  0x80009d0403b0802c957b98000a16ac94001e03c948000e08009fd004b9480120800107011468805a1b220401e4080690b004adc80bc15ba74011a080042511db2080d605dd8c0032a90d500070080703300a7d082781c42c002400800e6b02974080ca08003f56607ec803cd6d72400180864cc00063aced800140803b71058070803a08012b3031824805a055a88000226e094003c347bb400780970d1900001480164f1670001a080afa300019c8016082399b00087080081946200040126d2000200806c550005e080d0080033b07d1c081ca04e304029234a688019a08488ad00023c80dc080052f00d2e4802c27334400dc33894c00140800059044824833008a08af00002c8070378c3c0008279f1c003407b9e4000e2df830003a0987b4001404f28c0042062f500034b70a980012,
  0x8004cf8c7f5480900840f990000e4802c036a1c000c0800139080015d03f9ad000a0800059080022303f5a10024080014b01baf8800e0804bd9000f34806c080883d0115cc803c080b8270013cc81ae0855c1900009080123c59c400a4080076d7cf4b480a80800649016064850808003c7034f448176082736b0001d8804202c90c0036080008911ab18807202c084000408032f900080480060801511004b908084155bf8003e312ddc0042051878000a1653e40020024c3400403cdc5c008a0ae300004408000ad08000b517b359005e6f98c4002608681bb000170801008002a5007e30800e0800f0700bc5481420800b030027f0804e0800fa100ba24809e080894d0007588070081d12f000138816e22a81402a00827f2b0000b4823a0800a390037c8809808001f708005bf013889002e080d94f002b1480b60881fd700005080120821ce500007c8004100003b58aeec803208003590133a08016086a0430000248032080013300bd50806c0801499019d788124,
  0x80105100b298802a09d20c00120800907005af080860887ab100002c810208030370614c080581b4d100260080068500301080d2080038f0071e4805208005ab3f32e88026084e6310000c480dc04d57400c80f0044019608002a51d0028806c02103000060c14ac000236b5a0005e0801e4f0158dc80361176a800067366a4001408108c100010c8024080089b004f9c80d20800fa100c8c8803008003590056388054c837b0010008006b90124b080540800e8f0019988048080079f011fb8800815eae80042080ff9d0003a4800c4831f4001e08668c5000050803408000a75161c88230080134906161880103b22a80246080081501b594839c0800eb7005cac8218080064172167c800a1cf980001408001df018998802808032b7000bb8800819940800220802dc7010ddc8074080028dd592fc80180800329004c0c80160fa59000120800607011e748002080020b00d838801e082e4cb00068c8064,
  0x12134000043deee800020805ae5000f2c800a08001851499a08012099c0c00140800833002ccc803c081f1a70000c4801e08615650001608094080cabb000168808634073c00240800ffb002abc80e8034a0400da1923a00034080052fbe73b8802a022f5c0018113094003608466930000d880140806a37000b20804e08000b3c59414805e08001bb08002dd020c5900d80d969800200cc238003c15cbe001a203ee2c00f225577804c008016bd08836881620819e1d0002348002081097f001d30800408b4593000048807a080f9a30002e4803c0f1324002a147e38001212d7fc000c02eb8c003a080002b0800043356269007208003fb013d7c8038080009501c4e4805208001a5149700805a0ce1b4002a01eee800bc089881b0000808012098b3f3000014800445ca5c006209052f3000010800cd69b980010030a98001401b850024601b76c00ee,
  0x284f0007628230c00260802849001b5880ac080175d005ee0808007d32000b20812acd00015c8036080047f00d5f080260800829003b74801c080e6b700048c8066cb070000363d9944021c0801f991700f48050ca66ac0094074244009c138ad4002003fafc0036072610001ebdfd240018023bac0004080008b0800295066e65005c9a6894065a08013811eedd080a8019d8000220800a4900b544803e0800a7f20b640801808055c90003d0808208091f90045548002036448004608016d30df8cc8054080be25000234802c48109c00fc160c4c001e080189d17b858804001f8780086080015108e9fc800a083371f0000a880427a8494000e0417e800180802e3f00063880ac6972000012080a387000c248002080001d08b6b88010080048b093558800c082d689000060804208005bf6a488c8098170ee401fe5f64500550086e0ed0000f08008,
  0x805171001628801806296800184bbd28008436bef0001002931000444a49b801d8d806a800140819961000410800a0800137076d7c802a08048a104084880600802e9305086880740502a0009a082c3cf00006c816a080187d0e9b8880ea08064f9000854802e3289f80168080028708003ad01cdb902f6742a2c00104cbfcc001208008291cc548805009389290000388060161068000c210430002208000b51ef9b4804a0847755000178805e0801b8301b204804253080800b008038330074c882a617d524000c22f9cc000484ba540020080055101d6b4801e055cd000780380e0004608063e9000b7c805405d93c00180800821128ab4801e0800e1d183b40802408017e102eea88008080006d02ac0882fa21b04402bc560c4c00361684500014986068000a0801a7b000c9c80422332b00038bbe86000160805fc501b09c8002,
  0x8037d502e8648094080ea5f00044482be029aa8006e080062310316c80060800bcf0091a0807608072cd0165b4801e08002e70d7dd8808402b4d00078080094301a40084260801b650430ec800c080280d004d34803808016ed0028b48094082521d00009c8006099170b000018802c0809c4d00862080480d93f000183e64a0004690608400c8080107b55a6bc8018081ba0f00013c8042080017f02647080180399200042034cf40036080048185c7b0823a08490e70002fc80f608018d7061eb080c408001990137b8801808173b10000d880080806fbb003298801049d4180018637698007801e948003e022064006a080006508000890248890126059604009e6d607001920827fc00e4088754d00001c82ec080095f003804800e0f4d90002208003b308f9f480064cf380001a080059315412c8166080952100138080540881ec300010880a206fda400ea0800223093fc0806e5ea71c0006,
  0x380084002e08117910002e880026cc49c00281dd8dc001e0800755025788801431ea7000040802cb7002178806c0801a7d02be908026080185500cd3c800407d8a4005608004b10e989080840800c2f60d4d880a801e3e8000c0806c5b0005e0802a09e4c40010084dc2700003c80d40454640174080033501150c812c08080e7005e0481f208000b509fbe080ba0802c17001d14837012cc24002a4287180096425bbc001e0800095768270800c080a7ed000eb8801e0552b40002080098f007708803a37839c0024026e1400728f10a8006e20b43c0120973934007c53b17c032ad2b9700026187184004808006650035b4803c085ba4010c0801fb502154c80bc081507f000c44801208026590c8c38803408004a9161700800c0e71380026062174006c0800a8509283480be0800a81430098802008339110007a880460243240068,
  0x1c4d400a60803bd1000708807208552f500008480061b0a08007a080013703353c80700809f61000d8c805a08008690640808312026a8400c602d030000202524c004e0800bc3001510800c080b5870068388096080118d0015f4802208000c72cbbd8802c08001750c67d0802804b30002d00800515005e20803808075a7001ed08060cad2d0009a080a0f10002c4804e02916000260801b9d05c8b48078080009d08001df0831450036ae924800540801e3d0e1b30801e080205f049d5c800c01b1840046080696b0004b080860639a4001c17d264003e08005db209570806008006fd001f908018081736f00098080be08001e703df44804208012b900258080680828b000ee1e5ed4006e08002a546ab4880100949abb00001880c8146bd8020e8fd29400ec76f69c039a08000c502352080d80cafb0009605bc14006836a214000a03c8a000444baca8002a,
  0x3d6a80046082b475000294801208051f702329880060803c1f00b5d480aa0a0e080030083c4bb000058802808006f75b771880149dd270000a08a2f55000024800c11b0a4005008012b9005f44833c389d04003a072fd80030080042d3e3ec880a20801c33005c1c804e0800133080013d02fbf901380331f8007a0800bcf24ff1480062c7e9800d20800eef33617c80400806e7b00165c80b004e65c00780804c4b01f03c802e0800f0701eeb8802401ae50015803d30000b20811651000c8480b665a730001e0806fcb00133c80240800f0b00ef7480660221e0002e08007f7020b8c80240800223ce42dc8108080694f0028d480a20801273000e888104b631e0022e09406402620800fad0582c0806e080060d004124801008001f701b4ec802408023290049d4800e03df60001201bc94006c08089ff0003d4802a14755000280801f0d05ff4080140801229001fd8800a025b6c0020,
  0x8062ff00ff80801c0814b4b000348803c080014b080063d012cf1003001a5b000142d350800360808ac7000e8c81020c4d38000408001850095d08024080090501f42880a80801d5d03da88801e08029ed02328c80364bd1d000a208486470003b481b60599a00206480094009a08005ab007aa0806c02134800f029b9c8032003edb8002a0808b13000c04801208003e5035350801645e79c00061133e8002008002e703d26880103a55b80002080028718f0c4800a08000fb08001f7017e81006c080addb002dd8806e33cb2c00d808000a306a9f480121b5f38001c080001708001150c684100441f4158002409cbdf700001080465e1afc031a02dd90002808001cd080050300eee10002180001d0dec74803c08026270138bc821408090fd006ffc8006027690000e08221590000ac8058080909d000f3c801e0800871064848802c6f175000ea08042d3000cf4822008005d132c4b480f8095aec005a,
  0x21fe6000060800377024dfc803c059cb40018024ab4002819040400f206156800a60801edd0ca134800e08003fd003eb0808a0800ae700b49481f601ddf000ae08001d308006f10087e5001e08ab85d0000488180363f180080080279b0035988018080b37d0019a8801e0830c830001648004081444001808017090467f4800c020a54002c080398b0165ac803c886e94002e081716d000cf0800e57a17400420800a610447b0805e0b01cc02545836f4044a08004eb1dd8f88150080009701cc48802a080085d0501f4801e02aff8003c08000df08000e922b5f1001c1b9198000c080263f02f1c080a803da7000320f508400c00a66e4002a08001cf08002c500951900160800ce30126fc807e080671300069080485a9c00003c080224b001698800c3f0c30002608025d90012ec800a054f90001275c27c001214ab28007a957964002803456c0002,
  0x211700028035040003c0803e8706265880480af1b8002a080b1b300015c80600800071027edc80180803631021edc807a080da050006808036080a033000b24806a06ef40000657a74c0002080135d002410800a0800b9304c8fc801e080021d011fa0801a080f8c90010dc8070080275300182481040804177001e8c80a00808a5b0008ac8194080004908000670fab1d00180eb1fc002e08001c9794f1080c60800f2542b70c80660800251038fe8801207233c00420800c7315bc7080680800053080007f4c2b0101785c8e30027808016971514e0800401b2b8000e0802719005af480282b1e74008c13f814001818889c001609c1de5000018806c01eae0001e47376c000c08011390dcee4803601ce60000e0800581344e9c8016080018d080044500a3f9002408012c10013b080260801835188764803408001cf008d5480140800419051a54809a1281000078080b2fd000270801872756003ae21249c00f2,
  0x80e0b9001454817a0882661000050819eb2ad8c00f4082c39500009c802001f07c00049aaa5400060806ceb003408801e0800edb00369c806e08000670303e081c00800239045de0801a33ade40004080069d0294e4803608003e50641588024083490003808004eb0b9740803002d5e0002e080399100b88c804208013c3011a0080860b828c007013851c0014080fc790001f480dc0ecacc01402ff7c40082080160f0d8f9080c20803a6700216481e404d004004a080022304b3d08150456a3001424c8984007208003a99ef89880561a7b9c00040291fc002c05c54c003608023ef0017908088141e4001e20809cf10001f4808a08021970215d8800a081c94f0000fc804a092140003408042550011b880140800f0b0b28d080d6086519d0000248072078660008a08003f109f63c811c080457d00537482b809af03500001480f0021b9c00fc01f94c007e,
  0x80024101118480f0194b8c001808052ab00b79c8086082db8d0000b880100801ab1047c5880065353a401c20eeea8002c01994000600359800004080fbc50003d8800e0b379400700809881000b0481440803a15023fc480080800d3f007a9c801208132f100014080840816df3000298804e1206ec00300800a9f09e27c82762fa05001a808009e300c7808006080d65500018c80200802ba909013c8022a02450006c081aa070003d880dec5c3ac01fa08000b3080042502a009001e1eb89c000a086a019000078802c26ec40012008004490087808006080103d00110c802a0800f4f03b420806401a748005a6d932c006e080d5c7000758805e080017f62bc7480ba080904f0046c8801e082d6a30004748156184fb00008d6e52000de08006cd00747480b208024d7058980802c08006b908f6a88036080d65d00036480100244bc0018080e893001c74803c46f77c00e069d9240348,
  0x800aa9c0db28801c03c3c00036080248500125480d202007000244a72e8005a100006d4eb6dc8020080bbcf000284801001d67c004882a49c007a034870007e0603ac009c08006c50023ec8028cbd21c0074cfad140028080404304cc5c80b405670c0002080015d00f74880f60800065080010d934fad00f02875dc00b40800a3d02140c82220816343000c7082d008018f5004af0829a68764400582a51b40018156bc40008080044903929c804012e07c00360801f97006f00801e5d96cc00669ca60800025b2c7c002a080266f03cb2080100800139054d808062080733d0032fc80460800dfd695e50803c28000035697d8801808000290b65388066080694900543c800808106390002d4806c08072cb000a64801208039010008f0801608000a3025ddc803c030084040a08000c108000fb0693b9014e0809527002bbc80720f0a38000c080485b000360801a0805e450139fc8064,
  0x800ae701159480967df34800540cda30000608002dd00f1048016c8956800da08001e7046fdc850e08014a1002ad8800808000ad0e471880060842f7d00005c803c080f547000a2480040804409002e44802a021ac800180841f110004f8803c08098e30052b08048135ba00018070290003608000e319e15c803208303dd000160802408005092d1ad88102080100304c8d4804e080016f01119880b407ed1000182848a0005801da300038122240001e13ff1c000c0a823c000a06e7a80066b95404002008001c1d780dc80961a7ee0004008031ff00066080960835f0500024c809208135530032b080780800ae501316081c6c612e406260802cff00144880242464c0003408026f500aa2880440da65000180800139027620800657d504000c2bd32400520e59c8000ca83e400012080009776f2fc818e08004fd00938080545429380030,
  0x8011a12f1000805c061238005417aee0016205a13401ae0800ae7560280803c0801115001de8806808013ff002f9880100801777001b488020081d70b0013d8804803cc9800520802681007a4c8062034ea0000c08158c5002258802808029e901dc88802408002d7cd32f0802008001c1080037100c0510088080040f685da0841a08094670006fc800624b8e0000e0806ee3000c648048080213500178480040f46d4005408002592dc2f48086080adc300c398801c115800040e0801b9d0082ec8138081262b00111c800202923000340801e17102b58808c08003cb012770801208554990000bc8024054e8c001832284400101bbcc400200802f75010f5480042fe2e40054080a4b90001d4802001b01c004e080387100240880ca08069e300030c80025cd590024457af98002a136e5400141d0d4c01d2080009708001070ea67900900804483012a68800608002b3010cd4800e0859f6b0001a0807e,
  0x85a4fd0000c8802a0ab6d40010c59bd4002c0805e270046c4802a081c93d000ce88058cebe48002454bca0001a0834c450000a4800408018a70aeaa4800e08001bb01acf8801c08012af0c9630805008b38c7000050800a11aabc000e01a480016608020e3088c4485060e7e68009c0800409456bb080640813bb30003d8803829c048000c054620001207770400460800557006bd0802a0dab140030080011b08001850116ad004e08021e5002d608050d15b80004808006a3003e30801c080340f00da588072408b9400600769a4004a126e8000f6080215f00866c8052080006d080009713dc11008c0258c800fa0802abb01494c808c0800c6d00f49c8430030204005649c040002204cf4400240800b9b05007c806804592c006a083c2e1000090803e05e72c00de19cc2800a089f89800d408042b5002bf0804c08001cd216ee880300800d1f0018a8803c,
  0x6630c001a0800d01002a088004c5e0b0003203dc9c003a0801d21003ca8800225570c00420807e55016f3080222814e400081c7644004e10aa400028033090004a0801d410331f480b40e074c048401d40c001408002c563e67480480802f6f0080cc81fc080007108000e38fb86d008464476c00a8085ff2f00003c8192671ac000c605535c009eafb058000c080032b44a7a0803a0800df3004a34801e0800883001d70803c08018f5010638800e89ba44001008001f708003a100a2cd001e1e93c0002c080049d0060c8800c080149f01133080220d5cfc003e0cd2d0001c06b118002a532e9c003208000b3070120801608000e901115480800800833008b4c810c08002954752b48158084fff3000074848a08001d300ffa8803008304790003d8800808042c50016a8803a080134901992c8002039df0003608038530009bc817813d01c0030080068350a1ec803e,
  0x484b58000a146bbc0066080009701a208803008004250124f88096062cdc015e0808cdd0007d080b208098c9000bac8020bbf63400666f9c20002e080013947ea348068080475100049480ee08018d115c7c8817c0832acb0000a0819c0804e2b001878802408006a3005220800e25f9840006053a3800f40800133017eb08008052d0000d2176bdc001801b4e400c4396f0c002a0546300110070eb000600313d000042cff28001a08009a300f85c803608003fb0cc0e8806a080e76b0016bc841416365c0032080359b0004788006a6aaf4002a0801d5d00717880160805633034014802601f910007e080221b02834c80040766bc00b008028030009bc802208002691e1218802a21c5f4003608009350057d8800e0a3ff4001e08037c9000fb08046108b04006c080154903b57480b610570001000802149021300812e081604f0003d4816c,
  0x3a6890005c080092ba3f628800a0f615c0032083ec00114135d580324080674500029080300800e09007ff080100804d3301b8d080ec05a6f800220805dc701aa0c801e08006c500b688800e0800fa73eee94804e0800a75017d408112082b3cd000054801a01cc280372d2cb2c001608070cf01672880180800377009bb88042080ba0d002394801207fb00003808005e740c990802e080175d00399c807860aecc0012084058f00006080060800647010dac801e10b2e800320801639001124803616c59800700802077012378800608542f500030c80720800a63035358806e0807f330018bc80b2080048b0037f882360800425007244817e081735f0000f080500801ecb092810801201e97c001008006550029c48018080290301a79c80020800b8d00bab88048028c780184080001da1f5e0826a13f4f4000208194bd001bf8810c0800e7d005130801a0800abd001a74801e0801051005d80800a0802c690225fc801a,
  0x8084230002dc802008033d303f7dc80d0489804006e08008bf00245880a0080310301fcc8806ecbb1a400660802fdd001540804e0802eeb003004820821e8ec00180804429011a0c802041e4b4001204ac80004208010c90254bc800c393064000a08004cd004bf080180a1fa0000e01fb8c004208004a331cd00801c08091d90015d8806e080064d02c62c806614ab60005e114ffc000c0800d4f00dc14808c080122300661c80040817e8b00057c808c082053900094480a6753d9805c0080a4ff00212880ac0800871236df08026082bbc700029c8012080199901f180803423c3e8000c0800e9507a100808a0804ab102a5c481ec0804fa500207c81d40a5b34000808012290f18c48012081ca7d000b78802a141d24000c0801f4b005d7c80160800d01010560807408017d504ca18800a0800277008cdc8020476164000c08169a500061c80300921ec004e0801ad701789080662a7f84000a,
  0xcde8580036032724002c08007130025b4803408000e3080011b18cedd001e080ee81001b30804404e92800360d7a5c002e0804a2300228080d40801b23036e98803a28ccd4005a0cdcb0000601f47c0068081e6d900129480ac08023d500120c808c1e9c2c01920a82c00058080026b36baf0805408002570dc6088006052cec000e9aa5c0003c080201b000bd881aa08576b500024480342c2c1403c0080b791003d44806e0801ba716ecb0801c0800115080046903d429004408000a7080015b12e59100e81800017180060804a0a55e400040800493005f34801a021e900004026bf8005a080a5610031d4806e0811c1d001dc88042a3b14c00826e88f000e003e09000220802d3b001104801208010e703013880200c3ce800760800107c0f9cc804e13fd40002a82134c008097e764008e059d3002b40741c802560801e9512fbc4803c08005ab12bc048030,
  0x3fac500014087e7a9000028801c11bf50001801c380006ecc28cc01a27207e0005402a9a8003c0801d7b0078c08068080298304ddb08034080050b011c88806e080008306002c83b895967c007408045f70179b481500baed401c2080204702eab081620809b1700232c80100800e7d0098dc804a08002412d9818802e0803bd7007ee480084e5834002ac04bb800040806f3d0005d080a470e2d800120800bcb001a2c801832d20c000a0519c00018080ba29001cb0805a01995c002ca1d4f4002a08059b3001ff0807e2a35b40004080892700026480301234a4002406a2cc00600ecb2c009619a9e8003c0816147000720802608045d9003a7c80820802db50037b081b605add402c4080076d0c34bc832a1e4188005c080652f00505080661ed9c40048080142f0714c4801e0302a8007e0ed094000c0252640076,
  0x31d4c001e6c5d600038080468d0097f0802a0800ab50071d4805a0a1e28034808047e10004d880163cef04008484c3540012080435701ad00802a4995b4003601c8c0002a0801421016404801208005cb00346880680845c0b000068800a0800acfc96a7480c008029bf00b3f4803c080004f0800097045145001808002f5016f74801a080067f03c9b88010089cef9000078809e080274d000cf480820992b800320807e9b000874805e08124cf0004988014282fe000ac0802f4d040e18806c08003d700759081b00818c170025b080620bf4d4009408004450e298c80800801e250ccc8c801815c83c035a070a8000b4080ce5100291880ca0804643039c0c8014235f94003401cc44003c2c31e400c6080064d004e9080380249800064086d10b0001f880b40ea750003ec9ee240064080006dbc7bf4800c1695fc005008181f1000a9c809c0805e2d009adc805408004c109c10480b2,
  0x809e6f0049d4802a08063ef001ae8807408020690067d080884da1e00006494f94003208042e3004c9080186762800004080005304d268800e0955bb500001c800c080055701f12c80060939693000028800a0808d710015548002080c3d10061a0800a0290dc00120806ee9000708800e080b03f005e6c80180811d110014cc802a2c0e480048d89ff800d808008ad01e45882442eed800014080ce7d0014a880185d3508019802573800c00800a61002e4883ccd1942001da080028d055c84800c9f3ecc00221dabd0004e1e36e4003c0821d910001448006051570004212eb44005a080074f94b378800803f238000a19545c0020080a4d5000f44801cc65cc400080f7c4c00a030d89c0036080434f000de08018080003505f3d0806608002dd07e234809675b3b8007a0827b1100007481f21dd76000520806d5d00d82480b42800003d1382c803c,
  0xd226b0002e08000ef01de8c801a0803805024a6080600800e6b03bba0801c0800b571d1fd8801a080181300262c80041454ac000606d0200006086db6500012c80fe14a608003a1a997c00380804b85000c0481aa1454e001020352f40088083b3c500005485a20f3f98001e080204d055ba48034d9c3a4007e0b07a8003c085655b0000308072b50ac400980800e57006a0c80460882da50000308042558ad4000e1cef700072080008908004c106ada5005acf9e08004608003374375bc8042d9996800185bf4e80084747ed0002a1f5d14005a394de800120938dc000e0c64180004da13c00018042330002a0261fc006c08375310001bc80140cc26c001608b1407000030802c080352d046198802404e770022008045410006f087865ef89c003008002770333b48002080090502b240804008060bb010140802a,
  0x800e8f0015a480040801a89002f048038080031d006a7c80180dc7b4008a3356f0001e03a66c0064080205100077480a209187800c6080026900ae3c80de08008db068d00803608002dd99f1a4802a02a6c0006c0d057801220806e7700f86c823a54b110055c08008bd181fc880e00f1948001e115114001008004cd05dcb48002080221b00f5f8802a036fac0006080042d5fd36880c00805b67000778802e080016fb37d4480146396f400240261a4002e2d31b0003c08009d9020e68800e021b0c000a080017b00b718802610429c000a208f38007e08000b501bd74800608000e905dcc08006039abc00981aa8540552d3426002f83cb3d000380808911000280800a080027700fd5c802a148e480030080004f0800053032209004e152d0c000c0802f4500477c800808089630111ec8084029af4003408002414e7e0c807e080bcab0011b8802c,
  0x80160918139c80100800eb10791c480740907dc500002c80060ac3a0001608011630de18c8012080a11b0004b080481839c000600801c3300d800807e0815d93001bb48012080083f2b67a080800837f8d0000a080d20802a6509d59480904389a4035a0828fe7000358839604f22c00283753fc00480809b77000bdc80440829f11000064804008000950467ac803008007c906c204808a08011833dc7a080306b0880005a082a0b90001448056080019914396080360805aa3000ac4806408058ff00dcd4800ebe55b0003a080c181002b5c800c08061cd003e0480121c30e0001e0841a130005648008029e24000a08004ffa28ac08054605f5800b0081bf29000328821408012291ddb70801e080020b00998481ee054688048608015f713dec480700813753001314801a080d0bd0008488070080254300d0f8800c0800d8500de608044082fd17000428802e0805e21023acc8042502ae8003008003f10528d880060800e6b057da48020,
  0x8018ad0024a8822a08055ed016c3480064188c800340800011116e80804a1567e40010080f2ef0031748018168c84000e01fa800028080052f06e01080020800d8b53a55c801c046f5c001e06a6980006080044f00789c80ce04673000340803f7d00d5788296080123708b38480400800649069ccc81b808001d3080024b014ced000a0867a8000c08000470800089051361009e08762170000bc807009d8b4005008003290133e4800c2fed8c001c080201d00128480083956cc002a08010af00a19080040376f8006c080503500039080a202856c002c08163f70002a4801e75d2e80084080108500d930809a0802f2704f89c8092080349d0018388216080914f0024ec80460c34e0020c01d9d8000415fc000212082640700070c80e4080a3870057bc800c0977a4004693fff0000c08000ad08002ef027c790006080146b12bb14805a06fd38006c060840006e3793cc0018,
  0x81a1230002a0801a1ad254003a08031b1004248801e064bb4002c01ba240084080023903777480220817761000198800216d53c001c080a91b003204801e0800151204060802408000c10800529034c9900302dcd680096080032b01277480260800737411680805208539090000e4803e042ce00130080215f001200807433bd98001e03d1d4001ca9628400147b7b5c002a0802d65011df88082080220f0a175480e0081dd0500016c808809b8bc01342c510c02aa08012b300532881c8239e98000c044910003808138c7003380806408000830201d8807a0696f40016425bc800320800a970a5eb48066082655b000b48802808570230000a880c606d98c003c08d34d500006c80620800bc37cb91082a605cc3c00520bd060002612cf2c002221783000560802fc300c37480340800b5d3aa9948020080009d031e8c801e0470c0013e0801645000adc83be,
  0x53edf4049a0801607027d60800a0802fcf000e34805c200a8c002831c404004201d880000c08169cf001578802408adb6300006080ae3d36bc006650d348005408003d7161e50802a0814ddd0000b4800e034420009604dfb4000608005ad0037288030035cd8019c729930001e0803085007cec80260801727006e08800c080503f003110801c080075143a7a8802c080006b08001cf032ea10046080003b0abe04803e08001f301d4f8815a080a49b000bf480d43993ac01b422a09401e67ad1c801ac86915000060baa64002430df1c00120800db7042368804608000d3543eac802a080001f08001611f126900540965d0015e0b37dc00fa101040002a08a718300003c800c09b6c5300000c8008108934000c080035f02350c803a08004a300e71880320800ec3004eac801e08003d70fbe7880ac0808ba300c9c0803e29bb1c012a182490048808000c104d1a08160,
  0x81a2bd0001c480e8080002f08000650b886d428a08017a5006ba8804008027d100dd88800608003df0192e4801208038350064f880360808bfd0080f480960801edd148f808002080ff8b00022480042bd6ac000c0800b7b011f1c800e1276c0003c584d88005a080babf0001c4803a0832155000060810e882fcc0080080007f02d2bc808e080019904c5a880060558b4006008754f30000e4800e080068501fd808090570d6004f849f81001da436abc0042131db8004c080378d0005a0803e162b5400480b2d6c000a0800067080071303a381003c08034af051648800e3ec8340016080025105a3c080e41c35a8000208d804d00001480301b5eb4003c0306ac002e0803901003b40803605340c001810000b318a8cc803c0803b710004d4805608500390002008028080094322c830803808009ad001e40806a1bf33c0048083a62100044480482c74740042207588006608002410702e48354,
  0x8e744400100800dd500929480200a4efc0090097444039608023c9000700800c023d08000612d6940016a97970003826a8c0006408022e5000b28802a0800089132e64800268d920007002bbc000241173a8004e08340c000e0802c0f0309408076080022d53cdfc801e0800779028488808a13ef6c00200c72a4003a0b7c300024080061700dba8824e08415cf0001648310080470f003e7c81e208e32800d0033be801f80800293038148801a080083f00c6bc801002b71c008a085e56b00015080143278a80028080051717b638803e080538f00a43c80040a7b1400200829825000cbc802a08000ada3c10080489cc670002408004810763188054080baa100038080c401dbc8004a10f45c003008146990000bc803a08002e300da70801e080040903a23c80909ac3d40026086be15000038827c01d7b001920e83640210,
  0x5b0ec40030021604003c080d2a700761c804608006ad008af0801e05af24000208029210bad7080901167d0001008003051e9ed0800e080716900030480280801933001a6480482f0ae4002008f6d85000044802a0801ac9016400801c08002836cac0880420800599012144803c02a8ac0014615cf40046b2c908005c03d7200084037268008207692c006c0800cb300b34c8152080011b033868819c080375d0299a08008080413b0028108010080009d0415b080b0080002b08000491072f101bc01e3f801800a5d28034c0800a970042008050b62de0001008207a9000240801808000ad10cd1080066e8be400202ce8040066315dd8002e0802ac5004a94801e08001331319a080240803e65002fe8802c085ff0300004080160805d67000bf4805c040dd4001e08fa1e1000020803408004490197e8804424f410002878af200386081cd2d00007c80061000011080006b2dc14901ce,
  0x83907c0032033ce0000c0813e9b000c58800a080d081002f94805015efb4001608043cf0003a88006049914000e0800209080023b01ea41001606fe7c004e030bb800120801307022d1c8086080508303a8c88090082d3ef0002d88618080653900290881e608000e3181dcc80462213a0001aaa792c0076084b6a30003008032080cf6d000214800a0802027006a9880920804219000e14802e026b380012100c8c009008007790099e4801e08002511fa50880328bb07400169a3458001e080611b0002648060080118d0a2f6c80300800dab6f003c80060801bd7006e7080f608010bb21465c805a0802573035f70802c080035b080062b007299006a08043a5001eb4803204ef20002a2daf0c004e080be6f009290802808018a701a5e0801404d3780064080048b01e8708066082b90700009c80140800277006a84800c08001330247f48064086da9500015c87b20ac98f100000881780800d8b48c1c88030020688001a,
  0x19b1000a0072870000e080189b0045d4804e08057050005c8802808002d700f7f88080080082300ef9880840801105001b8080700f9120000602de9400c008001a38882f4800c082634d000894801a0805fe3001678800a040cd40014043f34007e4c553000fa0800b99010764801808180130004d4802404218c00540801b4100303c827201d0a8012a917a8400061a5e18009608f4d8d00002480902a0eac0116080438d02c740800c0800e21020cf884482ead7800500e1ff80010080ac090002288006051234000e09b96d9000010809c08004c10094e88004080026b0dc8f0801a080794b00dfac808e08019b50049e08002080448f0201a4800608001c9152cf0808208019ab019bcc808c08043f90031c48004415e6c000e080013308001611d2611003408035dd02ce98801408002a5022c408078081e859000230802808001d3028c8082128af23c00dc080037708003fb004d95002609e6343000008800a,
  0x801d3f143c9c803c0dcdcc004c1232f4001a083672b0001b88030036248007224ee940136081500b00352880bc080009735147080541c26e801f2082918b00032c824c0801bd7183c4c80040803b4502604c806c024a5c01a00805fb3000a048004080891100d794814004c8bc003005d49400540856f4b00005c80640a2ea8100000c80142d991c00280808dcb0002ac805a0802275004e78803608000df0672cc8038080add5000b0c802808020ff0078fc80122b7e08004e080276b07ee64803c0800287045d4480480f213c011a02f8e000c62849c40008149524001801d054000439999c007402e36c0024080164f016a6c80840801afb0660d4817862d0b40200087e96d00006481bc08000950b2b8c804e3bc4b00264900fc80010080004f28e0d8801e080d7210025bc806608085f90068a080960801a6b000f6c800c087631500006c8006082e37f0004b08080,
  0x80009508000e5426ded01c8080187f04e98480ec080857b00061c80a60affc8015e0804f6301ffcc804608005db2f2ce081ec080061105f2c8817a14f514002a080044f00390084340a374eb000008801e0803f3d002bc4805a030a780010080073725dcb8802c08003b3023cb0800401ada8002a0801df902256c8014096543f00002c8012a52e58007008002cf796de8801408031b1000680804e0553940058080160f003ad4800217a130004e08002ab00ae748028180dbc000838e36c0022340ef000300801aab01455080b61c6b1c0142080033500f120806c08000a7a2319881a404398000de080878f00033c8482080122b071b408006080abc5007bbc804c0800a2113a4fc8018080021d049cd480ae20bd10002a08007d3154cbc803240fcb800280800527005e38800e4a52d40004080002908001c908f69500026243a0004808009d9025250804c080050b003ca880323b782c0052200df000da,
  0x8006d9021b7080ba0805a1100108c8014d400ec03302fecb4002208094130008d0806e3904c40006077ac800881a182800449cf9100016c60084006805906c01e606957800ee0806c3500063c801805dc9c001e50d000000c3fce58009252312c0012cb51e0002a080060d009b8c8012a45a68006a6b8c2c0096080e3510001f88090080ada1000318808c7044700070200000572ea30802c0800c25003e1880123e3e54001208000bf01301080280800e9b0100e0804a2b259c000a0802753000a08829a080018d01046483d26d6f20006e286a8400240800827b644e4803ca1c14400060807fb501439880661f4554001008001eb00849c802408008a5022764800e05dab800220d773c004408011270d5f3480220de8b8001a080073700cbfc803008015c50052b4806a023850000e18178c007c,
  0x8000fb050e20804212e4cc00b6527750006608271510009bc807c2ee3b401be24ec9000d6080008902c07c82be0324d801922219ac010e020e080074080059500472080045bada80014724090001e02b0e4004208874210000708018367a00000601e56c00be0806fbb000a68802a0811eff000ce48066084d6770001f8809e47d2a40064c48eac0026080276b0014088018020368002806c798003008b5d8005c3f7c70000672b6fc00480802fe701994c801808007ed17ef848072080016712a54084480209d0022a08000c1080024b0bfa1d016e0805e27002e00802e9863f400140828bfd00006480460801b05000a50803e08020290008e480300801de1000e9c8130050b44000604be8800d2262e9c00120801f8500d1a0801a0825f3d00016c802203cf4800240a5360001a0906dc007208011ef009728801c,
  0x801357002ed480381a489c00220809851000900800275cf640018082eb430002b48006aaaa40001802761000d6080007f143f4c807801b1bc002041497c000608002ab7e93e880660645ac0024022154004008182b7000a448006080061f01ad18801a0803419062f9c804208065110023f0800408689d70001c880b40310e001ee03186405460eee88009008001330894e88046065f1c0002081d93f0001e880940800e594256a08006019a94001a080323504336080ea0814651002d7c80460805d5b013200800e43ee5c004608004430e7258801e5f6184002a259cf8000608003e5091c44800e08002a506fca0801e081bda30000bc802408021a105305c80700800be92c3fdc802a31db680018080024b01e8b88024082e8cb0002108024080080f0291a880320800ed50012ac800a0ce13000180813381003a8080060800347080059500d14d00ae0802c930086b8801e0821d4b000084801e,
  0xbfee000180816f2d0012f0816253394c00120800b65005a78800802595802bc080010f0800233067b01035c721558002a0801f850218a4801208000e3080011b01b11100060954b0b00002c802802688c003008013371da0548008080031d665b848028080026905571c800e0803d1b0307888286080083f25a6ac81400807baf0001cc801e080049d038bd0803c358b5800300803b4500e5488034410370003208002770800281007c250072087ed55000148800a10e084001e0806db70005e8801208050830334d4801e0c51d8001404aa50006052e0b000f008174bb0000b08066082a1400040800a49041cc4806008c7ca300003c8048988b3c00845ae2d400060f61f801f80805ea5000fa8800613a75406de082abbf00066080380800455033970805e01de14002c08023c5000a94800a080048b008448801a08102f5000394801831b754001c080062fd78854805a0800043044d1880680807d3f003388803a,
  0x686a001b00809aeb000d80824e08250550003c4814a4c88900364080058f619428806208003f53adcec802802d14400060b03280072080055d02501480920507a0007c01d6580038080756b0006f8804c08001610265208002080014b08001b7091acd001c080007f3202bc800201f76000060385e400060a5a29f000008804008000e5011a18802408000470800119158ac1003c1ddd0800e0123128003c08001cf080047f00f491000404e288014c0805c770011f080b2560cf40150080064100321c80f001e9fc0606080007121a200800e04cd0c0018341f3c00400802ea3000804800201ef100076080f4550001148008501f04001604a9b800020eba9c0024c3a2bc002a17ae78000a081159d00048c8042080b40d0065d08002180000508001018c1d3d004e5a1d500054080295d001508801e14606c02da0f34980038b16ff800b8249378000c,
  0x8036b9008808816e100004763869480260993201000020805a080b98d00031c80120800713018538801cc7c9b000203c27b0005a080102b199204801208001d331f41880600802ba900b048800a0809b9500839480061426980036085540f00011481221d0db804326e698400820810f0700054081400217c0002408010c103d73880043eedd0002c0db2a800287e1b7800263723dc007c0800c77526614804e962ec8000c14a8d001ac04dc480028080729b000d08802027afb800180709e80072080103d026a04800c07546c002e,
]

theorem S0 : RSFrame.seg 52065484000000 52065484997896 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414010114514104501115515540115555514514544555555115555545555515115545115555555155554545155155145555545555515555555555555555145555555555555555555555155555555555555555555155555555555555555555555555555545555555555515155555555545555545555555555555555554555555555555555545555555555554555555555555155555555555555555555155555155555555555555555555155555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555155555555555555555555555555555545155555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555554555555545555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065483991808 0x0 D0 7578 = true := by decide +kernel

theorem F : RSFrame.finOK 52065484000000 52065485000000 52065484997896 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414010114514104501115515540115555514514544555555115555545555515115545115555555155554545155155145555545555515555555555555555145555555555555555555555155555555555555555555155555555555555555555555555555545555555555515155555555545555545555555555555555554555555555555555545555555555554555555555555155555555555555555555155555155555555555555555555155555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555155555555555555555555555555555545155555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555554555555545555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065484 * 1000000 ≤ n → n < 52065485 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065484000000 52065483991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065484 <= b) (hhi : b < 52065485) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065484 52065485 RSData.cov b hb hlo hhi
