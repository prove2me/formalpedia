-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065234
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:26.973531+00:00
-- url     : https://prove2.me/submissions/66b2a5d7-5520-4998-8b3a-f2d1827ab08d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065234. Every even n in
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
  0x4be3580068080f2770012c8808a08001d302a1e480be0f5e68016808006a300433880380a6977f00000880240800e3b005630805e0384540092081b72d000290804065c1f00020160990009ab423ac00120800f07004938801a0ee0b4000407cf8c006e0800a97009be0804e080149f000d0c8004080aa95000954808c080039724a91c80fa08015413015f0851808031c702c0c081ae0a3b6c700000c80020800757158ce0800c118588012a080006b08000fb4dbdf5004e03a8a8002408002650436b080b408019ed05e81880244ab6e0001408063c5009b78800a29ba94002c08085090131ec8018080c51b0033d48024250144004608010c91f61b88006080321d0063248078081a6930016bc8018afe054006208000890396888006471f04006642ab800064080040920eba88014080008b2cb190800c0809241000fe88028080800f0001f8802621fb9c001208004fd04bb38803611af74162a,
  0x80510700228080d2028164001488abac004e1a24f8000a080049d01d0c4800808092e700a96c8046438a38000e0803653001634800c08025f704076c800673cb9800be072aec0120082d5a70006b4801a080004f2e2898809408106310005d0809e2cd454048008700e500019c821c081042100013481ce09a000007e03b81c000401e8f400540802eb100123c80241cf53c00060805e9f005a0080260800f2900ec24800a080bfad00282080500807e6b004f00804c080cdd9000918802c080013700e930803c0838cd70000b8800a06ceac001412986c00400800fd9005844803c031ecc000cd1439c00243b595c00305a5a6c00f206d2400120029c80058c028368000c080033b008f708018080009d08002f902f16100120806d2b0196748014080080f005cfc8006080011b04d438804008e4e8002008003f14796a88072705be4005e080a12f00037880a8,
  0x81410d000f2880820369fc012e9fda78039650693c000a03c1680026080c2110010648006105f70003c0800373134eb8804c08028d908c6408080028240005e5d70d40024081d6b70014c4803831981c01de080148d000d5081a00a093000040802a830748088038097288004207d29c000a08005170045c0805a08273a900006c8102823938003e0800ffb0194548036080052702b0a08042082fc93000094804c0229d40020070d5c00160821ac70000a8808008133810003c8803a0802db5038d2480ea3000f0003c082218f00010880420800551017afc802608046c7007d3880183052e801cc028a4005a00b2e000002081052f000464801eb05e40002e08bcb5500003c808c080147100364c80400821b390005ac8024080052f003e1c8008080020b014df4801608009351aede881e02ce278000e946d0c0042080281b054038802a0350a4000a,
  0x8055c9008a608018080283f05bf5080c81c85200016080013d05d1748180089655d000024829408032b300ab3c822e08249850003908026080044f01aa04803c089b1e300006480460823fbf0005a0800e080017b085bac800a0800371004050805008003d7006370802e7c806c0014a8f6c4003c0801d3f0014b4803008099e50084dc8004081883b00015c803e145670003617606c00783a5dc401aa04fcc0005a624824015a080103d4df50880025b9b34013602ba58024e08242e900031c80ca080079d00a0088018080fb470002e8802408001d36f36c08042080010d01c854803203342800301272680048080240502fb4882b008000952b7418801e0ce6c40024037a7c00060800f9504f128803c08001bb8b3800805032fd20001606885c00240812f170006248056199b40016cbd2d78000c04b870003008000531b129080380840229000580805421d4380048,
  0x8217b70011a08056034a3c00422d7eb0001c8413f800140807c69007a508034093a185000018807e08057a100030c805008118b500233c80460800fa720c4c080127dd9cc003202ce78002224d9740038861124015408050fb010c8c8138080011b04194c809e609ef0005208001b708003ad017dcd00c2080a0bd003dd8822c080001708009ad09f33103480802e6f021de0807a03d75400162c658000381d0e70003015db70000c08007096b1b3880520801525001b0c80140800f950bce54800c99741400723be3700022029e7400140800a6100be7c801216b5c000360e938401a208012d100a3508104080032b0128f8800a0832f770004bc800c0802add002334802608ca10024c083d931000118801e81b1a401ae3f0de000140808af50010b880282072b8000208006f727f4c48016080041b003f18804a080582b00163c80420804de1004ca080280800bcb3979b08078,
  0x80028101f16080060e527c0016021558000808000f10c11d880588b9218004815fe28009008012bf25da18801208002f90150fc806008043cf0293ac8036193308002a08036050038dc803c0801ec710a604818e0800a9f018940829a0993d9b00001c803c08000950354ac822803325c00940802f57009ad4802a080031d0281b8805a2b2b7c009608000e50532c88020080085f06f03881202000005c8a29880780800f5b00d59880043ec6d0006008005810bb710800e7b76dc005407bc740004655f8c002a08016f7092670803601fb0c0018080062b253a04801e07c5180042080457d0034ec80384a49d4002e080006d1b56e8800e08026d500889c80100a035c001e0804ecd036c9080c22ac874000a3cee0800da0729a401f00f813c04640ca80ff000004806410157401820816e71000fb0807e47afbc00f6080062b0406788022133bcc0012,
  0x80006d05cb70801c08006c520a67880b0022078012c60cbe000220b7dd400360db3f0001e1ddc3c000808008e90d0afc800a080008b1a22f0801279938c000e10002dd040070804208071fb00be1c800a766e7800c204e7c4001c1670c400680838d9d00074c80fa08000e9807fd8804a08046c900fc6481600802a9706974482ac08007eb0028d4816e01ae5002c61268e4008e7ede180006037ddc00143576940036155eb80064081b66d0004208008080dcb7001270804808001670108808010080002508000a7060a2100421bce1c00080e9be4003008097870095248012109f5800180806bdb0038d880840800067206b9080c45ff5c800f84f57d8013c0851d9d0000608194232dd8019c03534000202a038000d00800be96afc2083ce0c131bb000004806a080015b046230801208013c3003114800e136d90003003e5300018,
  0x368a80000408027c5000df8801808007c97f6a88800e2d868c002e393090005c0467f800300d66580064088e0d3000030805017d6b0018c0af72f30000088132023bcc021c2b3dec01a47882b4001605af1800300802363085908801208005ab018234800e08016bd25d7c8802e0821deb0010ec80060801a510f52e08150080024b0800335008e8100aa080007f02eacc80940a860c005030af04001608006fd0f6e2880800800977412da881540844a2b000090804a08079670073ac802884bf7c00320a5e93b0000088058308838006c08002814d70c08138294ff0009008137fb002f1080240801a03001068800e080004908b09480580808d9b0004a480b6164b9000360804d9b004cb4802404ddbc01360fdf50038c09612800420804c790017b4802e080164f02ebd880ce81f31c01060945300050362e90004802c840007e0800755042d24805a,
  0x1316dc0006080043f555de0804208013372b3374808459d1a400380800ac10020d480be08057070087d8807e08001f701d97c80180d44fc0014080055173f204802a080007136d1c0803c0802c2f0020a8805806c1680014043f9002e6080033d16d76c80fc080011b04916480020801ff30dd36880100800c9d0014288018020ce8002608041330007cc80d002b7dc00320709b803ccb70a90000633950c002e340cc800e6491c74001e08030b900ea80804c08001cd1b76c88018b06a480024080016f23e470802c08051a3029ea881123055a4003eda379800c60800a81002f24803c101bcc0040080092f2c8adc80780800c8900be74802a1cae500036080004908001eb0723250086252e3800a62a261c0236472180006a1984bc009608027d100078080de021ec4033c080006516542c8020080eee100278c805a08002a51c8fe8803c091c9fb0000208030,
  0x7e200017a080247f05bfc480240812077000af4804c01e234006805edfc0034080137b05fb2c808408000e301f35c8042080e609000c78800e0803c0d000b0c801c08004630284c480500a06cc0072083177500011080820603fc00440795bc0006086aff30000888040080c03700145881dc038fc0023a081a57f0000ec805e08009eb03de90806c080340f012318802abda8b400ec08569b10000c480a6080af6d00084082ba08059450008548048080229f012614806a08006499ace78805008005a70089a8801c01e510000c08003f100bb088012080195100366c805a0829255000120803eada4e4008e08000ef113b38803e080011b0800257025055003c1e817c00880800125014514803008032d10142ec804208004a34d9160810a08001df0641a480780add04004e080154922c480808e0805bf301ce6c8200da1284003a800430023c0349580154080004303bcd080d808000df584a60800e054974004c,
  0x8003b900866480320806c77018188803c0302e0000c1ba9b8010c08001013ce4908212080017500cfa4800431e57c000808829bb00015480ca080577d00b3a080080fb9f0004e08077e9000c6480400802db3000624805a01e480004e01c58400cc0ed2dc0104080033509a39c803a08000b30157b08170080207d01333080660d99ac00060270c800420806c9b012adc82940800761ba616c806c070b1c008803105c00207a284400660814cfb000ff880a608000950b66f48048c7c73400368bb57000360352a400e0b92bbc002a08006490a96108004080016f874848808c08caf8b000070802e249174005ad1ec8000420801cc9016b84808c022984005e026718016e0800eed00a014833608000c708002510c4621001a080b7f50001b4806011ad04002e1d187000e606223c0052080cf9d002fa08032051a9400786b53940066,
  0x8b66fc000c0803701000cbc835430743c013e08053e90051b882200800c6102f2c880062b9224000e3c47600094a7971800240824a19000270803808019c7022400801c08009e3002b38806001ced8005c08006470cfc108070080030100585080ce0803ebf0085c481d80800025080038f0d3eb5000208007cd063f20801c080c1ff001e78801408002a5019dc0804e0c141670000048016080af5d000ca88030558858003c03b46000a20802f7d012da4802a080065505ea5880bc038950002a6a628c00580800949016a1c805a0801d71001ab885a208055b70002ec801e01b628007eb7f15400040800a6f007764800c08001cf09c87c802c0800623003bcc80160800cfb00e7188002080285b0076048046077ce8001e31cd34001a0848d3f000038801e4454ec003604ca500010070d1000b4100002b1bd8d8803e02626400400288b401e80762d400d00882dd100012c8030,
  0x8007c900fc088036080002b0ff50c80181b925400340801a69000fb4800e081576d000b48807c08003a108006ad006b1100061218fc001210000172098e0800201b854005e08001bb00d6e080020ed4f40004081ea450000cc80180ac7dc007222be40002a08031c3005acc80360800955004980800e08d236700001c801e022838004e08ed48d000014801c08015970072cc80180800dfd152b8c803208470dd0001c0803a080732b00d674806e05cd5000ac063ac8002a05e4c400fe039748020e08b6dad000054801218dd580042080015b067ca4800602557800cc3bf9a00194080074b00a4a8801c080003d080004907f8010030085ee53000060802a087190b00003c800e0800607010750801e05da24002408001f3a5c83c8096080215b000c80803403f858006c080b8b70003c0802a08024170473048056080011508001d30c07c10034080de77000348829408118c9000e10806608021c100363c8098080d82b001d448018,
  0x802b6f006f188168080a1290001688020080179f0360e88060080010f0260c8802a080010d0fc01c805e0800eed10a71880d8080023301b648800e8160ac005e02a9600056231944002208001675ec47080140660680054156920002a022264014e08013f90954f0835605051c001208005d523c4e080ee1c7bec00500801bf705c03c8066080a855000578801c0800da328c7a0805008001910c22c0801e0e3504000c025f6c01c01f2594003c028a040108019be400300800bb91740e480b409a2cc000e9ae500001e0b04c4000a65db700006080283f009ccc80440802a970023ec801e4e916000180810bbb00385080280adbe0003008004070159008032c9b47c001e06f220005408050ed0116f880180807c81000478807c1b6ff003d408008e90030f88088080004f08002c50fc049056a08160870001d480380801b41162b14805a08029050006e0803c,
  0x800b03005994803e083f5db000110802202c2d4006e0a03f00054166748004c01b9f0005c0801a11014ac8801608064c1001134802408006c50466ec8014080017f17d4f48040317bd400026320f800e40823dcb00061080300812497000550803a080574700dd34801e080018d080058f01ed81004a08003a10077a4818411dfb4032c0800c7700200c819808001bb080032902d44d01c008009f70046bc804203166800069ad544003608012cd009ea08072080021d02795481bc0800581080082100342d001208021e504fce080180d87b0001408137d5003938803c08004810f4570800408003a907057880200806779018128804e4b128c0016019c8000320916f4001e01e6e0006602485c00a605a768015605ec2c000e08002a12444008006b29c4c00900b9be4f00000481e6433f7802020717cc001e08004a900f2288044080033b0800425007f41003a080a1c30004ec80fc08001cd01cfa480c6,
  0x2f19000081631e0002801fb3000ea09f2640060083c33100003c80260801a510012d0802e131784060c75b2ec003e232b4000240808e01000208803021240800720802c41005b3c812a08009ef015ea08018083d6af0005d0809e69ac3c00a813d6fc00040800779241854810208000ad01cc988042080016701b9b4804a0537800012080483101d45c801c0801511001ac4803c08000bf080020901d19d0002050258008a08228e3001084800a0800e35001c8080960801bd9000c54812e0800565002f08800c0818a3f0014608526080008b08002dd031525001e168ca800620350540054082ee1d00005c800c084d0390001348030080112743aca4804219d830006a1694ac0006aefc900062a907d4001803082400481ed8c40028a683540056080013d6a603080280801d3f0056408066080755f000c3c802a4429200054a640b80018080b839001698801e,
  0x8432df00011881d8080064d01daa8804e01cdf4006c02e53c02360bfb780036025aa400220802a97002088809c023040002c04e7d8000a1506b40048080599f00033c804408020e301a3a48088092887300000c801a08002336c88b88028080155f02f7a880180800107080013304969900c203e71400120800c73003250800c08048a100143880303c4628022808504e30000988378ce7cc8004008003d10109388014cebeb000427b974c00220805b2b003f18807211ff4c002008002412208bc8040080023903296480780802a650838bc812834dfb401ec0811be1000c34803a57d758001e080007f0800167186bf50044045f2c0018080faed0031fc801c0800b114555ec802603bc800004102af8003c0804b13001200802408003012a0858800c060ea000080800f17040e50803409ba7800ea33ed240114112a4c00a40800287015f8c803608894f10000388004,
  0x86d59d000150802a02a444001208006d913f57880480847fa500004880189f4ed8002c080093500aa80804c0841711000048802408018a7004020812c0800527002b68801e1c37f400149b48cc0006456488000a19d73c002a08ad2e7000030800c4908480050505be80046bf003400aab573a8010e02adf400a83b1c04007e080855100b170801608092c5000b7c80e4080074506450c80fe0800251506380819008003370384608146088c54001e1f440800a20801a93004e34814808060bf0041c4806e08021e900bfa88106872724001e08155930010e080f00990c0007a0800a1302abec800a01b1380032ad9084006c0d0304012c0800655028d0c800a080187f016e90802a0201b4002008003d700478c81140809c5f00ca94800c08001eb3768bc806c0890ae1000064800a08015b515e3708066c0834c003e0800b9b013a1880dc08fb66300003082cc,
  0x80066504fec880660376cc002208000fb028068806231ea7c00e205acf0009c2461c8000e04a564008e45948000260801073002354802e0800ffd01c3f8800e06c10c002808023830d266c80c00805a5b00056483740800859005e64805e084bbab000288800e080678500065c823801cfd401ac080181d0071b4802a06a9f0003c0804d2f0176d8803c08001cd0899e080040803bd100a5d88008668978003a08011c3063894802001d3ec0034733ca400180802051000c3c80240583bc0042c66ab0006c0800cc70023888122c625840028080c205005e14802403c36c00386ef5b4003408006d300b03480560bb858001e08168ef0006d4800c0a2fbc02700d0b5c023409878e900001c81e6080994900059081c808005572c1dc080400800977c31bc080320cd48c001c0812f4f000204805a4f6a1000a807dfa0004408037030029d88004,
  0x8019b1176ce084b44afb98005a699d8c003608000e51d8728802a3d944c005c0802ccb0025b4802808011630286ec805cb77e2c0012042e20001c08118ed00034880363d0c8c006808000e909cecc801021addc000e080352d075050801608003050afa64802073affc00940804cf302c2a482c00d3e7c02220802027006658801608068c500519c8008139714005e17dc6000500800455004a8080066738ec0072080632f007e50806a1c3554002c080486b000d3c80a808004074888b4812c022d1400426111e8018a03197400020828c370004a081180374d000240800685292ea8803c3e49f0005a94af34004e0804f19000420800608011830101348012080033b02f0108066084a68d00009c801eb1c46800860804e3703e6b480660866095000050801604485c00ba08003770065d080ea080118d1523ac82940801cf9000a2c8014080096b001a8c8042,
  0x804813001624805e048c48003609399cf00000c82006e72840270080044907661c80e20800c9d223ed880fe081683d000694802e05d120001a0802f51001b948030825694000a1cbd6800180805c87001578803c0254d000061b816c0032259a20020e06aa94001a02e270001e08002b3012a0c800a5643c0005a080051506237c807808012b915e67c805008008bf087604812a080427d00076880b0082a0b50000e8823a0800907006f7480b40801f9d0021a481c00803775001bb48092080f72d002fd8802a0800511006af480540802e1f0009648042080005904f3a8806408000c102b2008032092105d000014801e0800c1100a820800c8c4b3800160c393c00923fec38001c080f4af004d40802a08021f5135d44802a1da108002602adb4000a0c55f800aa57ef54000a1d81700030080062f012150800c080036d080037300502900320953703000014807c05d56400ce,
  0x80026900cae082120c78ec026e0800815003660814a08000e3029ff480ae084df7d000030801208003b90550bc8012080020904d3288002080245f00272c80120800d8d017200801e0a9a74000c080490d00caf480483ace1c00300801159001744804e0800af30b21608154080026504d7d880120804e91002f4c802a08000670a0500802a08059e90039548132041b38002c176450003401b22800420806439000294803e14f588000617b0e4010e440c60016214ff5c0318080891100172481f80801471002aa480840800239067f84807c08001a303104480604ec83400aa7b4648001208b48c002273d100002408fc3b3000018800c06bb2000180801c730a76d081345081f8006c0800295098170801624e28c00480228cc0042081178b0000f0802a02cebc001e05ade0000608092ab00dcec809002eb24000284799000e20800cf101cb9c8194,
  0x80094d141b0c802808079c900174c809075bfc4002a100008b433e0080320ca3cc0012426bd8000a080115f00161480080800a7f00283c80180b680c002e08d8d63000078802069a498004c01e630001a02c2e40144444c8c004608000c1041928812643b5940008c784f4005808006f70bb02c802c08001f308002ab007a8d00244106bc007050e524014a08000a3020d7883244416c0005608070f9014ec480160801edd08bf08807a0c9e60b000004804e08012b3008788802e61002c0020080052f00c544804e08016190dbda0809c2cc5d8014e08015b506f7448020080092b004b64805202f4a80038080093509bdf8800621f1b400d0084e4c0038080ebdf004ba48006117bb000300739d001680918a1100002080be08080ad0075fc80c00800e270012e480240f2c4c0008509bcc004008284c30000cc800c080025903531c8012080e16100093080d8,
  0x3ec48400021d27f00046d2df440020611144003a082183f0006308044080047f0277b8801c080b82d0012f0802ab864c4002c086ee400d009488fb00000c8030086a42f00003c808084e5840006080cf07000aa8803008009430041f88010075c78000208001f71a0504800a051ea0001e04905c0018080012508001a5069a2d00180802351000ef481506fbab4007e0801c13000f788084080016f02a060802608062ad00bc5c8046341ef803420800fa312318c813e01df5800620803a2b0029cc803c3f749c004e08042730004d080040ac668005a47c8d400080814c75001d9c800a33a7700054cd9bd80026080277300118c80660893f6b000070805808007090c0de080500c6f40001e080033d1362dc800c080855d00a624801e0801e4d000e30806c0859fd1000068801e028bc4024a080b56900181880140938e0018a080c3490082d48332051dd80012,
  0x80036d08005fb0067810146400c6403b2080017f612e7080b602a16c0070025584001a08030d701fa9080164084ec00380801069003f148040106f8c003e312a780018080ed07000298812608009070033d48024085f83100029c8016080082920fe68800c0804451050f1080a2749c34006c0804d2f035c4c8030222e64006e08007b5354238804e08011a70041548028080314501e1d4803c080035900c6b4801a08012df0029808786080133700a0dc809aa0d040001e080004f21da1c80260528f8001e0588dc001e0800125028940807e0e96d4000608045c7000538805e768b64003608004e1277650807e01d43c001808021dd001a4c801424607c001648e010009cb28e2800840800e8752e930801e08004a900474c801201ca7000660226ec000208097b100076081ae01ca1c00fe4b6488001808004250253888594080b4bf003a7080662d1c940058,
  0x1fb900036896334000e0803373010598801608002a100df4480b408000d3233b5c804e58a65800ce0338cc0066080739f001f90800a08001eb07a88c803011a4ec003801c81c000408011470073ec800208196e1000500806408008c30602e8802a0946a4000c08181250000cc8222c21ac800023392fc02760859ce9000038823a08019cf0d1734800a080041b0c5e5080500800de504d870802e0800d872529248018be2c0c000c08001155a2a9c803642a6e0002a080005903d464802c0ae3dc000a0831fcf0004e080a8084e961000030802624a4b4014a0802f110050f0826ad6c9ac001092972400540800503008a3c800c080232f00a08c80200802bcd0b3ecc81020afd980004071cd000c216f2dc00520804cfd00214880360a956cd00000c802c0800d550023cc804008035b7074f1c8024021fb4000c083ba6d00021c80021b06a0000a08007512b065c8006,
  0x1f224004a0816a6b0000f8801008dcd2900001880560791cc000a0801c9900d5a880321cde0c00a80319b40028080044f1b6c6c800208001e708003f500ea71001832a6a00048080089b027b5080b2100024107b5c4802c0852a6f0000c48076224c2800c806dc180084080183b000dd082569e5aac018e0801bd9001a4882b608003d101c9a4828208205af0002e8800603bc04000e03a27000a683520c001403b09c0016083c4690003f0801a20e22c00240800185205bec800407a37c005608024290007a0801c08006c50324188024080017f08003050101a1005a05df6c000e176d500012447adc005408001a5009cc4804208000df080028303584100761b63e4005ad3eba0000209d51c03d2886b880046080029302c964803808162d100011c80c621de70022808ee81700002081a451eea80010023988003008adc1d000018801e080786100fa5c8006,
  0x3012c005003b17c0066086735d0000288004080017b017a0080140821301000148804e0800b1b00d0cc80420a7e2800100800de500bcb8801408006d3071450800a080229d0b7b0480180802ccf00ab24803e080050b005a508004021ca8003808005d50805e88030023e780010284508004a080aa950003c480360804291006458802a15ee640090320c9c00b4080429d02a73c80360800623016b10809c08003b9070f4880101558c80006080045505de1c803e01ca30004c580758007205cb440014335c2c007e080187100a03080241b390800360837e590000948046441b10001e08018eb000aa4801a0757c00072119abc001e0800481027520801008000df01230080f005a7e001a008002f9258be0805a08001df0094ac80ca01a4d8006602936404d4080003d24cf0c81b0ad8df400320808c990054a0800608002ef10555c800a88b9c0005a,
  0x8006ad0032888084080040927e16080440802e0d0073e8806a084386b000114818c04f86c002008008e101c67c80061e3e20001e1b10cc00aeaec8f8001c07e810003255594c001c08001f70fad4c805a08000ef2845808020080052f0152c0803c20000052cb688801c080035b537b70803e06737c000c0536cc00342cfd84001808062fb00033c80f679d5f8004210872c03fe0806fbb002338838a02dbb400460805345033ca88068035b58002a0a505c00040a9b6c0006084798d00012080920a1d66f00001480180801079005f44804c03825c003c0800b2947f964800e0c95600006080008922de54805208008230028b0801e056f4c0152086fab70000508022081d89100018c8012058b7800c60592a4000283b178002a080f8e70005a4801c0800265021a2c814c6e8cac003a049080016e339fcc05ac0801ae3000834806c,
  0x1ea898010e0800fd10047a4809001e02c017a717da8008e09bd3c004e02a540008013d6c0004608002cf007f44808a11e9e0004808032c900375080441bd01800660806a2b0044fc80460800c6d009510802c044dc800ea0ad2ac034c06fad4004e08001190190508090906d5000440800bcf001448802408093430005e0809a01e8640024080146b00609c80a424865c01fe08004ff0445a0804e06b15c000a08188270000f080120800eb1001d348002080357b002fa8800411f340012c08026dd00127881526ce8040186085bc210000f880242ee770000a03138c00240801ddb00b634803c080010d03a38c806229bf7802320836ccd0002048050080c59f00262480040802b69037fa4801808000bf08002f50bada500060a455000180800f7f013320807e080064900c7d4802008009071b86548232305dc001a008019ed09700081c803af300004,
  0x80023b361e18801408e471300001080180c0700007e08a166f0000ac802e0822d6b000f78802a0800de5002c7c80121fe0f0002ca5ec9800b421fef0006c08174890014088082052074002ac1ecc0001214a1d4001e2c3fa0000818fbf00774957da800fa0259ec000c08ec74007a1c949800665d95240024080998500035c8018080319100c3048030080c8a1006fbc80304d4644003011af8c0028080ae9b0074948048082274b00021c801e0800acf082cf8813a0800a3d0500fc8004b05c44002a08061e1025ff8800c3a488000064a4d740014080267b05084c80222b1aa800b0b5d7c80022d12fbc01d609c7ac700000880d008020b90e27e8804e04fadc02d00800551328a94814608019492035908046153f54001a5cc290003c080c6b90003e8800c08000e9011f00801c0807d7500034880140800071080009703aa21003c,
  0x80729b004930801e1ffd14002491ea4c000a0804577000ac880200801607174308804208047510036dc8010060e1c001e3f6318006c08003e5021f008486a7c22c0008030254000409f60c003e08e652b0000208078020dd000600800b990432b0819801e9800016051b1c003e08ffc802ec070800004e19694400561efb98009408003970353d080060885b4d0000e4801a0800727062e10803002dfd0004c0891903000048801808054a90009188098019fb8000608300df0006a4800c08037c90123448052094b36300003080120823075000174804837a70c004e0803b2301d3a081460800dab001304874408000ad0c788c80707b3edc003c080011500fd5c807a0803ed7002680802a080adc3000214801e0800295023750804007ee10002408014b1174138801808006d90098e88090080cfa9005b9880320802f6f00298c8046214098003e080478700061c800a,
  0x418ec0068080118d06163c800a0803ebd000930800c3ad268001e035dfc000608021f1020df0800e11b3fc0024080a3310003d4807c07e8f4006803c6440010168b3404e2073d6000720831edd0003a480900827fbb00083c8046080429d03c930800c5988d80006080007f021b4c8032080152500c3c8800c080157d006850802a0d08bc00220800cf7009b5880423b1c24025e03c078001408008c3047630800a08ae3bf00003c8026020650001604d094001208034d3007e00807a08009eb89a10c80fc080025909fe8c811e080e68d0024a8801a08001b1013b1c80120800883004580800c08161030001e88028bb35480036028dc4002408030850032c4809204934001660800133044eec82fc0b3e6c03ee087154500006082361649e4004c7c13ac0008146e54001008012af0674f480248189f4000cc00744001a2b0c880024,
  0x80025f01a4ac801c082906b00027c8006083a58f00037880cc08001a300882080080886ca70000508090030310002e52542c000e08024b50009b8809405cc70002a08089510121bc817a1e2cb8017c07d110015a080082328560c81586aa044037c080028d080057701161d00600801b3b00120c808c080006508003ad027345001c4c52dc00500607cc002e405c78003808001a508001af011fa90036bbc1ec00063a6c4000720806a6900052c80542f13dc00040b2d64001e08003a10072908014653b58006007260800283baf78000c080281b000960802a0800167020fc480e40b8614022438972c01bc080f0f100016c85140800b6f0c42e4803005bbe40014080b3ed0001548054079aec00221167180050049b2800100541f800c2082aa5100061c802e08000bf234cd8802c08008ad01be30804c0805c0f003a088062080875b0003ec800608057a9000368800a,
  0x8093400da0802443024b30810268dcf4000a0800955003e28801a080023300b0848060047c0c0034080201d0018cc8006100002f45d3b08060068e50005608281cb000cbc809a0800d1f014bb080ce5c984c003c01fcac01bace8bd8008a484e3c00680817a37000454804002b7ac0006027b880042080a83b00b4b4804e02aac80038080050b011c08815a080abf50006cc809008005034122cc81ac080862f003f1c831c20dcfc0006080022d12da8880060367a4001408005d509f524803c08019b5000ab4802a029e480066080a4d500e0b4803c23461c003a08002cf0521a08002028e1c0022095214d0000188096163be4003c0818df7001b24802c0803aa5000f2c801004cadc001a080067f050048806a0801813065b44809e022958025008002c5032a788122033b4400347d2a04000841d0ac006608148fd0002f0800c01b9f8001e,
  0x80015b50c8f88024109c20001a3fe41c01a20df4b800a8178068002c0c19000064080ade7000858800e082ebd70003dc80160800257080051b010d1100c2042ebc003c08059e900133c8004081f93d000084802a0803c0100c0a8805c08013870b6d20805808002bd01059080980801f7b000b00802e080271700060c807a161e30000c080069d012c588096019b4c00ba1adf0800f008003d100ba5881da039f6400c0080079f0495c4803a08090fd00d3b0807815228000060805a7f002acc80a224e910000e08ad9dd00002c80be0801223001998838c8a8780004e0955ebb00001481120800b3f151a40801216e0e4005a0302e8000209c3a4001203e2c0003a103e0c001e093d5000e00a23709000010802e0803167048fe4801e08011ef060b58802c08000e5337fa0801c080043f1859b881ca08046b100161c8288055acc00f00a94a4001608017270e1258802a,
  0x473e8003802040800420f8aac003c080033d00687480049f33e4004e08000a7080024b0311b9003229ae240084080348b0033d48120021f74003c080044528dd948114d25c0c00340800e21018e34819408101c900334c81a208001cf348be882040ba8d0003c21e8380054080040f0800745004051002a08033a30008dc81080802ff5001c2c806808001c1080029302ddf5000ab60e38001e080668b00390c805c09c41c002e080207d0072d8802c2329a00094085b6ab00004881200817aef00043881940838f8d0003d080180800151171c20800c080727f005de8801e3aa8040048082f933000214804608002ab036e1080060813b79001b9c806e0800e6b0051888054033be0005a67671400303a7a1400280800017080001f9f360d001408096fd00512c80180800283080044f01264500120800083044c808012080009d080016f2550bd001e02dbe0005208000f18a17c4800808047ed01d59c80f01f744400d61f88a0033c,
  0x86949300018c815c0c06840120037314001a149ff0001e26df140006080025722ddc8805e33a524001e08bfb3300003080622ab39c006c08002f900e90c804e08080f501266880660800b237b61b4801808007db003cac803c1b1fcc00182d5144000a1825200050086b7710002008048407d100004085299300019880440808249000220803c0807115000808801208000a703a0fc80400800c2f01976485c45c2d9402fa0436f80024080411103ea00805a01dfdc00028dde98000c22cd5000785269400042080a3e10093d480221707a8000608003d10814ec800e03649000160801ca5011eec80aa034250003c080066503c148801e080153716df5c803608087f700097080185798800232080894d0001bc80564acbd000220807d09004584802c0ee7e40036080bc83007d68806408077210007208002080023b191894804c4840a4004e,
  0x89e3ff0000a8811008187b70006f8839c0832a11000860802208008f500789c804e91dac00030080010d031c20803c047628014c19d750007004a7300014081a4e3000128800c03f0b000247cb5c8000a08077b901a52c805008008f900742c801608000bf02c8388014080122b007220802a0800a61607fdc80f628d020027a080acd9003c0c8006080042d00f5a0801408008e91ede088004080625300027081220807e4300257c801e0804c2d02fef08004676518000610e41401440802b3d00bb2c8092080015b011e308186080020901286c8208080481900183c813e0d07b8003e7bb14c0024080049d087cbc801c020f4c000c08000df60561c801402e7840036082cf0001c506cb8016e02850c000e079e4000a62a828c01da08000fb0174c082e208043cf0029f4800e08004c70a2e60801008006a10092408032189a340012080465d008af8802a156e540034,
  0x84719100033480780801f670ce464806408332d5000384822e051f30003808004a96eec60803008005db95bc4080060800b99003e5c827c084fdc04500270f400540800ac100658c802a5091e000403131a000020831469000064803037264400101253ac00126ce028001e09711f100000c8014080052f0041fc800c05c62c001c0800a2102994c80483dd334001a082a41f000a00800a080123700cc9c8072080008b19681880180800335027978802a0800029080033d101a6d008647762803100c6168000cb16fc0003c08083d7004d58803012dd28001408001e72072c0811e0800dfd2f1b7c81fa0811a1f00221080ac080217d0018188020080083f2747188040080e869001c38802a080004925b3cc80d285b600028e01ff740008a1297c000c0817d2b00020c801808d7365000034801006b31c002c0de13c000a0801d6300180080020801279000dac806608016931f781080dc,
  0x86b96b00014c80426e6068002808001a3096bb881085333b800380af528004808000712c2f5880acd1ba40006e08010bb0010fc845a16ff50014608013450053e480183bbf0c0138080059f01de84810203f800009a08033b9005cac8030a8431400020a302800a618b214004885866c00140a70e4000a156030000208b2715000044808a08184c90001b88016174a2c00140806fa30004ac801208026c90067c0800cc89408004e080259d076714803a0501a80126080026b03ebbc834e08066cd00efd084c808003fd0241e0800c08002ab00a7e8800e080d08500429480100804e2b005964803208012b30034788040080082900ee38800e0804d0f001a24801024a62c000e0800115075dd0802408163c90001e8804808053f5001388803005eef80006121fdc004e1b4e10002a080d49300013c802409ec75500001480042382cc00600308040014,
  0x1abb7002105042500196082b240006080018d843708801408031910185b080708a50100024080040903dbd880840800aab7b3cc080de0dde5c056c33a3c40066080004308b0a0803c8539a8001208000b302fecc801208001df704de080600278600028080359900045080125e155c00020866d7900009880727a23c400160874c87000078807208046d301992c80420804ac5024f9082a80281e0003a01bcfc000608023d5097020801e080021d080048b00a50d003008003b31194fc8038977a74006a080166d1cfa408044080374f00198881fe13b2ec006a080006108b9f8801a031384002208479db00021080a4080227f00135881000828b7d00022880323c42c4027a4b183003660807159000264800208013670fb080806008004e103df40800a080089f9914ac800e08082430010d0809a08003010ebd94805608007f70211d0801c080015d10ff9880120241bc0026080006d1092388006,
  0x803c0d018d08800e080009d03457c80065410f0005e5dc75c012808030b9000a3c830a080c2a700021081b808000ad016000800a081865300024c802a080004308000e9046c0901d0479d58006c0937593000020802e080524500171c800c01e74400621ae6e8005206480c0078087b9e300003c80189a944c000816e884006c0691cc0012080baf1000418801e08002dd04314480700800167056694800201ae4800822e1fac005c080025708e9b480d008189dd0011ac8114080061f526e3c807a080179517f480801c0800185009558801a0ba494007e080051512252880841de13000c411f0b8039241ba44015024fc7400d6bba388004420bbb0004e0801cc9071c5c80341af25c000208001070fd0b8800a0800df300357c8062080022d07e31080520800185619df480660813297000840801209355d700000c80a22bf4b800140805f3b00acf0804232bff4001e,
  0x52674001a08087c7002dc880460e81ac00ae01f050000e09079a5000034804015d7c400480812a51001e24833e08005d566a2e88018080a31f00087880e808001f3073668813a080080500383c83e205f310000204c52c011a040e380028061fc8005a0d22dc0030024054001e08003ad15cd6880120802329119664801a0cabe00042080394d000794801e0be0a000120a78c40024088c640010080006b0363e4802a08002d7042f00800c08035c300c6788012073b6c021e02c4c803060801d3900259c80a608efb0004208005271c61dc80c0080465d01808480385ec1b4004008147050016a48062080097702285880645451f0006e080013902f9cc8034029dcc001e0a9050005a080093503c9b4808c2753cc001e87f968005a0804e790059b48010023de400ae08abf3500001880a20800115080042503b49d001a079b800064,
  0x8ae7b5000028800a35e1340032080013301dce08046094c8c005408749e700005480e4080022d080079f0070a500e6080075124590883b40800d2b00389080160804f07029724806053031c005a0204f00048080007f1101c0803e0813c0100018480640804879003e0480560a44751000010804201b94400760814bb70003608038080926b00025082080800047054de0802008013eb132d6081720802d65000564801202ba28000e01eee400160822f9f001110800621404401860803833027858805a3896f400f804ab0c00ba088dce500002082b6527f7c00b40852b970001d4807402ff2c008a528d90000c0885d69000088801e0d9354001c08d2f9700002480420800125448440803608001bb0bb2fc822809a5b400080be4fc001e2edf18006605564c004e080030508004a9006e310060080669b000490807e10aa44000a080307902e08080269b73bc00160800ad900fee8801e,
  0x8070a5004ef8808a08015b503b8dc80100567b400c2cb06c0002432f228000c458260001e080037105fdd4807c954c24010a08004552fd7a880720800119080027700cd9505080805a0d00f59481020800b150592e0800808063f5019270802a127064000c084f4ef00022c805a08020ff0cc6b0804c080025709eb98802c080025f2a590080240aa818001037012800ec080164f002440803a080008b07ead4800e08042610011f0801e0198ec006a0803e7705c6a0801479203800420800b7b76d86c800401a9c400560218c00064080109100ce588036080128f45b04c80600806d6100072c81ca0802afb0b055881aa480cbc004cae381c00c62c94c001100804645004ae0812c2c04880012229d3c00100801f4b01032c80f0081302b000624800c6922ec00e4080139f0acac481100800ae701c4e480ca08003c7077a30800c0800d8d060af880620801d5d00f28c80240850cf5000034802a,
  0x76b0800280800683012828803008039ef002148802a080020900a89c804408002a13827b4805404d44400e2080008908000b525d9110018020e2000240800c5f0e896880b4081cc4f0000f0800c080016f116fb8845208001cd08002c50088350342081883300089080340800fad01d65880869f1c040018080868700092c801cd6c20c00189db7bc00061452a8002a08b8d4b00006c80ba0871635000030800208040db00e0ec8094080076100306c80140c91c4d000004806a0801051002d18803823a7a8001c0855e8f0000c08158080060703bd508024080065b8869e880480e3af8000a08003fd080047f00adad003208018d703ebc0801608002231e12cc811624416801360ccf9c00840806ac900033c805a080045d321240801e0f069c02a6080085d982b78825803cca800980835acb0004b88046080083f00845480a2080c509007158801410f2e00012080399b007eec8016950130000e3688f4001e08001af4d44b88060,
  0x2f1d540036080130712d370801209dc3c003c0800e7500d23480340803b7b00c6b4804e077df0003e1807e4003a0400e000260800d8127a574802a08001f31292c080fa0f88440074080022d03925c802e957c18004a08035c304079c80180c0a64006abe7370003e2ad3fc002aa1c560001c080138b06b5088084083cbfb00042080780825c4b0000908042080037700a8cc801a08030d70013e8804c2b30e0004a483164004208fd0b7000028801c02bad0006e0800e170156ec808e08010c909d788800e05347400240805e7500238c8034082983f00009c82a011f5a4043e1218300026062e54002804f98c000e3f8648001608003cb004134803208093550056d88042408134002a095871100001080120800b2d03370c8054217c7c01620804bbb03e5a0801e294df4000a08009eb2363d0800e03874400880864bf700006c800e,
  0x8070f90100c0809a01de44000c109e24003e08006530116c8801c0806ff100564080b4080102504d8c8804ebdaadc00f0022ecc002c08035770004548034080be15000c54801e080006d30c720801e08006113168cc80da0f193000060802353002e4c801674eb18006208186b300056c8090080cb290035b4803091b1e40022088e3330000308036080b14001e0c70f802a81160f803d8049fd8004812f7d80006081423700049c801e291670004e8f9da4011e394ae8001a0806d0d0051a48046080013700e178800c702a80004408019c70026488004080076109291080f8230e00000a0802fd1003b94800802303c0136080835d001950802645a77400100801c4f000d14801e080429104861880141c2da0001c080134901b49880748b688000460801aab00087c816808005d100a164819403f634017e0800059098400842c080060d1385e88026,
  0x800425057bb8804408018c1130970800c3b1d88001008087a10041b8808c080006b1c280080060800301042d0c805a0c37c00022047ea4003c0807027001aac800e080a8a90025b8800608123eb0008148010080009730ff3c804a2e36b8005a080353300583c80ea045aa0037008013ed0051c080148b0fa803e4080035b1172b08024080637f00419880220801091045a2c803e0800805217118805408029e3001520803649b40400de1aaa180022082c13d0000e4804e0803209001ed8802608006cd00b5f48022087309300019880240684c0000e0806f3d0019f4802e2c2e7800120801db3004c148060083627500023480260802c81049a0880a008004bdbbbeb8803e080553d0126f4801c0208ec002608001af038018801608000712d3a8c801408072430002ec81060801f51009ac880ec0800049090a60824cc30dd80196085aad9000054816e08005930384008098aba990000c0812f5b000338802208011f50122ac801a,
  0x24a228000c21e3f000044cffc8000ebed16400100782c4005051cd94005a382c48021c081e9bb0016a083780808f1d00095081a20804cf10012fc817615b7400058080e84b0025508060080004306efd0802cd76498003451ae90001e08005cb521b5c80381c9f9400283a5f0c006608000f112afc8802604b8d4010c080009d02fcdc801808006d3d9bdbc8030080003b14418c80c20b34b000a6020d3c0030c3273c006e229b58006623e1b400160800287ca23f08038080063d00a720800609028c9000034802e612ee8002002fcf80442083d7d50004a481f203edf00168057a80000e0eca4c0060080064d0102ac803c080002f0dab9c805a0800da37fe298805a7a31f400120801139156fe0800a0800c5f004df4803c0806f7d0009b4804212969000440813aed0002688096080028d00ca0c8048080854f00b534803a,
  0x80155f022044801abe2fa0006008000c11f83e0804008054df003120828e0cad34016808c0a91000024828208005110058b0808c3ec1980010082c43500007880540800617010d708014056e8800220801ee301e39c8020080095f76ac8c80181a3fd4005a08000f102d080801802d3d00016337a340026592d9800880804b130104e880083c3058000c0829431000da08036080812f00cf2c800c081f72d00008c808401ffdc002e5ec218002007a4b8005408002a132d650817a7b6fa4013e0832dbf0000a083b40803d910124888016080184d02bfd480840800641da2af4801408170630012f480ee083040005a08005b345c75c805402ea3400ea4a1990000c4f12f8000e1238a4006a391278004e0804f2500a854801808010f3007adc805c7bac5400fa087810000e08008c301376c80340808f9f00021c800c0810f1b0015248006082789b000a688050,
  0xb56de0001809cf96d00001080180801ec1018c80800686b0840066a66b980018080071f00294880120231c40016450648000e083f53300005c80421ca738004202a38c0096080065b40229880040299d0001e08002f57ea61480b420c6ac006c08000650abe3480060f6a9800061ab7ac003c7ce77400060a3ae80036080075147b0ec808a0800fef0e2cf881c808ce98004208b0a850000248032100010f0b3440804278e9d40082080036d3576188014b779100028050dc0001e93914400320f91a00130bc6ac0023608018771426fc805e080008b0498788056be80ac002a01ec68002a08038dd001394808a08020ed00ac10801007acd0006007eff0008608017e9241e4c8096081f79b0000b8806a080315d065fac808c64516c01025e281801c002f058000c080008b03051080027b0e74001c,
  0x1519c8004e080063d01c6748090080159b01545c80560800503006f4080220801cb503e31c8006080017500a9b0807ac1e784001c080002b080003b593a6d02b414ad2400ac2f774400aa022390008a47a1c400340d1a0c011c08052a500189480180800f47265de48052b57a78001a08054eb00044c80340800b510bdb1c804e08007cd041af080183a3bc0004a12eb4c006a0802485002e98807414f41002da0e70cc00086d75fc003408069e30173f4808408042c500066c8008080015b02812c847e24c750012608eeda100002480fe286258000a0bc66400140800139080015d01c2a5000a228798001a094e7c3000034805e0518b8003c0802a2500315080382d364000300a85e0001229a964001c08007b501c5e4805a08a88c9000030803808a728b000020802e08129af002a6c801e08017c92161c88036080047f05c61c809e0800ae7006da081eabb52640476,
  0xad6f1c00ec08002dd00737c8046080005307624880180805b3d0020288038cccb98011808000972479c8808008026c30016b8800c080027702672080060e3c9c00a2080bd0d00a330800a0800a970f4404809e080025f066440802a096854002a237d5800060259f4001c183f0c0038080229d007a54808808002230918fc81941aad7c01f045996c014c0812805000bd480a20a23115000010802408143210000c881ba099474900000c80060800277007b78809681060c007e08008ddae27008050274c600102080858701180c8064687084001a08df58b0000208016093d8c001408010c9001054821084df9c002e080135700ec108018080078d003ae080063000003c0b1cc802608e540b00003880f008013eb129d188240080319900fe18827c080f4c3001390802e08412930001a4805007687c00342289b4004e08068630013b0801e0cc3e4000c0252e400061ae2900054,
  0x8009eb11f51c800a0800043080006709b0a1002c0a47aef000008804273dffc003c0801cc9000c1c807208028070d110880060756ac001e05d8e0000c081808b000da8801203382400120807d63000ec0801e05d9d4000c05e90c000c0c4d0c10000048034080134503a07480080802eb7005cfc804c0800c8909fa2c802c088a33d00001c808e0800e35029f70811c08038e1000bd8800a035db400fc5ff424033e08002819cea50830608008215c11b4801008002ef01244480360802d65000588802c0db4a000840b2ef8006c1f2a400010080480b000f60801a0800f171a6b34801c080013d02cc4c800c085416d0000b4800c08003352c35748002081173b00010080b80807f79001b9080ec11f548003608041bd00961c8004080032bc29d84800c080982f002d2480060807d530072608050080002908000a73707810214080020b49d4a8800c08009890018c081fe11e58400c2080e6390065c080d6080c613000da481be5732180136,
  0x80517900153c803202e9c000221699a40006020610001e080235100db54805a08019a9003d8080260801db700139480ba0808df5005bc081ba080134300be14811002fa4c007808069d3009c8c80603873440010080a7b90074ac800e0304c000ac062b38022a02a4ac022610000290ba558801a069244003a0581a001760278a4001209529000220905f400120865e1f00010880323f56cc00b240092000480800dc70151b08078080199904f6208080038ae0009a08008bf0020ac804a08abffb0000688016088d2450000b4800868fc0c00780933040006085c22b0001a0804c0750a8001804fd28003008012413c2b68803e1020c400426461a80034080066513f11080782a15600132107e5c0566b17150000c100003506a958803a01f5540030707c64002a080189b061e908120606690003e,
  0x81f7ff001310800a08001990204cc8030080383305a5f480320800b5d00669880226590c4000c0800c770066cc80c60800a8b2797b08024080127d054888801808014bd002c5882a80800293005ff8805a21a424006629877800460800cf100c87c80361676d0003c0b4678001a08000e3080026507de95003a08d9de3000030801e0805e2b00356480da09f880004e08011c301909480340808fef000294821e0211c000e20c6b3400421bba7800380805bfd0006b880660806e2900075480b20801ca5000d988012080015b3941ac800e08000c7158c38801c0e9ca000aa84bbc402a0080dc4002408235400960800d21065078805218845400620800685006e308006036af40022080078b743ca080b40800b8d12bf28800c0bee600054767f88003c080079d18cd80801808018ad00d05080e008e4b0018ccc69f800ac080004f06d92081680843d350000f0820050b2d00016,
  0x71d10400040d3164001a045058009c0bb940029e080179b018aec803208001c92c97a08022126dd4004a0808b07010ee8801808026c90056a880480813b3d000968805e08217bb0003b48066637680000c0800df300b8c8800208000c7494624802219f0e0004a01e4b401721b829801c45e946002627d60340036076530000e0815a210001fc801203f11000ac153a08001201af04006c08628f700002480360800377085e90807e08011270c2d3c8024042ce402ea080006d08001cf0a5de900940800a6f0082b0801e6f4df4001e8b7358001408851000460803e110053f4800c0534e4000e7df33000100800af12915d080681000053260420804e080259d00419c800a08065570076b08026080559702d514800c06eddc00ba0801981145448801eb428e401b4080122908be54839808000fb461c8c806c186d1c00240801025001fdc802a,
  0x1302f8014e0836b810007ec802008009fd76becc802808001a3080044900b575007e08002f90847b0806808d4f3b00004080280801f91056c1080140806485006b4880400974b8001a8fe04c002e0533b8002a08030fd041844803e08072e3005a8880460808bd5000bdc80da08083b9002048810e0c62a4035e080074b06f1b0815c0800ce501f458817c08000d30414a0801c08015bb01321880480800d2b001188805a1f560c001a08029a7027490801008062650044108068d19800000c01d3a800de0af7fc000a0801d4100b2c8802008715ff0000388022a5054c00202e087400160828e190000d880da01a93c00360a49581000008805a086ea1700011c80a6080321d002aa881b6081792d0000e4805008024dd050774800608040f70026908018bc63c00010075ba0001808000b5080011b178471010a130f1c02da080413b001818805408001990e3400815809e0b03000010810c0800761028de880780800c6d001338804a,
  0x800a75009be8804208001a50113c4802008000b5080025103c8fd000c043edc00a8080003506ca84803c080006d02fc74801ed2b42800120805a0100937c8022451a70004208230d1000f84808c1e694c006a080491901f38080960802f6f013d7c8036089f9350000a880de08116290002948134082c91500076480b4082179d0001b48498080058101934c801c0802ea509b7b480200365a4009c0800853008c3c803a9ac698005c080282109a010803c080020b033ab8801608000e3080044502c60500200383d4009a080023b26f508803e0abfa401860800b470ebaf080340801645001c38805a06185400060803edb004008802a30f69c0054080163d000b4c801408053ab00db5c800a083dec7000150803608147070002dc800c18566400960802e1f05a1e0800c0800515012ca88024080006108000710bb74100480800139a2f5d08014228e680052081fb7f0015b481e808002ef162524817e0ca84800120801871001fa480800800de700fb44801e,
  0x8039cd01c020840e182e5c00200800fd3038af480180c72055000004800a03aec000742359d8005808010390015488038080c221000a88801802585800fa15002400020807ba10005f080464d4fcc0014392d44000ca4dc04004256e6c0002e0801eef044cc481040d667c003ab5189800260afce4007208008ad4a3048804c0804739006ae080260802b8d00653c8112080016708002c501ba51001a1cba3400e81bfd1403e023a284006c28fce4017a0cfa6001180f585000aa0804f6700112480045fbb24005a08011a50020a0801a08951e30000bc8042080588d0015e88046080ef27000f0c80920800e3b2686a8800408303050004508056080191b009a9c80520805387003ae0806c08017950820c880800807fc30003b88088080025f02c20881e00803bd7000dc881b80800eed001cd881840803899000480808c08005570c48b88028080076d01a35880c608002ab0f4a4c802a,
  0x620a54017053686c00480f3f8c005a02bd38028c1ea08001340204c8028cafda000162080146f005acc80f00804c0f001fec80020802395001ec880161f397400a808006bb049b9c800e09c4c0001e1163fc00282399040006031998006208003e511dd248028080025f054ef4807803819c0054086bd61000174801433740c0024080240500280c803608043070160608012080042700e1dc800c45009403fc15ba8c00420800d87005b2881b00831ec1000208817208020a102c394826a080179f04d8b0802a080033707c25480440b0b240016080a2f7000168800e6c961c001c0ab9e400080806869007ae480d008003012ebe4c802408030a303ce94805a475f98002608bbb49000074800c0f8f2c000a1e9a500006080869901485c8026070a98001009124800c2c987c4008208016e1097e9080680802b3d0012808490,
  0x801f0d0155ac80de08000ef071d18800c94f2900080080067900325080700804c2100333080660a96740008080980b00050c80f608103e500585880a00800ac1007bd881fa0805a2f005534817a2ce28003282382f0004e0800cf1348c0c804208018490018f0800e027e6c002a6a2520000408004b15e05a8801a6f38e4001e1e9bc80016380d54000605e4d0001e080276b0005f480384492fc004044adec0054080018500fbac8060080060d047b5c81621f0f08008a0806f610043448044082cec700011c802403ad7401a801b11402b2080002f080004fd07101003e0808b130070e4801c08026650009b480240de87c006c08026810014f481a624cfa0004e080038f00502480a808001af00a424803006ae1c00700800a7509edcc800e080f0cb00063880280800edb002b0880060d95e400081f3e2c00162f1c0000080800ae70030b0807808002b312ef008022,
  0x8236a70004608034c06cd80080080b14d004358801e0800b89b5983480222ba5080030c3c168006608421ab00008481860800e8700e1c0806e0800509014f84825e081348d0005c882ee0800233080028701d36d02620801a17038a18818e9643540024203f5c00301e43f400820800c951a6f4080066608ac00422df75000320800923074b4c804e0814afb0000b08010035010001a03c404000a08165e50000a880365bf5b40054181b6c005c07fd44004e15d1200052081cf5d000324809c080011b04b5dc800e5d09b80012080501d001834801608002a503fca880721ea91400d8080007103e1b48168080037100fd2c819412608c0066131140022802237001360800c0b004f5c808a270e7000a899c660007a33e5b400301e62cc00d2337898001008a8e830000a8801a05d05c000c0877da900014c801c0800fb32fc9ac8030,
  0x463b78003c080349d03b910802404657804280888c5d000038804c080015d0800305048a8100ae0c005400124fcb00002008b1671000040800a114fe4002c08f56400181e6704005a6c533000604a4a30006408001bb011568800e03a4fc005a08066b500bc388006703c8400180815ccd0009f4802e1800013654a8080360800af100336c802008019790090dc80b40801b730354ec8088b1e964001e0800059080013906c66100023f376c008a08000c1080035901a109005808026dd01147880500818c89001168805e0ceb8c01825ef568012c080045d058060802803c6f0001808009558cd1e0806e186c0405920805215000420817608021c10f0efc80121b1bb0001608959ef0000e480120800a85001a4080681ebe70002206821400205961f4002808000a308001df04815d0020080025f006bb48094080158f00dc8c806e0d42d8002a080210d011674800a3c36f00008,
  0x80110b004464824e081d8bd0000e08076080035504034480de0800805004ab881e608000670399b4804231ecd800780d31e8000808078e5005728803c0555b0016608827a700012c802c0849cc7000434801e080002b1226b0806c2db3a8005a0bd7c110000048064080df8500018c804410e08c0034080134f00348c807e08071ad005790803602d48c0032080caed008ec0804e01d9d400540804dfb00cfd480be0821d0f00048080a40803bad00041880280801cf9001c38821e080e61500033480cc55f5f401a47c0c9c00f00800bdd11f5fc80be08008bf0edf9080600cbf70000e23911c0022081e9d7000090808c08085db008ab880780800fad006e48801e03052c002a3c4358001c080005908001b70f228100380809985000a1080a008006a3002d908006080257300326480d40802e6f016324803a0800b7b0abc488026035fa40022a5b95801c210c47c02580802a0100228c80920800b8d007b40804c,
  0x80c8930002a08108255270015e0804dc9000a24805808014e7369d2c8018081f1d7000e34804e082930f00019880ce0803be300eb4c8072087ae55000068807014f6e8016408006f794fed080cc0807b2b000338801c08001995b37a0805c85143800100c1cc800bc01e7f0001620fc4c006e1759a8004e4f3ff400360800eed01abc085320800239b07b04805a08479e700031880660812fe500044480060800d7907fcb0805ab4567c00361b9510003c0e7dc8002c080092b0772608004084e077000048805001b17801b608070630029cc81680325b40036080aee900b2f0801ec8113c007c08cfecb000054800208013ff017458803602500c002e0800b29456c3080440bf73800600807415000658800a0802da90005f4803c0382bc0014080883d0006d4801c08019ed00093c80060834223000090803609e3640020080310300127c809608011830e7358807807bd780166,
  0x80f20f0007b4809408013df00b87481b804d40400460c80a000da0801aab027ee481b008012bf00187481061dd840015e0812d25000c14801e06fd280010080045d02eb18801e8430cc000e08039a70036d080420844d6700021480460801091068ac080060800805004824803809f7da100001483c4080033502bf74807208000fb01e8888006286344009c080002908001251d3e2d0030205d0400c008007130f13ec800c0802b7b039a5c800209e0d80036053b84004c7e87e400f608021b502938880d408009592a2900802a10263400ba0802965007aa88028080080f54f1c880f81b854800b430b6b001da0802c77097f0c816e15f10000100804ec10056a08012086cdbb000024800203a1c800b20800347007d4c80240821de700033c80ceb570300004422f88002a0802e0d002ae4801e080c8110007f880680544b8012c25ec5001900898b00006701c640012,
  0x80abfd000264809e042268038e09eca0900000c81680800359181704810e073e3000741ec2680054679000002a0801993013fdc801c376b0c000c03f57c0014aee1ac001034004400aa08040250008c0800408043b50005b8800e05e9b4001e0656e000163e2efc00a409247c006a38263801ac3d6b4000661bd03c017a08000a7083c0080fa0806ca100024c810a0800869003b488202087e7670000248006080137b0102d8804206eb2c000803c20c0036080103d0155a880ca0817b7f0009cc804a229c4000c40801e0b127d88801e23b4f40104350614003ca1f164000a0631980030019f38008a037adc0026082ef3d00014880045320e000420803383026c4c80b609af100012280000d11c1bc8088403f7402a208006b92a4f5880462227a400de9b1bd00002a0269400b4,
  0x800c5f3ec4ac801208009ad00cef080520b8d940066870420002408010fd0d0c388014939b90000c040bc800c00803d430004a88106080454900ef04813a078698007c08150f10004208024080092f004098801a045c940012097480010208001df05012c80b8080c10100078c852e0800233007170805a01fa7c008632653000b20800a5703570c8044b6a9f4002a09a610000c4b6598008808006533a11788066080477d00f1ec818836dcb40024b1664c002a0286f0004201e1c4004208001df14d128804009d3f8003c0801b23036e10802008a70ed000050801c0ada18000e16a4d4009408003015fffdc80140800df3077434803003b67400183dd8fc004c0365f400140805e490295ac800c080160f00616c810c08001756b639480960800049627a80823050e820001008006b92d6000802c0805449001c888060025268000a,
  0x80141b08e548800c08004eb01d1f0801e0800175080082900de6d00e40800fad004ee4850468f07c042206ab80001e1df0ec00580d25ac001a080008b01c4608006425dec000a08002230e4840801e10000351e9b64800e38d81800420800a7f282454800447ae7c000601b03000540836b8000e0abcf400460804e1900090080141fdf680042080ce990006c4808a19db4001840ee9f800501c3bf800e81df7d803080801dc500f328800c080c047006d60800a03f2dc00e09008fc00400801d7500ecdc8048774b4c002008010e710ebd48058019bcc0072081000100040880cc080021d008af08284080013d018e788010080061702ec388014080817d008e00804008000973aed80804808007d300abf0800e0d1bf4000617be38002235c73c0020080d9d30072ec804808082430002fc80524ac7f0036c08058550007f882fc100c400006,
  0xbb0bc002c6f73fc004e08001eb026030802e083ae610002ac803e080059f124a0880720800cfb0011ec80420800623005e108004bce99800300e554800083c60b8006c08002230bf06080965b8e8c020a080013901c2a0819c0800b6f001cf8800608282a100042c82dc080021d01755c806c0800649025c8c80d80e70e4013204ea980140239a38011808000a701fc9880022698fc002a0805003006cb0801e292924001c08fe74300002480080992b4001608097d3001ec080380800ad92686f08006684bb400721605a000280806113001bf0812e08137a10010cc85b6099f18001a79b6c4003408020ab01523480620808ff90038f8802202940c0020140ffc0078a0a0cc003c01c604002e1784a000020bf59c001c080066500657c8012080013907af4080142ff9d800400815f9b0000d8808c4dae80000a01f5fc0042,
  0xb8d40002404210800f80281780144080b281000b0082ee080136922c2bc83f0084347d00017c8028ad1dbc002c7b6bcc004e08010af2b4600802a08163f7001de480880681b4002abd3708004204a3dc0002b2dcc00028087b49d0000f080120800bb903156c801e08003550216f080320e5d74000c177b2c00160800a390b8428808a02bb24002a1e2700001e08003710339cc8048080038b00f0cc80247317fc0036081e257000180804e27c8dc004e3a19e800480883b8d00004880600982080050407fd8001608001df01782c800e2419700148080052f022080806c802ed801ce09767400b60802d1f002020824c92c1e801f6471a74000608000b58a88b0803cbeea380018103698001e08002230198cc80360800551266ac08006080097700255c806e08085b7003f38808208006a1123564806e3364a8006a,
  0x800a750952e0806621bcc400f006a7c4002002b9c400240840d8d00006480122b3ac800280807ba9014fb8801a03b51c009c96e4ac0028080946900030c80180814c75002b7480388da324008a395cc80006080ec6f0018f4828e0801c550186e081900803631000540802a080031d13527c80360800b9301b0008080090d00056e080881b006ad4808c513d0c00480ec60c002e080017b31722080140800eed4cbc88800c08001f708002e300b8a100420200cc000a08052c700b508802a0800c410133448032080863900acd0802a080c551007b448028080634002a081ec5f0005888008081b6a3000c8880520812a37002dcc800e080385f00bbd880060804cf1001574801c0813d15000aa4804808331610000cc816e239808002a0a434c00620805125004600802808ba1000200805afb00f350801e0872d4004e0814dcb0000c880360459dc009a02cf2800140806cc7000c508088,
  0x82451b0006f88312b7b584004c065c940036080a76f002c7080140480c8001808091bb002b28800c7b3e6000100800fa1002d008032024ff4003408132ad00036c803c0886dd300002480303e7aec004a08027b3052858802e02c22c008c08f896f00001481a2056430000c1119a8003c080003b080010d043f810050063e20004008038c500cd208018080aca90007b080a2138a4400622ed5780090080139108ecb880de0825ce10006c48040080a9eb007c2c807817489400f0081e707000c3c8318cc0bdc00d4081d27b0015ec80580df0d400260801fff0178d8801e080033500cf14802401af14001289f1800034080665b001d2880060806c5b00288c80027460780012080016103785c830c083570700035c81e417b89c006e02c5b80022080040f080048b003b7d007804113c005c08071e100049c80222cc868004a08007bb1f640c80604f209402c2,
  0x802db5003c48800e0802197001264805a0800e2100113880100922f80066021cb4022e08415010003f0839c0800ed50222a8801e1bedcc0026080134f31a8d0802208009c714a0e4801a02c7b800520831cf70000fc803c41910c00d201b67800ec0207a0006a080079f02d0fc81fa02d5c80094bcaf300014080033d0048c8800608189ef002494801e08000e502dc40802439c038000408014b7061b90800e02410c000624ee480012758dc4003a080005902b6b0808c100015b0e8c8881c0080010f044f8881dc080eb6f001a2082fe041d0c004809642c006c080004f08000a72481b5001408e2f9d00001480ee04b1380168080c77f003eb8803eae5984014ed2a2f000260800c25346c24802a080e6d5000c10807c087c4800140808f15000290800408000b5013cc88014089a8910000208006080b0b1001904802208006fd017190807e1450bc00aa08016d30061008324,
  0x8127df0002bc8030080052f0581e48004080ae6700020480120801181002418801808163150001988074080ca75000230805e16b1d40062346090001608001f70a3d1c80c210d0e0000a0b121c00242214e4001208001c13dc6e0802408008290077b88060a0c7b8001e1297a4002408022ed0039e4804e081438002408004bd92ccd080120a104c00141f712c001008020470dfa4c8056080118d028dd880223c2a24003608017631633f880d408024af00a240805808007ed00693080060804f3f00036c825e080352d005ad885d80803929051d8880f00800329004b28800c0800905025420804c08002cf01543880560817681000bbc803a0276a8000cc4d8b00062191c9c005a0800281019ce8806c0fed800028176b50002c9cf3580018081413d000328803c0b81b0009608007790a624c80100858d4100006c80300a3ddc003032baf400300800c5b001a4c801e,
  0x8041401660800761062508809c0d91d0007a098117d000014801608b28610000308150089b231000030804a1a6494001e080011b03d000807007c26000e40800f3102a4f8809e18a2f4004011df0c0006082a33b0004b0801413a498001e01ad4c001e08075b9000410800a436aac00aa1b6638031e0802af1000674802a01c5e803000805d47006c6881da08003fd8e4a348016080094f144d388008080666100501880a0080088308fdd880560819b350000ac800608080ff002a508010080086925599080bc5fcbb80004080d7570001b080081460e0003a08198650000e480780c9d14001e0800a390366c0801a08002410221e480040bd354000c12672c00ea08c5183000018803c08008e9087de0809e15b4ac03a20801e25010de0801605e20c002408168c50001a48054962ebc000608006cd005a78805a08000fb0289748194087307900009484140269ec00c0,
  0x800b9303a998805608082f90066748006080011b22385080180800cc7177560804008027950070e0801a202e44001c48f50400306950dc000e03ec980010080136700b83880fc0800593002be080660807c37001c7480fe0805cbd028cb880220800269341964801a080f7310011e0801679811400200800bfb01c9f48006080006703177880a0042f78003c0800713003e10817408040450016088188080033d2bd69881560803d2d0144ac802411bb7400540807121000d1c80581549d400143bf35c00a20815af30001c0825208007c3013c9c81740824dcf00008c80586e7ec4005c0f682400400802ba3060b04801a055f78009a082138500096c805a08026270604b080184de080001808923e1000030803c080279d00079881f40358f0027408044ad000348805a04e354001837b804001808016b5025d4c801a080bdeb003ec08004080715d0011b8800e08073c101046c800c49970c0078,
  0x8006172caaec80140800455086a7480724d0fc800a81b8a680088080f17b005598818c080008b08f370801808011d10297008050080c98f004b208078080189d004c10800408004e1162b5880c608005950057e481f819ed14012003bd3c00503dfec4001e080cd570035f080421975fc00960ec6600022507144033e090403b000020803c080bee5001cd8801c080013d080017502f49100140800e9b001798808e0802e1900ab24801e085b90003807c0c0000a3fc96c00323b7e4800480800a498db0a8801c08005ab07cc80802c0805a0d02b76880520804a890216fc803008007090b289c8008759a5400c6080615501389880ac08000bf0800119389af100da08e73c00de01ff40009405eb1800064b1b540050109f6c007e08002b3006d10801c0454080744080154104f170800208003cb47bc4c801805fca400103f177c002a08f391f000018802608020e70433b4803a,
  0x8008ef012060802608b361100001480460805071002c88805408009f705b1a080bc08003f13738888102bccf140012080380b00310080061d8aec000a9e20e000560885ed70000648034028bfc0026089a80008e01f4f4002a08014990036908510069a50001860594000602a3f00003c0800925365ad8801e080012508003f500c775006c8c078401b00801115016a94802c08006110132c48010080f4630007bc8030080283d0498848032080f7550000f88022089d7b9000084803e0d3f58005eb85d8c00020802983004fd8824c124cc0000402b3980026080010f01c8a4801e080a05b0089308028129c60002007c4600016087bb4b00002480083c09a40042080396b022ea080181ace1000c408002a508002dd0102a901e2080011b04c4b4816802757401980617bc006401ae5c002a080e0d5001158806c0802221072990801a0d0aa4005a2e3898006a,
  0x5b83d401cc030f3c00ba080008b1c4490803ea34914002e08000590800067ca4029001e080b8c006e0800af309bf80800c080ceed003638808484f3e00024080436900da0880ca1129d400985af3bc011804ba5c0048080a98b00018c801e028b48027e080cca300326c80480800371005554802e080823f0004b080a8080013705c2e0805a03d71c000e080bc45001070802e098408100000c802c04e9ac008403955c021c080aabf000224809c057bfc01f20800095080018d097b4100e20cb2d4002c080443f00b42c802207e0600024079008002c084834f000040802e082317f000084807808088f300033c8042021e100012088477b00009c800808002e7007864801e0302000058069510001e0865b1300009c8066027a3802c40802ed3018b4080180805c6f008c70801a08000f123ea5c80a0094863700002481fa0605d800b40808281002fc0809c080002f08000430aae890034,
  0x567a400e20800be90032d080560800329025d2c80040fecc400680ea334002e03e430000e039be4007e0832c6300065880220a6f5c300000c800608039af000e58809c0813fb70001508060254130005a4d207404dc3fc74c000a080d1e3000270802c0b6188004608003df0a0a34800608003c7159900805a096f89d00000c80fe5a9cb000040331c800240a26000006080178d017b448044080142f008a04802e083d253000270806608167cb0012fc80320a2da0003a03b82c0060516a140006026160006c080585b00a548801a53fbfc01020816e2b000110809404ae98005c08afbcd0000b0807801d8c0002808202ff00057080da08036b902a3dc85081d96ac000e4e0550004808007db23a800800a080059911a44480306acd3400600b28fc007a080194501aab8800a08010c10112ec803608001fd0073088050031dc8001e,
  0x17df3400e8082fd401d60813a170000e08046087f2d1000054806208005cb1036908030043c1000123fb47c0034080538300542482960807159007048802e0800b5168cf1c802c080c0370039048010091c2c004808071690005dc80140803229004984801203a3e8007c08014a100b3d0819a04b9ac000a080562f02cd48808c4ee7d000120800edb000f8c805a1df6c80034080074f0b64f0804222d214014008033070895048226080570b00f7e080960872ea1000054802008000e30800137142635000c09a60c009401feb4003e08017f500fa1880a20e5d5c023801fb0c003008006fb6497f4807208002f90051c0800608007eb209a54808c1dbfdc004e08000b31b0700805408005933a934882cebd12e400120800cfb0ca0388054030c3000260927d400121c288000060b0d1c00060874fb1000028802803ed78004a080c7ff0076dc813220bde00156,
  0x81994b001028805a0800851030e8480220800067162b108428080089f69d3a0817a08002bd023b5480461285e00012080004f08001b105d54d00060804a8701d670801a05a94c00460824d910000f0800c2d5e08003c03efa000262cfd1c0064085d13700003c801e08c19000080800773522940805208a55fb0000b4802a0801ef7006048801a0805f95001c3c800a08072d9005b808006625a64003c9d3aac0012081b947001098805a0800ec3006ef480660933d8006008049450009d8802a5858ac00126be0e000440358780016052e540008080572300109c805e519c60002a3933e40176080ac4f001820805a06193400340803445019cbc80145b43d40036082d0e90006708010636a50000c5ddf980042083e32100015c803c08225ad000204805c08008a501d2548064632d9c0108b3958c009208005110304a8814e05a75c003c081034f0002ac81ac,
  0x7ab9800300b56c80002080ef930019b480120800f251ca740802408056f300993881c60803bb9003a4481e20803b39044cc8824405c3a00126289dc400c803725c004e0801f9d0175d880580800223181398800eb0f68400101e17ac007808032ad04fe0c804827fef4004817f1cc00f60801d8713e840800e0846d41000044806008099d70050b48058080ede50000fc803e08014330048f88052bea91c008010000c7206f84804e080103900a59880640800de70026d082962a423402bc08170bd000744823008103450010cc80a2080026b01e878807ec9964c00040814ffb000144804e30a5480030666f78003207113400101604dc008aa897500014080e45300032880fa0b9bec001208021410357f0801276c0d4001808009c70024e4807a0801367071038803608b6cb300001c80c43b3d9c003608006fb002928806806255801aa0301fc016e,
  0x81792d00043080a608ed84500003c80363ceaa800080a0978001e02170c005a0306680052080061f00447c80720802f810079b085900800a8500c1d0803a047004000c090a551000054802a1713900018062a6000560800b1502df948058080008b08007610307bd01ecd2789c004e17e4d0006e080052f00328480300284ec0072080276d0053f0806a08518e100003c804e08002a5033a80807423c038000608000a705891c804608099e5000f0080440804c4b0156c88046080175d29319c80420800c890213a8809e04e04c003c08023ad001f248648080d945003214800a71223000d2080b015001374803608012533711008006080268f0625d4804e0807d8d004338803808140770020d8807208005cf00d45480640800851b66db4803c08025b10025748114084804006847e48c000409e20b900000c804208896d10000c0803657beec000c087007f0000248086a418f0002a027ac4000a,
  0x3a93802d2bc7614001208011a1002ef0857a0368c4000e315dc00034080016139f828803c080028d08002e300bd61000c080159b1595b8804259ec44001403e5f4008808001a51f3644800e080dbeb0003b080160ea90c000e2d44780030085be9d00006880e408579fd00028080be080035b0184d480364627c8000608005f305df0c802c05d40c0024081a33b00008c8028574cd4007852a904000c3ec10c00c00800061035574813e0a1898003e0800eb102fc44807e339e60019e5401840100081d7a300083481bc0835e8b00006c8032080d2f1003b0880ee0804307024b64805c3cc1cc002e02dac800260800bdd0fd49c80162716e0009002f880003008010f10281a08074a7f6d8014a080043f4727a4805a070b50001608002f5080049d0132cd00180800acf015744801e08008ad0d3ff8801408094a500377080060800e7501714c80760800d85040e788074,
  0x3f209c023a08021dd0d3538803a1cb36c002c08005cf029a1c807c083dd3f00018c805002d164000403b3dc0050a7d124001c080076d004d94801e0801a930072d88066033174015608000e901224080260267d400340966b49000024800e080319f0110f080461914fc01080924840026031d0800120381dc00105ed91c00360ec358000c080006b08003290210c1001204f05c007a080737f004c1886de0be48400ae0a80b00010080040f077d9080909a923000984133600088053250007206d5e400360800355009e4080063bbc2c0006087f915000168800e0748dc000a0804c330007c880242ddc5000020800d4f1303ac804208077ad00396880f06bb37800342aa260007a080074b00af9480160800bdd00444080380e8030001808022e1015a608082080f4750002f4806e080d5c70052c080220b64240072,
  0x5e05a001e40799080104635e3000840800f674f0768810e0f0bcc0012d6830800040800ffb12960080140804205000928801c08003a104f1a0802a083d54300048c801208005d5004e488044249f20001005fe80000e0800ab500232c80040801faf005754807808018b902930480c608000fb5b2de081767dacec006c24eddc00ac68e74c02660801b5900137882c80800edb0029b8803e0707bc001e05bc300118080064d03af80804208010c9002e8c8042110598004e08012b90191c480a208005bf003918806c05b44000206c6080007e89425c000a08001a300a2308050080014b00ff50802a08197c000c04010c0042082fa00070786c0000c80800115023b70811a17bf3400360802bbd025c90800a1cca04005408011e70126fc803e04cf4800301d421802a6080118d000d84819c088b4830000848066411588009e,
  0x84c29500018c800808002bd05c4a4802208029d70172808012cf3204001e0801dd7134760803802f2d000240809053000a8881e4080246b023a60800cdc2828000e13504400c6080038f071d2080608e09a0001608016130d2fb4802c081bd2500055c800a02ef38005a08d168900006c80241b6714010e0a893000544bb50800140800d3d6f5660822e07f56403b408061f1000fdc809a08172490001f8801e039b64000808002f9080055701080500100800c41511464803e080007104e5c080160801229000d2c80020802063041ed0804601b4bc00440a34cc00ee080075127402080bc09f6dbf000008804615ffe4003e0c0260001e08b219f000014801c020ed40086024920004c03e7a8006e0801fe101022c8016081a9a7001e008018080033d327ed080180491a000960800b1b00399c81382c103c01981c665c00b008030cb0009348258026efc00d2,
  0x800047184b48803e08110f50000dc808a0800df326cd688282080388f069ba48090126064013e13ea8801ae08295d3000084805c0cdd69b000004819e1f75b80070a219f8003e0800a9f03bd6481180cf63c000808006471acfd4808408005170a38748070080e8e5000c0c80184d5554005c0816c4f000154801c056c7c000608003c7d13c5880180829eed000d6880241659f000080800029080004f27a0c1003a0562d400660832cc30001808096080183b00bb74817c08024c5018f34816ebc5a8000780237700028080465d00aa408072080016107ad24802a0800f290011b8810e0804955001c44801e080079d248d9080302228d00048080006708000ad0429c1006c183b58001205ccc4002009f604006a08003d70aa670803c0f4a580020044bd80034080008b08008ad01c3b1001208010f1002db4800c0803d1b000c9c802408000bf023cdc80061f5c000008029b70001205d2b4037c,
  0x8005112249a0801e08009f548f72c80623e422000700801777000fc0805608a36d900004480480803335002c7480cc0800e8f003b84804c0818985001dc48008cc226c004808001010586c48012318a7000a00800cb9001c5080960805f3b00033c806808e171300007481f00800529002f04800e26ba08000c9dd44000420801aab0011e4805802b1dc00cc077cac00aa08011051041a0802e773a9c010a0d7290004022b5d0001808000490def00800c08e55230000488014c04340005440ceb8002a0800551015f7c81e008003ad06a0f480dc080ba5500021c80f008172450014dc803cb4396c05b89676bc000e08021a10021f8805e0800665d698b4800c0833e1b00020480500b10ec00300bab3c001608095cf0001f8809208010c911d62c800c08016f70009a4800a2be8e8002a08049e1005cdc801a0800097041870808a08034c901529c800403a4340066080007f08002950241990018,
  0x23036c0046090cd80066080031d15ab9c8060085752d00012c80080802db5001f94810008599f900011481ca031c8801780802e0101b6a880de0801a17000bf48044080281305011c80480804ed1002954803c59ec3c003408064f7001bfc810a0880a410000208046026e2c000c8c78dc00aa08001df01d12880160fdb6c01ec060ce401d008013490cb134802a080032b1fba308036059fa4002e0800a630028c880624f345c006605769800400e31a800265dc64c0034080ac15001d7c8014065e9c021a08020b10045a881641060c0008e08040a3000dd482a20284e000100800c2500c6c08072080f791000bac8042080015d08001a303103900446090700016080124109dbfc8018161a9c0050081f5dd0000ac8010089ea4004acba4a0004604c9a400260803c43013c88803017b9480094080022d0660c0831208004eb01ccd481340800e4b15a4e4800a,
  0x801b050539708036080a3f100051c800208002f500fdc080901ecc200088080d523005550800251eb6400d06d9b9c03ec532cf401127c4c1000ec0ad2eab00000880c429847000f81821a0017206be8c00140803631000fbc8018080089f008414805871802c00540800d03001ac480f008006cd0b0c7c800e0800eef133e108004082fce9000108800207cedc002208023e306e040800e0771ac005a080637f0002b0807838470000e41220c802940800f3124dd30810c080fe27000d08800e6ea84400340e334c00065189e8002008cceb700008880100eb90802ea089738500004c80fa08000891f1c4081463cbedc00220e84d00042a50b7c004e8392b000600801a6b003a50800e080b82d0004fc800640a938004cc53cd0011c08007e116485882020829c7b000084801e100002f5148d8806e0821067001334801e0804b1f0022c08036,
  0x80166f14c8248022063918001401acf000460597e400301d0d6c00020802e0300e0c0802808fb50002a08053e900330c80320800295006b38801e0c4436100000480e20800013187e7881340800139080029302545100b40803cdf0057888028bbe8e80038029ed8009a08e88ef00002480243329f400c608020ff05f6a08110c4e88000be10b7d400f83edeb4009c0831b61000164834005b6bc0012425328000647775c0012023c88002408003ad00aec0801e080cab5000354801a02b670000601d95c001808e755300003480d6080155f002088803808aedf7000058804268ac2c027a05e080018008028df040c80814c0b4a280058af4418000c0800b9300df208026bd73540018080b7f5000314801608003470259c8800602493c00320836bab00011880d208013f902006c805e68d4c800182d7758000e0800097157eac8016,
  0x823bd50001088012affd34003004163400367550e8003e080716300589480100daa840080080026b0800347007c950004080035b01686c8014080722f00097c801208004fd078ed880301ac3380006081cde700019c807c081b3dd0007748084083fc7900003c800eb6a160013c0801537000bb8815802f30801fe5cb3ac01e6064690019c088d1e5000048801208005d501aacc803c081b037000294800e0e098000220800eb115ed54800e2a16a0008e080022d006e94804a08011f500251080de08132af002bac800a08003350169e0804808207df001650801e118ddc00028d60500006082bef100006480580802669001ddc80540800aa90557f480020800c95026ee88042081e64d000c44801e029c48008208000650751d4801e01de98012e08002d701d74c82042900fc034028d214006c080006108007cf034ee5010a0424b801c604515c015e0806193003a90802e0807991013e6c802c,
  0x8c8e0000e0846f750004ac8006110758001e705e3c007c7581b400560817263000878801011e7e8002c52bb2000460802fab008d24802402eaf4001801b2f4007e0637e0013a3ff8bc0076ad2980051e117eec000c08028310006648012038c080010080cca30006d8801802ba280024080d535005c70805a0c779400a21d6b68001208047dd00501c80423258f0008c0813b1d0006e8800a14a624002c08011c3001844805e301b300044080452b011af88016084edc002a0800e8700a818806003e50800085719b800249150b0002208004eb054534808c0224ec005a2ee9a0004008005a70092a08024080060d0053b8818c08002e700eb808008baedb000c00fcf5000728484440090080169700397c846009aa1c0078080079f011a84808008002519d2de48190528a14002a,
  0x82347f0002e081ccd3f1b8005640d9cc000c03dc64001c0803bff004fec801e08009430066308020415670001208002f921e774800a080065303dab8800e08005cb01b55c800a0801b250046088018091ca31000018807208003e58ea9ac807e0221b800c00451c800180804645000b58802c058e70004808007eb07b98080f00370a000580800095080016101c471046e0800f17001c14803238c0f000060854cc1000034806059df6400780803517001774808a3159e00154082ca530005e8808c0858f550000e0815a0800cfb5844e4803e08001d308002e70426d10004080151f02fb68804e0801ec50069548042080069d004ea880140818f610018a080400801ec70047a0801408012bf002038804e080c3a70006f4804812d3e4002808005510037d48020080f8d100127c803c08031d5001f1c80be02dc48006008005ad76216880080c063800240800139031b70803c0800c9d016b688064041f1000ce22d06c027a,
  0xf84e8002e01e54c00140318d400281e24fc0042046e00001a081dbbb0006f480040800b99219c0c800806d48c00060801ddb00e4f8807208046b10287fc800cd1dcd4001e080591b00bcf0802208bc4010000248002719468000c08013f915ab50808e0806c35006b3480362a0ee8000e0cfa54000a04894801d60800b8d02593c845c0800aab00306483ac1659b40002059e480022026a6c00365b4ce8001808004d500ff4880260821db70008fc805aba83f8000c080afcf001b2080581b2f1000020816d4000608721ed000020805a0821cc100007c8028080049300e67c8060912e6400120807fc3002f28808a061b0c003608000f100fdf88030080016f060dc881220819cb100052c806a08008ad575700805a0806251006a8c800c0800709431afc80aa08005030254e0808e080065b02922c81ec026bbc011422d1fc00c203704002d0,
  0x1f08c02040801613000a5c83020b2238006010262800420804283000c1c803422145400260710c00036295a140012197f90010c08016ed0c0198808408011270024f0803e08041350026ec802808032750047ac8024080509300639c801808cf1c0014160984008a204c10001002559000062c049c00080815221001ae4803024575c00a008007278a071480d40c1893d00000481200802f0b000dfc81248d20c402545cb25c03a80800f0b2d0ed4810e025b500018080065500f740800a057414000602a420010e0f6bc40024080024b0276b4801408e8483000014802a080007f05d9408028454fb000020800dc9087cd4801c08002bd01c2cc8048080b8c10026c4804208002b3315f60805a734f4c0008080006115739c80480803b9b015694809a08001d300d3c8803208003a100bbf4843608afda1000018821c225810033c0805e2d0002588020,
  0x80085d0ad19882a40800377004290801808000c10191a0801403e5880090047638001003d4b8005608022b700b73480360800b11042620803a0800049d1c0ac800608dbf41000060810a75d4d4004008000c7033f24804a0800e87005558822e0807b71005dac82aa080032b1c71a880980846b85000068802208dc15f00006c800c0c9e64004a7264e80006027d6c000406b70c001e1ad3d8006c08063ef0099008014080023b0132f8804c307bc000540800dd50275b88038710a580106080efb3000fb480e60802507092ef082f208182390003b48096080038b1590c081460803635005794801208001df4c93108036080700f00c85c802e149748002c032cf000a0080001f08009d90801f100140803aa5000b4880700800d3f00c138822416ee2000fc0247a800f4029a000014080091d4879d8802a08004b116934c803408008ad00d194800608006fd014f10800679ce9c00e40814e13000e1c803c,
  0x35d47c000c080a4d10083bc803a6168d8000c563e800006087b1cd00003c80d484a13c01a408053fb0248cc825e08c405d00005881d80c8028001408d360f0000508016048c3c0008055b04005a081069300140080180801edd01b23080a60800ceb08046c80120c79e0000e089851500007c808402aca400cc040f840010085e6570001bc804e1f612800420800d850018b4803e0813fbd0004d881ec36eb700010080010f293d90802a180000d14d714800c07d0ac000c0800f31001cbc807e21aa70004e054474046403d3ac00fa0805a4d000cd8800808011d7014348800a08005150203dc8032080010d04b91080540800f7f26e1f88006080e3d10002e480720fa6580028080422f0013c8803c081437b00063081e6082554d0000b4800c080006703bb2c801a2e78780006b423840064d1283c00500805e8b0040f48028b315f400ecc2270c0072,
  0x802443032ab480540814485000e048006048828002c08008710129b0801804c2e0001ea327fc0064080268f0b105480060da2b00078080319f00402080260800119014e948006d5b048002e08024b500600c808002b16c01660800083a01220804406ad78007204ebcc03180800acf009f9482bc08000ef164a6c8026122380001e08001b100925c80243a0a2c002a04d698002808023350219a8800c042840002408101ab0007988024048bd0000e14e21c0010073cd40032083814300007080880d5c00009e082060f00016c81360807ced005ec881e6023cc4016e08000a71446f080840440880026147134004608000fb013fb0800808c5a61000040804c080139f000f48803215005c012675908800e282872c02f407aa6c000c55848c001e024498003e0800bf52fc444801e0800199080037701b2c1004c0229980002,
  0x8024af02a258801e666aec001208ce080012080238f00585c803c08009ad04d724800853d12400cc0a58ec001e2de69800a00800d3d41902884ac080014b85b7a0838e8107d400060800065126b588006085e175000294807208004191029788038080327501bb48812a0824439000864801e08007550022f8800e05548c00160809b9f0054c0801a080143b004c54803a15b928003c0800e210011a08024080134301a1d8802602054c0016057720002c2b51580024086e6c50000408006034e2c00120803e3300cbf0803c0800449014948801e0801253014194801602373000180800a3d023b808032080baa30076f480dc03f7bc008a08006a12b2e70851c08006f7015798801801d4a800b40bd78000620eac9400640800cfb03d10482b402d874001208020ab00bdb88060080079d107a2880060d01fc00280808c5d0014f4805601a36000540cff98002e,
  0x1ef768001810435800fc08cdf001d656c86c0058080aceb00041480c0080c10300027c80424e5430008008272e100053082b6086991d000024827c08005033d7b5c800208017f500c1e8805a81fb1400360800c312a978880e402f5c0000c058e98002208007e11f6b248014150b2c00040800493621e4c80020804be5002ff0801808016a9275c00801e080035f71c524800a086ee3700003080201b2e70001e05641400be0891309000078814a01b33c00720801625001740866207c06c006608000290b50908040082009f0001508038080030109e0c0802263e2ec004a196ac8005a45625c0004080013d06e70c8008080112d004f4c803a48142800201110e800162781cc003e08008592a824080280807efb00051080501e6a30000638363c0004080760f000fe4802c0859c690000748010080007f080009d0b6bed003c1d7ec40036080008908003df01a4610024,
  0x801951029f84809a08001b1827b38806e0803bad00136c801608015250077a08024080059f08b128803e08092570003748010028df400380803cc7005614803601d0200010080027700f180816208d26a10000848374080af4f000724800a0215400008080049d0d9a30807230e5b400060247c000360807e5500e8648082a68ed000242f4f18002a037644001208000f10800305092e510068085672b00004080dc097318b00001880d20800347012684800608008dd0431e880a8080711500d338815e080019908003fb028db500163f0660009e22f90400a208092f3000820801e233674000c336764003002c1640396080025f01514080cc0af1c6700000881d408000df08d680803a033abc003803e17c002408004a3041cbc801c08d2ca1000054800c080055709ae0c80020800815005b00801c060978002c080402b004bd0801025d730000c080d94f001a28804e0800d87003b4c802608021b30006d080dc,
  0x8017a50147488020080001d250be880346aeab000300458d0002a080015d0aa2ec80260800d7900d5708084071858005a230f7400164c50d800b0080f2090013d88030080014b01e548805204b564005c0853d73000044801026ab7c004852902c01fe0c8640004a08176450004dc801853a3ec00541b217c002405922400060800fb32390008058080439300ec10842e080058108005bf002dad010c0800281010a04813a080086935c128801c1829700002081c8c1000874805a0803cf10017a8803665f7140010338fdc0056080108500ba4081061ada2c004e8c9cb80066080356f02f8ec802008044f90061b48046080085100840081e887b6f0009c571558001608065a1006144806208348650000b880640800a1f0063c0807ecea69c003c2cbaf4005608014e7008de080300800aa9018f4080460800acf04b60c801408007d300ade480a008276f70000e48398,
  0x826db5000d0c80fc61445c01d802258401f2112b480042080055d00a6ec80ba0800b03003b4080420800b150068c480f208cf4800244e7c10000c50b74800ac0842a3f0000608032080083f00613c802a0802755003f38802208570230000cc800c0808a4100111c8008208034002e17a8a0004a678c14024a922c980152080051b1a6614807e03db9800660800a85072a24800408174f700024c81bc08027b300afd48192091ed802c417b7a0001ab0285c00900805bf30184c480480803ab701da7480480840fa900019480424bbae8004008190d30003d8802407b720001a0b8720900000480240a0cc7d0000148022080080f2ee720807408227330006b8800a9e7dd4000e020e480060080004908003d706399900ee0803277006024806e09feb001420f5eec00fe08a1a05000070801208187390000d4800a0809ea10001f880620804b43007c2484b408007ed07d28c80ea,
  0x80664700229880087261b800a0080026501abf88014080034706fe5080540801c3d0030388018080017faa39d880420800a6101183480060c28580028346278002008015d7000cc880100800be17a9f58807ecbc4cc000e080042d056ba0800a02fd5401260234c000440805e3100a52880120523fc0054080012501e37c80421b74a8000408002a10184e0804e0474b400ae045168024c0802b3f0180308084052818005008fea11000058800408006830078608014082053300009880a20bcc8c002208053fb00063080320802ea504033c8004c923ac007e58e4c8000e0de84400fa254508002c0801f0f00d82080a8080fb4d003250807008013df001650825e12aac4001e0803dcf000d388092080071f006fd4801e08024290c51b880120803e87005a7c8028080081500fcb48032025cc0004c0800dff017ec8805606f86c002808002a504197c801a205f58005a,
  0x4e738c00261b1fc0001e1b5c2400be019758003c080207d10e870804808000ef072780806208812c9000064801e0803ee7007a80802a08dedc700001c808808000e301a13c804a0801597006238804c08005170778b080c80802fe70571a0809c438818001c1230300030058e30001e1ede6c000e080ae49000bc88018080351705bf5880a2880e640004080637100039c82e408008ad0207f480e2019d7002300800191008e30801eb036b4000c01c984001e2e0ac000100812e2f0003608096020a0c0018080e41900117c8102388ec0001e042b940078081069f0022ec81da080015108002b3011fa1006208002e3052f34802a01d75800d6080003d0a0ecc80360800aab03ff908032990074003c84ea1c000a0833e990002408062d00b7402aa080269b00c2b8801a080141b29389c8370080501b00f0cc800e036cc800ba0816af90001848042260080001c,
  0x807dbf0011a8803602020c009a0a549800500800cf76846988024474b500094364ff80002080085d47cb34808a080314b00085081ea139ca4000211a29800044b2cd0004a08c82c900004c80240801d3f0007ac80de0800d03087b68816c01fb0000a408e61800c4b870700536076e74000c03b81c001c0800095ad13b4800c0801af3000a148012080098923ecc8801808004cd043d58800c0800481004b308030080614b00039080620802c0f043774803a080002b05b758800e080232f0032e482140e8af4001808000e901620c80145ed81c002a020738000c4491b00078185120002e072444002008117d1000244805a0800827002170801e08000e5080025f0261c500a016bad4004408a30270000748010087ea5b000024808a080c98f000378804401a770004e0804f250057348048059f74001c1f96740014080013306a18480240a98f405f8,
  0x86c80500009c8008684214039c0409dc046870fcfc002a080012543130080285d1590009cbdaf380044663010000408000b308000c7197209002a13323c001808028d50e6f1c802a08001fd00ab90804408164e9000248808208008710161648014080caed002b24800a08078070002b88048058908002a08003a10187148038080215b075f1480dc0868dc5000054802cd0c22c003a08000fb09dad0801e0803a2b0006cc8018080011b030dbc801e08006417df5f880181637b8000e080017b080040f00f74d004c08005abc6203480501966f400041ff6a40084081300f00033c802c0800cf1010cf4800450ec5c005c09412bf00002c80ba02fd280262080147119b75c81c408071fb00067483be08001a308002ab03dfe1004e0809d55008e1480bac3d5f0002608003df0201bc803a08011830130b0802c0801ae3027de88076080220f02f67c801e081539b000cf08006344ab4005a89e2f00018080f8c90004e08044,
  0x8205450002708014065af80006b628d4001e0801ca50087e0801203a49c0016084f86100003080a408003fd009788800c0223d0005e080019906c8c48060080015d11f724802c080298700311c8006080101f0027b08012080eb61000cdc8016080006115e28080360800d8100431480086144bc002a96b530005a7481fc008a080009708000d3067439003408003fbb4738080e4080346906019884260800469a1019c821203003800ea080064d002a7480f608000a308002f90256b90022080187f0045548032d282600036080249b001dd48028ababfc007e08048970100c880560839fc50000bc80220ff798006008e6ccf0000488078679b78002c03143000101d451000120802173028af4800808006170a495c801c0813f6900347480140814dc7001114800a715ab800020802d610021d480180800f6b004d84803c03b444005861455c00e4080215915b094801208076030017a0807408032170049588166,
  0x800d2102acc0803c0800eb7038fe8838c0809fb3002cb080180800265d85800802e080138b0eb80c800e041c48001808b8df90000388048080076103ad6880402326380014080099b0027e0800408a402f000048803c3709200006085814b0000cc8018058254005a254fd0001e0800869002b148098505d0c02e20812cf1000380810002fb8000080705500010080004708000652423d1004205cdcc004e08001b72d5430801471e1d80076080082703690c811c1d3c0c021c123d1c010805780c002801ddfc0054080345700093c80060c430800500b09cd900000880903e9a58000a080094d023c7c808c0425d40028080079d2ab9ac8012354198003602a2dc00360800e8f0d2720805a1913f401b008028510784748014025abc004e0845833000428800c06b8f0004813676000e21c32e406608783f400320834280094,
  0x8a916f000060801461bb48001008000bf1befb880a21cfc44003226f090004c081c43b0002e8832008008db1632e880060803979006c04800aacfed8000e080597b0069f480160a81b0000e4f861c003a08a7bab000060801a1b0fac005a08077e100120880420807c7300097c813608001df025098811c03821003b8080003b063ba081d608001eb00bdec80841f3a6c000a08005cb007188806014efc8006608000c508001af1c4f95000e08016db004c108046045e4c00120800269cd3ec0806cb8a358003c0800f43001b308026080357b00046480600800943aed5ac802208002f5011a60800e244a5c003c0484ac0066038fc00058d615b00024080279d0a3a58804a374774001008001df00ffe4802c080a6c90024ac80d247f558015c9948a002c4d8e67800d85b7198017a6cf59c0016080cd670014b88072080016f80ac24800c08000c13b130c8066,
  0x4650c400f411a36c00480800971139aac82d8080232700326c809608029d7008f6083760800e950d407c8042b7c0f0004a124dbc001c1e2874006e01c8280030036bc8000c60d0300010777390007e0801f670061ec80a47337ec00667fec20001609401fd00000c80020a3b50005a080014b080026900cb6d00040800335061f2c80d86de6e400f603abd80020131a98002e081dd5f00117c80fe08474fb00008080300804f19001d6082c8080051101a43080080aca8000c601d3a4018c03df84018008000f114b8dc803408007b5188724800c19980c00060866673000030802415649800540803d73000720801808000df08002bd01cd71002a470dfc011601bd900136080059f00420c803008291470003fc805c08004bd00a90480160800a815f520080600adac0019a0807d1b0005b48124080011903a62c8006080079d009a9881047756300088,
  0x80063d37edf8801e08002771fd6dc80203a1aa4007e811240003c0814add001058800408005150507c0803c01c6c8003015bd78000e9ea6a400b449249400420801979003020800408064f900faf8802c0830a99000080801809fb011000010802e08000713404ac8024080429700039c805408002ab172c2c80060202c8001a2b2a3c002240fc80000e081c975000e2c80349d8e4c035c0800c111e385482a001f0dc044801deec001e080b5a3003f78800613355400140801a1105a68c801c080276b003ec480801d6dac001e080102107d9b0800a093e02b00003c80440800959008a94801e080078d082df880100803edb000798801808019fd023a488006080348b003294806c096a5d300000c80320800eb90a1ce0803c080222103b0c88012080a35100044c807003549c0026080552b005cf88070040ae800304c9fc800f2080562f000f44801c023064003e63b6800066,
  0x82c68100051c801a60c8b000063c995c003c08011830019b480ee155d300020080005908001fd2205110028080004f058f208044080143b0231f88018023cd8004e08002dd005d5c80720730a80028080883d000a68802c08000e364b700805a1fe934008408006bb4e4d8c80be8f7ac8002a080013908003c70233f5000224fbf0000608008ad01000480b219f200030211ea840124080013d023604833e080065300ec18801e17b31c000c0800511002be4801601cb18001a080217300222480763821280018020fe8008a0397ec0020019e34001008026b300da7c80180816d5300042c805c08052c700237480820808e1f00031880787f1268002408071e10004b080080801e490009408006080a397001f0c809cc3d8f40022019c980092080051512d96482d02168e402e6094e9e700001882ae0802cb3047b84800c080059f03ada480460806e330036d8801e02e644005a,
  0x24b40000608000d3080010707c975001e1982e8000604b24c00260508600006284d140040080015100fbc4807a757ae00004080792b004098805a0800617003a4480560803fcd0003b880180540680010095238001408003b30244c0807e080023300d73c804e026f68010e0844641000074801802d05c01b6080232f00db10855e03856c001e08009ad22bf388004080e6290007b08032080689f002c8c80220800cfb00f8888032080153d0186c4800a080c1e7000150800604a274002a70fad0005a08000652d5e74801e080005973aa0080625a67dc0022750018020a0a82e4b00000c809e094768000c07c85001365b0524003c081b91f000f24801808000f101689c802c0800f31006ca4800c05f9d4001208019c716a84880bec5396400620801d5d007be88172083b0f3000294802a080aa95000390807e080123100299481140800065034f8c824c3a3d0400d8,
  0x2e5f9c00549766a4004e25d1900020ad4970004e08014590aa08c80484553fc0012080195b00a4608016617a6c00620ac5d000280803ad500456081681b3a5000f00816b1700069083840874cb7000078823a3baf2401020961b73000030804a080059f0f60648088219a5c004208031a9004188802c0a25af3000010800c080017b034198803608018b901b1e48054292d74001808016ed25a344804279d2d0000a08236ad00042c80426579180038071048000c080227f005db080c001e130005a0802543001fb4802e1291200036082bf4b0006e4803c09f8dc001a252e48002a080003b2f661480120847e1f000190804008001f7080025f03fe7100f008008f9014fd081dc2c030801cc33d56004500264c0003808001cf8748d080120801d95003754800459c1cc006e08007d304f2088076082f2df0005dc80080800287366d5480420f78e80184,
  0x8095890051d480060805e57001f28802203965400560800cbb05a6f880f6082db29000424830004aa040130080066507b6fc806e0800d8d00a580802ac7a3cc04500800aed0152e480340891d1500003c803cc7ef8400020813c15000908803cdc28b0000a0801085001f448078080013907286480140803191000af4801c080153700e31c8036080230308202080140800d3d096808800a0800e9b3e3f048060080026905f94c80c017465400a22000007425b20801a0eb49c002a8cbaa8003c0253600034080de29004158803203ab1c01c601c218006808020ff04c6b88088080093500cac8815e08070910023fc839a197aa800360fb5ec00740800fd91161ec801c08000b511eb84801825f08c00560803c43037630802a080416b02b304804809c224700001c804c0800611015abc80c20900627000010800c080022da151c8813c06a6800018080006d0800329021ab1004e04f2e4004408005fb0566e4801c,
  0xb733c000808009230041d4807608004ff004290800208053950014bc800a080014b080025100af3900600381d8001a03308c0004080037302e14c800c7515fc00120800761131400801e080075102387480020dafc000160800f6b0064bc800c01e63c0054080028d00825c800c83a32400ea08391f10001088006080020900dc148138080247f0080dc80205e154c00cc080b687009b6c800454d73400aa07e5d8013c01ddc000d40800c9100d048811a0b7074016808009e301c94c807606dd5803680801fa500ba8880122ab8f4004608010b11c1bc8804a29e00c007e1019680034029970001e07824c00261b02d80028097428008405b530001a08004a900c4c4814e080002f060f00801205d87c00b663253000ac08008bd1c387880540801edd026e50808c081db210018c880240847873000070801c080002511ae28801208000e3080018d1ac1250008,
  0x2848740012ab54a80020080067f01113880189da39800100800b1b022c9881ee094ce401e0192c94009a080d0810034c8804403d4f00096032474001c080036d07794c801808054710003b480260497f0003c33e668004808037070072b88064080033b081c60800c036e2800ba085b8f500003c80a81875e4000e08013f3002fc8820a64906400c4080201d000b0480320581d8005e0802a0100081c800e161f90002e080357100b22c80380800043080041b0d053501242ec08c00d40b0e84000a0857dab0000c080140801b3b04f5c8805e4858bc00480800125454f5c823008011d7020d8c82440811e570005648008080044506b77c8028080090700e2d480141dc1ec00160492f000300805111007470802c0800bdd0022e8801c0805a5b003840803208094630002bc85ee080020939d700805a3cb51c0004cb8b2400200e3d1c00a808015c1000b748034,
  0x2a226c00a606c330006c092b6930000188042080024b25467c8078167ba4000e080078b002258801e08003ad021e54803c0800823d8e36c805a185f00001e39d324004c0808d0d0063cc80200a5d84003a60004805a01614180056066c8c00300802d89000e0c80060a4860002e080006108000df044f7d0054141fe400ae080089b00ffc08078046a1000a88a0480000208a783f00003480a60877f6b00015080923b3f8c004e8058b0005a0800a610e156c80166d941000c80800097019300803a0809c110042e48006bf3b80002a080754d002094815247955800f0573ab800400800065080035f02bc9900ce08001f3434e548174080032903cdfc801e34e928009a01f68c00720800b99001f5080b42383c80002a0652c004e0803a31000d1880601748a803962365fc004c08003710118bc803c93a8fc00603285cc0078,
  0x800a13158ebc800694d7f00020080c659001270801e0800bdd00b66c815c082e0ed00007c8010080540d001ac480060807e7900cf30802a0642b400487387d4008a40237801a03789380088080c3d10001c8802604d644000602525000480373c0006403f408001e20e11c00440804a45000c6484c6080ad5f000618800c08034130154b0801a080ce51002d34801e0801c3300b5a08006047d5c00be022b4800180800c83011ec88020050ca8003408008db0024c0804408014a1000ed88022080092500fd44801e04771802e40bc5d0019e08041ab0014bc80cc02eba400522d6408000e14d38c00840800e1700c2ec803c080033500724c80040803dbb02373c802408004810126248090363e3400780800745008844803208005d100a0b882401b70d8002201ff14001e03e7780006092a3d500003c800c0823da900008480420806c35002b5080aa,
  0x8028df049d08805e080a4c500534c801e0805315005220802a080ded70006b480ba081ee35000078801e0810aff001374806208396a30000988070080294700d7288360080019908002390334f90050080a3e70041188012100e3400120800f531670b0806c081392d0003b8800c4654600040a493a000120bb77c0042120498005c51ff40009a0800137012e34838a08448b700007880a40800827591e308060cb90300094877c08004a0836c5f00009480280b409c0030080405d01efb4806e080007f08000ef38592900520bb1dc010408101bd0003dc81480887f1100003c80b66d2a0001c0513d80002601c13c00104f7d5400120800293041c10802a0558cc001a080026942321880e408107290001a083c4061848003e0479cc001ec18ce0005a02185c002407678c00464b70f8013a0bee519000004805e0800dbd03547880d81349e80012158cdc003c,
  0x179b8c005608010a55577b080120201a40022279eb8002405d96000061bc6e40054080e3c500479480b63bce00016892081003f659000c006a08030d1000c30801e08009ad61eb1c802a0263a0008c0804859004ef8801204363400de080062f002ac8803a0804d2700846c803008551e3000084801820af24002417d96c000c080d757000474809e080281f00c45881f6080045d018eac80020807bb3006ed8801e050dec000608001150152f0805e080017b08004d500e425005a595b60003cb658d8002a0808bd9000dec80600800097080020905ed95004a44008000720800fbb12ce448040080067f0e016c80fcc9ae2401168e3108047e084aefd0000548038055a240006080006508001c949b6810060080263501234080220800ce500267c80140801693096e5c805e095688001a080015b15de2c804c0c31a4000e13405001980b3f80009619cb4c007e,
  0x808951000960805a0800a67005b2c800e08018eb001250801c8879e800301a76d8003c0800df3001e00804e08889070000fc808408000e5026994805001d86c00b808fba83000024803008000bf080051b014bed0096060e40006c08012b909c2e880020808d2300e74c8030424eec00481fb2e4004c2a78240024095a3070000248006050e3800080803335000d8880480d7668003c0754900028080017b1726e0800c08048a1000dc8802616105c001e080011587dc008090476720004044df6000500801d35026e40802808007d30aa79080cc2246e8003224bc3c023a92fb0003dc080116309b11880080802c4100158880220f3ec4005a08026d5031a40800211d13c0042080099b028438800c0802795004ca0829e14b67400260692f8004e08260a1000214802a162718001c08000350cdfb080063696cc006c5adfec0008041f140040,
  0x1b5b00006084285d00026c8028080818901476c801808cfdd5000024800608005ab055fc8805a01f73400540a515c00fe0805f3b021f4080e8100000db63af0806e08145e70003ac80dc45ab3c02c008020650043dc806c099296b00001c800c031244004c080020b080028303a495000c0800c5f0021548078080130d0c16a481fe080661d00075081c4080019908001cf01aca9007808032f3058b08801e08019150124c4802e080013700bf408036027a5c0092080006d145eb0804008017c9028a1080446abba8001008060bf00e868800e08030850004e48024090476b00002c802e1146d8003c07203000360800161082c14802c0815d49001f0c80460800b8939390080503a8aa0001e154c7c00b408007d308e5d48124080005902b6a4801a0800377153ec080284c7bb0006c080035b896478800602d4bc001e0800c773cca5080062e02840026100006d0299988082080025700933c84e808012bf022384809076793c0052,
  0x80c635002ba4833cd07c3401740f5394002608042f101b4f08058080187f240ea08090080001f0800139279f01001e01f7f4002c081801100037c801803babc0010415d04004a02ed080060249b48005e080334100b22c80200c0e71b000004804608017b30282c0802c083bfa7000548802a08003970e0204802a08563ef0000408058080034701bd50800e08018c700559c8088bf10e4004e080058101ff3880f20cf79c00964def18006c080dcb500086080241e7c780018080074f0049b882d608079401500cd654018a7d69b800140800287025ba0804c14827800da080181d02938c818618dcb8001049f878000e19f0f40016100001110a9a0802a080143b28e96c800208b208004008002930c9a9880a20800c6d00f1a4802a08005fb0113708030bfdc90003008000671b879080a2893604001e08006171635f0808623f1ec00400424d4001a,
  0x80062f01a4a8815008000951be0b8803608004fd015c9c80540801471034bcc803808038a703aa9c805401d0cc00a2080877f000988802a08047170007f4801c080394d064884802608071830002e0807e0800185056a4c801c034764001a100013d3ac79880281c7628000671b0bc002c35a454019c08052c302621484d6099545d0000208034080164f1c2f788044b947f00126111d34002e0c8fe80066081e0a9000c6c8032031498002814ce6800081fd9a8000a0458f4004a0808f65000d30804e0812bd500178481b0119f3c000c4b825400040800a3d18927c80547ad33c002a08040b100202880060808851009b64802a044c58002008092bf00e8e8800611d9ec000a08001d36b3b68802001e62800240939a69000010804608005bf119f9480200801c8113b08c801c0802f4d0006e480540800f0b2a73d4801e0800de7011fe880fc08001c108001f30140d10182080081505970481a8,
  0xa356c00142d089c003a04c3380086080277300afc4805e08007b5141d50806608004450056f4802a0805c7d02cdf08044081963d000a288022030384001a08016e5006a90806ccd0fe80028080031d1d8578807885e8e8040a0227b402d631ab48007e0803383023054823a0801c8b18d1f880540804c55001b408010069a20001208004c7069e7c800c200a24006092bfbc001201b180002a0800035080064d043a1d00500847d7d0001f4801c07ee7c002408005f3004cec80060a7d00002008ccd39000040801002ee600042023364000e9d7200000c080dc6f0027888016041b5c000607b990008408058ff00c0a881101784080154c5b4a003140801e950151a88372080e5370052548016080263f0169f8801214345400660c11b80012080af6d00987c801e08021411084c880060cfb7c00140c4ac6d000004802a080024b007fd08004,
  0x80f2db001adc80140800d874e566c80367cddb80004048c00006c08028f7066558802003e8b800c60800e8f0045c480f404fdac0240081728100120c811a0804297000e408012c89394005c4c73e4000a0800a3d001a708038080015102c020813604b84c010813aebc027808009050a5f2c801209feda900001080100823a8f000090800eb694ec004667ffc8007806883800200801a210150c8801808000710234c8804808000c50aa258810616860c002008015c1003a4c801008001d308002c501737d005007c2040012106b3800cc06caf00184055de8012c02f850000e0801dc5000a2480f008023f90007c48082080020b53b590800e08007c31fca9c815a0800c6d0e0ee08248080e683000170814a0809e330007248070082ffa70000b4802c0c5f3c0040080050b15621c803c34e12c001a08007f7001e38801c08005ad0094e080026ba1cc00781939f4001c,
  0x13d1f4009a080062f6c321080980803b21011800801e0800abd02f954801e08004cf00435880220808ac10001ec805008052eb0236fc803c01d564001e1d7890005808002a108008bd0057c1004e6908ac00143df0cc000408000e9080057701fdf5003208001a50e3950803a08004490594b4808c08073930069ec800c08023a700866c800a080259f0d82b8805a166f14000e0cb01801e40800cf7005ac081020800065080013902aa4500aa080044506830880c0081482b0034b880100803437000648801a08003a1435c2c801c0807c49000e1c824e08001d309e2408226080341b018e64804e080033501c818807a7c9a8c00ca05487000540809f3b00541880a408038e1000ca08016095b2bb00000c803208002778addf0801808007130522a0801029e980001a08052b1006b6c8216080052f27caa080f0460540001c080e1d1000f18800c0804e37000630803008000890800209114511000c080042507bca8806005e8a802121bb3cc001214e990006a,
  0x8000ad038270803a1a343c027202094800b20bde4c0012213f90001846ec60002c08004c18120388024080130708158080760802e3700197480440800119080018d02aecd000a08016e1017598801894e52800420836a630006cc8078665b5c00a4080fe2f0029ec8012080768b002f4880844df86000fa2caf3c029a0800287080044f010ab9021203d0f4001208182e100167080cc48e16800061a1d2400283a4bbc0002080354100e3a880462238b4004a080314b003538801e242f8c00ee8dd5c000481d523000303c26d000d2080024100ebd4829a08004091ac5388002080585d0054748012256af0000a081d8af0002dc803c08013eb020754801805b5e4005008039a704717c801208007454064b080360800d81007d748030032eac002a4d0dd0004c083354700016880d408034570362b080fa0e7fb4007e07a280047608018710891348018,
  0x8e1a79000054802628ddb0008e08073e70063cc80080800a75001abc8238083c34012c08008bd0086c4806c0813f6100020480020c4040000c022a68008a08022090148ac80121a1f700052a827e4004a1e08a8007605177400083dd2cc007808000ef08002410b4e9d0082260958002608080410006ac82826e49e80076355734000c08f688f00003c8044a05e3c0010080365301ad0c801e08012bf010b90817c1b74180060080067f00cb4881240800d3d0db8708204080064137fa88806e08023dd0391e480b4a312dc0048080679100049c808e0338e800660800dfd00183c801e08007ed03b5508026083a4a70000d4801608007270a34b8808c0801b9d0dd00080820c36b4001e0805d5b025ec0805608e575f0000648054087c585000094804c080276b0134ac824e080629b001ce881a808017f509115880da087fa05000034802a08081b3006ee0804008009e30506a080780805dd70237908020,
  0x8104890037c88062191d640022080f3770001b0800c03dfc80024140370005c1000011be7528806a87e814002a08000df194d3080f2080d1d7000464805a081eadb000628801e085d4a5000044806a08027d1018f1880243082e000924dad3c003405550c009e08004091e1e2880a0814188003c080bb3d0005a080180802485000b1080080834de900026080be4cfadc02883d262402240800f5b0030c48016080003b2824e0806e06c7b400700801567000d8c802a081b619000390802408067df001608801203693c017c01f97c0072080014b45e7b880520803e05002fc4801e0801d3f0236588014080025908002dd0366410024080260b028208805a0800a6700ae4c808a0800aab26477080c00811f39000f5080823e18f4002a359a180030080010f09efe8808008129d9001cd8800c080010d08001bb05abe100720848fb90000a4803602245000a0080003d08000971700d1007e08010f32e4ff4838c08006790028cc8070,
  0xa77720000e0efd7c00280801b5902cdb48014080422f00b9ec804208011f50170788054080296f0039a080ca080097700780c80bc55960c004608009fd0dc5188042080314500e49c801a08003a10192708022080026b00b364803802dca4003a080528100031880140a8b00000a0800761006024807a027068003c08001ebc5ca8080dc080329f05eb1886f808076c30002488118080230300be98801e0206dc00240df044001a08191b9000910801c0800bdd17bdb880380545c8002459ec00002808021f5023eb08018080004f26dd80800e04430c001008007b502837480180800bcb00c354805c1884a4005a08e4af900002880303933f800180800685004eb8801e0800373b3d16c8012080076d10641880180847b31000038804c02c3d000261c892c008e08000d308001f70a0de900a2081068b0001148110093afc00966a095802b005425800b62701c4023408003a101bfec8016,
  0x6b42b8000e08648c100004c80ba080132704a818800a081804900081c8038046d540028100015100b814815c15fdd400e60e89f0017434835800ae08005f3004534800c080009d14071c80ac1b5c34009e0804879013a608012080020b07920484f0149964001a08009770021688034080285b001680801e080003d2a993c801e08bb0d3000078807238f364003807ba340094049fa4000208106610007a880a80800f0b14fc4880180213f800480849a650000988040080026907cfc8805a0ab20400480277a4004849484400ec080b8c700a73c8046040a400054bdbef800d80812c1f0006788020093cdb70000288096080125300312480ea08792530000e880be08003b900b88c803203f158002408000df064f008070038b2000b0197b40013c04195802f4029d600260622b20005e07b75c000208005bf0051a0802217f4cc001e,
  0x80d2fb0001c8802c08004d5010010802ab8f06c00b208003cb3d02a8800808255eb0000c88030080a6cf000238801e0c43f4008407068400ae08008db09473880280802e9302caa881ee6211940316293af00444080013d080019902b819002a392e8c000208000bf08000d30aaa1100400530100086080f99d000134801e08946f9000098800c7030900018080a55b0002c080340260e8000c5154c0001e0801ce101e68480200801541005a1c8010080b8d5000384803e169228006c524bd0000a080044f0176c480260801105054e3081e016781000e895baa000e6080393d0007e481840febbc000e080014b02f6908096025414000c240c1401c20849987000248834c0804207015e108006099f24f00002480080198dc000a08010bb4b34208008080002f080004961d871005a3b9d04001608008cb4fdbb08012071ebc009604ae2000a2080050b554004812026b2540012,
  0xd7cdc0044080024b03f5e4801c0807d8f001e3c800e0805803006c2880b80800b11014cb8805611e1fc022008004a3072fcc81e2020d2802702260880240181f280064105900003002b6e0002431c398001e474a5c001a0d4468001e080022305dc648012080166d0c6d5880880a1bc80024083a90007aa37eac000a0858229000228802adbff840012080007f08001cd058d110014080025708006f700cae9001c022bf000200a65700088080038b00450080480ab810000287c89c00160800011326340806cd18b18002682d00c00dc08005cb003c3c813e01e408068a080064d0251dc80960800f6b0a4508802038ebf8000608003550c9c5c802808072a3000e4c8020751ab4002a471988001208019490013b4801c20d12c0030080148d0015848050080ff850052ac804c08931c0080080063d006a6c80100800295037a7c801e,
  0x49173800e45973e004c0080149f000c6080505a8e0000160800c951c33ec800c044d9c000c2a3dec003208000e50189408004080013953b9c880500800b2d4ee60880040804d650065108044080005908000e3045f3900221042d4001a35b6f00072216e2c00540b9ccc00180bd94c001e280948000a6302c4008a0801e3d001ef0805408ce01500001880e603dd0c001008015113422f480e607193001f808092c5001f6084ec138428021a08009a3cd4fdc80080804f07002954800408ff1c001a165b48006408006c502df00801408092210004888004025ef000265c1d34004e080382102b22880220800b510080c480240800d8d00290480020827275000cb8802e0802c230060e4802a08017e92687e880960800f5b00c4a48012060e580050033238004608159c1000f54802a0bf748004808128dd003c48817a0853c2900012c800208000950ba9b08016,
  0x26e698001209269c100000c80141ece7400dc05c73c00060931b37000018802c0251b000100833700054080191b086b6880380800167080043f02ac6900040d14f000420809d0100062480a451be6c000408064010056ac80480805c39005f4c842e080008308000890288b100dc4f6458002608002930083e4801e08015650015b08030080079d004150800408001a500af388062080122b253e1c802811a12c009825675c032e56656801440800493009ae08080085eed70000a0800a08176f3000384801e2980b0000e563834003a0d7880006208bd28d000064801e01a68000a808090850004f0800c0458080040807858003c0800b5d6e52608012080f8650005f48098082d93700007c807c080001f08000972a56f5001e41bea800200aa708000a08001af00c86480c608324170000488204065610000e0b113c00ea021dc000065af5a400fa1ac4c000ec,
  0x898f74017a080006d38946081dabfc43c00141092d4003a0801b9d00783080142950e8000605cccc00341000011c5a59480d20800c6d05c2b0800214e48c001222d19800f00806b5f000a2880a805bfe800cc08280990000e080fa01985401dc080be93001b64802e66ec2800324ca264002e080010708002091208b90014b73e50000c084b08005208121d90001ec8012591810003e0817ae9002024803a0d4220002614008c0058082e32d0000fc805403ee5c001a08234f500041881c20801faf0007548004080035f00a68c806c0800b5704257c804a45ef9003c00800833057830829a080121d009d94800a8b68480008059f4800700ff7f8002ab68eb4003002808c000c080038b03075c80500807b3700594480100aba440054037524000c052a640030146cdc002008002e70677a48022080028d084c788048,
  0x1106b8001a0800ce300eb3c803c8a4f6c005a0be028001602799c00800803a1f000b2c81924ef7b80246039ba4000451ef4c0002080004f0d77d0800408071510005b88062082ef5b000374803a0803445001d10800c0808d5f000288806c0502800032080470500c83c812429a7740024080b647005c648056c2fde00022082c69900009c808c0804549006f4c81bc08002c5a33c1c80160802fa5000ae0806c0802dd3002b6880300809c67000f78818e0801d2300334481f05f7b7c007809c633700000c801808009891a2f44800e06c410008808003b908003d700a0e1003c080013d080043f00d3f9000c01b990006e08025070d988c803a080b0bf000180807823d030023a01cddc0024080020b00be5c804e1fe7380030080002f08000971141f9000208015371bc94c806085afcc0072071c90002a08005d51345e480060520300096080116f01a144801e01a6f80028080249b034b488282,
  0x16137c01348f68dc005a080a649000790804c72aa58001a97390c00c00814c810032548300080261501d07481380808df7006db482d008015b50227848046080016f0800409013e19002a08003ad006f0c80120240f0006c05e6c800966435fc0096080011904db20802008010790184a080663602e401000800be101a784801208013490016508084080024102e7e8800c080076d1f791080260800b030019b4802208000710d68008014083eb6d000148801c0b0be0005c8b50b80012080037300826c802e08046df00b718801e3853a4001e08011c301b33080ae08026dd04a784810a080052702158082d402a2b8000ca9b2400014087651f0000e8805e08013190295ec8006162810003008010b138c3108080102c50001214e8d400400d28c4001a57da38000c435580003408028bd01225880480800e1d0099a880e6080074f1e93d481721028e800680800b8d02c9f88088,
  0x35cc400180802e0102633480860800b9308c01880f60865fc0618080085f18f334800a0801607016518800237cf94000a829bf0002c0804511001f58801e107b34000a0801f7b0405a88042080146f038c3480260a806800401916b80048080c7bd000408800e0800cb3009a64802e05d0900042080028300765c80860800aa9027b80803c0aac6800042d1500000c08c5c8000c080205f0cc570804808016b50c2f40804e080477100033c81740800d69001c2c8050087ef0b00001c803a4740a800a208001b101d64c873809d554003046cecc000208001a52002f0804208014210029e480220548b800b6b2f57c004217f81800780801e8900674880120802033005a74800c08000fb097054801c0800c3108f604802a080074b01ed2080124748dc001e0abfc0001a08157c70001fc800a0b02f8006e01abf400060743b000663cbd8c001c,
  0x8307270004e88004081bb830008d080360808b13009054803802273c013c4e3ccc018208010b100255881920ce3cc004e0800347007328800a080d73f00012c8036143208010a08001af00f17c80462e8ee80062068e1c000a08089390059408042081967500057c8006081ab0002a05eddc009e270e2000a8080a6250066b080241102a8000a2cccc40006086c2d10000788048080024108003b300c2b900500801d9f012a28802806c97800d4081d2790001c0831608e751b00006c8218081ee4d0001cc804839f48400529704d000f0080f977003bd081c823a3c00014080234501dd08800c08028d5001300805a0844207000464804e0805e9f00c53080ca08002577a8704801208006bb00688880200800ec30072f880580800359016c388084093c00000c3d6f3801e80800871007c18806608003d100c23c80041c4d24002008001cf7aff6c801e94766800364b01fc0064,
  0x800c3149b54080560b599400840a4e0c003c08004fd045e8480ac0800e170300b4804e0805dd3002760803008000ef02de4080a208001f710bbac808a03f2b801c217db6400020801d7d07d6e0803c081e9170002a880ee04494c00240809ba1002e448014081dabb000614804612de3000260c695b900000480100801393059e7480183ca3ec0062124fd001560800d69016b2c84603b901c007a0813a8f0000d0807e08010bb00139c807808d4a7d0000648022121fe0002c080444500bfc88018082554d0006c88010080025105d018802408007c931a37080060a06a4007a4faef000840839313000128803a9e538c007e14b2180042080035f00ac7481201038fc00ba01ae80003803ef90007259bea400602599fc003c0858fff00019c804c080006b088b6c80e01fd4f4027a08013f3012fd880b60801999000c94803608044170289d0801c0800d817759c88020,
  0x51518000d608000c70208bc804a057dc00022579e1c0066a05db0001208004a30051848084080059500b46c8030da877c002a0800665003e70c02c0800469258958801008016d90a8d08803c0801ea10bc9a080182b25d0001a18ae94001c1492d4006e3ec7e80066026bb400b4333d540666907e3800160805a9d00abfc802444b074005c0804c550005cc804c0d81ec00320388c00036421bf40016060fd8004e080079d16674c80120800a8b04be88801408069b300424080660800755706f04801c08007130970a480720801c45007098801a14477c005408002ab007ccc800a0805e49001128803c02fd30004a56f0bc025201d5b802dc14dd00024c2cf978002808002b3127f68800c08001c9080035b03b4010006080e9ef0007bc800e2b2a48001c12f7e0002a0801e3d000e948018080ad53005a6c800c086314500003c80a2,
  0x41052406be037338007a08bbdbd000064803a08041ab04bb70802008002f92a0350800a773bd40014029c0c00660777f8001c0800a7b009ab080320800b470265ac801608003a1048900800208043f9002ac4802e080121d325e60800c08001fd0fa458802a080189d00456c8018080006d068514801402f704001e022d2000240d49c80090080156b002a8880b4080023b03049080520800679009204800c0ee59c000844816c005a05b81000780600e001ba08002f91815cc82f608000ef03c50080364979fc01325474f000a010e0f001220800b3f0157fc80660bc3200030,
]

theorem S0 : RSFrame.seg 52065234000000 52065234997502 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100511045014000545400550504450410411551444451154511555010514555450454415454515515555550555551555515555554554555554555555551514555555555555555555455455555555555555555551555555555555555555555555555555555555555555555555555555515555555555554555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065233991808 0x0 D0 7482 = true := by decide +kernel

theorem F : RSFrame.finOK 52065234000000 52065235000000 52065234997502 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100511045014000545400550504450410411551444451154511555010514555450454415454515515555550555551555515555554554555554555555551514555555555555555555455455555555555555555551555555555555555555555555555555555555555555555555555555515555555555554555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065234 * 1000000 ≤ n → n < 52065235 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065234000000 52065233991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065234 <= b) (hhi : b < 52065235) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065234 52065235 RSData.cov b hb hlo hhi
