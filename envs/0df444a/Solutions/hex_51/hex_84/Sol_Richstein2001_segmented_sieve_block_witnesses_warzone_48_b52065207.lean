-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065207
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:02.4556+00:00
-- url     : https://prove2.me/submissions/ceeac937-816b-440e-a091-20f05889fb6f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065207. Every even n in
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
  0x12e868000c080002b08000c50a71c100260800c31014614800c05422c017a03792802280d2de800ea2f3554027a08047510005108042096de6900000c8012080acbd009918800247053c000a2fc7300042080085d2d5c1c804808012d1005bd48048080e8010000fc8018081330f00015c8020082a6830002bc80280804d59000474800c08ed12d0000248024081b697000b1c80021576d8008a0803eb900313c80600801b3b008f44805e05f29800740800101080016f133571019e01dc4400b8b8965c0152080007f032500800c08019150009e884540800bfb4f0ec0801e1c06ec0048083533500020480300ec43c00080800a6f302df480340804f3f006aa4809608003f119fb9080205599f00010080009708003e50256b100ea07e8640056081503d0014908004136248000808038c5004df8800c0810ca3000a608042150adc002466950c005e09c076f000018806607119c002c080023302cb9c961e,
  0x80161b004d24800c0801c99011a64803a3c3ac8001e080b495000ad4808c0805a5b002b6c80c0086125300003480b824068402529427e001f405d338015408000c71ea47081500800a93019a108084082593700007880320800907001b1c8030af5a6c00540d873c002a080465d001c5880100800e9b23f2f8800c080035500a770807a6a62d400600800f1702a88c80220e515800c827b908001c151650008a0803bff0022ec808a1e571800500b5b98000a0803aeb0074c4801e0801ac902a618801a02aac4004e0800fd30016d8837c08005fb003a5082ae154fdc008a08002a52950a0800a08003b301842c80960aa3a000680800b030054d08016081df89000a44803c491f34004a07ef38003608026cb01829c8190875a0c001e0801369074eb080560802011000e8c803c482e7c00521173a800c808001f7047108802804495800a4080c02f0020608004,
  0x800c5f00562880c6080023902f0948036080021d00def0800808175e50005e08010043a40001a04909400a8080f6df0027f480be25efc0077408007f7075a08801808015110028f8802ca7c090000c0c299800488cf458001c08001fd00cb7080ae084ed4b000264804a08107c3001f0080962f372c003c025f3c00180b3134000c0803e770003948042080d7b1000230800a0800529002db4802c08003a902b01c800408002e30e60ac800208000c708002ef03e0f9009a08115450004bc801408007bb005074808202bd8800a80801c550f8ec88260a94ea801f809d358049c080de59001080800617ab4c002a0863a000aa080a7590069bc80064ff8400042b9a32c005e0800577023580802033c5c0001205a5e400423b5778000408006ad003510801e533a3c0020d471b4000a080a9a3001e008012080061711580c802a0802383000bb8802091efb8005a,
  0x80c3ef0012ac84b44fe6e401260805d79005fb8807a61fae4000c08028bb00277c8030080016108749c8004060864004e24e9b800300250f80008323f3800160800829087ce480141504dc003408000ef080017f07331500e408001251f073480267079d8000c0798100022073284004203a098000268a85c002e37ace800c826fe18007201dc6c01020807ead001130803608023270012a487b008007730202e4801008c6c4000c0800a3906adc4801208000a3022bd880540801d1b000a80800cc00c78001e080380b000444803808002576523cc80049b50bc002c126644000a080d709000ee88048080366b000438802608095f90010848004075c5400080809af7000244807208009351a2a9080040344e800240800b5d015a2080120a99d2900000c804208552d3000048801e085375b00005480428651b8005408008590133b0800e09144cf0000448046,
  0xa675240034083a6fd00035480260805cf90280888076080749b0016bc800e08008cb040900801c0800905004098802a0df914003008359ff00015c8030080033508003c7009ead00480ebaac00080802b4b070c4c801638992800200aca48004003bd48001a080136d05f58480c4080bd71000564800c080176301409480ba080025908002d700d561000e0808785001594800a0800ac19829b080660d25c400f808056e700047c8076080098901a47885002d5938005892d708000c025bc00062081e44f0006ac802204aa78009202b604007804e5ec018008003472aabec805a080f293005810800c080033d080042700bd6900960803275008e54808a08b7a800100800419005e68807228fc74002008023dd00455c805408015b5005ac4802203727800080800c6d07cb28801662706c006602a5a0009602f8a400303c939c008a080022d023640801234020c00de02562000aa,
  0x800eb9071a60803c0806dcd000318804831d26800380af3e800187357880030080a8c1002de881f216ba34030613934801ae0825f1f00024c82344f5654000208000df080028707b7a10012080079d3cda3c8004437f64005636e5d800280801a3505bff880980603880004080103d085080800e03d39400283cef6400f2088db77000050801c08005950043c88002492424003471f904003846fa9c00040870efd000174801201a13000c00802b9902e5f080ce08025ab002054807208008f5056110806a33300c000e02270003cc0807d0900851883a232133400180800ae7003f14809a0810a830018c08042220dac0056080bfa1000170801c27b1d80050b34a58003a05399400b6533a98001c080fa9d0014a0800208000f108001e7014b3d001c083b0d50000b48096080083f002aa8800c0800f4d010ce0800c081201d0001c8801201f9a40014,
  0x8095b9000c788048080001f62b6c8815208009ad0642dc85861794a8003002fd78007a0791fc001c0800053267a8c820a4c94b8004808015d700a7b8805a06ea8400260805975011bb880300800c770011f88034d75ec0004808072d9000b10801a082cc8f000064804009e2ec005008ccacf00002c803008273890001ac800c3095d4000a9481500006055bcc00620800223015a00802855563000380c4dc001f8080023b0105d081a8bdd20003aa0ea07400300571040024087edf300001c80120800fa700d4e08030080074b005c80805e0801087007e6c80a8aa916c014008030b900619c832a025420008e0800241ce7924801808029030233648002bb8550000a04d904000c08000ef08001af09993d0042080098f0047a080140fb648002201d28c0002642a90002e080059f07bcb4800e06aa48003c08017950016c0807c080013d08002830a15990054,
  0x5cf7d000420800eb10056fc8064080d4930006e480123891000006080ffd9000a5c80380805d3d01b95c805a0807c73000790814408010c921417880c0080e8a50007a8810c08002811236908050080702700ab5080360833d40084080102500433c80180802d4d000e3c802e05f9d0001e080d3c0050b200cc002e08229e1000528805408065c50014d0800e08136400167a1b88003002df18005a19af1c0038080606b005d1c857408145390012848276080032b015db0800c08009e3015378805c08001c10436408028235dd00032040e0400c6242a800088081556b000270804a081c47d0000d4801608000710800377057db100600822d510000f0800856a02000c4080020b080034700a06900260800eed01b8bc804e080039700e290800408003590800859004639000e05fb240096080260500b920801008014bd02d600802c08071d10002688060083dc4b000218800645859400480801edd07c2448016080002f05bb608054,
  0x1e60c013a01ce10012c080044503de8884300801a21000d68801208360110005948006080ef4500382880322d9f2c00360810111005068800c17d9400010080033503b6a080480800e9b010fb0802607286c00040813711000f6c8092080149906a018801205dfc400b847e2cc001207d460008a085fddd00024c807e080035b0911d0809e08bd28d00007c802a0834a810002c080600800043080006515d601003c082d94d0002f880120805c51003b84801e080a07900684880282024880072080d6310002c4806208023ef093a30819c41a31800240b9d30012e0803d7304658c8604632e8c003604a0a0008008e56e5000020801c08022f709bc5880140800bc3110f80802234feb400320801a93065a388022080065b05262c801a340e2000b40800d8b0010d880180832c810005388010dacfb8001208001c907f344800c023b44006c0802ea300282c8002795e9000826bd48c000e,
  0x856fe7000120803808000e301d8d08004080881900373880240800101080099b00e2e1000e08002c5305a04802808078790194f480244752fc002a0803b11003cd88012080cd3f0032dc80303d302c015801e3c40028081b0b90007ec80980a516c00a80802c5900091c80f683db6800fc0261b00034080001f08003551cd8c900120801ba7002ae4801e080041b01d8f88078047928001e080006503b754801e080253d015900806c0802a730b2758831a31e6dc02d062221400240801c73019bbc802208209ff0003d8800c01d9d000a80fc2a0000c08023c90337f880800801a6b044cf880de080e275000ff480d6a80ea000480377d0005408005091386d8802c858df000060800e7d008c6c80100801835000ec480480800859002cdc803c07cf5c0026030d9000e808000d3027300814a2cf43c00980800af1350f548036359090003c0807bfd00119880100808db5005f88804e099aa4018c,
  0x803095002ad880020801d3f00e7a4805a0802a830024408016080033500516c8014080416b00e294801002472c00560800a61625f60811e0802f81000fb483060557e80018a058b80098080558500b338800c080050325246080940442c8002c080060d004b2080220800c310b1bf4802c0876dd50000d4800c34d66c018a080121f0222d882fc0803dcf00896081180909f000140804ea1001138807602691c00300800aa9001974802a2bdbf8002608008dd77aee4800601ff30003608017f50057f4800a08000e30129f0800208c5183000014806c080bbf90043cc804004583401640803e29003a3c808208003479be1b8803854c2680054080a76f0006b080040802ed309bcb8803c08004fd0a8510802408001b700feb880180802803006d98801e0801183013c74806c53640c004e5ee0a800780ae07802c6b3941400d8235b34007e08001910283c08234080013907ee0882520f41a4006a,
  0x2f0010007408017b301d848808a1a8234003a08002f5073aa0801255bf6c0108204384027608091030054c085e8029af0001a028a3c002804a75400200386cc001c0800c77002ea4800e0800d0f2741f88028080016100ac98802c080a2290005308036080011902c9e48012065860002208048a10125c4800e08b421b00004080040802f51058398809e080abfb0032148046024db0000e34f9fc00960800b1b01733880a83c78b8000cd907c00010080007f02d1e080b408003fd015798803289b44400040852aff00011480120801aad02eb78809e0e17e401360803c29011d0084440a53a8030008002654213c88008080302903e2e8802e08d87c006008047b10177b48026080388f02db0080160800745002634800c08000e30f134480260d2b9000a208005f3010dbc80280b0dfc007ac6ed3800180438980046080050b09848480560aef800004,
  0x8564c100027080f601a06400ce080067f068f6880309cbf78001e0a95f4003408000a308004090426cd008008013d9026a648012080000d080009d1333a100400813c0f003c60806c08005b305c1188246080cf37000e04802602cd10006c307d480072354c1c001201ad50001e080356f00958c804e080ced70078c8801e41d854000408004e1080085d00450d00360805d6d016728800e1261e4004608042b50007208020080201d02e420805a08009fd009cc4803a08001993be1588080b6dcf8001698bfbc00a2074358008c0801d1b00dcd08028080404500a7a080aa02563c00360802e1904f5e080a6080122b02a0fc83a208f9311000030825813302001f2080739300654c802a080011b049ed88012083136d0000cc8002125080000608c3b1500001480180803b810015dc8022080014b00f600800e08007c315b5cc80d8080204701a23c800c08001199de7fc800c080017f03d5dc809c1c1eb4003c0341ec0082,
  0x80006d8e7130800208002c5080044f009a4d000a082059f0000788008080009708001c9102e490022151284001208110810005a0800e85444c002e08a5aed000078801803bce8001a080641500977c800a081be1b0000f0802a94c8b400087b9ea40028a3a28c0044080266500326c80540800ce500595c801001ca4c001e01abb0004808000e96509a08078142cb000980810345000100837808028bb00c8f080c66962bc005201cf20004e2df7a40048037adc001e0800b030332e88008042a28003479a400000e080031300c79480be0800329080085300631900600801da5002148803e0801655002984802ad9e9f800640800199080077300ba310158548ce001440800ac102c61880640801d0900b9d0806001c3b0019e096f2c100002480fc08006fb010e6c8024080287506075c800801ef7c000c0803ffd04dbfc800a0825771000618803e081273300029c80a2021c6800c43734d002a0,
  0x747f44001e08010f3004fa880300802173030fb8801608311330001d4801e0808cab007e30807ed5cb040086080254b1116c880040800059080094f03198100602cfac0004a98a60400240809bb7006334800a041430000808001d30380c08016080068301422c812c02e35c001a0cc8a8002808ad68004a13292c0024081881b0009c484aa051128000a0809fc7001a64824e08019a300df58802e1cbd44001e08000f107cec0803008125d7000360802a0804efb0006cc800c0caca400480cf2f4002410746c0062a19ab800181afd98002827d818001a0802b4f09d84c8064080016105c58c80180858be90000cc803008003a102ee3c805402322c004a3e4fd0002a01de3400160855831000150800c0800557031848800e08029e90b1a3480280667d4001e08016a900a650802a08003c70dc62c801e08004e17fddc0800c02fad8002408024f5004f208078,
  0x33da40020083a6a900028c80220802353010d28800e94af24002e083d33f000060800604593c001e3f67080042080033d08003ad00891d005a080689f0005a0806e365b3c003a08021b31396508002080006704d60c805a08005d105d8188054080020b01ae9080be0802e0300a044812614ba5803b60810f5b00089c823e08251e90000c0815c3b4138008a08002a5014afc805c08126890001cc8030397c34001e081daa30000e08018080006d18d4b0801231c7d4001ea56b30001c081c7ef001728806e21eeac002a080006708001b10a25a9003470d3400020080001d3fd58080060802e0d00466480040b145c006208001672d3ba880100800ad94319b8800c038e50003e0284e4003413ccbc004404753c0058249ce4019847c48404dc042d94010e13bbf0000a0800035080026908e195003008000ef080015d0af105005c0805f3300091480060855f8002ab98d540018,
  0x18a5bc00048eb99c00a459272c002e0800a8b001c8080060810421000534809285331000047a2f98001a0801ac901e17c802807344c004a0901a590000108004418d8800660800779080095900227501c2080159b01c368805cd2772000242a7d780034080044504899080bc080020b0c6a78819208089230085ac801217a49000420801e4f001bd4803c5bb7fc019008004ff0082ec810e01e9a801da027414003c08013d9004fa480140810bf50001b480ae061da8004c08000e51c7f7080c0081381f0000f0804aa6e574002e0800c416bf9408050431de0012c080017b18f8a88004080177b002340805008010c90087e080360259e40028080def500026480fc0b000401e83a9c34018c0800985009c4c842c01ac3c00640800c895489c4802a08078dd00033080d2080474b01afdc80360811a1f00090080360896b8f000024802408008531073dc80141e25340004,
  0x8007cf0d5000814008000e30f338080040803607007458804e08006830092048036022b90000601dc04003ed362680006080775d0120ec803c02dea4001608004fd83e758800c08008290d36e0815c08000d30b6d78801201d0f40054080034700c1ec80aa08025b1031b58800a0800209118c8c80c80808d91003bfc80580433140062022fd0006a215acc0042707e98021c137d60013e080911300acec80aa080035b033dd0810655170c007208025d9059160804a1e667400061000083306640802403aa4801740972d230000108010080006b02331080020802d9d005c44801205f4c8000601a4440058080074f0ac7048206082a1db000a00800c85aa6800a606f6fc0036308a30005a08001a30c908480480800269080038f00f8c501980cb7cc00442abd7c004e0810a0f003a588036087e6c04240800427027a2c8006c2f928000e0c8a2c0048,
  0x277ff0001c08001b1015c78806208007f7080093500238d006408000fb1ffbe4802a29701800aa080e46d001fe4803493ae3c003008016970081b4801acfe398008e5566bc016a0801a170036588016080c25300084c801e080017b01e990800608003b902b49480440b43940042a47238045408ed700066080024b00b4e480140390ac007c080033b08006d900879d01f808007eb01187481e608006ad017448803608001af029844808408017f501f0d480080802c2f04a474802410c024000602fd100024d2e768000c08011a5011cf08114082301b0002c880161cc80c0026121f7000240800fa102559880540994f8700002080340800511033e2880120800e2f3ec604805a8bb360008c111d7800040809a9d000a808060080138b29ea40805667dcbc021a02ef20000c02cd1800a42a65800006080a993002494806008023b1002fe483f0160bec0048082516500006481a2,
  0x47bf880012446464000a04f5f001ca663d0c00540802e3900272c80c6057f980174800aa000040805a7f0238c88018082d0f7000678803e7f8b6c007c77ea7c0284080138b00304c817e05331001f808076df007200804236246c004a12945800040800083065ca0800808009d9987f10804601b6fc000e085ac8b00005880c4b014e000080f8a50006a01df7c000e0800b7b23c0e0802209a0cab00000c809c080037100636c805608003ad0280a880a608000e9a78e24800c08123eb000b4c8038080049d0a19fc807024d43400de399588005c02c3f000960806a2b0111c480b80ca55400b60806d99004c18804eb98b1c00040595a40014080009503feb4806610d75000461547c4014607a918005e080559701367480420801ad70018d882ee398b2c020c01ab8401020c6fe00012080a45700067c8036,
  0x81bf73000adc8030081dcab000fec8040d2abb4007401d0e4010623a5a0004e0800a7b0081848038591f44000a301bc0003278136c0012d09048005a0420ec00f601a27800de0801d7d0008d484aa91f6d800280807039002d4880300cfa38004203c534000c1a20d4000e706d6000302b6e40002a08003730053bc808a082504f0000b880060803d3300d58c8004080018507c56c80920dbda000429b494c000a08003cb018e28802403264002a808012d101bc1080d00801163005e5080480800029132cc0804808029e30b5e908002030d6c003a0ee068002a01bc54004e0819f7b0000a88122080467b000784815a0821d01000cf0802a085419f00003c813e08000971ea800818c0cf70801020804bbb00051c803c09d10400240800f43029c7c802c56fb3400062f71c0001808003fb1b8cf08006352b94007e,
  0x8055b100030c802a08031c70034388030080010d6316688018357378003004fd880024081087d000540800c0800cb9009ee880bc09e329f000010803608005a72b225c803a0800d1f01dd3080489fe7c000844461d8004a2d616402ac08009f52237bc805808000b32961fc81881c77ac0240bb2b6c00041f1304002a080038b00ec70805a0aa99e300000c80180800269080035f0099cd00a208005fb0d2168803008026c90e22a88060072d9801dc0802419003a70803a080030100939c800c01c58400020908e00012080590300058c80580800b1b7bd6a4805008014710a877c8010080157d00bb14806e080676f00fa70813c0822979000168802c06b7e00012cca06c000c7ca7940010081e93b0000b4808a0811bdf000930839c080146f00703883d20b6cc4007806372c0014d1e46c001204b87800400800eb10c72788020085d67d000188802e2eb06c008c08877450000648078,
  0x80394d0007f881fe0800517080067f002bd5050a080059907db688026080aa1500508480900874dc005a0aa228003c083a73f000590801e08124bd0018f4800608da28001654ea84000e0800e1d04780080ae5e0594005a0801b2f018730804c0c3c18002c25a500000c6324c8001cbd79b000180801e13001980803e033c0400640801f51003dec80140800551018cac80105c5e54006e024ce8001e08013d93c858480d20800059028438802808dcb85000078808602021c0004080009d080043f01cf150054084f3b100011480560ec480002a0f29cc010248cf6801b008536350000c882466114ac027c03a79c00ea08149c5000bf080609f1fd0002a0801777005a648048080017b00ac548016022b60004a080076100810480220c28c80012080685d00387c80180340a40024083866b000654806608001c1054d208048080050b068310801e080090705c3c48024,
  0xc7cec00964b6d9800066098340050080564b001fcc80be08026ef0010e08162021b34000e0800e2f087100809008008bd0025a080300800175080069d00fc81037e080064d003a24811e08001b7026868800261b17c008e08001d309d8a8800e08051f5004ea4802e08008ef00f150808006ddb0002e0801dd70022a48054b549f4003208000593c9028803408000df08001af04a52100540c0e58003808042b501cdc881440201400132063e1400280806c5f001f14801a364fe800120805a17000524802848ca2c007208002a5b69a0080c602be6c01220803cdf003e3080e401f25800de024acc000c579c640052785490001e6bcb44001a08024d700b680805802fa90001a080023962a614800408000ef017e1480b4080570b02340c80a4b84f44003a0803f8b0015908044081319900027880100337c8001208004c1310584808c1001d400a60800047b13fc08084,
  0x804135002a9c800e0197d803780800b7b00f4d8803019fd680510080008b080049301a759007e08159c00d036e4fc001e04f230001409cd12f000008803c0806c67007af0803408015cd076f98806844ea4800180801ae300dcd88028626d18002a080380501ff2c8012080002913ef00800601b39c003c296bbc001808008e92fbd94802408020fb00303c80180805f9500147c802a912a80005a08001190c6a5c800e08019930180d0801e0807361000ac4838e0800043080025f03cdc900328c5934006a0af3200014376ec80076080c94100033c80d80800ae701f3a4809e0dd6e004560ef3740064080048b0072e48074089f0ad0000948006080a6b50003f8801c10000533b7d80808a0801b410084e4800c08008050f7b2480240807489014e2c80060804b07040200800e080f23300031480840801885010504801e18d8a0009008002955202808010325aa0003c19813801b226a1040028,
  0x80fa43001838800a0801b5500ce7c805c08002ef08003290236e500580800b9300ef4c8062080065b0023f882140800ddb3a0c5081b808000b5080029301fcc100a001ab800594c2f6b8004209594c001a08000e9011120801208630af0000c4802e0800029080010d3ed4210008080b6e3002810801208000e508001750aaf3d00163bc340001408026050006e88060080004908002591b4aa9000c080230900adc080660815d37000df4803423e35c003816cd6c00120ad788007049b1c8009e07f28c00420778d80004081f5af00027080060800f670031bc802c080ae71000c5c804c5293a4005a0802d1d00312080740800133031e9880545a1bb001a80802f7d00d14082040806b750009a880f63e2d94002c080030501fffc800a0788a00012027f84009e3abb00000c026a08000c0f28300030094a3d1000010802e0800443029184800608005a7005fe8800e04e40c000c6b5c4c0096098378003a,
  0x8b979800a8080fcb50006b8801602f22c00060297900014080d8fb000b088034080009d024cc0800c2a8f5800b00aedb800107e8e68001a08f7f91000014800403dadc00183e7f3c00aa1b04a8000c080175d001bd080fa08001399baa148018b4705c00740818f4900150480762f04a800d20825d3f00009c82d6a7d40802e25fb0bc02b809e074300000c800e6d8688000636a90400160800047080078d032a01004408010af079628800c01cca0003609347df00001c80549d7d7c000408015170015b4800c4e731400a403158c003c02beec00364000002ab513ec034081cb3b000108801409cf3150000108036837f8c005a09b28a9000010800ca8fea800b416d4b0007808a3ce70000a080780803f410007d08028080044f5986208036046674001e08000e5012258801a04ec8c001c0813c910021248038d635040042,
  0x800419031758800802735800180807f15004b98804e080ef4500219480ca080b31d0004c8802408c460002608005ab3411648130080033702a3fc808a0538e0001e08018f50fef4c80260b237670000088034054c9000780801c2b076d40802608030fb00241c800a08007b50024608090366240007a08063e900058480366b1460004025356000d2192f2400080bc96c00220be008012c080b3e1000db0860808000f10619008048082a991000410803c14471800660800e4b00230c801c08000433fe634800208034810010f080605175d000340801ac90f8e08802a057534003801c6540004080009701c38c8056080058f1541b0802408013d92e8ab8801c3c03f000260801a9300346c807c08009add8ee2c81e0d0461c004203d5180012039b1c00960568080090192df8014a01efe400d4080078b00346483f008017e115886480c0080058100578c81f2,
  0xd569c005ca853ec002e080025f006348805c08009f5185740804e01f9e400d20803bb7034000802208006550171fc807a7fcc8800400801459007188802c13d3900016287f4c001808016db0059f48050027d34008e0807ba100dae8801808002c52bbc48808c0802b970426b080100819df90004b080c6080060d012c6c85ac080004908003050443050168080048b5076fc802602bb500018105440002e08005ad85b33c806e23e648002201a274002a08000fb18627080120835021000054801a081b3530000b88028080bdd100400880b6080013708001b70188e5019c08002ef02abc48062088b2650000a0800c0bf3a8000c0802d07000f10800608000610bdfc4800a080007f24117080020801dd70245748046080013700b88080d47755c80024080043f00fcd0800c049a0800120fee0c002a0800053080019103a301000c08bf48001e08167050006748042b568c800300803d1f013d98863004a8880028,
  0x235880078080b0cb000538800608001b7028eac80401dc4cc0032080655f001e38802a01f2ac0064098bd40110a5919401320806a67000238801e0807a59000a948082084a273000408800c080300d0013b0800c080463300058880802f744804540821419000d50800e0eddac00520801c2d001650804a0b6bcc00b4679ccc010008022870c04bc80cec3c148003a75d9bc0002080229d0314c080823fd6bc0002080692f001fd8806a121c440006080156b07a9e880300800eb703a8d88032081e81700054480e803c3e400320801edd00452080540800e1d0842a880180ad69cb000008803a122d84001e02b458006c080766f000300802008030a3020440800408005b30278e880feadd6a40060058e740432c4313803a808020e30e50e880100809cfd00106880180269b800060989f400020768080028d26ac80024021d5000a2,
  0x801e0b00cae880885c2b180006080356501c6ec802c08bfa3d00001c80604d860400ca080250100ac20807e080371b000a44807237a1000038402890002a0800a2105008c802a08003d10c7d18800608000a797e47c802a52d1680082088b1930000b4801e5d16c804440fa440008a080003b0fc06c82a0080050b058a0480261043200048555070000628fa84005404cf4c000608001a3009d70805a0804f19000dcc80420800ae500f6f880060801ddb00841c80960805d3d00a960803608212d50009f4802205c010002408007451cd0e88072080019100bd3c800e097178001204cf540066082b38002e080015d01e204800c16f4040086174b7800284585980054391e00001401dd38001e080103d2b4834809c08056f30004b482cea93cc8019809535800508bc978001e5c4acc002a8205f8001e080512500068c8042,
  0xcd68c002c99fd24005a01f62801e402001001280800a57001b208070036240001208001df019b0c8042080368b06eb3880f80837337000248826208011ab008cf4800c084692700006c815c2d24e4004208007eb01305080ea0801d41008844815c01dde400441df3ec001006812400320800623015878807c0801a3f004e008002251494001c2cdec4000e0800551016808801e0810ae90001dc8052080051701408880140801f6701a6e0815a0800e1704a8bc800e2f27f0000a08148a90001d48014bb8d3c003a080016f02a5a080440804e190149d88216080058f08b0f4867201f8c80054050ce000107d2ec0005a16b86400180801549000bc480420800b1100e5c8801a01db3c00282f9bbc001208004a34cd8b080027d5c1c0022080d283007d8880560c80140022080a5430005b8800e08099fb002e34802208007cd005a48801208006cd0071348026,
  0x74da4001e2c5ca000600800c2501c220801e03eb4c00120801d690a4a8080161f716c002c080003b1f9d6c809a0818ebd00073880140f9320001608023950006e480800dbcdc000c082e3d90001dc80ee021780007e08007db01ae2c81b00811c71000384811c09aeec01ea24dba8035a23a7ec012c07cfa4001408034c900eddc8046080259700286880326f0604001e3bad48001e1b0bbc0012050cf8000408011f5026df08050083ffd70000b0800608147c70003ac8022080048100a6208006081683d0006cc801408024d911231c8036024dc000280800d3f0015f0801a080427d00175c829202ae8800f2080025f006bbc81b00803491065d34809c087de6100001c801008032ed000a44801e4aafc0006207f0b400060f31700018080d4e3001e40800acca65c008a08003b90109c88072023afc0026081599500033880300804f3f0015b88022,
  0x800c5f06203c82ac8597bc0084080503f0008e480782ca1cc00280a40ccd00000c80365720a0005a0800d8d00669c80060800b510182a080da08004cf03ba7c800c0806a7b012f7c80100eabdc003c081430b000c6c802a083da800bc08335b7000050816608001d3023ea480380800c0b01d33c8198093bcc00660896b390000888072080aa6b0049cc80160205f80054080026b4f9380804e081005100446480921cb8c0006a0331d4007e080f2bd0015908066080039700d3ec8012027600003608150df002d6c80ba080572300ea60817614600c01360803103002e98800e10000831134dc802a080003b0edf58802801c9f800620806d7f0087ac802407f12403480452ec02380a8b7c001221e148001e08081af008d54806e08002e313de40802a025b44005a082918b000568803c6095c0000a0810933000dbc801e4c8bd00066b57ff4001e080e3c5000d688086,
  0x802077027ee0831208005ad015ae480060fc350002a0dccac004e08012af0017c0807c080095500aea8800604527c00180806341000324804a08124cf003998800a7fc44c006608000593f32e8801272f7d4002c0847b750000bc8012088b0800827513a4000807efc40024034de40064080003b080003d05a4bd01a001cc3c012c081774f000d0c823e19e0c000c23ebe7c009a85a98800446824000016080842500036c8014035c9c001e159290000a10cf44003c7c72a40002080013d04a4a0822608002690069e4803c4221e4002c0be64c0072080027700fce0802808000a308001a503ff9100203afe700010080d60f0002d0800c081e8a5000a98804e080037108005ab0065f502be0800f31001200807808008f5a3c6b08024121f08000e0831a770008a48060083dfff00034c80a2077c18018003e8b80030727f880064daf280010a,
  0x68f7c00320298f00054414908000c0a1ab00012020924007e0844d0003c027298000a082e0c000e1d8258002a08111a30003a480060394180046083dcb500003c8048080059f20082c8006080018d16fec080420819ab70017dc801a6f53d800f00800b8900813880289e20c8002c0800053080006b2c6d8100c615784401ea0ac56004f20626f401ee080187d07a7208070274080003c0800a39002b68801e093e2b3000024800647bbc000a808007510bb4d0800202141c0012141f8800100800fef48d9c8803808005e7007c8880d22512dc001c06851400140321c400100833f830000fc802c0800cb903b3ec80960815001001190800c0800a81266fd8803401f05000ce1b421c004208002ef0fa3d0802422c0b8006c03e9f0002808015cd0126008084588b5802ac08054df0044a08042080efe9000b7c809e,
  0x1b6fc0012080a1a500a81880200800aa901c4f8801608139bd00224480aa36a56800060812491003a7c801608013c3080160803008000ad14d24080320cad82f000004805205b9c800a4020750003a0804e8b0049a480240815ae700015c8024088adff00008480142f2184002e08004a9119fb880720801a6b016e24803c080010d08002d702d80500360810e49000ea0805a08003fb00852c825e080009d08000e50457b1020cdadd78035e080092305015480140800829002a44800c62309c00a05927f400f21c22c800220824e7b0001748038080242900241c806008206470004c480466768a8011a0e9c940024080508300318c8006080013d00b49080320801cb70045ac8018082dc7900007c803c0807133000de48036086acf90000888028080032b07c8d8804279a67c0084080009d01f20c80f00805cbf022c2c802a0885eef0000a8809e080a5e900024486eea5e730001401bdd8002808005c9005f5880d808009e34ad558817a,
  0x800125073e608008080125f05371080c401ad78000e1be08400340366b4005cb71064018c4f80d4003408c9c400260800af101e58080a201e62c000a041c58002a080094308151c803e08051b90182388024080568d0005f0803408005ad006bb8800c02439000420800095030804801418c16c00940853a13000054803c0800293019ac480d80b7234004e08000b501f788823a08001f34c6a7c83660803d9703c13880320800e950106848096034ee800ba0800a7b001c3c81d2081123700015080725c112c002a0c1ae8000802427800184c857800522078040036080f4850001c880aa19d0a4007002ca9c006e080011b3f2ca8801e03e0e4001e01d60000520802ec10033b4800c0803c1100069c800e08285d30001588048102f9800f0080468d003b3880fcbaba40061e0824cc10000d480480800f7f1cc58c80c008022250ef654801c,
  0x80077300648480c4080010113b24c801a08190f300134880100800029557aa880125487cc000608004cd030ca880680805f7b000328820a08017c913900c84c20800449008f60800408002e7486cd88078080d7110002e8807a08048470022e4800a0affe000a806c810003c032298002a08023510012b4802c7aa994002a5bf0b8006408057c50004b0800c2f40d8006c0820e190010e0801e100001108000a34de5cd002c4f4e640166080b17f001b00802401b8b80002080817f001aa4801c04005c001808023d5063654801e210f900014080c6850004e8803a08003f50155048030cc5a84005008c24c001e05a538007e08247a30003748018080141b002be480401f3f8c00440990ac003a14481001760800a61020a7485e83390a400100353f40036080009d080016138ff59001a08010af1eb66c80280807bc700092480300b2d34000677c598004208006d31960a4805a,
  0x80074b2bbd68802c03af6000060894c2100002c801e080017b1b4a3880420800fa7015adc801817b5dc00880801a21000e7c801a080033d010ae081802a232004ce0803551001a9c807208000891bb320806a08477b90000548012082eb05000108806c0800b930020d08072080f11b0002dc80089deb5c0016172ad0001e77ce740062685310003c0802d49001028803a08256ab0000b4803e0805c0f01eda8800cbb339001441c6a68000a0814cdd00044480c008023a7000b0480ae083e1010000d88008081a47f000278808202d81c0026080069d00b9c8800408001cf023310803646d76c0056d6e30803f0100001308000ad2ae73901f0507c78000cb0fd60001e9ea624003208000b508002d701fb8100b20802417012eac8006080033b01e270803c080660700538880e601eb5c00ba085fe39000028802a08036070396f4803408006b905febc800e081cd2900088080220803b210682448008d96d2c01ec,
  0x7a8f8001e082c1a70000cc80140446d4002401b044007835b75403fa0800115080029300d39901f40813ad7000f10800c0ccda80004080263f00ed90801a0800d03076084803a0800f470015a8800e0801079013454805801f5cc001e08003012751008018080139f0010b0801a0800607003b9c80180800dd502368c806408000b30359ac80080800853021af4804e0871f630001188082080177701b06c8062034a90021c080240b0262e8808204b4d40020080003b08001b705ee5d0004bf76e4004e1c15500014100f8800f0080010700f548803c02441002a4080a5a3002b388384080031300bdc080540802eb1001008805c08db60000a066b94000608053f3012fc0806e1ed4e400349628d4000608845a5000030800e08d702900002c800a2c2bc000320802e330036148076080015105cfd0808a082822300078c820a080085f61c6c8802a052dac00260801091005ac880043f0ba00054,
  0x257a00026080201b07466c800ab8830000bc08009259418d88028080052f0e0c288338080020b02e7f881602b84f8003c0804eaf022c50804a93b044006409b682300000c80ec0800ac113f2ac8042080030508004cf008369000cb63fc0000608004cd03d244801008001cf77c94c80080c686c002412ace400340804445000ce480120804cf101ca108006045714000e1cb818007008013eb1f9cf8805a0800e7d439a0480e0236e6c0216080738d00987884ce08725630000a4808e08035e7015bd0800c0818b270000d8804490f0b0003a020f7c000e01d4a00010080166d02610080200800581111ac0802808023950784b0803c08005a70052f8820c0801fb501d02080120800eef083b048010088c69b000024800608002414a8830800e080025f03eca480340800aa9015c0c8012080475d01279880540702c000421725e40006080191b001530801e080293f00063c807e4d1f48001201c29c0006,
  0xbc4fc001e099b965000018801808000ef0118388012180001f1238c48032092fe00070080007f08000f1032041000608011c30024fc800c0800829c66f9c8062081c493000158802e80556c00b0027c04011a080317f003628803a08005db00549c800e534b78029e0800125080047f00f6b500fe0b2060003638b9fc002e08003a1004728801408001c1080040701b1110052a799dc00120800f5b001c38803c085fb00006054ef4004208033fd083d60804e08004fd00449480361948c800120800649002b5c80360809f77000498822e02bcec015e08004c77559b082b202b1e40012087c2f500002880540803bcb00160080280809445008c1081640800b3f03419880660801273002204808ed5ab00006e08000bf043ce4802e08000e50190c88002807c2c003408007270048fc801e080013d6ecfa080300800425014c40802a08047fb00032480140800f950017e480d66044b800ea79f584029c0c84ec0016,
  0x80115900125c800a0802e57007ff8808008096d3006ea880cc080919d000e50801214201c00b28e4808001e0801835007be4823c09d7a2b00001481020647900280080047f3a569081b80800f31000f2080ea08018df01d7bc81981252dc0004080039700431480180220d4003601fb48006e024934003c08044a1006a1c802e08195070011e880665b15bc006c29547c000c080110508d2ac802c16b0ec001c908004003c08000c101e2348012081649b002760803003f7800024082b6f3000498800608007e10023dc803208001c1008458803401ab200020080022306f9e0801871ff5000a2196f5401300223a400ce080325d00235083100800841350a90804e080017f00c54c80060809aff009978805408023450006c0803204b7c40060041b94000c0d924c00ee08000831c52e8817c085dfad0000b082e8080021d48eb6080244bd2f800360817803001a6c804c,
  0x81b4870002dc801a08000b30b9d70801c0800709004908801808006110089888002336af4003a091e90001e14778c009858382c0018080443f00100c80a608000e908000fb021109002c0304100028314be0002008002bd9c49608036154094008a080004f09c260801ec001f400068fa1a800600887035000058801c08001f7023160802408042b5003eb8805422449000507f8dd0020e201dd406f6074928001e13f59c003008008bf002004800e6c38f0002a089768b000034802208027af0045a88002060bbc000a08000c73cf1e08080326c600010080254b00084080325027bc004c0875f8b00003c806c16b6e40002080497300cc38803a042f8400c20802ab90236b0800a08003f50094a480440800a391ff414802223ba1000260b0084006c08028df01113480303a615c00040dd3dc000c0803bd700b064800811c05c0030,
  0x82d1390000d4806c0206fc001e02393800280801b7f03031881e208175f30023e4801608335410000a8803c080008b20d720801a083b3cf00053c80120c9b480006080160900641c801c0801567000abc80200835d1f0006948058080030150a50480f616e648000e08147830009f48118080010115a8fc808a1ca4a80030732e2800f6138dd4008c169394010c2f6eec02cc080df5500220c819611f088000e080051b1ca06c802a08007eb01326880b209592db000024801a024ac0001c68f2f80024620f4000146dd4080064080016108001eb02a87100782a2be000500800355030f40800c042c980054032c0000220809feb0001d48060d7daec00060805281002850805c0800dbd00332880940800fb300951081b8025ee0002a0553b40214098a1e300000c80ae0813729002718823692ee0403060802bfd001370800a080170f000c84807208008ad8da2a8802a,
  0x8033c10268a0800a080a6f10001748006080685d00ea00805a0802d7101260c802097a1bc005e080017b35ec508024080052f02749880a81c51080014094c10d00001080f00801fa500af30802a080133711ae54802808843fd00003c801246f30800b401d280059a2083bc00300869ec500012c802002145400281ab95c0012082e69100007880724a654400bc08013912313f48006439f30008e2cc78401400800d7900ca1c803a1350c0003e1a345c003c03e1ac00a80e94a4002a08003f515623880b45f2e4000120eefb40024086134006a071e80013e5a939c00140800e35002aac802a1a4de80058080e4550005588020b18438000a08008a51dea348002711f80000608003d10391dc800604d278007e47fb94001209a1f8008808002ab0458b880684fbda8049c08aefc500009080980800ae5099700802a,
  0x1fbe400367fa56800680802e0d0074a8802a06da740018035c5400120835ee1000160803c080024100701880468f06f400080800c9103d7d4800c080ee4f00010c80d00c2574008c08083cb00058c827004b1940352413f8802529a55f400c80800e27023494802208005150ef940801abbe50c00a008016eb0037a4800e378290001c080008908000ad029bf9008408025b10070b08024175ff8000c599d9000d204f34400020805227008288800c1c4810001c0800133178d28807a01fdcc001c08014710023c4801208003f15535488032029554007208005652df700804c082559d0007f880500a601802e20802c93000a7c80ca034cb000b6525ac40378080c02f0008d480cc080df87000a84805a080010f00e7e8809008003cb009d48802e3a73dc001822dd5400960275d0000e080a079000844803a08001850d21e0801e0800dc7002c4c8002,
  0x80116f016cf8801e08004a938d77480060801edd007b00801408002c5205498801808006230149c88076380f0400081d4434003c0c4f24004c13bcb40018a89984033003351c03aa94797800121a497400d008066e3001d7c800208037a3000410800c03ba58004c22e54000560801093001ce481020806467001d9080060643dc0084060ff4003608009fd1b5950801c08011690c9ac8801208007eb098b5c800808004e100958c8022080025108002a5006c610014080028dc405f8801207835c000411fe440054086ae4005c09e95d10000148022080157f01cba8800636a95c00aa23f7f8002a0800373017cfc80760ba3d8004802f448017401fe90061e03e364011a0802c35006ba0801a4b8ac4002a01df38003c235d2000cc0837243000098800a0800d3f013494804e0801279003678803802d0580022094198900000c8030,
  0x80013d025db8801205b0a400321cca500070cd1790000808012b319a000805e125cf4003208000e308000e922412100300221800094080136d002f5880024f376c000c5e92c400be0803dc10126c082400803cf104e0c0805c087b5bf000188803008020ef00354880b41f16c000b2613e8401b0080098f00a35c83fe08012470e9800802e0800f25002ed4805c8079ec001818689c003c08003970595848004431274001e080489b004200801a0800f4704cbf480360809e27006520803ca86518001606fb94000e080008b5e316080187c5cb000040801b8300b4d8803002f50800a40801073005ec0830a0806a750123848066080338302cb20801480ef280004735090003c0830f950002b8800e9783a4001c080042500ddf48002080fed70001a0801e20caa4003c0492ec002a08003470da8e880f0080a0c900e908802e08000df1ea8fc80025910580028,
  0xe3ec000462cc2a400562b136800220800773302e5c800808006b919fdd4806c0cb076f00000480060821ab5000e50801e08000e301a9fc803a069c6000323a30fc00103cff0c000208d2ddf000028803a029034003c83a0fc000251b918004e3b5244013008a84c02f008041b700057481da0801a690033e88016080037101b3b480142be83c0058080032909213c80b6021908025c021090004208006bb02c40c80020857a8001e62b1fc000c945c5c00b808023bf081324800e0800e17198d88816e132d6c0034080071f02466c800c0e5cd400aa080481d0199b8806c032780017e26904c003c18b4cc000808002ab063de48046057210003e0c2b669000004808e1ed938005008002a107158880b808000470f5ec8802c0dc7b000823a3b54023627710003520803aa500960c802a04d8c80048,
  0x83012b000354801a033e78005808003a9004638800603acec0008d7eb2c00880cf69c005608005b300caf0801c0800107013cc880a80d081804d6024104020e08003350132c0804e080493d002c0481100808c9f00dc0c80a001b6e4018208001010800175135741001e080004f02e964807606e41800240803ca704d310800e0810da50020ec8034077574000e0800377070eb08018080051b27040080420800d2108071c801008018b30b38448018420fe4001e707e50001824d8c0000e080340f05b54480100772bc00b6080036d060dd8803608006cd14086c80060801a2d072a60809a065f64005a08000bf080037101d83900262dc59c0006206f6000be0800b7b013b24833608001f7a709b881c20f3f84002a2942a00024229c38005c08000fb04be60801c080062b186a98805c74e2d00066074d7c002a266c300022080013900be5c81ce0800c0703cc308278,
  0x42678003e0837a35000424801c05a23400426b3df0004471d7d80048045848003a08118c700018c802608043cf004948804608000bf043fbc80260806983004700803408002410503e8805a01c14c01d008005cb0041bc81da0801f750091708244048138001e0518940006081692b000cc0800808000652615308052027684006e0823a310001f0802e37277400c84452dc002a594830008202c5140012218dd80032088a54011807f4f40032106f3000a0080082101635080ae080013d0225cc812208063c5003a3080ae08374cf00010c8220042f9c03a40805705009f3480100d52dc001e08000530579908044cdc178002258deec002008006fb0d4f0c80e2080004f17ade080142167b8003408009a3011250802ad95bc40096081177d0002708026084fc2d000184806c67a87c00c608992000340800b11a20cd88036,
  0xb0cf4003e086c04f0001b8807290b23400c4080830b00300c800808006b9c591ec8046d10a00015809bc9000240d89380034080011b01e9608072156e4c010e080c173008e2082160802b6d000dec8174081485b001af480689d08bc015a0800fa701dbc8803e0811a7300037c802402ba2400ea0800cfb0012b0803a2894340002082687f000a48801c080030500ec4080200800161040b80803008006a300bea08064080fda9000708805a080022d0099fc82300800281950bdc800c0818e6300167c800a08024df00a7b8802a03b1cc004a080337f016070800408000bf041c288074081bfd9000740809c0a526800120800bb900a2ac803401a1cc0072080445300ff48809c08005d1005220830601f47c004a03ba40003c083f1310001888006041d140040080aa81000a2c80260846dab0000508246083a0d500007c822807a3e4000608006bb6ff47880641665c0001e0800f530f4a4c804e,
  0x8008a507d82880240817d470005c08004080035b2afac880060c4e0c00204431bc000c069ea40096140e48007e01c39c017e081dd590000f082780800e9507f04080b208009ad08217c802c08019c70050fc801c875de40008152f0c001e33d100001808003e508004fd009cb100a011ff10002c080062300975880b8501ee8030c045e10003805a1c0001e5ab50c0048080794b00026c80be2fb818000203192400121c9d5001182a93600122048f44005208002f90122b880ce08edd6100002c800a0988d770000188042c123540072080057700b8208096080094902d624818808001370278bc800401dafc003808006a108a32c8084080144d0dc6b480960805f650003f8800c0d592001180240f002360823d37000334800408002a52c5044800e082405b0000e08096ab84c4000408006a35cf3f480020813435003068810e08000ef080016701e6950004,
  0x8025e100369c805c0840bb500016481a216b6d800500803143029d3880120808ba90003748004080005305a36c800c08003b304b054800608639e900007880141dc270005a080004908000830b3f9d01a220275800fc0800eed024ea081025a6a14002a081171d000258804402b10000400800043080015d0dc38100246bd2b8001a080d55900029c801e080031d004bf8858208628cd00007c813208000950271a080847ddc08003c0fdbe0001c080018d2b3e78803c080001d080040f0c61b100301692300060081e71b000090801a494134000408004b101788c80740840ba300024480160804fff007d40812e0a7c5400d00827b29000234810a086c35f0001f0800aa7e50c000608002cf00cab080624a73d4001624e8e000541287780042080ea19006a8c802c08099cb0003c480282798ac009c212cac0044080325d085ed483b20802e6f0004c881588fa83800340e0310003608005b307ed14800e,
  0x3db60005608080ab015d34809a08039dd00048081ec0801d35004b78813808026c30011e8801e12113400300802c8105a4ec8044080118103b0fc80161c1358002608000e508002390bd3d500040a1934700000c800208009d9155870806008005cb00343080780805989000320805808000b537e09080f0080010100e8b0801a81de8c0012222bc80016080e63900429c800e080007f066e5080180803c97015280802a082487700012480c456e9ec01808aafbc006e0e4b080030038698015a0801e6d00450c81f44b843403e21be14800080920ff100002880160a9c8c00260800281275d8080220802363005c048012080a0b7001038801a239c2400066e60f8006a0d32fc0026081c4fb000ea880ac24a0e0008c06d678001607c9a40008689cb400120800a57067948805e02c94c02960862e13000100816c0c53b8003c08011fb03bcd0802c03c128003a,
  0x80cd630007ac80180efdc4002e054a20009c24c648004a080dbc0234629074021a0801609007008806e08020770025e4805e0800b656ef5e0801acc4714001cab97d4001801c5cc007a0a45700022080089b01be1c8036080375d001260802a0826e730000fc8044080078d0059fc80247d246c03ae087aa890000a080040800cb5113178801208009d906a8b4808008000a7038824805e027af8003c08004492ec44080141bd648010008014a119dd18806e10d18c02143d830c000c596cdc009286b6b8001c75a0200072080893900d6d4806e080078b0022a0801c0800043039738800e0fb33c00224836480056080e1bb00010c80460807b35000210801a08010f100643c805808003cb27552c823c3a8eb4032e08004272de388815c080024b0f31e08002080014b080017f00e055001015e9c4000e049460003608029230085c4800402a9b40006,
  0x80864d004ca4808611e5f8003621e2ac0040a1cc1c00aa7c3f48013c08001a500c57081e60c0edc00080810d270008bc8058084e6350001a480260658e80048025148011204dc0402340808acb00033c8020035e6c0036029c30003c12f4b80024080045d1c043081ae0b249400ae097afa100001880060b1d8c002a67e318003e0802b7b0031e480ea55d7080052029964000c0800cfb0099248080081c59100024480180816ec100112c819650d3900020081244f001eb08046083e147000084805c1a8acc0226080856f0004e080c60238ec009c08058f900045c80d20835b070003d88014110750001e01f96c0064080040f00435c809608011270016e0801a02bccc00460806dcd00162083c86ea3d000120415b40052080001f080002b2bb079008a05aa140008222a34002a0235f0000c08073930002c88006,
  0x80122b09f300802c0844365000508800c08ea90001022119000aa1b547c001c08137510032c480360801c81000dc880260800ed1006734808e0804f8700dbf08110081e93b00011083460d440c005004756400480827bbd0005cc800a04cce0000e090d47300004c805a080595d002770800c0456280004080016f115d10800e08ce3400360810d1b001168800c3aebb0008808011d1013380805a5abf7c00da08000ad080060d020049023a2e5cf401bc079a2400163d1a0000080809aeb00a3f0801c318558004e0e286c00067955700026080082940c55c80c4080229d047d6c800c0804b65021804803c08f0fb500003c80660826a0100042080080800f5b0243b0805e080232700690c80120800577ba861080b413d7a8023c03e390014a080205104520c81300a3b6c016e01b9c0001a0803daf0099ac80280807dbf00021c8008ce3ee4003608057af0013c08076,
  0x153680015a0801369009ccc802608388db000080807c0377e800447b6b0000820a3df400c6cd0890008603944c00a608002b30444488090080486b031ff88050080030106a5c880a0033e88005c0809bb10091608072035abc018a081889f000498801401bd4000460901ec023a080026b009fc0813408019c708e5f8827a02e23c00184369d4001e080114500aba8803e08030e5085624800a413958003608467a70001148026d793900076080008905a7bc800e0b3c03100000880967e10fc004628ab500008019c60006a0800083043e248014061c8400226e7a20011608003fd0079f4805805dccc006008000c1080011501473d00080d024403ea0802c810539208088080023b275970811cd564d8001c18fde001b8080017f0097f08066081dcb7000d0480a0080738100ec64801a0df7f0003a080061700294c806639ea900198,
  0x8001bb00e0f081009325b0004a08008e12f4c9484ce080c697003500800601a284001805b59400102315f4006608036590005b8801208011f5253bcc801403dfcc005808a36c000c04c3ec000e7d9158007e0800199009ed480220a3308000e4794a400900875a090000c4802e14f01000180801e4f001ce080060802dc70334ec807a9bf5a0002803d1d0011a0803e2f00312c80d40800fe900a33c801008088850009248012080064900369080483818a00068080004908d430800608001192ac93480e40802eeb00f74c80041d44a4004e7e4ed800a83fd818009c0800cfb00abf0862601e554000401bb6400240af59c001408001f700e6d4807204ef5800120800b9923646480360a6c18001e024bcc00b20d69c80056080534b0028cc80fa65a3180072080657d0051b4801408013f301576c801608001510288608050,
  0x8b594008e08033c101f5908032082668f0009c480703cc5f400024a94b800064fcaa400340800c5b0028a480420802d1f000f9080ba08000e508005b302fa55055a1a37e8006c08072f5000df080106cfa50000c280b1800540316b0002c56472800401562b800622bd0540166465eb802640673e000180800185076b908008080002f080036d08a321002a2e23bc000a0b6c58001408000c102d47080280800a6334a4c0802c0afee2f00000880541dc840001e40ac84002401975c000c0300ac0016080283d000648800c0801f75059ca0804a03c6ac002e08007130079508018652bc0004208077b90020dc8044083e0a700013480104f28640024080654b00108c8038088d87b000104803c05279c01ce01971802da081fdb300077480020819cb100025080280801da70066c080360860c950000548006080151f00643880081dfbb80084,
  0x80091d06d65080b4176718001e0801025079c5c8030dbf864001803a4c4006079c2fc003e080009708002b30599c1005408011c5011ae88012081bf2f000674844808015d7040e548042658b60001e05288400244abadc000e08207590004c0801e081ac330000bc800601a6a801300800095080028101c42900e4080112d01155080067fd7b401502898540008080741b00076480101e95f4005a08016d9001bc08038c6379000240257d80036080be09007d2c80060801127000d7080e4083fc2f000508801e1f2e8c007cd2ebec009e080340f07023882ac022a00012020a4c001f20800097080018d039b0d003a08013bb09a9388084232da00090606cc0003c142d880012080524b0013bc805a59f190000808001074ffa6081fc3cea78010e0800407417a148050056894002808c7b400680c7fdc000601b400002e0800509d885d4802c,
  0x863b80078080328d055f0883f20854b3500002c813208efa4100005081c266e57c000c0c097400060801387247448802808038d7000738800e09199cb00001c800608ed9e900001080160800c9d001be48026080163d168e98802e034af4006c0947e0b00000c808c0800a6f03770c802e08000d31256d080720803bb9000e34800c5e079400128a0270007e08027c1000dbc801e1c0488003c080775d008460803c02f9e8005602fd440040080007f02bbb480e0021a94008208017b300742880120809b77000924806ea2f1e80016080189b0015b480120e64d8002608345d1000574810071e97403b023dc0401420810519000168803ebeecc4004608000710e2e908038080a91b002a4080463daa0c019a170800009c0a5a68f000008808ad059ac01de080005910984880c208015cd02ae3c804008144910007d4801e08023090a2f78800208001850f1234800a0802359007da08078,
  0x807357000c6c804402aeec004608001cd0582a880240802e5702e53080240800b0308e968823caf7c9000a23010fc006a04639800140802e97060310803a0b69dc000c086de40008081f34003408018ad202704807a3f245802a60804ffd002594803c0810ccd0018c480a8080ddf5000634800a0738f00018080f77300084080a20805b670002dc8012c59d18003076897800260856ac10001fc80040a5a4cb00000c80121fb300008417173800060807825001adc8006080045508d2a080321a73dc0046080002b08000fb078f910044038218005208007c901f65c813472ac94019808005510530d48034080155f00afec801a9b2b10006a09d84e300000c806058df7c000c080017b10ef848038080031d004b5c80d608022db106e78801a08032cb0097dc80283c7164004208020e70561c08008080089b01aa1080a6b244b40032947900004010de80000c,
  0x802c390023e4803c0428bc00a8080006b03fdcc805e0da6b80036038214001e04ce900098aba22000960350fc00ea579820000402dbe8009c0846bbf000120808c068db8001e1506ac003a0e020800960803b8900ab6c805a08004196dc488808cd7bfa0006408c524500001880ec07bbc000600805a5b009f8080fa0800fbb03171c80620816c8b00065880663d3a8401120397f80186080d4b10006fc813808001cf06b5bc8014042eb4000c0802e03000fbc806a080052f0ad988802a0800a7514553c813a080066513c280807c0403980042080119b0630fc80620803c890009408028287730003c0b872801320802b3f02859c8092080038f093d30827408006b905ef0880089530f8003408b33e10000308014081439f000f38801e080006d0800095d6138d003008630e300006480121e1f5800060af09c0288080052f005cb4801c080061f0edabc80b4,
  0x8006fb080089b0020a1000e0a9a540012080baa10008208016866c340008abf9640022080009508004c702766100f61e111c008606b078001c08012d103de90803c0eaa080006099c54002a080064dacc998800e08020e30eb7cc804008001bb02b5e481c40804f19003dcc814437223c05e201b508000a2da44c000c0245dc008a08000e5049ea880900800bdd223278804e0858285000054803008017d50b7bc48036082b795000120800e081201700055480060fee1800040800a9f028710801a04c3b400720803a130013e8804808002a101808880d201d1dc0052080103d004440800608001910ca5b480500feb84001604b348003cc90db000622ccbdc002a3b5948008e080151f00123c8174080042dabe43c816808911cb000024804eaf486804ee0800c0701a1d4802402218c0012938ce0001e4bf9bc000a0236d000240801e2f001c088026,
  0x8059ed00056080360947f0100001c80420800ab5005570809005c810000c02a7d8001e08037f3003b9c803c080006b333b3c8076080283f0da0888048080013308002e7016e1902fa267bc400c6080970f0015188068055888001208065210164448042081c39d000c50800c08007d30c249880663aab7c001214f398001c0800c950104d082460924d1100003c801408b1605000064802a081c919000088800c67c1300018080009708000a7019841001e0ba92c00700800359015d7480a405ec3c00120802065074168802a082f5c9000134806c08014cb000c7c803c503fcc001c021f0c00300800b51021eac803c08009ad003bf48038083a4400d2035330003c080103f064b8880100801777000ac88020068a58006a6927b40168080037102bcbc820a4385a0001420b4f800165b37ac001a08685fd0001588510080dc390004e88078080049300ccf88054080006b080050302bea1002e01da840072,
  0x8005f30069a88012080089b447ce480300d1f94002008000e3078d348034173d6c0012080156b094458806c03222000b608000a701b6d4800a0315600008274d3000100801b23027d50806c08028f703f0d881d6464fb404ea02c35800142b66f0001c080008908003fb02c839002008001bb0105688058080a00d0001c880420800209011e7482ae03d2e80012084651700005c802a41d610007609600c001408001d310414c800c08002f5005e9c800a0276f00018080002b5a918080240adb3800360800d0300ffe4802c080c7bb000d0480360800e1d00df88802a94d524006408007ed02205c80ba0cd5780252080180700eae4814a08063d900354080b00801fbb02846080408ec62000e6081624f00013c811e12202800485691d80014cc0520003a08005990036248002064e68002a06b3d4006a0800da300c30083061000017249d8c8060080128f1da6b4804a,
  0x93e0cc001c770334000c08080d7004074800836c0dc00400800a850071048044093cca5000014808403e2e4002e7306980036369e7c001a4be5e800900437f803fc08005270c2f30856208035ef00f0b480307f9ca400180800fd300186c80125a5c58001e08033670116ac80124d1648001e089a33d00006c80180a30ec00502c8a5c000a080385704c99880260756d4001808059750006dc80580288cc003808221a1000c4c800c080271901700c80a8595b04004c0802abb0073748014080040f0231948024080a793003994803c09d4cc004e080019102a9088016c3990c00f00802717001be48096080085d034da0800802bcd0002808001f30678c08020080010136560080ac096ee2700001883c20c4fecf00000483f65c87d800220801381000c54801a08074890002c080160802f0b01a964801808005c90a7304800808667c100016c80120800fa101e5f08034,
  0x8019510c3abc80241813bc00140827adb0000ac80b4062914004c0801d7d01463480b00802fb30357dc824c080955f00028482940af3f401f808001f70229f4801c08018eb0a39bc80024d8558000a28e57c000c081040b003e7c80121ac7a800480811f33000978808c0f4a30001c0800c310210188006080431f0078cc8006637d4000240819d6500061880020bbb2d100000480760800821c23b98802a08108ad0007d48032082554d000bf080f0b14f10004c0800a13197628803c0800071076560804839aad0003c080ac630005288086ba3514001c0a6819300000c804e0804357010518813a08f9c6b0000348082080008b244200804a08013eb16b5e481f608042cb00078081f20800dd50028ec81100803dbb0198ac804608265990002d080780800503436200802c01d548004c080003d080006108dbd1004404a818019053bba8000e0804177000a5480100744e4004803186c000c080068502e5248008,
  0x80279508808c805408006fb385f14807827f2dc01820804de1005a58832a08014b707193c816e0813531000ab88012080e4a90071248024082e3cf0000d4808208017e90099a8804801b73800300802db30014b8802c01bbf0004808177b30001c080460aeb4c003091298400320824de500031080820416c4004e080045d1842f0806603e5a40056244288001608008cbd4ac9c801208005d15637488002094513900001480220800b93001ec0801226c4cc004408cafc900006480d636e02800960801e13000b4c829008019ed002bfc847415be54001894cc7c002e0800c83009ee880660a5fe0d00000c802408001b1039b04800603bd18001a08007b500484480a808022bd000f5c80a0088ccf50000cc801e09614e3000018802a08016db018f9c80660a7ce8000c080011508002e300f031000e276b0c000a452be0000e080ac8b0002b4801c1420440066080016f01c38080060a8649300000c8018,
  0x9140400300b89d40044080025105aa6c80520804d2900e17880481ccba8002603a304004008005e70102548006080026513d940801202562c0038080035b088624801e5f94d00094080008b14a288806c08242e70000f0800e01ae1c0090019dec01142259bc0226080021d0bed4081d60d4dc401260800b472116b8804008003fb00472880244a1c0000660800c11005ba480aad534a0010e02065c021c020954001e05681000221931dc006c2c538c001e080017f08002a1034a8900440803a310073f0800408009e30884588024042360002a0800eb1039174801e2739f000424369ec0020080618b0003d4800c0255a40010080102b1403048056064058000a080164524a35c80120800a810124508060b9d8d000480801169339d20817c081bd510001b8801801c8f8003010e7b8000c080051502854081e45a385800d2,
  0xa6b14c005e30e0e8005a0800d0f0012cc80aa072eb0052008002398fd090801e07ae2c000e06eb48000608036cd00b5548012066ef8000408070f900210080aa08015cd031fac80d2219248002808037f70016c8807e081af69001bb48006085bf000083171e0004c22f2480006080042502c43c803c080419301dd3c803008072d7000234801408002c50d8404801e080a585002a40803c811678010638af3c009e029b00004e51421c002212a0e0003808003f502e270806c0801a890c3b9880240802285000d90804c080cd630026e8800c054720000208013bb0080e4801c500cac004e2a7d5800ae0803dcf02091c80240801a03000b7c80120800f43506340801e037d940032080075500e2a083de15038c008e0217c80066081d2c1000324800c0800239116f7c801e080a9070075d880a408004c7008120826e08030df00d5fc80e608004451df3f88142,
  0x43fe0003808022870d79f0800c0807b55000668809008046c70083c8800a6367d404140808e15007e0c81a0a059ac008a0362a803c60489c4000c2965940018020e2400242fec840070089e167000024802691ad200028080002b5e91108030080028d143e5080140801d350059c8802204f56c005a0804e2b012990803c08009ad016998801a080491903e69c80100f02ac00600800d872a56ac8014080044f1b4e14803a08002330104e880140800281080034701df01022808001b11b75b0800a734fc4006802dcd40030080a80b000c2c804e080ac3700109081a25b4de40018080008930588c806e080c38500058080c4080103d00f6a8800607635c006c08317b700059481ca0807973000280824c080004303f3f88016081a5f70006cc800c1761cc004e060a68004808022bd000b58802008037a3007ac88042080062f0188e4801c080013300ba6c802c0207a40010080085300e8748038,
  0x62279c000a064ab801860800859002ba481d40803b1b0234fc82c40ae6b4003e01ba400046080083345c9848008080254b001e14802a08000b304fdf081b40808f53008dd88090080006bae4e1880080801f990f89f8805e5b731c00140b8784009008004ff00796c80360804963000b08800c03db10001803f080001e08007cf00f404800c0800101044354801e08024430492508082080545500198c80720801e4f005e0880140815a570003a08024080f25f000a288052af9d0400d4712984005a26cdf800124201f403340801517000e048288471774003e08000a775bf80800c31d278001e08006fd1df9cc800608a75690000a080482ca770001c0b29f8006c08005a7b4fd808014080010f010d68803408001f30112b080140741f800940839ccd000060805a080081500395480320abd5800540800c9d20a56080300802c35000c808018080015109767080100800af10040b08048,
  0x809bc5000614802e47cdc001a00800025080033709a10100647929a8003c100001308000ad6a7341002a042ef402a809a0f4001e0206e0009c0a3e1ad000008838e080fabd0006fc81380800ceb47adec80144e83240048080265901ecf480600800b51022a4480061469a8000604fa74000426b1c4000e02c4f8009a02ab7c00923cbcb000040804789002d1880620a2569d000014801208000ad08002570999e10034080033503d158807202c2d40030042d2c00b01021640060376b140100046a64015603d0f8024c081c4ab0002d08120049170018808000470701c080a808008e101ce7081cc080059f005568802427cab0000808004070b4e80801eca882c003a08230810002d0802c08041ab00db58801c0e2d40011008006fb02b3a08010080003d2ffd00c026080004f080015102d0ed003c08090df00297480180804283023aec808e0831b850003308008ae18a0002a,
  0x81981f0001ec8006080010f00d110802c08007270077a880c6129b3c0276080480b000e8080100809311003ba0802c2ef7c800a8080af270008488034080649f01a970800c0831541000738805a1d319c004e0865e5b0000a8803e081424300089c8022022ff800560802e79003694805e080008908001c1094141002a0822553000dd4802a0800161080058100ec29007e0800191080059500f81d001e190860004801aa9001b80801d89000aa0805a0800e6b0b8c548054080125300205c80c40801c45000a1482a23e89a80004dbf870004208020330454148030098934002008006791b472c81c0080050b0070ec807e0234300014080052714b35880363de85400ac23091c028436d6e4002a08036bb008e588064080041b374100808a163944007a080010f028ac880ca0f843c004e08005b3007968801410dba000161360ec000c080bff300036c800e7f5f40001e080bfd500186480360803b45005768807e,
  0x6e860c007e080783d01870080ee02cc6401ce0fc4380014045260009a08002ef00cdec802c95107c005a47c960008a0805cd10003ac8066a7e1c0005214a3b40014080a6bb0001ac805a034ac000540800f310013588004080021dbb51b0801274769c008097459c01ce38d79002987e4ce0002408001c10195788054080135d0063f0801a0806b110035d4813008058a9001aac81dc08000a70e536c80580bb914002a08004a34475a08084c99c480012240d7400260804f4901b2c8801804dc18009c3ef200003c0227f800e8080010121e328807874fec800260801b651039e48004aa2ca4001a080006508001fd26344100406e3dc000d41bad1803125b3b8c021c080010d3fed14808e08331330000608008080078b0034d0800cbd1508003441943000060b976c001806338400080810cff00010c8034,
  0x815bfb00013880bc01ecd0000a01d8bc00205b8214001e08000b508000e9961a61015a08084470012b4802a25357800c20c23b4001205981000160bd234003c8e76c401280248ec010c15e9ac00c008002950077c4816808002f9037bcc8014021b2400120442a80004080026903594080021cec0400b8873ec4000e04bc50003008005f3003d908012080215f0eee34806a01a418012802906802440815af1000780808668b4d4004008005271aafe480426cadd000ea4c563c000621fdb0000e11e984036601fe5800e208021af01871480320826623000080805a08002f93c8564800a08a240d000018801e0876c6d0000fc8026cbaad000420decd4007e5623100046080261500132c80423ded20002a01ef5400788cf64c004e0198c00032082d09d000104801c080144d02526c8014,
  0x80017f06673880080827f2b000e4880b808010a50a3998805c08017a51b7be0802e08104b30010a4804e071ad800d40801021008c00800a0803bc3000c6c801402b5ac00780803dc900984480040806e2900063c801e65367000262c9464000c16251400425546c800b4080187d12d7c082bc08021b5010248815cda28900342080041951b19c806608000d308000df90edc100e408062ff0006a8800207a924005a24d6400036603d3c00ac0801619318bac8002080d0990009288012bda2f4002a080382104ac00800c030578007c038490003203246400f0b8cabc007029cafc001e0800dd5006270806c080020b08005990120d9014a04397400aa74ac1000060222ec003a0800ce3002610811033193001000f78f0002024b51000460411240098a97b6402e00806fd7002a6c80180803ebd01c38c80243200640008021d640022,
  0x146520008408067cd00403880440bbb50006a08000670800359093c55003c09939c013e0800de7004068801e04f23c002a08046df0005e8804432e870001e19a68c000608012531b4bb880220801d5d03945c801208d900015c08022250183d8801408113cf00016080de0801c0900f62c817a20c770007e0cbfbc005e080023b82d508846e29382c000205b85800baa9d38c0078080022308eb348004080107954d7ac805a080c7c10024d880240800b23008f7080020c7f5e100000480280954a6500000c8030025ecc0086028970001e869c5c00f4b4de3c006e1a69b001e00800de50b88b08028457f2000064a580c0038080033d1f39fc803a08e185f0000308050039a70001e0ce87c053e9fd5a801b203d51c000409e4b400360800ef902d18080064e69e4003e080739f000de8803433f7b0006e08004a308005f3008ce500ee,
  0x82b3c009808051c1014eb4827008029210036ac80f00a30b4016c04b09c009816813c000608003f55c02d88054129d60002802c07000080a68800016bed85c001e07420800b40800eb10213f08006b7915c001e0801e3d0107e880984462e8005808013c3011d78805a03780c019e080002f08000c7dbc4f900fe0800737002f54809c08153c5000854801c1c376401f43a43cc00460800e09001998802a08046a9008e1480620814ae90023e08058049110001801a940013a08251db00019481120b35c803443653e0002a080003d08ad7c802a5f0a38000a04f47c000608008bd012648800e08028bd001ed4804e0a76200034085477b0001c880500800773391a788012080011b0a247c800a08003771dcd6081d63fdfcc012c44d0f400d608055b10005708018080016f01bc008032081067300172c800c0f85ac0094080d9510045fc801e,
  0x8018710865b0806c03dcf800681e58880034989ca001220800aa90060ac803a080030108003c700cd690030d09878000c3fd2f00024080188f030918805a37005c000e08005db12fcf8806048e2a8001608007c349a034801408000a373f424801e08061790002f880fa080002f08002872c04fd00080598f4019e08004eb036d78816608000350800185154e9d00089b182c000408000d32c20d480142ff5240012126218005e01d3ac00ec0800ae5c8cfe483d208f0191000020800408002e302c98880241415d0001e029c94003608045a3002a18813e080609d015f5482b24db728000e083272f00004c80240808d0b00247c80309abe8c001e0800dbd0124b8804614da14004a150148001208010730972ac80b208011a74bba60802c08007db01d7c8806408001fd080028701434100621f67ec0034080b041001bfc8078082554300015c800849918400be0800c8947efc88140080059f0316288106,
  0x2d5b4008e09dc50000808330410006e0801e0a2b1210000148078066ae40022080007f08000e90df531006e08028db0016cc800608007272d0a28800a0b1d1400143e146c008e08160870008d0800c069c48005a0272c4003808009eb04b2e4800a1a94600032080ff7100143c80f009077c001e66fee000222af99c001408037010179b4802803dbfc00380cc164005e02f838022a90dc640016080014b047ce880480a20d800300880551000078803e085e6810001fc801220951800120801cf3002734802e098a48001808004a900fa9880a20800da3002c4c8002080020b2f2c30801e08006ad0067e4803a7c5d8000200805ced000bc0800a07113c00140805c090099dc8010080118322ab74803e08002090f921880a2080030503d68486660246f8001e080094d00ab04803408005d122ad248078080280d02ec8c801208001d30259e0801e08008dd480954805a,
  0x2cedc006ab125500006080251902529c8072080892d0002a08090056ac00092b80634008208149d50001f880ce080d56700053c805e0800f1702cac080500801bd718dfa0803a0801a0303c39c800c08291f1000534804402f41c000c07d464004e080044f4a3068805a0804d59002524802476ee2400820800e2703dae88084081a885000a50801e0a5a14003e17dd48003a08d60b100003c808c080013936fa9c81b6096f349000020823e029a8400a808016750012fc839008013370015b480aa0874a97000160802a08217ed000a6c804c0801cb70072248014083d2fb000064800a2028a800500803d1f004538804e0802a9d0023448006081638b00013080220b91e40072078468006c0801c99042db080184c8b4000388112d0003004d290001e08000e3080025f023d8d00160824b8100052881ec36963001880276e0001c0847080524187120000c0815ec50000c8801e,
  0x8007eb03f708802c080147500c59082d00800bfb01ed3081a40dca980012080521f0386bc802808153a7000ec4800e213698001c0bbb00002a02408400d2286f08001426cae0004208013ff00175c800c023ad4012408208a300084c841030e12c001c080047f012474801e0800fa10279a8801e1137cc007a08000c505e148801c080006bbdea00802a096504001a080108501b238803c081a61d000500804e131ccc001604f4e8000c552ea000440c6bd800040800b5101a370802408006cd3b8968800e03d84400720ba5480004d3fec0045c1b121800180800ad9013a288008080067f05cdc88030080079d0bf168802a080467b0003ac8012826a50002a0330f4000c19bca4000c12cb74004625fb60000809880ff000010801c08000650390a880540800e95051b708506080058101c2dc810c10aea4000c04761c0008,
  0x93d480076080060d351f9c805ad41f48035c0e82100186081ad31001cfc80f0447e9c0054b2189c0036080305b00103080c4080021d0248b880120811bdf000264801a08007b5012c70804208ac60300002c80400ad8bc00060688e00006080056500a08c802a08014e7356f408002041a7c004c08013811075d483a408df1c002e1000025289c80803c080089b03715880ec27931000a80818f2f0003a080941c8d38002a0ae38400122d12c0009008003a900eee080d80636f00008080008b05c7a0800c1205480036080029505e16c8168315fdc000408005fb032b4480ae080065b2ec60880480800a1f00616881940803ec901cfd080480384a0014404ed78039408000c132e650810840b4e00006080003d0a887c8002030550002408029f30070488040082facd0006a88014071e60000601fbac002801e8c4000c05fab40012,
  0x1cffc0040195d2c003608e30db000030801e080076d00ef94802a091aa0008c080051500395884c202441c01fe6af64800180800c77939f88800a080af5700036c80a2080152905328081764e3c4400660800a7b04e638803a034e6c002a08002692bd40080200861e23000040801001dbe0007a080071f01c78c803660a1c0007e08004b105620c808208007c90021c0802c08205c3000388803a0fec1c0012b918100096657d2c004e08060df001848800c0802a9d000e1080680800dfd017720809a062d84003808001192986f485f80810975002bec8006080c3710027008014080070904c16880109c43f80036a5a6ec00b401af1c0126a970e80050080268300239880061012b400360b0080001204fde400fa080315d092fb8800c0805c51004950804808060110159c08006352cbc009eb938e800060809023008b7c8078080baf1000914808a,
  0x151aac0012087a3f300016880260b1494001e6ceba000ba0809851008fec804e091b50001e2c4f64008208000e9031050803e08003375d12d4800408015830043ec801e70a550009008001f343fe308114080133700bd48808604a2fc00760800fa722821081346df0a8005408006650a10c0808a080327b05b054801205837800400800805017658807e08024dd016c5c804801e744003c967d64007a33dcd004800800c256f51b080242761b80046080443b046e24801e22a880006c0800d0f07c3688020080768500e038801cc6369000e0080770500413080b2086059300003c80a415de0401320800047080007f05df2100348fbb48004804afb80008080199700105880460801e25188b2c801208133cd00034881ca0a0984000408053ff003abc801a09d4227000008800c01dec0000408003d707cf98802608000f10586dc80820804193007c08801201e4740014,
  0x80015b2d8e94801e0834ac90006b8802837453800e00800251011f68815a080401b0004ec812208070bb01a7208012329bcc001008030950213b480fe0801aad000d60801008001a53b55c0801812939000020800eb100d6248016082d17f0000608020080003b0b5d2080040911f6d000018802a14580c017408004430036cc817a15b328013a08006470148f4809608011ab002fc8801c080085f0949b080560cdd44009a0800137043a70832a0802eeb0657b48002060f3800100809a9d0035e8803008003ad01d32880140eac10000c08ddd800f027fad8012008109990006f88028195f480020211948001e02209c008208003772a1db8810802afd800c208009ef01b7e480040806965001e6c806e080011b2e087080480d23a000b208016c3002f4c8008080061101c804803c0800e09032b048022416550022208012474496ac80f208024bb0029a8826e27366c015e08384fd0000b080b2,
  0x80009d78e2ac805e074178007abcf29c0238080a89700044482a01f637403aa08000bf017c308066023a7c0054081cd41000cd4807e08000c508000e9027141008a08002cf00e6a48034080c3ad00587480060803419046848802c0827509000260803c0add739000008802e0802a13040b3c806c13dfdc000e697408000a08000fb0a48ec800c8523e400080f67e4002a0808477002408800408001370675008054080094312949880080801609003db8801c0802807000d50812e0281540276080a4d10005c880d0020e98005c08005ad0027b0812008042cb00095083b203b8a4003001c80c004880697c001812275400c003375c000e01def000120424040028080003d060c6c801a08c617b0000688040032388000670b834001e0800dd31378e0808c07d69801bc08013ed0050b0820808135a9000600803e0231c400c45d1c2c001e0807885002940806e,
  0x80337f000b888068080148d0226a8805ac2276c014a0842f0007e0ed77c0016099a98000e08194570000bc8018080026b08bf3c80520466680062087236500011c80100801f991754dc8042080ebb700465080960233ac003608070cf00064880187067e8006e06d12400e82ce2b40044cce59c00460800cb57e70f8801e021d44004209d935f00001880f8757dd8015681d12c052c07970400360364c800267704d4001c0352bc000c080158f21b934805c05068c00be08001eb10ec1880c008bae800f8020078007625c8e400080e5db4007c0800f0b02c8ec801208010690d5b1080180839c610000c080140802bf9005878801208004c703d55c800a080051b0049e0800c05f9b8006c92007000240802345041ef8801803e0e800060c3bac004abdbdf800883724f8001408c2441000020801e,
  0x2c8dec001c08002a101d88c80aa080010f3104a8801677f0ac003c095c69500000c80180800f47015ce480b408000530eb41c818808035a1004c548004080043f00aa4c80302c1eac000808233dd00008c800c08023590b555c807e0800a390026908046034824002408001d30208a480240800b29077754800c072a5c004803990c000e0808a41002450804222340c01fc08006fd9d1c94838c715dcc000c085aee300014c804c08000610d0884807408016d30d0634801208005092ee1c080f69cea1c0172211e90005c0800d1f0a39a8801819e7d800060800a999afa7480220800ce500c678805a085ba99000084801e0811357000c48819402b2e00060080177705c1e0803a08004cf0334ec800608003730964e0800e0800e2f001fe480100800fa7003cfc803601c9c8002a0709740030061434000c08002e7029094807e0802db3046230807208215170000e48452080096b576458811808035650107e88198,
  0x4097c00300804eb502c164802a4872380042080316700249481620a1f60004610995c00060821691000198804804e8b8000c3f6de00006080085100630c80020c75b0001608426430000fc800c08000d3080052902d5ad0128149efc0046080018d00d8908018023880000e080177b00458c802a0802d89009830825608003ad0225cc8272080115f004e80800a02e9bc006002709c006c080067900249c804202961000181786e0021c080322900772880b60563ec017e0807a93006480801e0304d4000c87852c001208000350a1118800208037f3015f6480c64241080024081cc790001708052080156b2b0a34800840e2ec0006071dd0007e0803cdf0572748018080c83f000824806c0812521001b7c8046cf64e0006e08000a708006b9028145008a0344900016080008301d76c80e6054ba8033c067e8000580805d67000450816a1cb59c0054,
  0xb6676800de38a39403a8325c94003a08077ad000318801808016ed021648801e0803c530012b48006080f0bf000f9080142360f8003c095e017000010802808029e90017a08066383cf4000824f90400100800097157bb48030080138b004854802408002590062c48002044e58000a8a7e2400440802bfd00491c80228e210800e408003fd00cf3081100801115001430809c080036d3148d880b408127f7003df08246080758b003e6c80546fc4cc0022310698003210067c00dc08b5d81000084806008003f5010f5c8036080346303b9d08020326ef000520800161058a7c805a193428006603675c004a080006d0256b880040800d0f386d90808c02229800340800c914e8f70809e0280e4009c0806f79001ad48106083d3cd0000f082dc08f1f99000018807a0804337019c5480408a82a4001e1910580164080044502906080d206d10c003604897001da,
  0xb32ca001300800a39074580806623a36c00060800209006d38802a61368c015c08006a306ccb480aa0800e87217d9880967bc60400160809883000210807e081e97700156c8006b979d8015c943ad000480800851330420801a080057701ab94801e37375000040805fd50182e88074081aac5001cc0801c08020c500e47880ba9452c40050cd226c00960811bfd003f58801e02d9d4019e0f62f001263575ec04020800bc31a9800803c1160d8000408001b700c1808096085581d00015c804e080055d0065b8802c080259d0289a080041feb88005a086d9e1000084800208000594a8760802808020ab03d95080723f5f7c0096080025f196740802608027af03b9b4804239fb90004646758c005608003590061e881e468d9300048080006508008a502d1e1001808248390000908014354178000a2b7bec0080080c3ef00112c808408102590047ec811e080018501b3f082b4,
  0x80029313f398801405b9d0011404431801980805989007028813c6cdbc00128104ff0012a0802027001c74801808051a100078c80c00802047001c2c801e0800cf1002c7080720802c8100453c802cced20c002408010850034b48066080fd550015e08036080266f0006dc804c68595c0104093103f000014801e24fc98002a0801279193ce48064cf4524001e0489c004f80828de1000090802c080015b112658801e251cbc005476018c000a5cf28002a8094699900001080880bf820012e08000b308004490580350012080011b080017f1264a1000a08006cd00342c800e3a5530003a080006d0395948020080464500b05c80160803e09000bd0800633e67c001201eea000920805617001e2c8166021ab0002608013f9002bfc802208013ed0028e080380606d001020802a01001454802408339710001c480100803f8b00120c80a8080daf50002f4804a0800175018d608204c3bb48021c,
  0x80013901c8e480060832a9d0006a8801408028490009508060172e10000408003710280f88024200000308001334dd3c1001e080085d012624802c081f65700073c8010133224001408003a93624dc8036080125300206880ae284a0400420823b93000d88804cc3438000141562d80048058058003c16b550000c080377f000508804208038c9002c74800a0800f4f026520803c01a838035a080587301322483fc06d11c02a00800397016314800231c5f8002808008dd033fd8801e1c22ac00381c545400060800db7026990805808239c5000180807e8884a400021c1380000c08063c50028a880786ed848000c025a60006008002775d53e0800c0813b1f001d68800c080a9370010f0800a238ac4007808074a701491c800e08002830075b080340800df309fb28800205b53400242cbd7400ac28968c00d4cffd34008217e548014a46bdd40066,
  0x4ab40001c08000f10f29b8803616e96c003208004ff005a98805404acf00028019bc0006e10e2b40034525f6c002a1587480056080008908000c703a93d001e0801fb5020840805208003e500e40c8068a7b09c000608059b30035c08012085688b000094802a08079d90004d8800a4e2d84006805101c001c0b1f0c014c020f8404c0ccfbdc0104080f91d0015f4828808644c0018080667300065c8012da838800040224a00026084586900004c80060800277019498805401a3e0003a54c75c004808003df0bb254802a080b80700013880360803659004ecc803e080df33002c608034407c28001a08000b508001b701522500460804771002448800c50ad200054435b88001a0803ae5003a8480040800fd3006bdc80500a7e9401300845f5300011482160c0c3001b0aa5c500560080008308003f1045dd1003a16d61c001a0530780022,
  0xc6f6c0024080406d001ee4803603564000480803e630033908002080723b0018d48066087da0b00002080c408004cf014a788018bac858007213b50400360436380014028f70002810d1600080080113940d9e0828e3bcefc02b20800233020660840c0b2f98003c450510001e08009710293c4800201a0f000460817df1001d34801208084830100e080180806c9b000930802c110ba800de08032f9057f1c803c080065598a7c48040057d2c004408065570058f4804c82746c001e08002933a6818800222d15c00528257e00096080296f0086dc81400800c6d021274804c719a8400381efc640042aa38180072080030104f6e4808a04d23003eeba32c403304d14ec002408001f3080025f03cc6d000e08000c759933080040845b5d0001f880141a0a200192080136734fd14802805c634006e08002e3005b90803601b1540012,
  0x80366d0005648002094828007008017f5034428805a47235c003009c954009e08a780700002880402e267800a80803095076d28804208dc6c002008029210a16e4802a020b40002a1542d400460816b0d0002a080aa08c36c00ee0fae90007856ed40002a0739140050088263900004c810812029c00e855a58c03f00801d0900720c8240024bac00144e1534006ca81f9400120801c3d00584880120800db7003224802a0800529004ab0805e6f4bb4000e080065300399880240a33700010084ef350000f0800c08084e30087d88002081caa5000584802e2b57c800200c6cf800704a48e802de01d44c04b008008517ef22480046e38bc005608013d90747c880540802195009860805a0c12133000004805a0801d69016bb8801008001070258188018080634f002568806c969c9000480639000002029f740004,
  0x81e6d90001a480665d8b98011408000df061c80808408000472ff6e8806e0805777010c3480280800ffd0e8b0c85ac08000d305561480083c0bcc000cc9db1c00340b2a4c00622ca6200012296f44002a04dd38007608002bd03645c802a0807105002868807408000434fae008006368d44006c473fa400661794b000120d31a400704cac0400240800515008bec808c091a21d000014802a0800065080063d0281d900940800eb9003750800808b67e500002080243f4168001c080143b014d60803008021af055c80806e08002f9198214806408001c90b04b4808a0808c89000a38803e5b3d6c00a20485980024080079f00a4c080520b9424005008106af001e64813e080058102d70085204d274000a8080068500d470808c0e4d28007837c568000c0800565008930802808000f167e300804808001c900dbf080427c6a1c000c1f9cbc00120800737687d50802a,
  0x1c8330001e0820d400026e4370004c01cdb800140806c73015130804605c01c00fc107a3c001a0800a5719f768803c01a60000540807bef019048806a080091d07e1a4801808020ab0028ec809c082ec6f00015c800201f1a800460e2824001208000a701960880025156bc001808012fd0dae34803a08001c1208a408014084de33000058803003a6d8002808005db026598802a0b30dc00300801afb003da480120891315000030801e3602ac0126080260f002f2883a42d5d4004c8111df0007208b8ac00e491ea24001808002330800925007ccd00220801c130213f08054080035500e2f8802019cd4800221e3774007403049c0046083b4b90000908042258744000808021c700544480100802fdb0005c4802c160a54000403dadc0006024750008408b548d0000788138080d033000228814602c2b400067bf1c000a6,
  0x8001c130053480440801bd71283e4800cb214d4005416a2b4001c616dac004e08038e1073b1880aa052f94001c0803f0b0009cc80545d4524014a080094d002a0086e008012710013c0802e080bd35000984800608001c1010e4880420248c40012080cc41000210803e04603c008220cd30001808000a3cc7080801a0800301407324800a08a3ed300007880780c2358001408000c5077420802a2446dc0078360b2c002e080ed11000d80801a08027c500bbb480406a9a1c001e0849879000330808c782578000c08006ada20ee080a80800709065a70801e02098c000605bd68004008012b3050868801e09cbdc001a03f848001008001252cf35880126fca2c003208000df01819081c848b860011807eed00114080019170ec4883b6082e4b300008c8336084006d000250802e12ad1c002a08000291d6dc0801e08015d731eb4c801e080c707001158800c,
  0x803401000c6c80de08ce00300009080da1602c4001ecd1360002a080544100329c8028401f7c00e4083e7e50004ec80444ce20c0052080269b0067988018080531d033dc880ba080043f05c814800e080bc6f003148805a08066010005ec803c080038b4b266c80420826e73000fc880123dda4400d284f41000181713a0001e2a02fc00645770d400f80646cc04ae0804a1d000ed0800227b0b40072080043f70ba28800601a4140040080010f015ad480060800e2731eed08020becbb00034080335f0006d8801a262eec000cc4b6dc001c081d36900012c802605c2580084080007f1d2db08052080095f01f974828808001011ea5b4800c080011b01407c80060804fa90049388006080a06100105c80620af31f1000008801c0800119080049d0237310008086f39500002080060b2b940036080015101df488006080c59b0049b480d208046d5015ae8800a230ff400360800977002d48802a,
  0x8001d3007c6080120801b5501d4dc800608001c9035950801890be40007e547a740028083efe700009c804e080de59005418801a08636e9000034800a16d4f00002080a6f70002bc800a080023b080061100e6290104125ed0009a0800a9900287482ae0801b310d2e608172069744002c082112b00028c8024080193100d1248028080434f00891c804828b2c400320d37d800104c4f88000c080044f123360802008004cf8f6660801c0806bef0007f8808617416c00100800455003624803e15e840001c1e0528003c0a0f50000e08027190006d4803cc8536c004c080a00d00209480088d5ccc002a039f800012087e76f00003481060800d3f026250804a01bdac00181572f400280802af1000d8c805cca2fec0066082893f00009880dc080015d024600800808000e91c6970810621f4ec01fe15f948000c0801c3d000930838405281800501f6588002e,
  0x8035dd00339c800805bbd4000a08137c3000d8080440813483001b58802208362750002dc800604a178005ab2ff5c003208002837c61908082197c4c0186072d80029408001af0322088044084f8e5000070802a080549d000c94803c739934000c01da4400ba57d1d800d60800125011e4480141492c401902e233c00964997e8021208013f30010c48060082e92b0002b480fa08001c903528080d408790870000c8801c080296507e420800208d2bb1000014800a08004933369188018782dd8002c0809581002500800c080003b073b688058085bde30000a8803808268cd0006c880541713200010080017508002b30759010018019cb0006008ccf490000308078065b2001ac08122c900063881f2080033b0a9c7c803405187c00480805f09010c4481f40802ba9038bb4807c26b5cc02ca080061f058d28802a080079f07458c802cb4f29c0010080250700d34480a8489774009e,
  0x4b5c4005008013c3001c6480c629d9b8001001b9480060118d58003018aa58004408038ff001400809457ab780084080085d00f0f0862651d804006c03007c002a095d9800420b7c14002a043180002e292a7c0006088008001e080051707fb3c8096080032b1c329080f808008532acf4080300800dd30690a080520679d400e408029e30232bc800e0806037000b9880640804d0f002130804a081a91b00050c80240800b5100326c806003fb9c002a080f2b90001a0801601b18c0018080152b02c034803608014cb001848803c0800805003d2081a00800ce300356080de080064700bb1c810c08000ef3109bc824e080077900b5f0802e080025108006410090e5005408cb5db000024800e035e7000300807ebb0007d08142080118d0026dc812e080094d1335b080cc080017f1f7af8801e6b104c001e08007c9004fc0800a19b1ec0074a9f6fc009c07176400f4,
  0x80005903f75080680800b2d014620806c0800e2f0038a8800c09859000060809e810007e4803058b874007e01aa98006c01fe100096086658100005c802e5248680038481fb800121b601c00420802b6f004a908022080035f023b1480c8045cc4040e0800b4700226082160800fa108707480280800c890026dc801e01bf4800bc0804613002e108028071460002a10695c0092272428000c79f01000b20215ac004a0800745004868801208091f3007edc801052296c00b6080059f0210e88028080021d0367688096080020b011bd4802a080038b007428800c08003f50282c080380275b00172080242902fbd4875208001a303065880240812d9d00028080040613f8001e080429d0006b4801e08046e5000900801403b06800120975ec700001c8030ad1d6c004e081a08d000818800a062f1c003e0801003002b48804e270974002e85c470001e,
  0x3f31d000043dd14800248ac96000900800335255c0080600804a570012c0802c209d68006a13284c012008691c0368080060700404c81ce0d39a8012c0800e4b001550803404d718002c08011a1001f10805e81285c019a03d4e00148080003d08000df23e83100180800511049ce0801a080034721a8048012080051b013228800a08017f32651f480560800665012998800a0d21ec00060822c85000078800e083f6230001e480100238d400500800de50101e4803a0800d69002c5880360812c1f00441c817006ad2400d208001df0787a880520329ac00480800f5b2ff40c801403632c006a0800409007e18819eccb0940588080189b1fcc148050881864003003eaac009a080e639000138801408004c1023d10801201a144002801f6bc0044080ddbf001844806a0800b5d001c80806cb058180132116cf4000e419de800160846d0900009c8006,
  0x507e000c4080051718b02882d8080336b0036f88022131c3400980800bfb01dbe48148119ab4012208050930037608066638114005a080044f04ad20802826c010003c0800eb70011b8806802c288004c08003fb01e9f0805a080006d0800209020b8d001a0805c0b00200880163f309c00c808012bf0020b4801c0803a510160bc801e21865800dac319940022087b419000120803c021528002407d2e001a6080058100e09c81260800133012158c0960800bb70017e485aa36136800ce0830deb000064801608003550054c0803e0800cbb93c904801c06de9c003208005db4f4c48803408033eb06ccc08018080153d000ed0800e0c8f589000004804830ecb400763dc4b80012080cfa90004ec80660800bdd0096d88024080062f018b40808c080161b01b248800c08005ab0488f0800a06435c00ea062058009027d3f800605bdd48000e08001371d0b24808e080062b04fdd08050,
  0x803103000ec48026080162518f028802a08037a3000794801e08a8eb9000028808e16acdc003003bc0401943b626401029ee64005be7cfbbc001c3a5da40030083a523000174801e0800329005610803208120a9003a94802a0800515011f08803c0af6400036080112d00200c800a08023090006c080244cc45800180800137080020b0ab9190018080b3e3003dc880060be344003808003d7003f5c80d0a649f40002244348006c08097d3000220800c08005b30034a8800a08000a3080044305a4ed004e2d09a80138067bd801d60808353001b4481b0121d24025608001070b9190801808027ef032b80801a080085900736480045cd14400420808477001a408068793c30027008414e500007080f0080a2a9000ef08024054d280004080194918b8e0803c080035f08003c7018a09006008001b17d40a8800808004bd027118804c080413b00cf00801a088b5710001348010676e84006c0800c95003bdc801a,
  0x800aab92a924801e0801127008a188024135e70004a0802fc3002764800401d8d4001403edd400523a144800c208004090432948010080006b085f5c802608005ab258b38801e086412d00019c802e04ba8000080804ded0049f0805802a6c000020cb894001607d9700072080004f082cec80a208000a7080058101aa19003c08000430a05f08066080349100072c817a37893000e00800ef90b7e508508019f2001fa0800b7b001abc805a080010108007cd00eaf90040080021d4a27288024083b6bf000150800cd36008004a0c536c0012382d200016080058f00f1d48042bf24d000f2082618900086c8012080091d00534880e80928f800bc08018ad0024e08016112a3400120973b0002c1d8208000a084cacf000054800608063e9000618800cc1644000300804cf10010e08050a5e740002210d0940014033a3c00103f55d4002a0802ff9019b60804e,
  0x800f4300734c8036ba161800e808007ed002ce882400800c1143e2e8817408006cd09f84080600801583001980805cceb7d8007208011a704678c80f0029a5c01187c46dc0320080022d080052701825d00d80d42c4001e08002bd00a8e8800c145c700048080018d04f9008010080004908000df7c0561002037ec200064080020b0075d8806c9beb00003608001510116948018080103f001bcc80aa0802479020b3080ca0806ff500021c81220837b0700011880660800fa31418bc80104e78e4003812590c004606fb700078080170f0caf2080bc080013910bcb88034081745500138080247e51a800f2046ccc033a030ba000c002c6a000182b431000180808d0d000600801e744cfc003e9a91d800305b8f980036080021d2358ec8030d585f40018080028701271c817a056a98033c06bf80002208005d1afe294817c08070e50126048004764f040024,
  0x800abd3935c880e831ad1800f80802669094048813e043664001e02f36000160800295338c04801e08001013c133880120ac2e1100000c807808003f5049cd480060279d8001e0bd33c001808106910001148098c0da3c003c09975bb00001480300bcc740244310854002a080026b00e628800c4379d0001a0800d8504681480060800377011bd080180807e9b0001c0801809535c30000108016094104006008000df592af4800c04bf0c004408089b30044fc807ca6686c004a0800e9506aa7880f40801639040a7083fc042348027e444ddc00720803703001f48800615b31400160a9500001408aa2ff00009880161b924c005608003013a6600800c180003d059ac880ac01d610008a0aa01c0044081070b00071c806415e7e4000c5d1aac017a08c460003cc6e058000e2f58ec00420800f0701ca48800c0ef3500006,
  0x8daf9f00006c800608056ff011bb0803201dc14023208028130116e880261c9d5400a008192e500009c806eb58d6000520812e0b0015cc80360b78d001460802ff904234c806609ccf8000c080071f0879a08010080015b00f3c080180800829004050807e080041906c2dc8066036cd8008c081373500011080640800dfd0018188170080c8f9001018807608010bb1fc524802408034af00204c80302dcec4000c08002b3038a9c800e0801693012440800408000ef0b2788800208eb4c001c02af9c02dc08156050000cc80cc0820a4f0000cc801a162e080238080a4ff0025c880302bd83800261bdf7c00f6221d50018c08008cb682018800a080118100198c803203e9e0000a080010f080042504a7cd01eed72d3000a8809ba000288030d000060808f710017dc801e0833623000048804203594c00560800fbb072f388450080011500ee588100024798003608f52c001a,
  0x1dbf5000360357cc0036080df130063188020080130d000f28801c0800283005d00801e037374000c17712c005007907c000c080e1890007b480ac0807ebb00062480a40801d41000afc8024b87c440076080295d0053a0801a28dd3400a211e4c800b83c41b80180181e7804b608065a50015fc8198bc6f040020040d8400047fc65c00243f2bbc000e08005fb004070801603ad7c000c0a648ab00000c8056080353304f000801e05f9d400527a9d60002c0805b1f000818801c080a5a30094508014368ea8002a08006f100719c80060576980030037d0800cc0800a4900fdf08064d90c0800e45caa8000080808b090113b0802402a3e8000a42666c0038080380b004204801e080076d0118288036b07e3c0060080353b00931c84380fb66c0138c5bed400340800b8900273c80421000017700530802a,
  0x80044503ad8080100800985b82060805640f84c00b2080007f08001c90c3cf1001206417c0134acb08c02ac02e12402c4080007108001f72d9a4d004e0c4858008808009e309c258805a03c51c00325e226000b220370c0020080052f0396a4807c080dfab0001ec803c01a034002a08017bf000f7880121d376c003611fc58003e0801e13001d8480401bd044005438d05400425883000072af15bc00480804dd7007aac805601c6600040080025f0085e080300800ae702c4008044080102102ba48814406043000060253b4003a08000a303e430800e099adc00b20820167001770810e081412f00120c873405489c000a0801607077d78803c08013431f5f60801208001e701302c80560800295057370800a2004240002041f78000c3ddd2000480800aab7f649080060c5774002a02cf50002a02dbb400183dea34008e,
  0x111d5000660800b1b1cff8c823a0800841002af0804408006110047988100a37ef8001e0801297001974804a028b28000613a32400720426e800602c513802f411d38000ae1e266c00d20800e0901b6808022080074f0032f480800231f400b8080071f1e4554801e08003ad218c10800e0bf074000a080378d0028e080840698e8006801a368001c049fb0012c3799c801b64797e4015e1240d00018080024b052960800403fd98002a08000c50800481047cad00e403879c0020080058f00a3848022080c911002cb8806c080963b000a2080ce08108c700045480240804e6700547c80be0207c000360800fa1040f14809209ce90002418000057ec238c09408050450015c0821c08000e908003e5013669005005c948000608267790000ac80361ef2b000ac080169706e988800c025e00001a115424008408138cd0011bc8084080199704db64801e,
  0x2f4e18004c08021f5003ed080680b7100009a0800b4700777c83087f171c0060080191b01f69480220800de734f3f884a01174d800180e16580024080beb5001100805a08394670000bc800a08001d300ea78800c80b92000366072e4004e08096cb0038288084084d0cf00009080564f02f400ae01e998002e08000a708002650349a50080151384000408000e508000f104e985003008007db00c15c80140807f610049fc804608032f9008f708032080008904b794804808046df005d1481360800d0302e4d0812205ea3c0376080118d14a900832c171538002a08006833846bc801c1edc14003c080058101e21c803c032514000855804c00540a951400169a7a78005408002692dd6e080026a444c006c0385c4002a08002f934ff30800a08003c7020094801408219e30000dc802a061460003c0212f8000c080a7590022908030019930002e9af9a40072,
  0x80571f00600480d208005cf009a1082bc080040714c508818e035d4c001e09493e7000020806408007bb0122b880060289bc00429d12c8000c049170002a080017f009dd48006080be7f000ff080180800cfb019620800e01eb14009008049d300179c81f212980000461d3ae400300239ac0014cf736400a63035a00068080c2050014308042887abc007664da600002ad3bc4002e080001f0800329392101003c080aa830016f880360801b4700b49c803c081b4190002c480500b80340004120564073a04898800161e056400120499c800b6082f7cb00058c808203d8d80044088152d00004080843b37880058080642b013f9880140813a03000160803401f1580090080786d0014b880080804d29010a388042080026b08008a5006eed001e08002ef009518807208014e301d9b4801c4a5254002a08002b3015348807e0800223045bf4800e08045c7001880800c,
  0x89dff9000018807401e5300034080064900f07880660853ba500005480441170740078cabe6c00dc8990f40066080465d0029a0801208006ad01091480120800035216e28c048080045d8be228806e0811ba50006048036080aa71001f00803608017f502cb54801e084396f00006880602aea28013008070ab000558820a36c5040158197624002409e3a402446a208402160800b3f0049f8801a18c2fc000c674c54000c091da8100001c804202b9300016185ebc00140806c2901049c80240808c0b000b8c800655c61800100290b800aad58c5c00542518b4001e080412100e590802808214e5000fc08006084cf6f0003fc80547ff0d40182019c58015c0415d00084150b08001608018c1003f3c803c0800eef52f95c80f80bdca400de9797780174061250001c662b680006081e5b300123c80183db0b40044,
  0x80023b2214b4801e08000590cbb808008090984100005080160800aed00c6b4801a336f10005408005c900af18800699202400105c670c0126080635f01d8b0809208b867500005c804e096224d00001082400800f470165708088080013300fba085b464d67800362f11ac0022098865d000018806008000710565c880360818b570000fc80621af8d80018aba1980018197728004c0803dbb0004e080120819c25001c14800c08005990c9dbc8042063ba0001208006557b1824802a117ee8001823bae800560804d8d01aaa4803aadf478002ace403c00300a560c00180800ec3002244801a0800209b7a4008048d0bd3000040802eeb003af8803818d288001207733c00640803c4300cf2480e6026440004616f4340104080035b010ffc813208075eb001d98812654e47401f0080009d020f7c8120d69824004e08013d93aa3408032080448300a1a48052,
  0x660d4002e080178d00186080120498fc035c08033830007ac82dc080085177d01c80720b2809900000880ae081aa2f00211c801605a1e0000e08c0a01000074802e080071f00223880660806c5f001c748006074a30002a0808ce3010d4c805a080033700df988050bf2318007c197a900054080467b0043388074080314300296080880801b3700a050810218a65c0038080658d00188c806a07e018004a0800557004e148064081654100057c8026080033d11cc20800c0380c800040811a13001b0080240805093003ac88008bfd87800280dc2d800b008017d5009a48804c5ff520038008051170003208238089e0f900009081040800d877b5f68801608006d9052fbc80480801ec1015c2480620374d8000408194e90008a0808608008590025fc80b822187400c608003df044778800880c048002e080027717b0bc80800bb33400341aa42c00860ab0e8b000008805a6f11140004,
  0x2aa6800d41348900036788a8c007e0822ac30001b880a20840e5b0000bc819c043614002c060664000c08000a7025d3c800a080467900a7588066081159d000f2480ce080098f4e952081e60818aff0012148004a951a400d40800e5d008c14801e03f68800a008000d321c258804e088a13f00002480140868a590000ac8022603c6000b00c8fc0005e0808b910009fc806c14850c001e7053f0000e080621700088c806a59e20000680816e73000f708120100070015c4f17080246080277700989c800a0802345000f18800c080009d05bf80805a586ecc0018082f7a700098480060801e3d0142b0804e0502a4001e4271e8003202e51c0084c3d36400ee080fbb10001b080c80800c5b00556080700826c7b000c0080ae052734005a08013eb003690805a028b8400661ea2300026080214900ca2480a25fa460006488ef78000e,
  0x8012b91ef4ac80ae190660025e10003ad004ba480d205318002380804087001e3080380800df3001b20801808000e92cbbd0803a9aaa24003608d9c570000308030572e50002608ec6bd00001480fa080044f02b6b0801e080051500e4fc800e5e7f4800220244bc00604fb8f4011c90eac403161f3d7000021edffc0004080040910d94c8026084b743000428800c08057ef000ac080a80823ac50000b0801608025e1001104803c5097e400ae080065302ea7080480801ce10010e080c012f5a000aa43822c002a05bfe8004e0800c25001a1480340806b27000a7480260801c19047548807880a83802f87342f8013408000b308002810173e1013003fe40003807acb000d608001750d037480300809c97000d44804405d5d4000c053e7c002403d40c00402ed514006e854000000c03af7800540abd40007008008f501ffe080e4,
  0x8016ed06654080f67d316c00420800aa908ecb0805c08007cd9837e880d00800397004f38811a037ecc01a602e768007c080008905748082c6080082939717480960804c2101ac0880363018d401860d3b50001c0802275010ba8800e19fe0400420808c4700cd7880462b8144005c581f8c002e05b4e800020801d7500b89c808e08043b500202880c004a8c8001e3333b40006080010f058110800e8629cc0006247408003a080281f0137dc801e0800167015c7882ac0404400354080391d0017b8818c080000b348000c00e08044bd004f8480060804eaf027448801208a62b900004480220800083040590801e083951d0004148008080028701778c8040080013d025344800808010b102e76c80d084e1e4000208005d148cdf0805a0d131400a6042c9001f408005150030c8806608002411b362c801806cc7c002e080150b012b1080720800e710166bc8006080a28b00474080c2,
  0x3998c002808362d5000054800e10000537656e8815a080908b0002dc81100827b1100026c810808031c305504c80ee59da3801e8479b1800040ae990001808018ad0ffcc080020800e3b007f6c8072110c9800120d303c00062091b80028080160f021f18800208018070032b4807690f52800020800abd036754801c0805cf9001a64800608012470aa6a080060800c7711907c80020f55300024114de80018077d88002adbf89c008208002f5378e4080ce0d9904003a080175d00219080780800db70159c0800e08247310001e4806a5f50b005de78c904002a080efad0002c0805208049690088ec8032027ae800300215080016080207700b2bc802c93fc6400ba089b19b0000208010d79c400084080201d0f44888048080063d008628801e740cc4000680b1a0001408104390002a8811a08000c7c1ab94803a080001d080002b37d7f1007a6d556c002e,
  0x800f4f072e18800a0800e21561e34802a0801f850079b080720522cc000c084bb1b00003c80320800269d0f9d081baaec81c007a08005d10c495880460800bcf00618c807412ce24007209aa66b000010800a08003352c610c80b408006474483d481e6709c980030085ae41000198802c0800af149a450803a052ecc00d4019ccc02ec04275c01ac081ad070004548010080b03f00222c801807baa40032080163901cd5080420801ac9004f3c80129c9f68004608000c1080010704b0e50092080229f022b888052114234003c08004eb1bcbdc8122080009d542e28803608004ff008024807e062c5002920ab8ed100000c80560801d5304ea40812c0477c8011208003ad006b4c80420801a6b01d7c080182893b00032080023900d67c804c06017400620843b0001208000470c6aac8004087e209000054801208001751b6000807eb79054011a080006b103bf0823a080323500210c80a408042d300a25c8090,
  0xa7d18000e03fcf400fc08028310441c48066023dc800dc0782700198080008908001a508c8210048080e567000150803e0800af30067dc805a0b5e20005a2a77d40022080004f0d285880060804e37009bf48032083a8a70001588010a59b2800120802fb30009e4806e080042d02b14880d20800d21007a2c838a025960003008000ef011ec081ec22b478000a08ac6c00120800869008370800c0800b9900f468801a08037f70010f4802208004cf4055a08060080127d18e8e08002080b0050023cc808a08001b73ae87880760295ec002a0a1ec800320800097080010f0685c50028080ec7b00012c815808006cd9345648040080dcbd000804801e04ace8005a142aac001a080548f0005808018080028d11c810813c080034703da588036066a5c0108abe9ac00265bff9001669ee6a403b60bdc280054030cd0001e029b4c001001a544000208162a3002ad0800c,
  0x46f3c000412cd1400327b2db000046c3948000e08002e314f0e480b208007610058988018122928001408003b327785080180397000040190080000c93ab180036870894006008007f7134fdc80060802051007170801808000890bb50080a808009eb00d290803c067b78006e081c92d00167c804c080038b00cce4801e080082141d6a880240cda40007e5d627c005a276a5000fe08021af00151c881419d2440012080b9ad0003488018080467f0032e8803802d118001808012230018f8801c2229c000082675f00004031548006008007eb138468806e08000df0800139016ef500843950cc004c5bbc540036192d800012080a6cf00396c803c0800c610038f48032080094907eb80802a1f8a0400100800883014db4800e08001a308001b707a6b1004c0805f35000b8880200cc5d801120800f4f003e4c824c0804fbb000abc81ca39b9a80130,
  0x52d8000a2082edff0001cc8012080023301b608800a08009430026f480060807ef700040880320801c190d157c800a8dbe80001e08c715d000084801455b8fc002e080001d080023b17afc100540805171002e98800608003350565a4805407424400600803c3502f81480366f5238001e1ceb4c00720801fd304480880180783d803a40800e710113e0814a04652c007c04e41401ce080bbc900a1b8803c1fc2000032080040f033eb4801c08142a900078c80362215f80080080d4c5000118801c0801e070212408054080005308001855047c9008c05a200002e080138b16b09c800e056398003a0818f6100056480682cd91c00ba08001df33fe5080120a885c0006081b0370011e0826a54200c001008029ed03e25c8050a2d7d4009a0cfc1800241c6770000e083125b0001b480166556380662080094d01b82c801e080194905beb88028a7aa98003c7192800002,
  0x80003d5e37d080600800137666750800802df80002a106274001c0598a4010e08955cf000018800e080049d029f0c804c05a0e400020802be7000be0807205f50c0036028e70002808018d1000d80801a08108b300067480040814db30001ec8024d7244c00900802849000b9480fc08016b5003e1c804e080585501f458800e082ce15000164804674046000120800ed51131cc815e01cfc000640802a6d08cf2881ce1e00e4002608dcf27000050800c024cc8001208046d30217648066080062f04cd0880600800ab52a3f68801e1adc94000a63c73802b8086f6af000048804aa0312c002a0800745010ae08052080060d0203f480061541d00002080052f01d9d4800408004ff516a1480800baa6c0006080254f0839188064080009707bf90803208009f700484c811a1d670800f00810880210081c277000188807008001a317a5e880140803afd06dd3081da08369d1000574819e,
  0x80006d5d2a00803014c2200056080321d0015d4801c0800c116cadac80e60911500084051ff8000a0804b3100fb34801208047510079b08002086b84900004c802808065b901176c808608079cd00205080360800d8500322c803c0803ec300339480a8080003d0a1554805e08000ef080015106f421070e080359b03528c81a418f54c007808000f112b574800808003d701d84c8064b132c4000e08001eb02fc688030082c84500093880161d6c7c00500464bc0028d10994000c1513d4001a08001510f0550809614fdd4000448ba3c00180800481007254804a080215f02859880a20558dc004e08009a30f4f1880240d7f30000c0801b0517f5e8806c0d6b40000c0810f79001a188012490c0c011203e5e004102aa64000480802669005770803c080083363bf488036080051109b77480060817cf30019c0806cc274e800660a1794001008594130000b48020068b9401f6,
  0x1ef0c001e41afd8000c8b1910001e030f0c001e0599e8003c443b80002634366400460800d0140366880360800dbd002e74802a080c5470004c8804e08127150000e4812e7a5c9002fe080925700f38480f030a50c00620ed470002408077b3008d3880242a47c0009a08b794005001a86400be0800665043bf082700c4710003e080144502a5bc801c56ae4c005a0683b80020258898007c0804dfb0148b0804408051df0383088058bbea68013a0800e3b047d9480ea099295b00001080d6664104005c08d101100001c8004558474001a0801f91004ff0801220210c008206787800140816da7000880832808002b308fbb0803e49d2c4000a0801b91108a208026080127104d9cc8202041490010801a1c0014c080014b024298808a08a453100005c805a033b6000220805cd70015e4804208004d5192f78800c,
  0x8003372a20e8808a3818dc000e12cb780018080690b002d68801834f928004601d49c00e40803cd10062ac80a202886001640b36c110000088034670a700078080dd7d0003c08002a5ec5c00640812ea70019ec8006080002b080014b4e1f09003e173414001c08007cf2db5bc800e080406d003ba8803a26997c0012028200006875bf3002be295024006a0802dc7047220803c9f283800662696dc00060581d000141878b80372114d9c005417fec4001c081acfb00072c80200820ed900097c80189f005c006a94f62000500800ceb0b1ec080241546b8001c08001010800209066cc1003c080dc39005dd88048080131900d818818808499800d295128c004838e2c4005a080d0cd004fc0801008162df0001e080cc08006fb0d8c18800608001eb2c2fa4804e0893c35000060800608004a36c2fac80120801b250deed080a20243840054,
  0x841d9b00011880900b17b800100800827001f6880140800125014d20803a02e29c010a0cfb78001009fd0800440800d1300173080063bd53c004e0800335577af880840800fad216040807e080460300062c800ccd1c2c003002b46c003c080242902941480302e21cc003408b533700003c800e0809ab7009c5080a6080003506e064806e046bb8003c03d8100028080010d0800191013b01001e08001df00c3b4832c0a301c00d20ed42802a43c22800032355db4000c080083f0699c4800c0802f810152ec800a0949c80066080107b026b5c806211d05800f0046358017e080005308002dd05ae65006c081e2d1000dbc80300804c930099fc804e0aa328000c4ea9800032080554f03131c80a2084e157000058801e098370900001c801203f1d80022080457f0135b481020805dd300039080380800067080023905a941044408029d500b1588166072e4c003804579c003a,
  0x528a38002c080119b0600a0804ecc4c640030080399500944c802a08001cf008cf08078082bc97000460806608026dd0b78e4805a080085110292080062731c4000a10000e906f780800208000e50102ac805807c5cc00c00a4934004a255ed800106468d8000e111b54000ad390680044080137b128920804ca9f93800060bf04c001a080055d002a08802a09c2a4005a228a0000460806d730002c480560800727003b78800aafc76400660800d0f1034e881fe0801087004524802a08001cf008748811a19427401b608006830a12c8804261cecc03c607d658004401c22000482ab4500136080059500cb1c80a402639c000a0805f270013f8800e08080f50015dc800608000950420a080ae0811f51004a1480100a5534000e08000e50582e8803c081522d00047080300800dc700307080125a7ad40040080003b419a6c805619af20000c,
  0x8001190800175088091016c080009501de6880e4a2d1700182147fac00467fb000008c0812b11002048817e0800aed03e454815c08021590115ec809203851000120aa9a4003c0800f0b5edf0c804808ff6af000044801c08010851cce54801a085a529000038808408000ad016f30805808020110a6ec08038cf37f00006af814c003c0800be9002bac800a0a8408002c9b35a0006408024b501bbb8812c080028d0072c084b6028e9c0018080019912a83c801208001bb0145808044080020b2e3df880b4080003d085cf0803a0cec940078080263f00222c801a0801ead0deb18805408003b3054e50807019a370000c2082780044083fce9000230802a092113b00001c802a01b0e8009c0dd1d0008a74e63400640811a3d0001bc801e0f8da8002c2ee680001287832c00120872ecb000038805430fdd0004c541428007808002230083e880200802a1d0476088508,
  0x800aab002c7480644b0294004408018c70189f4805e080341900157885640801dc5036ae08012080050900b16c8018080122b0063e4800e0836a250001d0800406d2a800322fb48400d20805b3d000a608070080003508001850afd41001408020330007288030080071f4291a8801267dc5c007801dc54000a0800115080024b042811001408009f7005a28806408000130e916080021d804c0016039ff0004a043b8c007e0800f4300116080c6082d0a70000f4822c0c708c0360080266f023cdc82a6080089b04d2b0803279237c000c09cc04006608005e7134b288088059ad8004a097bd2700001c800a0807d630044d0803c30c13800441da7d00028087ba000120e3bd400d20a8c78004a080111503a1fc801e08017f5009008800608287590009ec80fc0803d7b003254803c47477c000c08601a5000134803c083c5c90000ac80060800cc70041508084083e4ad000058804819a1580114,
  0x186200001206badc001603c7b0006c08a618002a06098400e0080017f01c84c80de0926b39000028801808025e10a05b8809008003fd0039288024114710001e0408d400420800abd0106d08022087f26d00002480244924ec00080fb114001e074278002ab949ac000a08034d300ef10800e8ae8cc00460e2a88003201fa440006080033b047798806c0803703017380805a08001850192a480ca0800ac1003c788134080026b0452f0806608003591b709c811a0745700336085907100004c8036081fc6300008880fc08000c502f3008016051e94002a080025f624180801a080028191b784801601f9e0001e386784001e095d480048133218007e08051f7002094809e08038cf000ce0812604ad04000a7f728000962d2f040006081638b0017588018c970c8002a02f064005408052c9002ba48066080eadf000e10806e,
  0x809221003774805a080011b1c4a0080240800869001c388006073bcc0044080973900568c801011099400260be508003c04634000160801c5502d774804a080028d7f8580800c0803e87011788800a080013d539b5c80fc24a3a4005c17284c008a08101810036d0831201e07405c40802d4300280c80780974ec00220803b450315f080482d94200018087646b000030801208015cd01d6348026080273500fc8080120801ee300119c808208008db004f0880020863bc0004ada5dc0018c6d5fc00980a49d40030080046300ba6480226ea88800781fec1800240801297000c9080060803cf70057248012080aced0002a080066aead4003e0708c80022871ee400a4080ceb7004ff480285ad19400602fb0ec005a1bc2e8001204e36c003e082de2f00008880b80800cf706dcc885f40800e7504b750808438f1d800ea08003a92495ac801a,
  0x801cb700096480240894df300007c80940f957c001e08002d700fba0801a3ecb94002805655c003c081224d000204813a08071210008f080580af5000098700bd0001c0807d59001068803c0800c111f44608048c664b0004e08006410177b481e8080701f0021f480ae0802291008eb8814239e01c03ec096841900001c803408009ef01a4b48026070ef80066c0fa94009058771400b2080062bc12df88074080a05b000380804c17fad80030080011b015168800603e64c002405790c001e378af80012027f540008080008308005db01e4c500042b872c003208013bb0037b88078080a40f0002388040080d565004488800e08013ff01580c802a98f618001c3b4cc000805e2a4000540354e8005401d1100060080008b080015b022ff104b4082069500010880b40815c410016e0824e02b6e401720801fe7082da0800c9728b8007a5d907c0010,
  0x8000951cdb08800e14248c00120800b65085468808a25a38c000c08021b304778c805202c028003808001fd74c9a88036080005908003470386550004080045d0053f480660810003004e488090095f253000018804207e234001208003fd96c84080660800071080025715660d00300b415c000c081f7f3000ce48266080070903efb080580800eb9012a80801208025e1008cdc80da0807051003068805a0f493c000608008f5004bf8803c21f9b0000a080739f0053c4806e080151f2ce28085b008011c5217aa08020087e2b9000020802808034ff02c7308020080bfe30001f0802403e468000c1db8b0004c01d9b8000e087343b0000ec80c414bd94002402496c0030086167900009c803808066610002b48016d01790001e08003cb06b27480d4080609d000a6c80e408000c108001011e229d045638de98010e949d8c001c0800ce3003d5c802008000c557b2b480ee08005d54348c8800e0816340046db0f00001a,
  0x1bf580052248b44000c0801da501bd5c801e0800c2f004e6080789250b0008a0800049080013903054d001a078128000c0800833020ad0816c081f9bd00073880140a0e8d1000010802808001bb1e75c0814a080055700acd4801a08005e700ad4880e4080502900547080040709380032080071303f38c809410cb2404a4097a0e500000c800e582e98001e080d6ed00039480600801d9900352c8240081fa470002ec80300f257c0006a38830002204838400069a8900002a0817f5f0003fc805c085aa67000034801008075d101b81c809208134ff000130801c08001df01a3b88002080040745c34480880806dc1011f948020044ccc0186021878006c031c40007c0800175011da881020800f59002844806c16a79c00260801edd002660801608006df175ee480a80801d87003a4481802727b403120800abd08cb80803e132874001e806c1801e0081685b000de8800a084851500030c8096,
  0x21818002a0233a401c00802f41000a8c8008080084101dd5c80160200580084080b569000360800819de30001e08001f700772480460afde8002a0364440042209c100114d28238065c0838b73000110801e08003a102720c801c1549ec000c08001fd0551c48008080041b66a094802208002d7010e90801a07231c006c080c30700401c800652da58002408015050a4dd080700b6eb0005c059c98002808136c7000108800801efb8002a24c374001023ec2c00020395e00006327a340024080005911a0ec801c184a4c001205d5700200080abfd00bbf0802e0801087005cac80420951e2f000030807406c688015416698001a4080204d155568800e8e24b4005a0a7368009c08000e5080033d010451006c16eb78005e0800989005a6c836808025930006348010080144d00f1a4803e092b7000600804e170038f0800c,
  0xdb471c007e019ed800180212580012080041900cb04801ed9c09800600801c8d000b5880a201bf6c0078080094f56f16c801e0800e955146688084080096b0020a082bad515c40036030140005408023bf00c1a8837c0800337024360826a08029210021cc8056080b4e50002e080ba0595c400400a3974000e849f50000a05d21c00140822895000074804609e46b700001880200800b3f09b43880360818f950000bc80a00800abd0249fc802408582490000b48014027434007008037a900066c803e01aa5000280800aed3e3340801409d843f00000880280802051001a8881585b4ab800603d0bc803342e4df0005a08011d10037a4810a080040f007148804e08007730026bc82040c72e4d000004806408001e7014f7c8008082bde9000164801e0801ea101dff081180800557004440801205a3fc001e03cd200032081f06700008c81240803dab00057c801e8d4d280080,
  0x1c6da0001212e3640026042eb000600820b3d0003108028080043f2df12080fe0806e8100847484f208008230b920080dc095f96b000018802467980000080801ac9000c708048080cc590006e08016080027700b814803c08101f90004d4801e032e800042080486d00147c800c01f464008c080096b00724c8106103d4001ec0800c6d003fd8800e1153c400281fb4bc00060800071487410802c08144250019188006b99a64000a08676a30001c8804a57c97c002e08001f7080036d00f76900260805dc10133cc803004e55c001ca3e3840024064e6c003c11939400bc0801c3d00083c80dc0800f250d6974863202a410004208288af000a548012083c907000068802e080035f04c2cc802c080481900b3e48066122e7800d2625b7c002403f944002a080314302c7e880300bd358002818000074151b8805a04266c0026308368004201ae0c0028,
  0x2bb6c0018086ff490001d480061601a00062a8989c00300800b1b023f3c80540800985001bec804208393e9000230800a080035502b9bc803208079cf009d588016080077900672c801e08000a708000ef06c871403808008bf00bb4080de0800161038a7c80c6080397d0118a8807c0801d0900d68080da0344cc03b809ba8400320803fad000a48803c0800337013b8080060864c4300004c803415057c002a08dc715000048809e080a4e100b89c80f014a2bc012607c99000e2bbc7f400bc550c9c01240800089642b34c0a409919bd00001c8004080424000c592644000e0805c0902d8c8806408020ed010080808a0803167007d7c82220800a99053d488108080001f1d1138803808020b1002488809008001390800373011fd9001c32b1d000020804c8d0006d480d8746e6400aca1eb54008a0ea5d00218080f0a900110080240801a87009128800c0801069149f20803408000a708003010f11e900320801229013454803a,
  0x801597058ff88084035190008009ee7000760827f5f0000b480120821c85000240802c080009501ceb8804622ce0c004e5634c0003e05a6bc001e0831a59000128802e0800d4f0063548038552f5c003008027530dc39c807e081451f000c208004080115907c63880204221080010080019900b5688014081d27b0003708048b2a540000a080021d01565482ba080226703ed28803a09b2a4009665482800e63d2acc001e08061ff006b5080520a5b7c001e1486b001e808009350048e0804808004cdd44130837c0ee5d8001a08003550074b48054064274002e0800481436aa0802c0803d370133e880120836dd900053c801807af9c005808008cb04050c801227bbe000022e78e400160800277034c5080e64307e40130080c401000ffc810e2fef9800fe977e3c01ae3469b0016a0d863400f0080048124c3d48046080b8b70003f0823a,
  0x800481011bdc849c242c0400ea7d2cc80138082b03f0000a8803635f0c40020019744001208082b5004ca880280f049800ea08000ad08001df09eb5d001a3158b00004bddb18004408000fb080013300e381006c04fe3800400802659001548805a094654900000c802003bb9c00d212b630005a0f67dc006c0800e1d002e84800c065d94005406a86400720803d85004160801201a75c00220823f530002e8802c89b6a000de1a7c64046808066b900be7c812c080009d01ab4c80060808c3b005e30802818f720001e0800cbb1a5974803809f48400524503f0003c172d58006c08001b1aa7e40803c033f18001408008e18efb2080700801bf7001ec0804e08156950010a4803208000a7024a40801c08011d115c588802a08004a90125ac800207f69000460800e9509201c800c0804a4500f71481e80895f2300007c822e884e60001c0fc85802e8,
  0x7d86500008081975f0005608016080220903531c8006080ae4d000e888044636e200004040a58009e9a7dec003c0803899019ce4800a0805d0b006450803266b69c00180800ffb00197c803644dc50004c28a9b800322f101c000608011f5001a1880220805243000abc802c0d306c00520ab0180050080015d827648819039898801ee53707c008a08184eb0003c886225a597c00084fe9940022080008b23b80080260800515003154800a08004a953346080066fa794002a080067f17a840804a01e37c004008003c7026f1c800608021dd1336e08054080003d85dd78800605bfbc003c140c040008019e8c002408c751100002c8006084070003c0800e3b02cf7880ae02a04c0018080035f0060c480160803d1f00252080080801f51000df08084046e58017202c6c400b408001a3029db4805608003ad00ccb08018080385f046b208036,
  0x1e9f2402060803f37001718805e1279a405c60801b7f04bc8080be63da94005481f834003608003a15ba730800e7a47dc004ea241f80004,
]

theorem S0 : RSFrame.seg 52065207000000 52065207997294 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010104100014054150455004545450504505114515114045155500000454415414515555104151101114415154104104105514454115044510014514544051510504140154415415554104505150504155154054114415015544514114504101514145544504414054015105400544550055414105545414110504104144414514154504555114411115010551554114115411405454101514115415014104404101544150555415115405450504500500515514155554104414150455014505504514151155505514404454544055545155044501515154155115555551451514454551514515555554555505515555554514514555505555555555555514555554555555555555555515515545555555555555555554555515555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065206991808 0x0 D0 7556 = true := by decide +kernel

theorem F : RSFrame.finOK 52065207000000 52065208000000 52065207997294 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010104100014054150455004545450504505114515114045155500000454415414515555104151101114415154104104105514454115044510014514544051510504140154415415554104505150504155154054114415015544514114504101514145544504414054015105400544550055414105545414110504104144414514154504555114411115010551554114115411405454101514115415014104404101544150555415115405450504500500515514155554104414150455014505504514151155505514404454544055545155044501515154155115555551451514454551514515555554555505515555554514514555505555555555555514555554555555555555555515515545555555555555555554555515555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065207 * 1000000 ≤ n → n < 52065208 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065207000000 52065206991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065207 <= b) (hhi : b < 52065208) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065207 52065208 RSData.cov b hb hlo hhi
