-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999673
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:36.641157+00:00
-- url     : https://prove2.me/submissions/d3ed4e39-fe37-4ebf-9ee7-264851bea876

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999673. Every even n in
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
  0x804255025c2482700fe8cc0198079b6400120800a6702e7208034080013d010968801a080629f0005cc801008005e798e59c807208001b108003d100f9c1005a096071d000024802a08001eb611b3880141894d00040081d27900129080aa7ec5e4009c01f8c4001c01be94008404d63400260812f01000128800401f110003c091292d000018800803e1e80102917e0c00ae0c76480136d9eda4043e08010bb0dbd20802a095fc4010215c528019e538d94000c080222505dc5480860a9acb500000880520803afd0007bc80aa080041b06d970802a0242a4009c0800dbd006b9c800609045cf000058801008033a30010688020041518004808087cb012fb8801c01f89000080ebfa0014208129b5000a2c802608003550262f080400800f0b014fd0801e0b07b4000e70cc78006604e41c001808011f510594c801220df98003c08000df6dd0e09634,
  0x5217e80010089945700004880320803419012e5c806a0800871186e10807a080b2bd00019480420807d9f00bb488036080183b003acc801008000bf08006230354550212bd72c8000605e6fc00941180bc00260800ef90014c880181ed118002e56ebcc003c08035dd006c0c80cc0802903001e6c800808122f90005a4801605ba10001408035bf000788804c0843bad0004b080440fad080078080359b002bd88304281c7003d208001390204b4801e0bd7500014091138005211ea04001e027b2800681ac48800183c2a68000601aad4004c02e4640078086fbc900003c802a080008b024b408014460d1800063d3e7c011208010e7001278806e01b6f4003a200238002a4730f4001e0800a31004cc881380814515000138801a080312d0037dc802a1c3570000a1e762c000235d2d800060803aeb006fa48018169d8404d4,
  0x8a838017e0805d6d00027c80900fe724002a08009551a59c8801208034910110ac800c0805ed9000b04800e0804e1d02663080280806ddb02082080900813c25001500809008015250145e08080100002f07b020804002c760000e082309500021480f008030cb00c82c827a02685001a008015050d909080247c02e8004c7163d0005c037958004e03569c01920817419000d588102080321503ada481ce9ed4a800060801bf704fbf4800409687c700000c805c57563c0004080015d080033d01e4a500060800cf124abd8800808000b3037858802e0802b6900b73c80060dc0e00030265f80002408000ad080028106e71901280802d1d0042e881360800737002eec801e100004f3b7b40806e2547bc0036036bf800062824ac005e36dd100018080035f0c66008344854ca800421950bc00d608b2e3b00001880de23337c022e080ce7d001d7080ce082ab2d00055480060800ab50179f88030,
  0x80051506d470800c0cc048001e080267b0046bc80aa080a793001d98800c0ddcb0002208041b7013f1480140818739000ed4804608000ef04063880360803d970182dc80060cd0e000b646378c000a0802501008ca080c2126a6400a81996cc016815239c03180c1f8ab00000480220800251006d688002080353b01c3f4801c01ee6400540473040062078320008202970c003208014d500269880c00801e71093848801c080004f0800083066a81000c0810e2b000a3880321a6d740016080132708f8088090080048b00cb288092080045d003e2c838a080e1bf000280807c0559f80038080838f007d78803a3a484400660bbd2800087bba08006a08053450009e4800ed611280018080af8b002798808e02154c001e080224b00fdb0801e0800fbb04a67c802427441c00360801073001aa080b46af18800180801c3307cf68800c080005305a0f0806c08072d9004e1881d0,
  0x800a9945c90080860e6dc4001008000c104e3cc8018080433900264c8006248088004486f4100066040984000c0813c790003a4807e0833d9f000110800c0805c2f004948803c08625ff0000a0800a0228e400180800d2d01682480181f128c003e08039ef04637080460800b5700218480f00800509025d6484b008ad74900003c802a0800679032bb0801408990530000b8803c080046902fff0808a034f6c00160809a1b005b50801a10d93c000408004930b62bc803e080153d044df880a8087cd69000088801c0800a7b0393f080080230e0005a080280700333480189f1ad400d20b811801500e47d8000a080068304fc74806e9239780004081b163000540804401ae28001208000b3291b9c802a04dbc00004080059501900880d80808a0b002508802a0822b830005c4807e01a50800240817b93000750806e08131a10001c480dc08002ab128cf4811c080ba7f005d04832e0800cfb003738815c,
  0x813b3d00119c802a080044f021da0802e12cc6c0002080db85000800800a08002833106ec805c0800355005eb480425b595000041614d8002420efe0005c6f46e800d802036800541d93500034050c2800440800515014020800c0a3e8230000088006251c14002a0803c290079488012bd077c004e08008271b5678800c08079b1000eb080ca0800e8f58395c801a462368002e6377f4010408079ff000fa480ba6cf890004e085ff4700002c8006080fdc9000368800a03614400ba08003770666c0802c08e5980006022b64022608050fb000c3080260801e01000b8c80040800313004e54806c0c696c004e0804bdf003198855a2c9fec00480b9c6c001809aacc00040879501000144803243f95800060802ba3000b9c80b2219108004e050424001e1d8da000dab0267c014e05dbd000a21a50440006,
  0x19ecc006208011590873988012610f7c001e082707d00017880100e770800305c7be8005aae842400b6280048015a081ad31001eb4806e03ba880004083bacd0002a08054081affb000f18802a030b4c00120808fef008d00806e0484240612030a00003a0816c430016bc801e080005303db30804e11add40050027b6c0004080586f0008dc807a080bcf3000788804edbc6f4003408004810094a4801a02e22000040802d3b00118880080a308690000088024080002b0800133056f81001008007550034e080060800ae50030fc803e080620901b99880343e0d300018929340002c08004fd3baf68803ad456d4001e037398008c0288200018b6ccb000640800517017bf8809c081a5970000f0806608003a1065de480420802cad000c60804208001b106528c807e4aef2000a83d63b00162080332f000a7480fc0c36fc04fe08008330862088032,
  0x4b9f84004208009a305466080300801091060300800c0801253317d4880240376e00008026f3000160826ef10006cc8078d6275c000806e33c001098eb3c004208021c1000b4080020d9fdc001008000c7021a2c800c0832a830001a4800209f680002e08004d5487194802408003d7012ce4807e0306600014dae738004601b864002a0800f0b005958801a121d5c006a0802dc50064b0801e08009e3020a0c80060812d2d002b9880b602defc0046080090500489080da18f1dc002a080878500081880b40816f2d00286080100801da5001500803e04fd44000408001cf2024f48042080d4f5000618800c3bb920009c0800565014ef8805a0828cc9000774805628da38004210b38c00220a548001dc0b9a28002801a748026006ae58025208068ff00045480fa01bde000268e1a3400360800ce500dfa8805e4b4b0c0018,
  0x80069d008c88806608005d10198548008033cec00be080050b00fb1081dc055ce800ca4ae6ec0048c8009400bc08271d900017c801e03250002940800443008a9881c2d9e554019c067ac40032537868003a0d131c000c028cd40048080152500ee74800e517780003c080172703c748807e080bfe1000f2c80824791d800420800e17004efc801820b82400322e4630001c100003d136f0880c8081638b00117880f09e77e8006005ae480126082801f0000748034080031d61c9a48006024888004a0801fe100bd64802201e150001e0800a7f001d648032d9dcb0004c081122700028880360802cef0028ec80421349b8001408008f9001ee080240800841003db8802a080153700a24c828220c80003deab23ec00220800083d8c000802a080005308001df060055000c0975c4900000c80122c2b300054080006b08001070455b90006089855b00003c806c,
  0xcda800318057350002a30053c00280800ce30ccabc800675a8600038a53550011212e33400360848c67000060800c08000fb14dbe880540821f530007e0802a080028d0800607007e55001e0a4010000c08002e70d6248801406b3900028c1cec0007808000a703cab0802a08027b3022e6c803c08167d7000504802c2737f40034084dd5b0001a4802c3c50740004080c56b00186c802a5264d0000c0818e6f0010f8804808000e5080015102df490006080136d01791c801e052da000120802605010f74801e2a87c0000c24e7a801020800359064b24805a01d9100048145e60006e080120d0017fc833c0800a9f0016f482a008003d70041b4801c080591700060c803608032b7044538800c08795f500015080623665bc001e08e030b000010801c08058c10005288044832630002208005ad0087fc804e0800af3013470801408054a90172288022080020b042ec4803806ef3c0016,
  0xadeb0009605480400420809ded0010e0803c08006550070f8803e09812c0012235528004e583394001608009ad6e3e80801808006ad038af0804a128c2c0060aff5d4002808018c70062c4805a08317750002b8817003a8c806c4080023bc29670800631effc00120801ff3031aa0803608000a70b86d4806c0283d400bc0802f27002b94802ea3b2580014080035501b860806a080518f0051cc800e080024b24cd10803608257090002fc80061ed798004271be34005808018d700393c80560800bb91247c8802808471b50000d8803808013df0ea6c880168e2ec400560802bbd0419c080cc08092f30108088010096b57100001880180e8e78003c080001f0a1a60808a080011908001e70714e5000c08007bb8c98ec801a0a08800016b80614001e08041cb00ccd8803271521400b20800b5115ce7080200800067080009d031e710018081f0e700022081980ad410033c0b1f08015c,
  0x11c930001802b4e0000608ec90b00002c8060047b4c00a81071640030081641b001694803c08c5bfd000014800a0824ea1000168800c080b567004980801e02ca6c001a01d3b00048085fbc3000280801e031c7c0030080017b00d48c819e080363706f758859e08001c100ac4481ee081553f000470801e98eec4002e0869029000078802a080062300e6c48078d92b0400147b0544004c08014b7016a648024099d981000024802c05e47400360804a23021c98803014e808005e0810f1900048c801aa90858005a0803c170026fc80041ae68c000607fe90002a3f5a9c0002179bd8000a03efc4004e08002cf016cf880083629c800a887c9e8054c0801d2100b0b080b2067dac003e0815fd90018d081fc08025f9000d688078090519700004880080800757002ff880360800c6d0219ac8046080022300de0080360800a215d79d4802c2b5ecc0016,
  0x1f78dc001808121d9000e0c81781f9554016401b5e4001608000536fcf00806008001a30800409023f41001403960800340800493007cb080120f2afc00680802273029a8c802e0808c0b0007e0800c0802a0100e718802008030d1000638804201b4dc0124080011b0df7dc82640800fef161454825a1d8840002872591001645534f8006c0800047080009d05a1d1007008001e703e0d080e619abf400b408018fd000e748084080c24b0008ec803a0801727022ec0800c08001cd0bdaf8800227a46c0024032a14004e02c440006a0522cc00967fd4c0003c33613800500bda78001008000c5d24c68803e16c004000c0800d87003c4c806a08182c90001e080ea0c593401e008059e300096c84f208086630073c8800c0801709016e30801e0802a5f03f03c8060883b6c001a080d2e90003a08022861cfc00420800f0d471d0880120800a8500330c808cda05c40006,
  0x800e5d0203e4804003885c000c02f6dc001a0801ec7051b808072139e5c016e72a240000420d9a8005a0973da30000248036080e4f50001f880560bf80b10000048240048b84000c0800653002c2c80100671dc002a080079f09b82080080e62f000401d58f0006c0caff80012042654001a152f60004c08004c100c468807808001fd4ff99880fc098ca0044a576e94000e181430005a15f814000408184150004a4802425419c001a0365380022086c4af00009c80920207100012b46f5c00b40803335000814807c66eb8c0026080cc23000280800c080766300bd28801c08006fd315e708018a8d200004a0797cc03a6b70060000208025cf001154804609a3b000260c63ac001e08039b301b93880340801693036960808c595f2800b2043d9400de080035503b298800e09dc54009c,
  0x4d7fc0002082f0000522ba8ec00068e5f9000324818ec02ac08006c5b6527c810c08058bd00083480264d3d50000a08007271c121480547e29dc003093948c0014080015b00b02c80300b2d8400d60805bf30066608152080013d080046301e26d00820800fa10036d881e808001d3194d88801008006f10a198880060e1c6c000259871800a8899c980028080067910abf8806e080688700e2cc80180800883010a3c80766371a000066c5334014a080d50d000300801e19a5740060080149f00167480d870d85c015808012cd002f0c82b60815d490021a8801408000b303bed0805a1292cc006a06dae800720807a4b00024c806808035c300bb3c801208f1b000180fd580003c491368002e08000e308001610256d5003e056150004216a8ac005208003134661588044ade28001ec085303f00011881fc080198101cd70801a08123e90005ec8018,
  0x80028104a038801e082159900107c802808002e700ab548032080021d03ecd8811a66ed0401cc71a984004804140c001a39ff580022080044504f44c8012080669500063080840808cab000d6880742a6020017a085563f000034820a5cb3b8002a03184c00062f26b8006a08000f1080033d017f4d403017c19c00381c1e24002208005cb39a770802a080b17f004464809c12c74400142ea20c00be080013708001b7010c21005a01c05c003208005090034a8805a08917ff000064805408e098d00004c802e43f17002960b94bd30000048058db9c3c007218cb100356d73f2c0028080078d00f11480209d7c2c000a08000e5080013d044701002a08eedab00002480320a8f580078067b98023208000950840cc80902c781c00561bf808002408086d10064a08036080260f017fbc801c080a213001fec80020787d80060041618001e08fffc001c,
  0x800fa30039d8807202fb8c001401eb240006d32a100010090f3000900804aed00453080060837df5000204806808058ff002eac8124bd68ac003c3438fc0396055c68000e50492c00308062f4000c080079d00695c80780829db90001ac8042080069d01b8c080040800a810bde28800802c9480018080a76f000658809c0800e8751eb40801c08013490022f8801a0800f31066dc48018063dac00460270a800aa039cac00100808cb1012aec80544716240042080085d2dfd0880320df5ec0526080c665000c488078022fc80042036bac00143d5c04002409fa7c0018080c659001d5c815039bb9400a8080011b0ae94c80de337d98000608016390d8ff4805850c0dc005a0800f952da00880360858e6d00014480b40b7594004208010b103c2408014614938012413a1f0001e079a7c00504ac0cc001e,
  0x1190840034080d4e3007b84804e0801d53025e7880566fed4401140807e6b000e7481f208007f707ae008004080086930de1880500813589003a58800a0800683436e3c80080801c2d055f64801c080576d001fd48006080019908001c903a651006205de54004c06996c00381c4a7400900800a7567f024801e0804357000958806a0449ac0080100000da119ec800a04d8e00096a075140038043a5c03c0080025700af54804c3bf904003013aeec00142c152400427cc960001e080159b039ca480648c619c000c082e73f00012c80120802a2f067aa0809037f2c000140902080016ab28bc00060801a11186960802a092f80500000c801223b518001808000ef080065b01b1090018438a68002a08029d7000dd480024be870010e1a27ec04064aae5800023d4674001e0adbebd000008808208003770bb26c8024080015d38537480180800b930019748072,
  0x80685d00047c8034080009502bc14804e0809e510003308084080064d338538804830214800080ca7d800400833bdd0001f8806e080024b118bd4808a2cee28000a04287c003202b420001e2f509c007e6af618001e0804b5900363480282e88ac00026731f800760800a13009324800e072910021c44de68039033cb98005802044801b8610f18000c08006fb05ef00803a080038f1492d4800833a2ac00040801bd1016c8c801e08010e723227880b009aa38009408213c5000ed0800210c62400cc08226df00016c8010080df1f0041dc8012bbeff000de080a05b00021c8098080009701beb480420930a0001008002690b0340803008004270089a0803c080747b0003a8807401e68000460a1a9c00660800551016968823a081434b00155483e6080018d0ad878801808b4d8001e080290500068c8024080f425005b9480240804c670037348018,
  0x673ac002a03d940001e06de1c002408ae6c002208097cd00211880742f7a10003c0c96080004074910002602ca5c005a080f2690001f0805208002dd025194822208001b700c198800e0df7cc024a080001130f6d88030081333d0003d8800e08002a108003f5008e3500280800cb9009cfc80b00800fb50e7eec802208007bb0020e8806208dd8cf000014810c08023f301938c802cbb02ac0378080062300418c80360800aa90099f8800a080204700123c804408075b500725c801c05114400a434ac84006008015910a3da48054308294001c080079f00b1b4806215420800fa047c3400020801a21000f8080700802f41022b6080061fcdf4002c0802519008dc4801c1b75e4000c12272400360800de500df80803808c53001c0080bf390089708362196de4002e082b0190000908122080030500a57c80b80800de70011f48176098775300001080ac09dd5d700001880c2,
  0x1230e4000602dca8003c1df6a000120802a6d00129c800e080e84f00092080b208001fd080044301cc8d009008008a560d7c48078080040700de24801a0913459000028804608084cd00c5948012b64dc800b01b9b68016208234cd00124484aa095930023a0800d2b00484c8012080187702505880720801dc500217c808ac6f68000100f2e20002a0a9434002a06316800441849d0000c08004490246e8803a08003b3cba44480080f496400160844443000078800c1308f0002a0800463085194801a0f6f68005e0801d6902cd0c8060080249b0e6ba4823408c371500005480aa08007c900b8f08078038c60007e0c90f4003a0806521013950803808001990c14c0801071aa2000180899a5b000030809201f414005e075c3000f6080887b001af48162524be0009601d1fc002408408b30001a4802a080201d071a78806c0800425046140828a27b35c000c,
  0xb1adc028c088f13500006c806808019310012648004080064776df1c803e080067900877080ee0de30c03b621c188000625f94c000401c02c001a358a8000b8b12850000606f1ec000208027c1002300803404bbe800a80819841000d9880080808837000b08800cdafde000120801aad0efe3c801608009f506063080480addc0004408009ef02708881ea085d3a30001a4805a0801a35091d7080a2cbfd6c0066b3a660000e5c1e840022081ab8b0018c080260811c5d00058c803613e9c80028080f7ff000b58801a0800377080044900f58d000a05b1d000080805a2900d7e080244db38800a808011d700329880784fae1800de06242c025608006850be6508470099128100001081c24914f400e2083b97b0000488008080044f01fad8801eb41afc002a0800cb50340e8800408005275b3b6080240805d950022c8804a143c6c000a08000170faef08006,
  0x80268f0017c4807e08032ad0010e081e8c0de50002203a11c002638c48000700d6b60049801f23001a69f9764002208f5e0001427ed380006080d4950001f480460e98e0000e0802f090011148042026480012a0873a8f0000cc806e080491900c9508016080246700b004804a08001390a11508006080628300026c80040801d7518f2dc807e0d368001f40801a03056f188018471ba800180362d8001606cda4004e08053db02ae708054144b8800ba1186bc00d2080062b004e30821c080026b0071588480080002508002c5081fd9000208095f900131c802a0810c190001a08024d31828003008005cb1a90688072096e2c00160207180044516920002a0800223007c0c804e63e410002e081459d00348c80180800859007e6c80440800a8b9269a4801607ce9000741fdab800240802141000980806a190974003208158c50001b88066,
  0x4815a8000e080481300929c805e08000f1120c60806602409c00383b3b84004001ead40090080006708001910b10b500fc97e12c005408009550b337c80c22ea320009c0542d800d8080dea7000208801202f10400100801945001a1c80aa026aa0001006a68000b408002650b6508803c1ab2600032019f3c044a08ece80052080648d00a17c802a01aa3000d20800241006a14802a21d2a8002602b1a400160800709037d40806e085aec00cc2d719c0324080075700808c804629b1b8001e5ba97c00240804a8f001b3c801408006fb1efee481741df4d400283c468c0080094772100001c802808a759f000024800c01d5ec00120803497027558803c08002bd012870802c08037d5015cc880d2080dcd500031c801608001a3c4eb288026d1118400ca080a74500037880420800a498f3964800c0815bff00060c8012080003d08001f70730c90036,
  0xc1c90004633cb340092080006d87f82082ca070d6c000a0800be91f8e288012a55a0c00266859480004080c1db000900801203a3ec0012080016704585880b480caf000fe0801fa500ac0c809c08003a94c7a3481f2031ac80070081b30d000e8880120800647008634803c080199302b7ac800c0802a4f0044ac8072080025fc564c082660cc53c002804f58402040801f5100080480620805293025d188094192990000807d4a00006080564b0003148022020c70000e2bfd44005203645000c6083f0eb000084810a080f5000d80800b6f002b4080c405bc980014019e1000045583d8007e08000ad016404806808d23cb00004c81302cd744014602c210011e0801f1b00a79483140801147001f4c805e0faad0006e0afacc0030082e3a5000104801e0a07a80078c85898016008013ed0050b8804408074e7018b008004,
  0x8040a30019dc805e5226c0004a08003c70191b4802a0800c41019118800c033d4000700800a7f00ab6080380800dc900433082b6086a20b00002480140d1dac00360800f4f06da9081c208043b500952c81b01f30c4002a0800ffd00a1c8805808007c3025788803c08002f510707080a8080019107764080680803f8b00a150804e08007c9001dec80120801c450015708052080151f0014dc802a080d721001008805608048ef000b0c802a08004456240f8801c2d3d80004802283000500807dbf0027b0801c08004699b9118801e0801de10f9edc80420e3568006c08033a305f58080840800b3f008f888288077e08006e0a2c8c03fa08071950028c8804a08000c78714fc80d81626dc000a4653c0000c082dd490000a8800cc7bbd000060802b55089bd4802c11428c001c13babc01a0156b9c006608002a117f408801c0803e5700c8708036094c97b00000c801e10bac8001a080188503ff748042,
  0x80493702f46080a803c57000a205bd7c004a4b95a800660800e1d77ebec80044486a40032080ab07002e00804c115b48013e18d95c005065ef0c0004040a94006e08c07bd000088802406cbe000820803ae10004d4801808028ed0007a4803c04551c00260f9cb800303be0a8001e0803e2900047c801805173c004e0818445001f4080340800611032928801e0800be196342c8008b0d8bc001e0899b7100005080160803d6f003e4c83c0080e40100039c806208000e30800607011c6101180801139039030840808019b50016e080083f8770000c08359d70007e880c6287b3400280811b0d000d5c8098080074b033904801002f69400900815bed00162c80201e6794001e0c7bd00004080014b08001d301ae0900568dc98c000602b610005e08025bd0006fc804a08018df002420801e080349d0007f4804608007453c42488024097350010401e2c80006,
  0xd1b5c000609f410d000018807a05e27c0012c03c5000465053a400a4080580d00ae7c818623bd90008e08008bd1e2004814a080011b190560800608000615c178c80324f46b000160801b2f05703c804208005b300c9c0802ca584e8002a08053e900ccf480400be7dc0032031d900072081fcc100009481f608004d5006ba080140484a801c637aa8402000801c09006284814e080595d000ab080187a1d200084080006d022d5880080b6f180070591e88017c0802ce3053390801849f9c00004080028d17c688801e080346d00395480500802911037b4c802a08002590db808800a08003ad1cc53c80a43088cc0162ac5f38000a040a7c0032080177b162050807c08006cd2f70a8800c0289e00030073b0000f20800e35016f0c807808000a708001c12b3a3d011e0831a9b0000f081a408008270034f881ac28ee90005a72e01400c40800b8d002064805a,
  0x80044f01a7c881f608000c102b05c803c080421f000564801408026dd02da3c8012329ff80034080051500a1408020080326f05468080b403b28800300763b800180809c5f005098808803f228001e080028100954c803608317fb000390803208004c7003364801cd88eec001a1df000004208010f303ed7c80dc08007cd003744801271b9e000260801993012bec81ea0804ed703048081d60804e9100193c801608068d10084d88060976fc8020a05670c009803a33c008a08008cb0212f080220803ee7009d14817007a5fc021c03d64c000c083a64b0000a4804e0800a930bed80800a09972c002a0819e0d0001c8803608017e90010148006080933d000660804e03653400260859395000028802a271bd40010044a540020080b41300017c803c075404005208017b90637088620080036d2afd288016099f240048084d1b50000548036081a97b000180801e08004450216848018,
  0x8007b511c93c80160bd948002c715360000408045ef006a38800208009ad0217dc80280801877018bdc80180e3bec006e0802cdb0007e88036be3f3c00340bc034004a029ff0007c083cad50000a88042080354100690c806c0800107080016f08f25d00da01b6980624080136d06e600802a020c0c001e263050007c726a98001e0804bb302055c80240801a9302eb2480120800371029cd0822408091f90004d880de080070909b96c800cb9cadc00b80fd59c00140803b530005e4800419b87c001e08027770095b88012a8c1a40030080017fa5087c8024081048d00081c80120804adb00d87880bc032a5000820800527014dfc800e080f04f0002f080220810e890054b480240815a990021b480620d4b00005208003fd04db74809208006f709404880ca1b00b401ce0805b0f0002e8836008e2a80066080eeab00111c801e71dcc0003e09e3e4004c306abc00aa,
  0x80085300c1dc84681d9a1c03ac15701400145679dc0028080060d98a2648030082aef300012c80620e7430000408000e301b4388006080277f0005f48024080019900f59480740800da329b0e4805e5f7390001a08037f30149ec80180800fa10056bc800a08015411be4d88042080049d07ef5480300803457015654810e080db23000cd88002082068d0001f4800c081eab10002cc806008014b1000bb4800a3dda48005c0800ac10046f0800a607ee400d426b76c000c03ca7c00580801f4b096f24803808080cb0069748048179d8c003403c72c002a0811645000210801808006a31ccd40802a08009230161348002033db800420800b8d001b7c800601dd98006a0800161080028706570d00f2187ba001420853c99000054808a08125f5002f288350080041b029f1880d2080620900123483c4029ed400da1ec63800648b6440005608d33eb000034802408003e5008b64801c0800a610157748038,
  0x805c2900114c818009bcf404f41c087c001208016eb0838a08042080c66500078480583967a400120812c49000528801423d020002a834904001e2c1fd0001c0803aa90009d8800c080017f1e0900800208b6b6300001c802ec5c2e0006c080a4d5000c7880023e5f94019008016b5122fdc8014080055d0060a4804608001151f9d708036080269f06e5a48038045e5c0072080052f007a908018057200001603654c02b2080014b00b6d0804e080009703c9848578080bfd50036bc802808093c700090c81e60801c3d000f48800e081869500046c80060800d7914a8e080544e10280022080b11100a344801210b030008ccbc668003097aea80004083887f000210801408001a30e46e8803408000b30800133069181006e5b490c003c0800043080041b0563fd00182018440024080025f00675480880803db502f10c8068086ee550000748004358104012808117ef0025c480222ce5780092,
  0x800b2d0018bc804208044d70024388078bcb19802e608009c70288fc801808230f9000234804a17753802d009da18017408014b7003b60801601aa0c0008080c635001dec803a080010d191df0803608a6d090000248002175a000028037ad0001e080008b0800133035965006034137c003208023dd0028f08052b7f48c0044080565f0004c482ee080006b0340a88004b640c00090080733d003120804208003ad013bfc8014453c5c004208000f108002690151d10028080003508000676f82e10084be3f680026080c72d00224c803a02530800061a2824005a1a31d8006ca0be400060bcec8000bab26aac00c6084b55900018080080806b27000d70802a3b58ec003c080817f0173fc802a622610007c080121d01714880380802c0f012568809015855800520801b0500747c80542f76cc001a08004cf00ae88805408010c1002320802e08018fd0012fc8008020f540064,
  0x80013d09a5248260080371b001dd481ba08007bb0802c8840a087e55100004c80060802501001dd880300935680034080055d17994080320addf4001c0801087001b3c80d4063d1c0186044c5000340e2668002a0807b77000774804e08030e5015e58800208006f115da5c8004081473d000f8480025b146800580809f73000228804208100150019a4809e08038cf01502881140802f090008f0811808001010165c0809c0800b7b002e9881be82e86c0076080202d01596080c035e260000e0801a2d007de4809001f0840142072ba003420800b1500a6748012080cf9d00832880020d63dc006c080010d0c0e3c801c08017f301c32c8012085b615000180800609f95c700000c801e0ac7b8012605c004002c09cecd100001c80060801ac9000ef880de0934dcd0000148018c64da4001208089fb003068801053d048007401b950012a431c4c010a0865f1700003880480857b8f0001b88066,
  0x813f6900011c801e08013d5006218804c162120002c08005cf004558802a1166bc00040800a6100cec48006082310d001020804e2479140030081b2110002948002053aa0002a0ebf9400300800db701252c800608000d307a960806412edd8001e08006fd00e2148014531acc004608038d7019218806630ad7c003c13fd1c003e0838915000178804608158e1001704806c08001af02d5dc8002080074b048b8085c80800293dae29083145a3e08008e0216e400b00803161000bec801e0807c070003b08036032ef4004801c814000408014e7037ac480060279000030082b35d000060800c080187d1e1848803608086410008dc802a080004f08001150416b90020a9169800c6080051b00364c80340800f4f004824801a01fe200004080229f021fd88006cbe7940024080023b097b9c80060850d97000078802608010bb15f3ac8006080ea4d0057a08054056768005a02ec540034,
  0x80078d0033b0800a05778c00241782cc0036344b980066080008b74e9748012098178000c08004cf00816080785cf2b0000c081066d000fa8803e0810bb3002e3480120853a7d000058801608002cf07bd8c80f8905dd40328080006108002952481b5012c0810d0f00012c80440548b40022258468008008001bb00a208801e08e0e400a0080232700aa6480c60806e17003c6083d408d81f7000038801008006a103277880262a241c002a080014b290d288046239184009e084df1b0000b08016593064006c0814b1900027c800c08007c9022cbc801a080df73000e6080540802a5f0024e88036080052f3d30cc804c08003d7535b8480ea08013ff283c2080d40802029052918801808004fd3482688088051798004a0801f0104eacc827a080300d0006f0852408154ab000ad880601249b8001608173a700138c80085896fc0046020ee0005c0800f432c9fd8800608011f51d656c80160800089078690803e,
  0x2cc69400e60f6f4000160cc1ec00300806f530182f4803c08008a501fe3c80684d0fd400120803e6300708880060803eff00185c839a076bd8002a0801ec10127a4800204be5000641278a8006c08003b30679b0808c0800565062038803c01bb80001c080024b072fd883568f7ae400f401fac4012621e3b800060b721c007aa6ce0800220720e4001e08002dd0802f8800e08006410baddc80a208023a70007a8801c080004308000531e29710020138170003603c7ac00580514bc000824b4f4009012982c001808008e923d334800c080280301d9d480040b775c003c082dd910000cc80428d50b8006e08014e3229f34859408016970009f4801e8e0598002a2ae7ac0004089406700002480867f5f50007202c944028808019810021ac80de175ea0003408189b30001f880540802da1003db0801808000594aee608038,
  0x8a0cc900001880e0099f68007e17fecc00b4080337900182c807003cce4000c0800dbd0048b480440814d73000334803a08001077a5bf0801e13a9c40042340a1000420803ec90119f4805a08000c5080015d04c069001208009a303387c804a080013d0274a0805a08340690000a4803c0801223019ccc803a08019ed043f8080180e1ab00030080044f006210806e201d1c02f411e7740006076ea0007e1a8984001c080260b00800480062fe7a0004408008dd4baa18810c08002a5129e40805008b50670000a082c82e9a7000d203acd4001208004a35d9af8800e080029502c2ac80100803c8500d0d4806c07eda4003c85817400b0080008b9ba4f4805e5cf4600098080556f000cd0805e0cdeb4039808033f1066fac801843f874002a08016af000a008030085a600004061908002013d8b80024b6deb000180b2d20005408001a55330f88016,
  0x2678000a60800d1f0688bc80d4030ae4017408003b30041bc80b2080009508000e5027e41009206efd40064317a84000c60066c005006935c000c01d80c006c0801ad51550a48066a9096000a0321060002ac88464004224ef2800120810133000204807e19b28800f0ae5b08048c080139106f2d0805c08001df01e028803002bdd80006020b3c007e0831b89000050801608012c12ce08c800818a6640028088672f00003c80d20265200054083d5d90004f88068858278001614b89c001e08d18000364b70d4001a072e2000303a8280002408205800181bd6e800241a4c4000540800a1300ec08800a08006c5010e24803209dde00048082966f000190832403f328010c0802a6b0065108002d65ea4006008001cd11083c80ae0800bb91eeb70800a123f6c00a40575140226,
  0x80041b12b29080400807243002f1080180df62000ae087bb9f00009c8014086273500005c8042a5b908005208007e100ecf4802a080357b013fe080206a0ba00004401688006602dec4002a08004ff0047e88006257a84000c080667d00e40c807a1166e0002e21a1ac000c0bd81c005c2056e4007e08027530065f8818cbf692000060802363000d0c8028063f9c00fc0802467082dc481ce085cb002120582bc004c08011d70035ac82c4080079d00363c803e08005650a4510808a080833500068c80103434ac003808009a308b7a4803406795c006c081110b003534813e0f6b70002a8cb98c000e56d7a0000603427400b477888c002aca1a58001e037a5c001e080100f009e60801e0800ceb1a02e4800a293f70000208000b3048afc80ea20ffc803520467ac00e025f004000a764ac00020,
  0x867ff90000908002bc01740016080033d0049808062200404000a0808acd000618801e08022750e90ac80120e1dc800780997c45000018802a02c2a4004a080205100ebd080280800269080040f01c4a100628fe54c003a080014b0744788018063d6800d8a2dc0800080242180448080151f2ee4c8801a0bc4940028080018d0113dc80800800bcb00425c801e08037490038a88046089d3070000fc8006080cfb3001bf08062080080541417c802e0875817000030801807a040002608000834224448004080091d00699c801808084950001ec803604b63000f80804aed00abe08070066000009e080395b02b4e48004158f0400320800eb7002e78805a08016190e2c54802806bf7c00ce024a18008a0671fc009c1a5d3c00364e5300072a08083ed004d34802604c220001c0803cd100fb88802a08b164003c085a98f00003c806c081c055000714805c080160f013dbc801e,
  0x6b5940028b1bd5400b602723800300be528000408004c700c840809008002cf0139e0807401ba1800ea04f6cc0010087017700011480140803c5b0003ec80100800f9518dfbc8012022338002c080148d04a48082400800a1f01dc00828608003cb080065300521501e802404c005802d99c003208001754ec550801e10e0dc008a08dec0005426966800fa106824003857c7ac000608002cf007018800408008157ca8e080c00800833222ea0802a08001c10800347026665000c0806443014484803608110810003d8806605e8e4002c7f1f6c00940801529000b1c8044080920300d9e4800a08309ef0001e0803e083a29500031c80160801aab022c98808c08009c7c3e020810e32f7d4040e0800d87001268825e02bf94017408005510272a4814a0800d8d0b42308144080351d00465880040801ebb00ada0801e1efad4000608001b10117a8801e0800617048c3c8024080089b008ebc8012,
  0x8025f703e1f0802a0a094400080c48a4001e08023bf00773080580c9ae00036080d343006ec4828a338c2000400808423001320803608000250d8e7c80b60801e89009748801c3de9f000560800d2102b1b480340800af1002f94804a08016eb01aa9880240802c770008208172080015d08002a1043b8502820c6d080200c630080004080043f8464b0800ea891cc000c08006411aeb5c80229ab588006e08000c70537d4803608000470328f0802e09e0fa300000c804207bc900074034c88001e02be1c007602268000244cced80024c15cf0000e2edfa4002208033b9014f10808c08000c103098880061bdeac00a008259d9000504817a0af5a803fc281ac00020a16e00004210a0cc001c08031d5001a4c805ca0fd5c0012080e2d9003758805e080457f00be7480140811b630000f4811808130af0037d4809c081c6d5001524805a0800e7d12e9588002,
  0x809a4b00038480a201c3f80014083ee4b0000b0801c080105107b0488002034afc004c02ce7400020c2f38001ec0362c00349fe9ac004803d6ec0036080037749e4c8802a82d82c00683ac61c00ea1911a000fa080151102d78c82f008129310009ec802a0801795005108801c080951700258080545e546800300802db5000fd8800279f09c009a080b875004440826c08161a10001a88124080007fb6ec2080e408025cd0233288014113650000611c234006a01fd1000203bfc50002e08043ed000a74805417b6ec007808027c100786c809805b51c00c6358060010269df84016808463f3000104804e1ecbb000160319d400540802a83002bec80540359c400f608928cd00004881280f3278016c0800137010e6080564e280c00fa74ff4000bc1f5f8800c008007e10800829002af900821b9c0c002a,
  0x800e2f002c2c805e095aa8001e080060d005acc8128080d12f00151480062c18b0001008004b15f0550801408001752279c8802a08000bf06705480100800ac100294c80660e0088006c60483000661608b40410080041b34943c804808001a3080027701d7dd0058080ab0d002cc4804e0801f8504531880a40c1e40001e01b9dc000ccce7ac00100813fdb001734804863abfc00e428cb0c02b40813b8f001814806608129fb0016c0805e149c640002080b8d500050080a24dd9a4001c080006b080013904581d004e080002b08000ef094c39001408016692c324080420802c9f000f74801c08013f300144c80080839b290001f480340800515011754802004da14000408037a9010a1c805001d534006a0854ee1000090814402617803cc036ab00002088bd4001229c728002aaa306c002809e2bc001a080032911d710816208aca5700004480f6080094f0a5400831611511c000c,
  0x8004630507008032080a86d000a04800a08003cb013428803802762802ca080115f062d1c807e09220c900002880540800409d80e20804e08628e100016c827c050d8c009a080470f00079880782df4980062080008b1b335c800471c484000608000ad08004bd02a7b100143a86580028080febd0009d8801255d9dc001e0800257008d48803c5e77000042080095500321c8018a9a874002402ab940090c566dc0048080074f002ae48080080078b008fa481564fcb08015408000e909d800808a08000ef06d28480de0802a1d00681080540808e25000fd8808602e90c005408044bf00b7ec801003ab0c00d8080429100068480621e04c0011e080035f0263dc81bc080065500d25480aa080149f1311288010080023b00e4a88042080259d0017f4806e084470700027880360df6840222080204d01686880ee0800a670401f4802605a4600036080042700473c801801c4ec00a60819ce5001878813a,
  0x803865040c688054252ae0000e8ba0a400060801d3f072868810c0200a003b64af80c00fa080009701848081c43464c80334080006d07a070802408094e10066a8802608001670344fc801e08000436cc940806ab866140006080036d08006d30054610044080c5db000d7880042a471000143387980024089f007000020804608009250907bc800c02772c003e0805b1f0005c0801c080069d0027d88032039bd4007208030b9003a408004080244300325881ee386f3c01b41abd940036279bb8001a1cd74c02da08044ab00516082e8080006b2ad830801e0800935021c84802408003a1064efc8066080162500d9808002564c4c009c17789c002a080025f083450802a02930c00340800c2f005a54800e0828b250000888016080341b03a14c80324ae318000a01c9bc000e08013670018b881026fca640222040fd000361f613c0034366f24001e,
  0x801499000b88803008026b30b6e9880240800dfd26e140801e20fc7c002408015d70d4f0484e614f6d0014c0a4a8803640256500018050ee0005008000b329e0c08010367b60000c17d2e8004a0a7a74001208199930000d0801201bb8400369af840001e08077c500040c801209a8771000020807e0800e5d44c344800a08000e308001eb04fd11000c08000650800119088519002c0800107084f20802e080238f06b88c801e080157d0d810880262770c400180868e7300004c802e529b90011a08041ef002e2c800c067fbc0008401adc01ae5f23c800c8090f48f0000288246aab2f404b62b613000240802717000968800a9589bc001e082ad5700028880541da090004a0ee7d4000a0570d80084080cf07006840801e080492b00d56c8024020184000e08025270054e080c4080015b036c188102081602500237c803e03c9880004086622f0000908024,
  0x8930c5000054816e08024f50855f0808a080091d02a9848002080028113b47880189efdf80072032ddc000c0803c290022348010034cec000c0dc4f4005a08001bb0fb340802403b7d800320803d7900121c80400804e79000d74804402af94004608000e59d1e8080800802b270bfd80800472d158004e0801d4b10773c802c08017412bd7f480120205a000ca2aec7c009c0c7164018e3ed3c8061e08d5419000044806c07b274003c080cc59000344801c08019b1005e74806c0b13e4001a245d0800401c2c78003e1483cc00180800b290f6ed480240800cc71528cc807c08ed94000e080016703a8a08004080033d0163388008080701f0003e88004074d00001a08022090226dc801e083ebbd0002308076082de1b000114808408025010070bc802a080c3ef002a78800c080026b1d739080183e280000660801445004bb480260af448001608147dd00189c80ea,
  0x800425003838800627919400180273c4001e080059f0f49a082d081e380008e0802383010ecc816208001fd0633608372080035f00ff3c806208003010066b8806a0814bf3001a34805080b154003005e6c4008a08043330007d080166b624400320801d3917e480801c08021490a89a880de10a28c00260833d8100014080162ea6c4000208004ff16c0d0807208016db0ff5a480a20477e8001c11caf0001e08005bf006174800e112a0802040803299007ff084e60843bfb00043c82dc0800a9f002bf4800a2ab2f8003008006bb0059b880020347e4000408003e5188a54804208041330087d8806c08000e311f9d08006082cbcf00009c803c080230b008d2480ba0a99c8005a08256f900041480380e4fd4000a0800f1700dd408032aa12840046080c7e100177080447905e800460517bc007a08261a7000c08800a08006d908675480a403ad8400900801b250009948640,
  0x1a0d5400660803e0f00156080420800b23077e5c80c2073dc8007207670c002410915c02d6081548d000dc0828208000ad2c34bc801008060df0003b4802a082f90b000168803e02feb4012c274ce4016e9fd628009c039d6000540aa686f000008808808004450036a8807e080751f0102fc803608029030078c080547cf24800141981f000061f84c4004c064794000e4a1ef0001e080022d3a9ad4804c0edc24000c0cebec0024080024108007e10066cd00180805f1100708c800613824000cc0807aa50005e8815c13731001e808005f35ac2e0832216838400c6025dd000d4020fa8005a0a094c00161c4d48003e080263f0053cc80ee219bd0000207726c00122def68007809a1d80070a60a580012053b140006080178d07ff38803608016c324c504801a080227f000958805402dd0000b4,
  0x80095f003da4806848742c01440c8cb4025e0801cb70007c081c005ff400008080011b078eb0802208165ef0001d4801208cee5d0000488006085283500027c8024433134006869ccf4011e08009eb00268880da06d5dc001ea488f801500228c8005401d81001a2a9d10c00300e26ec001808012311b85d480301cc3d40008080011b18442c807e080028741f710802806ada000782b7c1000a4080406700506880100d2ee80024080051102b200803e0c1dbc006003860c01c208004270037c0835292b824000208015430d6e98801e080205f003cdc800a080026b25285880c211d0bc00c6080b81300432880f008006f101f37880520373a4000608011ef0019c8803c9e63d001d608310a50005b4801657340800380802fa50019488022b32614007e08032170217988096080191500377480600ca70400560800301061c108052,
  0x8037d5007314818003f45c01322b43a0006208143cb0027a48066080007f08001a305b3110108022d00012a080f2bf000d4481a60812f49003be0809608032d101a56c809a08000c5201300801a0800425003dc480247752f4000c08018d7002654801608069d30018c08036081a6a100053480b608d8b9500002880580573d8000201bd6400586c989400c2d3a380003a080457d000654823c03b014011808000d3497a8480500b59fc004608660a90000a8801e9eaeac004e083e4910001e0801e0800047080050908e4f50446080565f0041d8814e080044302420480320256d800220802c3906b67c8066080023908008150067c9003808000b502b4a8800a092653500003c8032023e600030ddefc0001067f1a0003cc62088000e080b281000764801e059cf0000a643fbc00900ac59c00620823bc1000ed880de6f46dc00ee080008319e9c0814a80fd5401023a66f8002a,
  0x83d0ab0004b08032080274d0deae480461667a00054080025769b868806c087f307000120800805e5b000162acb4c000608005c912f9788038057548014e03c33c0020070e2c00300800aed1ee46481420805d190233e881261280dc027c080028700cbac80180800779364e548026082049100086880340816efd0006c080360808f9900072c81080801619001a348354c8ad8c0006100001168c8b0c104080091d7e9488803452a0a00056080300d00428c802202cd900002083510700007c801235e9780058073de8000e08077b9000bec80280800a211163dc807e07bcf000201391500042b356ac009c0815f2900067480220cf390006e0929041000034807e0800edb025d08803602a55400160801aab0ec0408020080063d424b80802a30f9c4001e0800bfb00af108010080015d0415508140174ad00012087b64100019c800a0987a2300001880b608012370012348154,
  0x8009850595f480720800823a1327880ca0801b9d01d5a48006080001d080002f2c58a90036216b34000e4552c001321ee62c05140800599a6f134802411c754008a6a2a6800021606fc002a01e380001c08000f1080033701114900540800da30418e080080802875007d30801c08060cd012c7881c214cf1c00e60850d8b0002f880f407c9e000ae18ad340056142ca8003c02402000120801183003a4c800c08182c00280f6d5c007408001fd00977c803c080058f0579f48106080806500cc18801408007cd04468080300800e2f15a9a080a81ce61000480802ff9003d4080180800b150018d0803a0804ac50334bc803e0293e0003078d7c0008808002ef013b90801a869a1401cc08001250234e4807201aa0000180ffdb0024e083cd010002a4829a3dd800000a0800133078504801808012fd001314808c0490cc002a080a81d001fd0806008012c1023f5080a0,
  0x800d13005ae881081630d802a454e400014662585c038e49c6c8005a04161c008644735800240805e49002570800a5abe44000610000291a26b080320807525000fdc800c0801ddb002e9c8006080099b0379b88022080051501b2ac8032080016700f100802808051f7013cb08024080026b05fec880f6037b3c02660803fcd0310f0804804a060003a080484702e6a480ea08113bd0004c8803201a1dc004293cb90001608015bb02745c802c080478300316c8060080040702236c80308cab24044e08001b7149b50801e08001150d94f4806e025fa8003c2760a0000c08019ab005638802a022cc4013c080529700335480540ca494003608012b329cfb8800e79c2f40006080033700a4008024082cad700005880a025e7c8001a07b6c400660849f090001a8804e501784007205ff68005e0800409032304803c08039ef010cbc80381faf240144,
  0x8002ef1dd180805005f9e0003a080013908001df01f8cd0138208ecc00c208001d30cf6388034ae489000320b9bf4000c0413e400422b9c700022c8badc003803e5ac03e29f64c800420800119152d9c80c253f05001b40817437000498819408000c571740080120803be1003d548028080006b533acc802c054d0c001c091f5c0020081257d00100c802e02076000203c7960006c08018a7172ca88046055794001404220c003c080637700169480221585980030502e78000608008510562bc848e08022e1008ff0801208112990001ac80640801bd9124f5c8012b2d7c0000e1389ec000616bdb8002808002513e2d58802c08024df0bbe70802408286c10002a880700803e11002748806c0802b8d00a7d0800c8b1fe800f8642d28000a2a9f54000806317c006a08008e117823080c20811357000164808e04da3000bc,
  0x4cff68003c0819c250000f080180c4da0007e1398540018080152523baac802c080582700147480100844a1d00042c810a08069c500101880e8128c58000808019b100782881a20800da300255c80fe77592803180a4cc8009408008ef00b370803008110c30000f080846109f800800d496801d4847460002e08057b5000b94804a080cc2b0003b0808210212c0020323f0c002a08548d1000268801c08001010668a0801808012af0155708078080c4c9000600807812f7b0001a080ba070001cc802208006ad002a488036080471700063c803808006a3bd866c800a928b4800503f40e8007c01bb1000180ba8a0018c08018e50016c8801a07b91400f602f87801e4113b2002d05856c000120de48c00140805fbd001e948058081fc970000b480660822625000c788020080095f171508806c0806d5d001420800602fbf400180422ec0052,
  0xd68a8014a07ab5c0084080e6ad00075c80a20ba3a802b208002095316cc821808013070715fc810e0800bfb9fdaf8801c053dc000c008003df1d3940807a0800cb902f414800634d0c000641a2ed8000e0800dbd002ce4800c0803d73009a8480722f43a0001637e2f4003c080950900891c802648fa1000ac080163d000d98800e6523dc0054a0934c01c819358c0012040960001008002b3080038f02bb01002a080268f03ef1c802cca5374001e0800a970655e8803c023060004c083fb800c621e3ac012608002bd03b6d082300802ccf004eb0827c01f32800220c52a40060080309503e484802c08100070015bc805208000bf080019905b969000e080a6ff00021480185c767c002e08014e71a9fd080b6091d84002801ae14006e025828001c080c9af000120810408eef80216205d5c006609af4bb00002080120800101033664803a,
  0x72104000408229810000e480260cc1a0007808015cd02bed0801c102f18001e0804787001c2c800e150f20002a081bf2f0003048006298c40002a08d639d00005c803a0800a5700ac08806e08039af0010cc82e208001610800373029a8903c452b270005a08a8c4001e01aca0003028e600004a0802a2f0cb60c801e2f0d1000223e06c40002072218001202fd3400180a7f2c008a08000bf01d380807603dfd4005608005cb0104d88072036bbc00be048258000607a67c001208008c3005928802408011ef0358b0808c066a4801324cda8c019e080097100a538803c084f7030000e0800c0827239000f2880700803d91007e48801e0240840030294b040050080095f011134801e16d4b0002257dc74002c16217c002a0800bcb04448081360801c2b000b7c800c0a794c0008080548f0003ac80d0080191b00555c80a2,
  0x80080f0039cc8042080116f009768806c15cf90007408018b314f648801289113c004608011f5001bd880a806a8d8002c0810ec50002508078080b82d00538081ea08125ad000204810408000a314240c807c0800065080051b02723500fc100002f628194826c2eb134008e082b4390000c0808008001010134c08058094590009c080036d01fcc880306d762800b0080856d004bf880e2019e6c000e08007554f8f2880361b00040082081c9f700028880d28d4764007457c004002405c9b4005803501c01ac08015b5000f64801608002ab03864080240800059059f288072253e6c00605c7c84000e4d5438003c01a0c0003408000c50cec28847008077f30157e8803a080b051000264802a086dc7f0000f080301f77900024080005308000e306d009001a08244bd000514802a08003052a50008024080025f007cb88066080044527732480300812ed70015ec81d8082821900012c80c00809f8f00114c8074,
  0x800445375cf480461262e8001208080c900035480080801e0102c77c8034a973040074120d6c00464b06780038a89db8007c026460001a6e37bc00a80805d6d00fe5481f22eaf1803fa080006508001bb09507d0056089fc80028064db8012c0a2bd000680811173000220804c08008e9acfd58803808204bb0000c8801e56fdc4000a0f052800800800b89028058807008412c300007881b005be4800320806193002ccc80640800b03a94cc4801e0a09e00042080374900a374802c08014cb048c1c801c0833169000474802c0800e570f28f48030085b95700027485700bea75d000004800608000a704e868800a08001b100b2d480c2088c36300011081fc0801979015a08800c0817d0d000a80802c0a7ca800483e6138005a0800869001bbc80044c688400600800071080038f04f075000c080008b080017f2e1a3d00060802f45017f28800c0f88e000685470d000429aa95c0040,
  0x26d0f4001e166bb0001c0810f1b000af880c01b71280020588c0800285dfc4800320c0df4000608001910cd8f880460fd3bc0002080018505a758800a04fe0c001808417650000848014080669b0004f480420804955000988825830b858052604d04c006608c5500018203760006231163c002a2280c800540a59a0004608012b9003d14800c080276b0c7fec8050294a64010262b8e80006081c6210002b4800a0800239009e28800e08adacb00001c808201bbb8006801ead8003a090b02f00003c8008083f5d10000748040080032902f25c8012028aa00036088d54100009c8012bee8700012080397901514480080800b9b0541ac82aa080003526b8a881e83d3a48013c922680030008034e106ac8080a2080113917444480442622c400ba7931c000660800da300251c80b2061b3000508aee700006,
  0xbd9f000a808129d900096080300800b030027c0800e080df3700014c801208000250fdc0080ac08011e71f59d8806e0801ec704e93480a8bc0d7c03b404648c0070090f9c002a08043930004e0806e08007d30b40ac801e080380b0042c88028080064902fe38807e080875b003bf4805ad4a8e8002a0813a3f000744800829d124008408009f5109eec80400800b57075da4819a0806ef3008ca88010052c38004408001a333df008072d123b40034080006d08817c800e037d78002e08013450fe544800873732c003a4e7a280066080075118c90c80081cf3f4004e08014a10235c0802a0801feb0012ac809a08000a30294a88014919a50036a080129700179482a8080045d02682480340801e4f00e844803009b544001e081b1ff001ae8803e08b4c6d000014803c0f7d1400480801dc00520805455024fc081b60800a3d03dca4806008021c10029dc8146080274d0006f88054032da0002a,
  0x5e3cb000960800e7500560480de25bca800200813ea10004a8803a0bd69c000804f31c002801bd8c006208004b1199690805203195c0020080fc9b00091480580803b1b00abcc803e114f2000580806d61002df0813a250aa4004e080119b011fe080a0080800f000420818cc0cca8002c18c7900012217744004e1d5ff00018080006b08001d3191c81000c2be8f8007807a09800643326d001dc03126804904124e800680311a8004602c6c4002408aa2c000e42bdf8004e11caec00120442a8000c0800a61001cc080160818827000f2480500802573031ab4801608c26800909e7858004203d224000e08001670ad2e8801e5517f4000a1efa3800902df378003c3e5f2000260812cdf003fd480460800de5009c18800c0826dbf000150807a0800a99002e8480a80800f170142ac80be,
  0x786d8000208025cf0bca5c802a084921300040080062198740070080009508a62480185702f4006e081cc97000218803a1b843c02c608001a5080028d019fb902dc08005d11a60f0806c08007572edb18808808002c502626880240800bb75b5d20801a052bd4000a076548002607b154003c59fbcc01b40802983002cdc8036080102102e440802002f30000160824fe3000264805a08000950ea5a08050080838f003b8080a0082d40000608034c9042834803e152ea8008e08012bf003f248008033194005a08199af001c48819cc5d72000d8a3f2300488080052f09fe6080040803383004de8801409609af00001080160803c850054b48014a17ac4010c080eed500024c802a0800935b0ff70810836e7600002080035b06c73c80280802bfd00201c80140804e19026c3c80ae081c5910014f880423384d40034080f1550031148024080a22900018c802008000a304660480fc2000007a1465c8076,
  0x1556f400605454b400aa231260001e7873340024088eb8b0000f4801803f34c02ee1f4db0011a02040403c0080bdb3009a9c80161eca50003e4148ec0012903e50000a08016af01f94480a20cb418002c08002770167208024080535d009db8802208190f300183c80360800bdd574ae88006095a3c002a080016f15655880480b3fb800b408007cd0047708030080008b2953b0801244673c00540984b4005c1fb73c002e080540d0002d0806202389c0196053be000080800b5100b170801c161ef801580b03c5f00000881800800d0f068788802a0801dd7019e74822e11c3d800e808011390183a8802c08003cb02d5b08004139248001806928800de08008f51d8794801e491d6000780802263008f108030080018500bfd08096080016700b6dc801e0821c01000af8823c081c201000a908046080269b00144c80fe0aa97630000088028,
  0x801c2b122c14805201e720001a0800259020e7c80040231fc0024080d37b0001a48036080403f0032d0803c273bb800da08018710173148190c5442c00c02de874007e080007108005f3047fb9019a0801639000ba481ba2877c0001e0247bc000cbec644003076a3ac000c080b37d005b4480da0801b590043c0801204a9d4005e0800f67298e60804a080e72f00032c802a179d28006c95c2a0002e90d9bc00500803871003814809c081228f0000dc80488e4014001e088c029000020810c03acc800ae09bb14002c147e6c00660305980048027338001608939401b813e0c4016c081e209001aac81b216982001a408002810800305007539003008394a30002a8802a01b0ac0016080386f000c4880060807c690016bc804e26ac9000420803d3f055e84807e080017b0ae510812c0800259aedb48802608018e5223ed480406b55fc003c,
  0x2817800ae4ff63400340820c2f000d5c801808235cf0006248078afee640074092aa4001c0800c5f6dda9c80ba022d100036084f6bd00009c84343995e401480800f2507db8c80081a9b54002a097a98006c0806bdb00947080180e1440001808002dd0ca310806608010930e5a9c80040805f6500bb14805013bacc0076080a0df000ed081dc93b0a80036c1b85c002e08001af1a92b08068080177707cb208094080024b08008f90065b9000c11e020000c08016b5006bb880240804ad5000b40801e08a051f00003c80d26811e0005a080389901d40c802c633df40088080300d03519c800e0800a8b7e9d5882b8080332b00f11881f80800653014ab8800ab3b65c00420800bfb541f50801e080112d049ee4806202bd50006008085fd00049080401e0d50003e2cac2c003a0824629000a8080ea080b6db00066c811016dd04004e04ab70001608006d9161b448080,
  0x80100f0dc6bc800c0802eb703d35c800ea0f5f800224f6be4001e08155f5000558806cc1e03001d00804577001250805827c960015e0816da100061c804208012b300742080dc1f2fd8000602e1c40018080055dab2634810a04fcd8001008007bb00f7f880120805723030ccc8188ba007c00220800b2903ac8080060801c4f000e4c800208000a3080025906edb100941371a8003c0804e0b026d90815e7399ac00405566d4002c7fd714004808006f72858fc800c1b78ec00d819300400880be494009e3490e802ce0811c3f00012c828e03e22000c2752444005a2212b800060a9fdc009a0790c800360819a270010148062080006b037078801c030900000218d2ec009608006230048d080e80b94000150247c20007a9be0c4000c0a76ec0028081c2e500018c80061177f8000c1abda0002c,
  0x8008e1001ee4802c08005a7152eb4803a080006d08000a31a6509001e03fd2c000c1ce804004208015670034e0803608156f5001fec80140202f400100801ead00261c801808064f701dc1c802601f6d00004083327d0000a8801211991c00d2080132d00cae0805c0804d95002c9880a008157190002e880541e2a0002b808000e3080080f00fab105a608006fd0119f480441eac3400160800061143f70801e0282e400800adb54000a081962b0000c0807a036e8400300800095080035504fd1500061a7760001e081c5830002fc8054080d4e10048dc8022080335f02c8388002080124100595c8006708e38002a0c89b4004e4e1d08003616525c0004080438d00195c8018080ac27003dbc801402d70c000a0800067619c088062c3a8d4005a0470e000f40800d870e1a3880920644740016049ab8002447b92000380806b5700d8b08012250d9c001e08254cf00029081ea,
  0x800209174b58806c560310003008004bd025a108218080009501ffc080fa080023387d6d48014080096b0be6ac802408084a9002e5480ae08195e9000100804c080035b4e1998833e030f3400be86a8d0008c047b580034082b2470006f080d4082466d0005a88040090288013208000833a6be480243ca17c0080172e9400220806d7f01c5a8805c058fa000221350cc00985a2e04001802daf40018081564d00020c80061d5340001c66bbf8006008168f1000b28802a08375830001a4803e08001990358a8806a60558c00982306540090b0a62c04028c1e5000de0803145002b5481f215761001c205c40400041f4cdc0060080045d06561c80fe109b88003a08000fb0103d480080800fb350fdac800a0801bf709cbd080200800133080036d025451002808001cf013140803c6dad18000208018f50b978c8022080033b1ed6808002080b7cb0008d4801c,
  0x800bcf031b0c81e00813a9900348c8374080569b00f34480421ec380001008003a9b669a08006080b21f000a1480b6278d6800a2080017b056764818a080001f08325080901cffb00102024a2c001e081d0930004b08014081456300020880300802e3702d998801605e77c003e0496000016094a3dd000024811c071014000c08001a503fcdc8048080469d00f2ec801225ba70000c703b280028085b9a30000a8803e081b11f00037c80ae07b3b0003cd4e9e800160fd14c0012108eb80060080033b01cb1880e00800dcd003398855c1477b000bc484c58000c0d9d0000542984f80088060018002008070ff012fb88010084962700004880180800cb552783880380800fa7024c3880c4080276b005940809628692c007463793c00220801ea110bb2880140cf4c00010080259300762080725f18ac003cd560fc00320825fc90000e0801c,
  0x4471c000c0800f432f4bbc813e1137c80090080673f0064b88094080035576fa708018080064101710080b4082bf37000318822e08004d50372248038080079f00383c80480800779007f94801c40b7a4000c0801421091d34800e08029c30035f08078058120000453cd7802120806d610010fc82460800493003db8800408015d7000c60800608015830043bc80da08001bb01f160821c01eb9800189f0c98005a95047c001648eda800300804729000f48804e080094d0249b48084084dc09000174801a08051710024a0802a08001fd074fcc80460800c31232800804e0800fe94fda54802a08053e90011d080c608003cb00decc8066171a38008c081e00b0000a080b83614700036a287cc00140afa0c002e08000c5080010f0246c100900800ce3005b208024080038b111b58806e0803325002b04800a080962f0002e880780800fa1002bf880300345d800080de3c8003430a1a00050082b6db000080806a,
  0x80297500281480263296e001b43d1f88014a024f8400242fe914007808093010005dc801416b2b4001e08006a3054538800a080007127b76c80782b1f4c00cc0a3f47f00000c8132080374900ba18800c2416b00038866a4000280800a5701cbf080ae04785c021c08010c90a167c82044211f40020754e8c003608071ad002768801208003fd00a6dc801e0801c330009f88084080051706a640802408002b300db38800a080143b157674802c08712fd00004c8024039f940018080aced000574843608004bd00a638800804ddc8005808f418001408068ef0004c08016080457f000744802a0800bcb0018c08042080cc91003d5c800ea796200012080051500814c802a07ef980010080c9d900193882d00800b5d00dc08817c2a27d00010d05bd00008053ec0001207a314009a0713e8009e0813d2d0019cc81480bf5a400020380480006,
  0xf503c000c1883540034080b69f000dbc80420837c1f0001e080180800cb901de5080320806179000994804c08a3d3f00003c8036080020900d5a8800608056ff00a974802a0d471800d208079cf00af5c80320fe9e0003008008050152c08028080d945002df0803c080015d08001a503c619008a081d1c100009c801e04717800780806475001ea8800c080004708001190f10e1032c0800fad009e6882dc080107b01c310803a10e444000c286e0c0096080ff490002b8800e081eac90006dc805408005db1e7c7c803a1202a0003e26317c0094080028102ecd481ce08004b100bb2080c80aecd0006a02a114007a0800c950151a8803c080008b080079d01adb1002a08044fb001d44800abb015800380801387001af8800608008bd1fa36c8064080033702a9848060081479d0000b485360800bb700314880a81647380060034d08005e79b39c0056080032b0a24c080160803761068b8c803c0892a7100003c804a08000a7080013341dc99002e,
  0x805a0d006e88801208001252dbae480020ce57000d0358c500020532ab00024445f48005408000c10151c0803a080ed37002c1c804803012c0054080268f0048fc80180801e490068ac800685990800d80808fb300400880080b5138007808b8f67000038813622445401c22a0bb804b0080040f01e3a880c00db4380026081708d00082c80940810edd00396c80540d03740018bbb21c0002081006f001a68800c063170000abd9f9c0074078e8c011a0804d410067c080d2051f7c00364cab10001808016db00598080600c124000460832bc0014152d5c005a0794d80010749028005c061180000608293b7000bbc801801a33c0012080163d002260801608043270408cc804408033470052e4805a0800449280e3882ac08003c7243da082ac08008efa371c881ec08007bb0adc50814408031c3005368803c08041ab04ff908006,
  0x94a8c8000e08008e1014f8480640811d770008f48002080062b0150e0804808006a30031f08042594ff4000c0805ed90057448018385fac004e08069b30009688244080ece9000de08492080fe1d00039c80140eafd4001633e71800743000005a8ddc08022080d3b100027c808608077ad0002f0804c8dca68005401ebd000900800101494f7080261a4a3c0012080460101802080060804fb700a61c8036695fa80018403048005a27133c001208269270000a0801833c4f0000a0801cf9019cec801e080a7d100dfe0800608009eb00198c80f20b17d00042083377b0005e480060802f0905bf60801c0806c73001d28807885e708004808003137fe9a880740803aa900fc80809608081b3002e5480308e11ac00840bc854072a08105e9000108800801ae1800060804a87000b5c802e08015652cb26080380805ba3000f50802a08052730097b4803c0c2d8b5000004800c0800827b5f79c800a,
  0x81452b001d4c802a171138007808001a510bf7880de08001c1238bcc801208008ef1621688002073acc00e202e1d0001e08001c97d274c80988c249c009608338ff0006c880ac0800971076140807e080078d010e3c80860e7128024008000290a62e880d00800d1f063198817408005c9002a30801201b894002c0800115243adc8048084743b0001dc803a080017500e49080a87f3e600002750afc000c22e9a4000a0f16500078080040f8544c08450645360001496a1f8000a0ed8f4004a172b50003a127c44001221049800aa1f898c000aaab110001a08005db741be4802408028df0063c4842408000c1a987ec800803ca9c0040081f3fd00105c800208086d1005d08805a038f24003a0803f0d058d7080064193040024100001da0e5dc80742493d40076080010108001a3042a0900747189c0002208018a700851480860812ca1000a108034,
  0x700394002a0644380022080a2bb0007ec8030574fd40024048e4c009605bb600014362c68000c081073f004060809412eb3800481a77c800a40321200022080112700125480b60b7890000c046b98006c9194c0003c08001cf00d9a882aa0805fe300333c810208013490ec6d0809830cd4000fc080001f08005d108f21900e2080204700102c81ee0805cf9000c88800a08006cd06fa14802608006d39c4f88803a0c321c002045b6b4001608036370005b880060800283007cec801e0800b5d1e276080bc045a28001008016ed045d98813a0b8edc005e0806d93000f4880620204a400a20849c1f00029081ce080023b09346c81800bab02f00000480280aded400362733480084051ed003ce0800e9b001724800c42cc640004080015108003b301b75d00920801cb701ccf0802808006237c1640801e01aff4002608003ad3b3708806a82c71c0024,
  0x80191b02245080640800199008e38803008045770004c8801e1307c4003e02cb90003a3155dc005608008bf0123b080180811d110004c0800c0800059080051108fcd9001801ea1800040805003030630803008001c99f80d08078153f60002008002590635e0803a0800407006fcc807a080114506f218818608085db000f9483f009bbbc3000014823a8afe08003008010390437088040419868001a0807d390039ac802a1d8df0002808005bf0050a0806618105c001a080062f007de0805e5872ec000605deb800660803d2d00998480020800e590300388064031e00002003de4000220800d796bd48c80fc044dcc001e0804e85000bb8801e08811c003608000df08000ef1db921006008009a3017520804a08039bb01f5ec82d40800eb14c1a0c80ea1a0fd005ba1b05740042a76438001008000df029388801808f6af3000018800808138800464a805c00500800b5101111c8060,
  0x80aa170090c480cc29bc3c010c3979bc006c08014b10df764802a08006550a11788066080048b030e0480143b750c011e08002230ae768802cd83620011e08023290b50a4802008a2257000094801c08006b9173004800208007c91d09f8800a0800f5b005ae4800c1b0f9c000e08001af04e860803c08074a7000248819208002e30fef9c801e08431b3000118801c429810041602078c02c27cb1e0002c0bcb18001008445690000788032632b94003c08003ad32a44c80160803b8900246080920805d0b00214c80368fe4b000286019800014080069d0201b880820eec740030806ed4005008006fd1d566480d008000bf024bf480144f0e7400360d06a0003a02fd3c006e08030d1016d50812c025238010e05a2e4013608006fb01635081da08006ad52602c81c209c5c53000018814408006cd019ad080e06ee4f0001008002cf013950801e082237f0001ec8092,
  0x80063d1bac2c80500803f0b01e12480d83562e40028080142100d28480425fc58000140801c73002008801c08001670d7e208090105f0000420805deb00582c80540800aed57861c80080801c9902420c80520e57a0004409f178002a083f8e90002fc80789516740042080065540e7d0800a0802ff500dd1c802a07b4f800a40b0de0032429978804306b6fe8004e9719ac007e080002f0b00a080180c35d000860c6866b000004801008009a300276c809606dae8017408000c508001f71f5451003e06199400128fa9d0001c295e48000e08005d5025984800624439000040818fd70001388038913508000c081ddfb0015e0800a080036d080076d005245006847dd3c0010640c4400f822a404012408003130081248084080136d0036b4815c02dc6c0098131a440222499c70023a028e040082168a68003607d0f40044,
  0x8001f3080050b009ac50064080060d00281480aa5ebc5804782e2678000e24620c007e08005bf00fa40801c0804639000c7880120902c0700003c80082bdf8c003c080011500cf3480b42338fc0010094cec00aa04c780004c03022800500801bef052328800a08045550006cc804468eb1c002208017e1008d48801232283c00480800dfd00186c839e08313010003b8821608042d300149c8114080121f002a74802a85e4900004080326f0010388018080183704d868800c0807e9d000780800808015650072508022080887b001d0480c6080025161f2608078080089f575c108030085b300014399848008e82512c0030081b8a7000114803608002f559ff40803001c3e000620802abb0201a4807e08000bf05d5e0801e0800a5702cfa4806a0800bdd034cb0808003fcb0002e362c94014412cb340038080135d016c34808a4a8c2805140802be709048080fc08001cd3cf1388072,
  0x6e224c003a08270bb0001b0800e1cb5bc000603768800160800f3101e21c803008015412293ec802a0806c830048a8807a0803dbb042c44804240b2b000180803e2f0054a080d008013270936c0816a0811ea3000224815a0800e213b0c58815e08002f900b00c81ec100006104789c8022082e52f00006080181f983000422bf7f4000809a15c000a08004fd0072188012035124000c064d4c01520b7c280214789780003001ed20005a08000a7a799dc803e08176810001708024080136901ca1880b4232240001848ee7001660801a4d0cb28c8012080356f011a60802408268c9000798801e080b1dd0066fc801a08001610101f88016080141b0e4684805608015110463f080180243200024128738000c01db00007c23e818015c08001b708002e70355b1026c1acc6800244d4e900010080195100d17080145f30a800100801a51005c588008080a44d002a38802a,
  0xc96200024049b58001e0801c3d0459c4801c0d02cc0030085310d0000b48012080124100522080020803cb500c9f480362fe55000820803bad018d5c84520801ec70021e8801208057a10004f48006027928004e10b3f4002ada38a800a608001f30c588c80f0080006502cb8c801ea0014000121cbb1c005608deb000402eb6f000740805917011248801ca9395000200dc0900072080368f00110c81147dd01c004e19eb48008a0ea4fc00dc04c98c003c4a298c004408e42400280e26d40014b8fcc4004608015050175088042080038b00509480780995b7500000c800e08d8f80556045594002c0f906400060800ffd07d228801c08004bd29a840801a080ce7b0026bc8046080003d09dc8080240801e4d143ce8808a0806d0f01701c80560803ca700041880286332b800385a3d48007c082bdd7000540821e,
  0x80922f0005f4807a08027b301f1c880461b810c00360aee10000208080db0037dc80940802b8d00cb1c802c072cc401e6080103d55882080ca08018770383c480c0084a9ff0000fc80065a5d00005a0805bc90004bc80142bc77400100801db700afbc80440c2cf4f000004800c064f9c005e05f4a80024a445a0001408003d108005cb0045b9009a5e3cd4001408015c101805c801831b9d4000c083a5e900031c80d0869334003e0b9e78001c0800529494dc080d2071b44020008001cd011534817208043eb01a08880ce0bbd8c0022080156b0024a880140801a35162f50802408016e112fd18801802e08800720803a63001c4c84061ac9e800b6083857b000104809408008231dc5148048080097707ff448026080049313c0588004080058f4140908008080028d01e140807c0801fa5000858804a0851ba700023c80d6080019116bf18812c08142b1001dd0803e0805afd0023a4813008001df04131c819a,
  0x8017270184f8805023979800641a2bf0007a0802e3900064c801208c76800ac1eea00018610c0140116080159700242880880800107080033702dd39023467a3d00254080ad65006688804005e0f800321f8b24007e584548004804f3a800280807b550071e8802a0524dc0078081089d000144808c0803d730003dc802427c72400180205b400160800a4902ec08804e0478a4016a4fdf98011e6c0f84000e08026cb005ba0803a8178cc002a080033b005d18803208005cf00358c80120928c8f000010800a080022d0137ac82360800665815770801021eaf00006190e9c000208001f3a9252081566b55c400120801837001e1080e4082cfa70001188030086b65f00017880ac080110b282d5080d4080011508b0588148080004308006070711d902fc080044f09cb20802e08066b9000654804e0816f6f0002e8807801a238001812427800447c2e000052,
  0x82a2f3000c1c801c0860c5500006c80360800035080035b04fbc10290080539f0007a083120972d5300001c815c0f6574003a08007db005550802a0806f5300207c8006ccc4b0001408089ff001508800674d92c004c08000c541d804803208003a9d4a940802202966400180800883016dc480904804ec00ba0800595003fa880fc08013f90747c080840252780014b8e0d0002e534cfc00540800af302793c8074080aac9001d3c80d2080cc0d000880802a22de7c001208060df014ff880220849a2100017480a8091eae700003c8020130edc00e80800f4732513483e4080006d08000b30d5355000c8688fc008a0ab6300084085dde70002288056082731d0006348036095683f00001080300802a8b018dd0801e2cf114000c084016f00005c809408001a30623f4800850c9240036080010d029de8806a0823ab3000cb48014080166f144d0480422e9ce8003c0800edb0eb10080241c7ca8004831b2d80028,
  0x2145c0056095a980018080011902e7188150080c9af00305880600804ed70002f8808210002c5087d5c8018080556300420c801e2775a8000605a74400680a262c0040080b1bf008904801808144130019bc8026080d8290028f0804e17d214002a06cca0001699891c005a039600000603be8c0086249e4800be0d3e84006c082bfd500012c805408a12bd00002480c60801e8f0568e08642080045d0d38b4801408000a719c94c80cc2e14c400360800a6707fe708010365eb0006e0934ac002408083b900802c80180872cd30000ac804c080296f00222c800e08023d5010dc88010239fe80012087c5400b4129a5c00b608e7300024146a6800040802197023ee0801a082017700076c8012080f3c1004a48807c0800fa707c71080020804ab1016e44808a01cf88006408006f1007ef0800c4e2718001e022f8c017c749e840060,
  0x80026b8a2be0803e0806b8700137c806c09d2c40018360cdc00043ca0d400a20fa0500048080016702820080240800fef0033a8802a76938c000c08077b900753c801408043cf0033ec8076080486d002e6881740875d9d000030820605f0b400cc5bcec40274080164f16a04c83d40625e4001208007eb002378803c08000b508008db01a181001e0832f9f00017c801608032290046f8800808019330c537880182badf8000a0804fff00156c801a0a6c70001c0803b390228488054766170000c2933b800080801d0900eb58801c8a48f0000817414000cc659af8004808000b30a0778800a0800a31003dec801e0800c3102e2d8805a264264009c080067f9809f481920ffe28004408006a3966a9080180800071025000800a0734f4003244a3f8001c08000bf06e010824221ee54055e0a76b0002404d0a8000a08765400123e7e10001e,
  0x8053150017448010080041b00426c802453a354002008106af0001ac80100809bcf0059dc80ba08003132a80e8804e08018d70018b480aabf639800d80c6118001856aff800340800611026a008030080098500f8a08002110584005e080794b00cf60800c3f1c68000e25afec002e08002f912cff080120f9e4c0038380cbc005855911c00260801183005b408004106038001e11eee4003c08aeac00120800133080013d315121002a09ec1c00380800265ddf7d480accab84c00481684bc002c19b22400ca125c2800a4285400076008000b3037740801204a484001408007790cb084802a7abd20001c08079b7002c888026405fd4002e083988f000240800808007cd05ba5082100800f31001c708004021fa8001a12fee400160400f800248e51e0006808006830029f0801c080730300dcc8800e0fe80c002e,
  0x8008f906ef80801857fb3000066a9b7400283263ac0060080007f11a7ec800c0800313007d4c80060800139181e3080240802e85004ea880120800a8b01ac04801aaa5df0005e05c8a4003c080020b01c86c800c0917511000024801208087bb001b00800c1a51b8000601cc8c0032080095f1f8268808a331d6c004c626bd4000608000f19f7a40805a2811e4003608000650800107068d6100908b3c80001e07eabc002a1455f0004a07585c008814feec0026080009701a20080340a048800aa0815ae10002bc81da28f5b00204080080f65c7c88058080aa71008fb8841c01cde000de08017cb001bac800a080067f002e50801e020b8c003208040f7003350801c08019a3007b488014b13eb000120807361009a0480100821295000234805408000bf08000e9042e4d0060080006b080061f032d25004208017c91ad420805a080061700b4b480020a69135000008806a0803b2d000ad48050,
  0x805f27002cd0801a0a481c005208003df006ca8808a050d0c0012974940005401a9e8002a066504004408003f523c44c8082081434b000b88806208004c7003f3480120801d6301ca508028080080f02f7008042080002b0a4e7480300ba36c001425372c000620b1c8007c0800107080030503e0110048080006b080012504062100b408000950408188038080156b0a1068804808003770fcc688294373a50012a080387d01127481b80800593298c04800a26d5b8000e1740dc0004020d0c002c0826ab900009480640e10cc00382b1d6400462a8c280024080188f0457b080a80803e870007e0807a0801a89004514823462d67c007c4bf33c001a08007b50091a88004082146f00111080120802581008994807808084f100111c803008005db0031a4801e0823615000ae080380806191007c9080060801c0905d494811806e514008a0800737da3760807a16858c0046a30f200590,
  0x1f97c005804d60401ec082ccd50001d48012081916b0006c080383c8030000c08013af009628802a08002a5009fd480420800139032ea080544d3288003c316c400010080ac9d0059a0801408000d30261b8802e080009d016a4c807408000a71aad9c803608013ff0012b8807c08009a91ce27084c406fb3800840811a13002e40801e054ca400223d26c00056080629f00e2cc801cdccac4003e05672000220800edb05b854801e083839f000060803808000fb036290805e080026902a8c480ba0803b7b0003c0804a0802e5700a6dc806408000ad08000b30915cd00240639fc005a08002e708005090125e9004a08091ed0006dc813c080098505f6f48020082aec00300804045010bbc800c0446440042080be8b002920803408001cf105018801e08005fb19a244800c08021af003fe48074080119b011a4c808e08008533489608054080431f00037880423ad4b40374080094d083ca484320803db5004208800a0803079020ed48042,
  0x8085a900182880241438d00252080ae23000f5c80060801ac9016c4080520282e401340409e400b82c3cdc00080801273000dfc80720226d000280800b6f02af0080780810aa50003308024093738000c4827f0001e0ee7c401020800ffb00de30811c04ef580012065cec007008045f704f6d4805608008590c050880c004950803b203e76c000c1728fc027e08008f50347f080f008000c5ddd230815a080006708003010443950050080b8af0001c48004080ff07004b6c800e08001390239f8804e0805125019d5c803a0804e5f00fd088020085923f00002880180801e2b00300880d80363f8001c0a13d0000c080014b427638803001c4b8006608006bb07f04480620804339003898800408065a1000240801497f078003a208c4401d602901801f80812dbb000f388118080085d003eb8808a164034010208000a704704081760801069001abc802808063e900e70c808c,
  0x80032b007ce080200e066000100800f671e78008002111d3c006408019db00167480aa080079d0050e080c4727db800020e374c0028080bc6f0060548260088f8400220805ca7000300801a0236740064081619f0023ac80420800c4100eb808086080179f010c6c81121a805001d408016450b0ec8815e9a89040174055f9c002a08002591d1790808a34a1740006234370001eaf76bc002808004b101c254802409a4d4900000c804ab88368002808d768000c0800f952ec5c0800c071ec8005ad355ac002a08014991a6520810a0800ed1051f2c81a208764800540d90e0006208025d900cae48084080640300828480b4067474001c25e414000e080cc59001c188148081f69d00022880780275b8005c34bee000c408000530f35e8824c047ac001383e1570002608133330013dc80b4088bdc002a08007f7001d388048,
  0x80005303bb80806e2d778400a60e85d8016408016db1c5af082b0080f07700183081dc282958016e08003cb080076100719d004c080009d08000d3714865003229bc6000b210583400b435fc4c002008002f9080038f022575000a530e80001208c2f27000024804208752210000a8804402135000fa93852c003ebcbee0007c08068630008888068080059901d468815c0631a0000c0800223080045d01a859005801ebb8000c0800fa3004c8080260800287cadce4809a0800101608d008006918e1c0014c3f6a4002202c598007e635a24002c0550ac004c038c34010e2e4280000e08009710022cc814e08003dfa9c81882c60823a4700082482c209c4b810000188210080352d002b088008146338000c27aaf0001e627d7c004e08046d300750880700804813004398801204059c001e0816d71000708800e080015d02b8ec805e08001b11300808038080125f0018508058,
  0x8036bb0059bc80fa93651001280800b03006a6081385fda70013808ec4df00004080e8080035b0188108006361e9c000809d54c001e081d8f90005f88016030b4c00ae08018eb0010b080060801a2d22455c803c080025710c32c804e067950000e0811bc300146c8198080011904072c80b808018770055a480360805aa300c138800c08011d1006450801e08003e51a7354805c07f0cc007e0801069007ac0807c20017800480802b7b0a3a58809202bb4c01720803a31002a30819228cc8c001a0809ef9007e98806a0800d13049dc48018080139d01233c811a08000e3080015d019e6102840800653048b68801c08002e701116080441b2e480004080038b0135f08012024d140014080094d0842a4802a0802a01006cd0806006b9900046021bc4001ed343e80264157da000020804855024f648006080267b0192d0801228e56c004040e33c00020f7a6800580810327000108803c,
  0x800aabb5d670800e0800f1724077c800c0800d4f0779ec804008737b10000cc8006080114501b450808a080011b95364c8012080038b00d548811c02a56002e20800199090fbc800a01fd28003c7c2b70000c08000ad038fe8803008042530088c8806c6a0680003e0822627000d4c802808007b5003aa480aa5f036000242d0d28009a0cbb44014c2e0304029a091194f00002880de0f2024005208001fd080023b022e790030865398006c08002330f34808050594f200070145e000056081037f00016c8052077010003008000df0800463036ff10056082bd400b221e4c0002a33a0d4002c0804be900056c80880800cfb570e948216692a7800aa0815daf000ddc814a042df000160802c8700191480d20800a6302ca60802008000df0278e0800acfe4fc00141c448c00520801633003180800ecea82c00be0a41d8002a08046c701dde4801817991c0080,
  0x800f0b008abc805829b3740020aca81c00400377640048080043f0486fc8068277d8401540800ad9004adc8168084a6750001ec80366ba31801802b1dd8006e080991700430c8184080025f0886bc83f20f1810004e0c6b9d900000480600522dc005e0800cf18345e88036027924001e0842a250003f0800208221e9000f4480120801237003ab8800631a49400223e0a4800421f57a4005a080204d08aa808054237978002006e648006408001917f131080304e52b000141b1258003c128c300006046b1c002e08008db00a638801808037c9011cb881040800e75436e70817e08199a50000b480c05eebf400bc08012af004b8c8244083019f000294805a080384b000f008032b14964001c08002b3012c2480e028078c004608002ef01ba6882d608004bd0effdc805608eaa4b000040801e38a70400721258a00024084ae270001588004,
  0x8018b30d9da4814e08075a10059b88008080177701a428803a0934ec005a080696b001890801a4bd0f4000a3d3fc800aa0800e95011c2c8004080b07b002e74818c875b7400aa0a6520004e08018df143c9c800c0800e7d004364802208015bb002628805008022730a1af8804c080f8350003908032022ba40040080062b002ba4803c094fbc00680801d3500ee3c804c080024b01b45c80b00405ac007e0351b0016645dfd4000692e6c8000e086f37100018480c40f43ec00140802cff01f2ec80121c26f800160f6c5400600800b11025e5483862323d00148080009d5d750080488919f000300800c9d0011d0800c082410f000948808c10004e1092ce08114081f6ed0000b8802e080015d08003ad01e63d014608020510016d0827401aa780086079dcc00464eb3100074d3ecb800100800f25041508800608012bf248cf48008080028708acbc800c040e340054,
  0x1cf548010e4ac34c00e008135e900400482020835b4900013880b008001c100fec8811410bfd00036080b48b0055cc81d49a9454009408033eb0005648110080313907f3c4813c2447c400780800c61268bcc80680815ef90009d4804e706e800016080b11f001494805a031320001208252cb00012c806605295000b00802e6f03ac3080840800b4722e1d8803008018eb00c36880b408139eb000f8080340801e2500e08880a208ba88900005483e00800ae50027ac81900800c1125bb6480062adb18010839f4c80024080116f030570802609abec002e09c7d3d000018801e1bd89c00261eac60003c0a4aa150000088030794a28007008d6a5f000018801e0800925d40034809e3baf10001e98dc44001c3718bc004a035768001c080044f006810817441a408007e08068d101b5ac803e3047b0000a080032b0ee6ec80a408000d3148d748010083beab00030c83c8,
  0x8029ed004b6480480805aef0003ec80a0372d5c01ac08025ab017674830424501c018c05be9c000c274f5c00620804091000bd8800c0800049080006b450011000c634258001c0800269007260803049ce00001a08057c00b403f284001208054df0005c0801c0805f4701d628800c08007db0049b08008080013370a4e0805a027de40090081c933001d1480880800191076b248096080106905feb0803e08021e900ee4c80a2083410004e0804bb5001cdc802a081f2cb000220805a08008bf007c54806a080098f356538802608084cd0010fc8064080032b07cbe4801e90eb0802b208029bf001a4c8306680b38009808dd7800300801c990178d880300800ab500633880222c1bac00ce08026f504c0b8802a083cd370000a480521ac1900024080082701ace88044088decb000040800a0800cf70011c480320801d7d00fef880060ce10400a608000e5080017f068011001408003ad3b684880ea2e1b04002e,
  0x8010a5002da0800c08009ef039ec8803a3fcf3c003608000350456d88008080611b0017f880ac1000061113f40811415001800cc0803079029d00804224165c000208000e5077378806c1d93e000d604fc74021064a73c016a0800e5d009500812a08001af1aed94800c080ab190002c480120800779c049b080741075280130084e6550000d880ec082c5eb000770806608004e1052c248016056b68003863e07800660823e0900010480180801e010011cc8024b49d6c02ee52370800120800ef90934848034082cb7f000834801e080004710c200808a5865cc0002080089b3c7648801c08001c900c270819229a6e4011006eabc0010080026908004a900dd3500b60801e7100082080f4080793f0002b8800e08068390211e48136080067f00459082642a820800200800c7700c89880520803d850025d480080819ee900037c804e08005158d39e88004992010002c071d08002808008ef005178803e,
  0x5ee6c000259664800363e77340048080038f08242480040258e40018080577d0127a4800c080247f07a0948014081912d000104808e081d1c5001128802a08001bb08001d303b335006008023b112e3dc820c0801f7b0012a480a00936cc003c0892519000024804408003ad2e4194802408079c900423480463ffee8007e05bcbc0006080060d217140806c0800e2f0377e8807e02b20c00260562a0001208008c300373c80b808acd810000cc8306080007f042c00825e027b7c00260404a8006c08001c1033fe08046154b54000c16b564006208000c7080037309b849002a38acec008a080405d003bb080120845887000044802e0803335003270803c080165503dae8805007731800180812547001558801e026d340034c6267c0122080015b01efa080480814ac1001150800c06c808001e032aec00120803e81047168820a0846e2b00014c811205e020000204b334001e,
  0x801b7f00228c803e0420080036031b74000a02e038000c08010a3138c60811a0825bf5000144803004248c0044bfb25c00160846531000078800e3510d40036637930003402a828000802558800040e5d100032080017b032b3481ce0805e13012f1080b40802897000da8801c080009504d3d0806608000c108002dd014c7d003c02d414000e0808b21000670801808007cf002d20836c080002b37fe088072813964035e024e580024961860002a08004639a7c4c804808011590031d48006080020b013a10803e080e819001114800a080007f1ae56080380827e410000708064025038000c080024b1fc2f08036080005908007f703a6bd008002631400766ab0a8003c18000059f46808170080a795005860800428dfb800443642500136083f2330005dc808608011f51227e880300800f4302072880be0800e7d01c56c8092081e793000098858e082fa9d000974801608003b3204c90805a,
  0x800481007bd0800699625c006001e86c001e04ca9800120852bef00003480303118ac002808000710f074480aa080075111c5608028063ab005dc084bbab00007880de0800713aadd5c820a678588005608000c5042e8c803009bb0c0108080bbf70066048016080138b002ac080300a65600008080030108004fd00d391002201b9b400500eb12400040a0840f00000c80200d4a1c000c080b50100596c802a628a98001c080013900ea008008081e3a90005508018089a7350000408018396b50003608009c7004dd480243a5efc00342c0c04000e080008308000ef04f419003a0828a570007748026081d479001a18818a080e695000ccc8096081cedd0001c8824c86604005120825d110001f4805e08406000080800119056c508006081fcd50013fc8010304e2400720802681008640801a08001eb0d0eac801e1b83b0006c060f08003a2243f40008082aaaf0004548040,
  0x2840c0016089fc5b00007880480805b2b000468803e248bfc00460802501080fd081b60ad49c0114b82d1400020800eb903b8a88052080015108001af01c6bd000c25890c0006080a247000a50802a08017f5005214802a5b2678000e8dae9400282acd140002080035b005398802a4ad644003c0800371356b94803408341d500015c80320803865056da08018080bd710026308016080011b08002d705184d00e6084d04b0002a8805408000b30d2290807e080cec90016e482b6081da9d0001f8829c08012b9004c30803c01fd78003a08004c100bc3480fc08182470000e483d2027fd8001263b22c0006144228001408001b7092fb0801008001c1031470802c080064186e618806075ff08001c0804e190293a0802c080fe9b0007188060080f653004918800607168c006a1f8858002a8070cc0048082a02500060c80320800727002060805e08bcb55000024802c08002ef00aaa480120800ffb025288800c,
  0x803c17035b70800a06687c001a08005ad007328801e08106bd004dbc801e0364700036a1b6f40012218560002413b68800040a2570006008174a90025b0803ebc8acc001605a2b800805813a800ca08033fd003c548168080820700026480c0234d14002c08019ab00277c8052190c080156c829d4005008001a30643c4805a1e6cf8000602e3fc018c0d184c020e237cd802d077044800080805215000418801e0802659058a2c802a0801ce1094b8880526205a40002095d7f300002080640800581076a8880680da2b800fc080011500efb0804e023a2c002e02791800720806cc700aaac80205f22ec006408000a7054eac80fc40d55c002409b31c003e0803325013790805808007c339d980802c05e5f8000a080349700a854805008037f30019f480a26971900060080155f03a75085d6080065b257ecc8108,
  0x258700016080006108001d313b745005a7e85b0003c08098e300ff7880e60802ccb000a3c802a077d68004e087586b00006480121679d80064155f10000e0801a3f000c7c8010073a4c000c881e2c000c0801b471cb48c80620817cad0000a081ce080115f00169c80e208000c5028e0080840803517000618803003fcd80002031a740012081f6270000b0807e208f9c0064c2ad1401b81767c403d8080738d003154802801c17c00366aa430001208004810be014800e08010c10083b0812c080015101ae58805e080175d00705c806e083fef90000e08046080011505594480ae080eb63001d5880f60800f0b00bb5c80202416840034080005908002ef1185cd004808000c10800101091b25001a08000c508004c70208a100540816c7b000268801020a288002650b69c00600f3c4c0004674de400aa361570019601da84014a08007550e7ed084aa0781d4003e824ba00018,
  0x82b9c30006b480081fe5cc0024058ce40018080011b0800265011c8500580800061033fcc80260801aab099b90800a0807f610003e48042082449f0004f881a00800b150e6de8807c3a53c00042080005908005090492b54008080003d064274801005958c008c08411c001818169400527e19e0000e08009fd02263480e412dd3c0006080055102d3d080220b9acc000222560800060b884400d241e62801e40801391137f7081b804580000240800e5d0bab08800c080040f006460802e08026b309312c801808000a347a60c8012080029307ef908008d419a0000604eca40046080044305350880963f389400360e13900146088220100001c801008075e50040ec80120800241037260801a2477d4005e08066b900abf0801408000c53d1f18800c0802ec10151d080c03b44f001ea0802a5f0051b4838606d2d0001c08be1800300800cbb0dcfc8827003e98800a4,
  0x80023b05aae0803c64a7d8000608246cd0001148038072b3c0054051bb406ae08006fd7df8888024080006d0316a0802808003d10069f0805a0a512c007a51a35800100801ebb000dc880480819585000168806c081b2e90001208078080b5ab0005d0804a08034ff00095c804e08003130049c0805e303bac001e10000955a0dc880a8080001713ca88800808002b30106a880345adb00002a0800a611267ec80062648a0002a129dbc002008068870043c4800a080024105d0a8803208007570127cc8006081c579000b6880b41347a00004080378d000498805a08005e700294c80ae080080f41c1a882c00805d190009c880a2021b8400240a5eec00707a910c00a202ae580012080cf190007ec80480809b630002dc8006021e5800ae0824f5f0000cc8120080062304212c800604ca10041426533800260a1ba11000014802aa96b38002408011e7043a60809614d1b40010,
  0x5e194003208002e70056f883280800013180858829641b85c0190080004708000e9446b4501d4080004904644c806807cb4c003c029c2c001c7702bc00020800581005d408004068ec8003c08144e900084080140ace12700000880dc5b82a00074167e88001c08001bb95c340805c0808d37005948800a080012503141c803008025cf000bac80140806e45005f5c804e080121f126dd0801e83d664001c1549d400181d232c00200805fc500522480360800ce3012a00809c08000b305c068822e04924403341e7b6c03aa7325300052855b7c006208021350372f88028080410901e438800208009e30026e4801c0fbacc005c02b25c002401db54005a02dff8000408001c101c50080022d253400d2094988002806526800420801091001fa48036088bd800740401f001027af03c0022081002b001038800c19d3d00018,
  0xc398ec00400a8150100000c801a091aacd000010809408010a3013368803001a5680002080007f040b5c800a0874f3300015080bc080013d0186c88016a4df0c002040267400ae3bc7b000340801f910045d8803c0c9db0003c0800049299118808a05ae64015608004cf0a0de880a40800cf160a7b08198515c60025e234bfc016805d13c00a21347500162042a840006080037107ef408004023ef8006c077b200024176598006601da9c00300819b35001a1c80780800d21073b6c800208add8300002880162eac040014badd2c006a0815ffb000150800608006c50156fc80180e15ac004a080007f08001250bd581001631b3b40054388404003c08201350003e4807e9122b801b802c348004008d2b8f00001880141de3a0002e0b7b0400180a7a0c000208004eb45ffb08004024b880012080040902c2ec803c,
  0x80059901dd808034080174100a908802402127000ba03ddf40096773730003039fc3000801b2290002208006470039b480260807e470092c0800c323b58001e0826a5f0000ec805a08f2b800a6080006b08000f102349d005c05b4cc01606f2c4c003c35c04c008608001c9744d90804c08fc7eb00001881aa0806b750008ac816a076f9000300800c2f5964b08016028df401320216c001ce16d94c002c0810187000284807c0802c350449c4816a080001f1f5b80800408007791b1e78801a080694f0028b4800c0808c4700022480060804e9b000c2080c00801625000fa080ee1991f40084080be090003fc800c02fd240050aff25c010208005d103430080f4050e6800120803c53031dac80b60807e290002d8809a0ca3a4002008030d70199c480a208e3561000010803ad6c6440354426c0c00740803a67003104800c08003b90054c4800aa1eaa0000e,
  0x8484f7000034800408021f1003b7c802c022ffc001ec5dce0000c0366880024080003b33a900800c08d7495000058801e080632f00859480520806fe90044b88024080002f08304080cc0800b5d0897a881d408000a736708082a808007eb033d90830c12d288011a08015cd0fc67c819e080127103f9b880640802b55018c608036092f84b00000c8008080685d00607c800413101c000808031b101179480100a99a2900000c8020071854003405234400080800f7f04973c801c0edaa4002a08052ab003e58801251bd54007a081b09d000230801c47a19800ae080105100465c809213cda800040a137000481a6e80008008001a504058080300948e0005a41182401121376880024080006b023a00800e8f650c00a008c1e4300008480720808df700054080d28052e4014c080097701474484aa08000836310908010c31590005c08d218002e022d7c003e,
  0x80008b897698803a0805e2b0068ac802a08003fd080048100bd0100d8024630000c080016103994880140d1e90002e0bd1a40060320bd400d208032a70005d0802411ccb8004a080457f047c3c831e7c686800a80ca0a80004084e8ab0002a0807e1bd88400c8080081500420480ca08001076ea6c0803c08005ab6ad7d880300800305080055100aed90036088e2ad00009c805a080370700b14880cc081192f00063080181c380000127d38a4001ed5ba60000e08114c5004f7c80040800e8719e84c806808002e70800653004e65006401dba4009c03660c001a08013f300180880780800107018f288072132d84003c08001b10c30bc80b808005cb12d4c4802608002a1012d9086c674b1b402400820d670001cc802808000d3080049d04430500180802ce90011048024098f9400360800097028bf08054080121d00d488803c08005d1009630801808063b30008a0803208042610004fc803a126d08005a0800355095394802c,
  0x803a030011808030c11de0009608004c100b074804008001b700b9348014022474003c44228c002a04a180000606b83c000c4e25c4006a080335f023388800e22ac6c003002dcbc001803aff4005e080486b00576080328d23140006080059f03abd080540800ae7001c5881bc08af2890000b082e6120fcc0038080c6910053d4808e32b69800740803835040ed080341971480020022dd803b4080014b01cfc08004080f503000768804408098f900e9f080102b8690003e08005cb8fd3c4801c0801ab9012774800602ac30009c83f65800e60800fa300565480048660f400064c47a8004e03d80c0018080038f0162cc803c0800fe904020c806208000c70800287080ed100de08ca34025e1d649800ba09434c008808005e70a81ec80080a852c007e040d4800ba15f0f4000a08000590367e08012080080500d98c801a,
  0x834640000a08011d101d4fc807216c78800080a0544d0000088024080540d019fd08046081adc70001ec800c080d54002a25c0f8001e4fec6c001a0b4aa80006080fe0500028c801e08113e30011c0802e0800af104d72480623b4b20003408014450198488020674b5800e20faddc0032080a099000ef08004080017f96b868806008001156a53488006071a9c00247a178c0018080127d032364802c08125d100022480045e236c0008080e70500015480228325f0006e0a2be400180803635056a74802ec96b880012080065594db8c80425f22c000360a10e9b00000c803808005d102041c80280800329041a0c80423a203001fe656bbc01980800167080029504ca35006007440c048c5793cc0002464a0800181389c8007c080685900156081024aed0400120892bbd000108801a301ad400180be0f4001e130a48000c,
  0x2cd1f8003278124c004808009ad01d5c4800c0802329008eac800618cdd00018080017f00f26080100801b41038100803608085eb0147248014084ed2100007c804c1a112c00020804e91000af08058019fe0009c037a5800b00801139159b1882446e280004a408000a7089a48801408005a70038f080241dedc8001ecc9b8c004608001bb0457808026085f7dd00004c80121f3510000403f3d800c808008c30135f880368c3b84017201b0d80056114c94001c01bffc0032023b60000a163fd4002a08020c30ab8b880140435b000420470a4006607090000580e2590004a08ac1a1000074800a0bf0580012085ddc002008004d543ae6c802e080359b0080e880080805deb000ad880f0057c98000a080e831000eac80720800337099000856c1489a800708d025803c80800d03007e68802808001cf00a0c88014,
  0x4181800a282e7e4000a0800083080024b08f6410050292a600030241fc0000c03e70800289a3548005a0800cf7032214804404e61404600805345018d74823a08018c700538881ac253a5000120808ebd003734808e083c3f10000f0803c08086ef003f4880540800cc701a250802c081279f004138801e2d17e400280323f4002a08005bf0a462881161692f40036080cad9002e608006081231f000824802a0806b110041008030083d823000260800c5c37f8002a08009eb061ec4803c0806c6500a00480460803c010035d08020b30770001808030670032c08004080024101ad18801e081b49700042c8024080076d008c1c800c0828fc002c080213500e9bc8030719da400d00800463006c0c85823bfc400108bfbef0013a08002a5005c84800a08045a3007188807239c75c000208024d70942408018092cf000f40be6c80014494b0000280800c5b0014108024,
  0x1d0538005a0800233176e5c8662100002583159081e6085a5a100026c804808002ab037ebc801008001fd00897c8002024130003a828bf4001808aa0d5000054808a08001a50441d8802a080032909c68480320279a00016083f75d00005480960804423002a18805408108f50004208050db43c0002208000a706f534806208006df008138801c085fd53000180801aacb86c000608012af0bf54080640800ae70025f8805c02b3c000e201b1740006080095501a430808a08009ad0022d480a2114168006858afa80016023eec002c0823a1d00086c800a020d30035a02de04006c487e84020a0802f83024570821e081c89100012480cc0803d0d02b4d4801608007eb098c1080140804f090037788018325a4800100802c4101a298804a0804ea1002df4806c0874afb00002c80520815e350001f8803808033cb0035988064080795d00a23080021a91c400162588a0001e0800f4d002d9c8026,
  0x8009d91967f4802678aa7800660845f910003c4804e080762100037081c6081eaf7000114802408074e10003fc805a02023800082a9d7800a208006790036c48022080027701f6508038080398b001360801c0800151080015d016c6900d2c6b70c001808008db090624802a0800de51aaf008030151aa0001208000e90175d4802a0805c09000288800c2dfe70004208002f95901b480661f70400092dcf2740022080064900514880140b2fd000240420f8032e087ea49000054835cc617ec004c0801ff30042e480d2051438000c9e95800014080015d018a88801803df480004aaaf60003c5c0c28006e08071ef0004ac801e08023ad009ad080ae0807b0100020c80d20801051002110800c02261800dc2b38c0000e122b6c006a01c7700006027b64001208007130037e0805003fb00002a080201d00472c809a08001a395d5b8c09e080dff3000c8c803a,
  0x99ae8403fe072290001e1ba88c00340800b23001e24806627e940004408abc8f0000388060287f1800100801d7b0011b8803008150910001c8802a0218c4003c080074f015cb4802408008ad00300c8036080254300e32880080ae08c5000008806408006070052e080b608040450052ac8036029c3800040318c0001e0800b8d04530c801208000e5030a208030188e80007e08003e533f6fc8008104eb4006a08001af1213e080600800dd30011a0803808176e300041082bc08001b708001e700b74900860801433000fbc828808002090d572480aca315a400422bd400001e08006a1030084801485294c0054020bf400ee3ccb88015608002a10c13148030083c847000234807e28977000560803df3003c3480f408012711e123c800214007800367ee89c004208000c708002770fb069003c09691000120800dc7094e4c80a00800a750594e4842e7095d000a20736040034,
  0x8023b1001610801e0801bbf01f654802a080042d004840806a08017090036248012080cc41008088800e153cd4004e02ce7000822365a40020a00abc00700808465008ae4800876f60c001210af68007c21aa40008c79e18801000800be97a41f8802608026ad00d6ac814e023c40008a0e8f4401da080032b00871884b808f7edd000038804c65b1d00018066840008c08002c5b8d2b8802e02d7ec00325d3e38000c0800713022ab0801c0800f0d00c0d8801a02812400540800d4f001ec480880248dc001805279400200800089aba7fc810808176cb0021ec80061a73e000660808fd500311c804808134c30001948046080166914a018801e3c43ec015c0806d2b01bf8480ce792428000408d7c1500006080380a64725000010808e10997402a808000e5134f0c803c5203dc002a08036af013d98800c08012cd01dea0803602e5dc0064,
  0x80181d00fc1c8052029dc0012e08035090037c48006297d18000c6d7ec000100801c8b0e81a08002611174008208f778000c068e80000889ce70001c084bb8007a0800da302e25c804608051a3027b2881a4c8dcf0068a5dc9e40092080177b17aae8805208176f500009c80240801f1b0e2ee48006080e53f0002408008961eb000300800355005b90807808037df008de0800c080017b08003fd00b909001e080016f220c4c80a0080a04f00b5448030355b24002008000b52e735c808e091df1f00003080a804cd40001a081d3db0001dc80d2080e42300344880c00801b47000b6885044041e0000407d1a80048c5410800201bbc4800100c3948000e0806a870007f480340802b6d00140480b475606c01940946d1d00002c819c0800abd00b00480de08001b1bfec20800c08ef21900001880120813507000324801208000b314f280803c08054d10306d880181f63f80044,
  0x8000a709fc4c80e40a7134001685aad800123813b40050083796d0003d4801c0801639156414804a05f7b8000a0eefa40002123a1000100d39500002032b940028080399b00126c803004095c00320803be1057148801c117a200048126c9000500fbef0000a02da8c00140fb914003424abfc005a0800cc7031068800c11fac0000608000a301863c8012080553d0003f0802070ad50001c08011d703d2d8807a06764c005e2d45a80152a3d5fc0142360fc0073a08009f70018d480180811f8d0002d480040800dff0021cc80300800337347d6c808601e958002208000c7080041b0215c500207caaec001ed8f068001644bb240026080002bcdfeb08034080079d00a098800c0943b8700003080382918000034a58c8800120c6f84002c01fb0400222322180068197e280012,
  0x41c63400020800ddb0317a88034081cc9d000810806208018850067e48048472394008a0229580184022ce001380982500038106c0000061d729c00120802597007270805a0801279001c248006080191b002b10800c08023e300098880900800f67014ff88396084d5cf000134801c4c2e1c000e08000c519d88880280548e8002420274000180807393000330807204b6b4007813eec4014415f71404d4080398b02f04c801e1db110000c264198000c08001d3096de080080800f430027b080660800305004d54800a8c553000149df5c800648430c000080803dc9047bd0808a080824300695c800a0516180066080010f10638c808c080564d0007948012023e000018080166d00b530802e0ac3ec00d408250b50006f4801c1849740002581a1000d20801e1700490c80c608001f70846e08024076af800c601c21c0690,
  0x8005e7002f3080760801b2f16ab2c800e0c1498009639683c00be080315d0009c083aa080353b00152c80b2467b3800ec08191690005b0818c0818bf30002a881e4ba4fb000380650e00084d8a2b8000a45c4d4004214124000540229c8001233f7d4004808005ad85f02c80260802b6d000ed880400803059003b2880143fb5300072057af4001e03e4500028207c00001e0800b0300b67c800c08024fb03779480620428a800543c734001b0080241900a52081c60818ebf000624855e147018001a79234c00240f013400900828cc30000f480821b1398003c12a680005a07aafc002a9a53a80002080ad5d00091c801c08431090000b4800c08005a78ce6ec806c0800f7f0017ac8044081c7350006348070080acd90039e48020089520700001c803a33c39001d01025900010080014bdcc7108008080b62f0019608052,
  0x8018850031e0800c0803979009ee8801e0801b910015548030085b06f000234802a1ae8480068029cd8001e095c14007208020c305c248801e1a2abc002a092f6800403a9098003008005c92102e88002029894003608021f10022e8800a0800b2900f86480140cb9540046080003d08001610ae00100d8081db7f0008d080083e32c0001c080220f08fa4880320814e75002d648036a01be8007e08014cb000dfc8028080b4e50006cc809e232450007c0802ae3002f888048080001f0773b881b20800dbd0d04fc809a080006719f53080c613b29406ae0800293080065500a2a9002a0e2fec002a080099b8b1700800685df7c002a0803bc3010f20800208018f502d7c4802401b65c00127493f000060812ab700076480c66f69f80030080152b2d2cd880120de0d400700803541000b7c801227cc3000020dadf4008aa666d8001e089dd77000094800a0c8508005c,
  0x27ea3c008c080092f00964482b202ae20024405e5a800a408014d5003190807808002390158e0818603259401b0503594003a362d00002401b3a80074080dfab0026b0802408139d5000de8804008001f30e97d880060800239575d3c80aa05a8980064080af7f000d20806cd0bb58010a4fda34003a39ee800006297c9c005c3ddf7400121fef98000c08017cb27088080461e68c401bc08013d900aa948474096db9100000c826a0800a39013140801e1c1544004408001cd33c19c800a13b348004a6cab9400100801ddb008dcc805c0f981400480fb45c0004048f9c001a08000430350f08006af74040022aa9ca000180803bd7069030802008002570089308144293428009c2f0990000a08000c7582c6cc00808318d7000254808408007cf003d7c80a20801fe70019c0827602db3c00420800e9b00211084d8,
  0x800419004184802a0802ce301a518800a084237f00003c800eb13cb800300b75f35000008804208008bf1cb83c802a080035b005410800c080035f07025880100800f4d1570c8800e1d7ed400160808851000390805408062d50047e8801a080b92f0024c4803a83e4a0003008015bb00fb408014080a80b002378801608005cf79e63c8006084f7a500006080482c23b0000e1eb92c006cbcd82c0058080b7400120802897007db88056132f4c051408a45b700002481fe080005310e58881b611cf04005008020e70011ec801e062ad00046080141b13f02c805008000c501368480280887dc7000114810e080a0fd0018188032335c9c0006080058101bf28800408ab4bd00006080140801499000d78800c080107900382080220801ec71434fc806008023c9006c9c8006121830002614893400423e5cc0000623bb44001e0d5bd8003402bef0003808027530115a0802a0a204470000148058,
  0x2bd4f8001e112cb400526ae438002c082633300058080e257df14001205401800020818cb9000b54802808004cd03a2b480080800d011f8c148006029348001008001f70117d880800800f4f16772880fc06f6d004fe080148d00313c803608389f3000718810c572d3000549edfa8006c080387d00777081f40800d6919bad8801217960c001c0359640014086fd190000448016100003b5c80c880300800ac1004728800e08088fd000854801621a35000360800fd1001df4802c0800eb91217b48046575280001e3dd64c00080807e9b003ebc800a08038a70010e0801408002bd015ba8807c0800679d19a0080540800e4b002268803e0800bb7004e5c806408003a1070bfc800e5836b8005e09aa6400140800bdd0c224c802a0986c0000476db3800d24bf414007e0fc288035aab9c5400d408001f7182fcc85d408119e7001f8c80560816055000178801e,
  0x28768002eb6d66c003c080009d025494803e083a4510002a880ac08012b327fff0803c0800107080010d3996490026080bea900139c802a082c68300005880065dbaac021401aa54005c022d7400120a35e805c8468a98000cb165a0002408d8a7f0000188126078c24002a7462c8001208004930067a480621b6f70006c08018c10caad88022081752b0009e480144f2a94001c07c52400684e3f14005e081a25b000c1880aa080005908002510b456d000408000a30594cc80060dd460005a03d134003c0754d40024080023302b6a4804401ac1400480800e9b0107ec805a22a0e000120800067111d9c806c4b643c0084593164042a0e3ec8030808100150001e88024080f4bd000230807608018f5026cf4806608031ed07f878801208023950006e480840804a0f002a6c80bc08047e102ec4c80044f06bc0056080077303c760805e080009508000e30ed8ad0056,
  0x80161507b894808408016c3000b048002084d5f700006880fa03ba54002402e6d4002c081381d000ae480f60804c330008f882b80815c79000d18802e080001f08003fb0bb56d0516ce4c6000440805615006298800c083a12300010080340c295800300258180066080819b00411c801a2ad07800460800829031efc80120800d3f00e3e880b40801e01001f2080c2071c54003a0800a970083b8800e0562b4003c0b141c006c0f883400a60800be162d7b0805402962800028d703c006abaeaf0005049ca50006c784c58000a1243bc002408020ab0037ec801212aed80066028ca4009203d29803b410aaa004780809da500021080480229e000380803e8103e3508004039f18005a19b3840086c67108000a09792c000cda9f9400cc089afc00080803d3f011ee480060800829027068800c070490000c,
  0x8010210173e08064031a880012d5eb74001430f784000c080060d00fb2c80220800e751c3530803c1807c80054033f30000608030bf00060c8068962bcc0028080052f0519fc80de080002509eef8811c080059300ca10823a02535400460800049237e708044d315d80028080074f04e3a88048099e92900001880aa60e854002801eccc009ca10e8c00500807b55000c1c8070080011b013b84802a0800e091a08c880680819033000f98800c454ed0001c08008a501d68880200be708000a08000b301ea8c809e0829ffb000058806a08065ad01cbfc80c20a2e979000010816801e98003b81bdb900054080fc730006488024080006b0268e0801858149001220733b4013e08001c90b6dd080f0080051100c19080c00800665011090801e108e24004e0802da9003968801c0297c0000e0800257080026900a725000a218250001208002e700815480060e3d60001e,
  0x12c81000140802ea30026d8806c080003b085cf0802a08547df0000a4814801b06c00f8082358b000134810802fd5c0468080009708000ad08cbcd0046080027723d930804e08002cf2f78c4804830cec400c209a7000102080afbb0001ac80a20805cd7019ef880062287c400280800709015aa4800c04e06c000c080080f00e9f480140801c8d08963c80407f3224002a0805597002df0800c081d563000678806208015cd045ac480cc5a2d5c002e080de61001fe0805c08617b3000098800a080868700969c8066080016f026f2880240801b6b006180803c08040db056658800c080017f0a0dd08030080128f001b3080540822f870008b88074080049d5ee70080900230e0000a08003c700705c801e01e630003c4d2fc8003c0b71e0000608004ff2b749c807808efbc002a02ea10003c0c2fe8002a0aa93400a829259c00780dc5fc01be035a3800ba34ec94029a,
  0x827ebd000484800c02b96c0034080c3010068ac80200800bdd009c44811808088850039b482a208cfa800fc37cb200034080006d047238801ad35bec00220801fff00a08080060a6e15d00000c80600800665003c54804a081930f0023e0800608021f1000b74804e080eb85002b18801c0801d71077c4080a8080014b10d250801a1894fc01fe041440013001db2000500aad400082080017b08001af05d93d001a082fd2b00047880e20801e250184d4848008008e1016f74807a01a8d00096d1fc240010237bac002a0800755001e9080604c45b00048020ee000020801e0b000b4480a85ad26400120805e690040788022082975f00045c80323175c0006405f7d8003203ca0c001c080008b080010f05742d00680802c8104232c8042041618002a0bc09af0000048028089b89100005480561020580066080191512370c800cbff014004c08001f70800293008d9d011008012fd0ae04c8016,
  0x8007c90499e080023ac12c008a56ab4800241ae540001e7b1f1c004018e97c00244c335c0092132a1800302b1668008408093e50095b082820801b6b0009a480d003b934000e080163d006430805a76e32c0004146f9400180800829002e5c803c14120400a82f97fc001e0804bad03c780850a0802aeb00468c81400493040036080a2830009808042c7252c0012022b08004208009ad14956c801c080bde3001bcc808a43e3d8000c0b76f0000208141a3000194803a0802a130095e880787424b80002080150b0241dc801208082930003a08028082c8070001b08008080083f01bd00805208005bf004284803c08011a700116481860803e0f004968800c080db8f000840810471bbe800062361bc008452c79c002e0800d0100ce5880662d6b94002c080259f00babc801e04cf5800040283e0009208005f33df8948018,
  0x80a29100028c8012096b48006c0800565002cb080341b9df8002408000c7080025107ab81005a0a2520b00000c801a080c5fb0001e880280259980032071f3c012a0800f950040508020081c43b0000d0807840b1a000544940480318080276b0546288004058680001408071e100f8a8802e0812d55000f3c804e08000a711baa080660800277638274816a080aa8300cdc0801e0926a40046024288004208001f33b0874823089035c013001f4940014080017f02943480dc1a31fc016432ee740054080137b001574801011d354001408000e901d15c8016081068d0000f080140893d1f000028805a041a14001c080138b0c776483a8227cc4001a09e63800180639c8009a0804c8d037f2c803c20949c000208010792ad988800a080006d5fffdc8078080b11d00201c807a080d4b1005980801c0835a01000078810809b5380164024d1001f20889f3900001c8136,
  0x81897d0000a88006080028d319944803c05feec0048420ffc00241df78401b8080815f00020c82f20801aab0c6be882ea236b4c006047b4440004115434004808113e30008ac801e0629d00018605460005608000c7080017b029325003a111240000c0804a5d002b988002084a45900005c805a08009ad09f4f0803a081da1700120c80b40813db30003fc800207f2d000120804a89000334804001f9d400920c45680036086cb0f00013c81a40fc41c009c08049d301b29c803a02deb8011c01c330001214ba54001e080002f08000df0a75d100700804e790214b080a22ec80c006c0801f1b059cc485240800b1507dd4c8016080004f040ce080a4608fa800769f0b4c007e08006df544a108002082bee3000064800a9697680030541b48003608016d90059f480420d3c380018080b17f0017b880080800175105fb880480b66cc5000008800c08004fd029de0805a,
  0x3c45000e40b0388032c08012cd001e7080160ed12c00260800853065f08803402d210003608619c007e04a5c8003c9cb37000180379e0002a080343700641480261d314000060363dc00581137fc006cbbeb9400da0a0ecc300000882640592900034696618009c59625000a4080296503b0c880100805f5d007cf8805c0b095000304fdc3000402686b0002a0802467000b1c802c080f95f0001fc802e0807f6100109882220e50ec01581cadec015497a574007473e8bc002208034ff00d440801808278b900009080500819d8f00025080362db3bc01b649d7e800a21321dc00a6088a9650000d8812808039250005a880600dfa48004008000c7080051b01b7690036081567f000354800e0905ff7000010800a1f66a4002a0860f2500004880bc1700f000100800f5303351080140804e67000ec88010,
  0x80121f002f3c803a080023b0316c885340406e002cc07eb48001608000e302450480861b1ab0002808001c900af8080147bd4f800180801f850d3e0880461dd81c002a08004d5008c2881b808001611884b8800c3c9dc0008202148c00200802ce302f8f480100800fa10097a480300812e270008c48002198098001e8c387c000a08054c50008e88012b4ce64000c08004cf0563c480204a8ec402a0029294058816e3ec01d401cf7c001008003f500732c801e08001cd08005b300f889001e0801b730014c48014021104000a0802ec30029a08008037270003008001c908005d100f9b1000a1f1f94008a046d580036083f2350003b4801208013f3003d68800e080f42b000124805807d5740012080015b00d728804e3526ec0054080b40b005754800819b4dc003a080079f4618808066c1a28c00020800869d88ef08030192670001c0801e4d0e03888054,
  0x24814004208007c9007e40800a08001190551f480320800071154bb88022081454900108c8038080ce990019dc8142080217d003b7080d44d1c880040027f48000c080161b2b827080d404f3e8001008002c500535880560808215008824801c08014590768fc80023e8a200030080028d08003a900e0c1001603e4fc005618bcf8068e0470c4002408c59e700009c80560803341000c0880042e1d90001a043e7c00480802d8900f914801e08003c7522e30805a161a9400580879dbd00003c802c094504006a08028750092408030089d615000060800e083621b0002cc80de9516080024080038f0242c08034030cd8004e08008e91bdbcc808c0802bf9000fdc806c080930b00362c801e080039703ce30805a08029ed026b34800c0805563002404805405cc2c005e0382e000200822955000820803a5cdc3c001808003b90066b4800c0800871d7c1b480ae082d880048080266901b738803e,
  0x8000675a439081500800dff7ac470817466603800844d70a0002809ce1000061a877c00303b781c0042080730300ebe08128080187d0050f082d0083653f0000508090080157d0012b0823a082b51900025c801802a3ac000a3d5ac80006b4348c00c60800455be2cc080060804d2f001bfc8024085d1a300006c800608009e30b41e0804808007b507fe308012450f2400480800be90057b4814093961403c001c564004608070cf0008d080380c1060001e4d23c4008e080187f0028c8804e0ab90c015e19f21000162e145400aa0820c4b0001908040080019108001bb01b511001a1d3a44000402e044003808311b30001f4802808000df23bdc480180800301080033500903d006c01a124002a080a35500064880da03aeec00640802d430069848230080e1cb000614802a50b828010c08c812500003083661585d4000686fd1800140803afd016d308006,
  0x3988c005454df7c0010c5135400140495340028080b53f003da48026573580000c080055700354880180800dc71183b88090080a22f002df880a208008830037dc807008038a70072b4800c137274003264b668005e0802e3908697c80720b5db8036802d9c8000608032b300fe9c804e5b38a000702fe680025a08003a100c8cc81e01028b400ca080222b00310880120807759000fcc802a08001cf04620080180803929002eb080662fae7c006601ce4800200227780076190a04000c14be84004272f8d0008a0e7ffc001a086528002408189c1000320801e0802c0f002224808208027c1005fa0800208087bb0115c4809c080214f024e84802e3538f80024080138700ce4083205a938000541d0b8801f0080dded000168800c080035902d06080da0800d1300481c802a0c87680046080b8d500411c801eb719500110,
  0x80baa1003e30808a0254fc0018137d14004e0853d610000508028080009d3e9400805c0810a6f0017f8805a12379c000608027af01d82880a22ea644003a1e3ab001940801e71006db88190081906100019882126701b401140805efd0008cc803408044db00c2c4801e08005d1003318808c08058df008980808e2279ac0006b1466800244a4c300054a34e380018046f0800c008004550e4df8826a080094910611c8014084413b0001e4802a374918000601d11400120b4e0800420802f7d0072a48004a48eb4003819ac2c006405a26400600804be9000dd480120804a89001d70800e08074fb014f6c802406d184006006259c009a077d4800d80861e1f000048816808051df013cf8849a30ae04000c0236e400062318600094080038b0488e8814408002950095d081140a0b78000208006df01f9dc801e0378e8001e,
  0x8034c901439c80cc3d06c4007e9f811002b61dc09401f20800e5700df208002ae8764002e0caec0003808052eb001550801249691c001e1ea7f000a008020ef005b5080420805b49018774803801a3e4004c0800cc70013ec80200801ad701591c8010080b34500bc1c8024081772b00009c804408003c705a6d4803a095880010408002f5a810d88054080044f004e508036a9463c00ac27081c022405cbdc00280a383c0096070f980006080300101718480240a37640068083dc150003a4808a0804cf301a5d0802a1d9d5c0132163208010c113340012603f5dc0170059aec014e14d52800780800f95005da88008cab5f8004e08016d9004e3480340800971695574802a0809751004b6080540801e890097f880cc08139f10030608002189ecc00420857780012120c7c0214025314002a0597780044,
  0x8236470008dc80360807277001368806e080038f10c39c804008014211027bc849a0800943001f18800c092995f000020805205d3b40216032070010a08443150001fc801c08187d900054c801a05f810000408005ad953cb88050061c28007e080b27b003ab4800c080283d005924800a08afc0000831633000340c92e8007a08022e5021fbc8076312a68000e05ec6c004e0223700024080170f001dc8800c080a1e300091080c60543c4001007e7bc000837e224001208000df04d7108018080089b0197c0801c082a2090008888294080650b002e20822e0800013205b84808a034a70000e08016f900452c803cd39d3c003a6638e80342aacf64020c02b9fc00060218c000041dc118001e5a4a34001a180000d426cf8c01e148fcc004e3d4e3000160808233000b94802c0802ea306332c80460eaae000680801475000b508006,
  0x8008410361c881d037c6d8037e08002bd4b046c80cc26593c00f609befe9000008811407028000100804a570398a08032080553900e4d48004035fc4009c195a8c0030080264b01671c803e0806fbf00cb20820a6333c4008a0803841003e08807c0939c00018080c97900561080063250a400240800527003e1c801409c53290000148034080128f3497f4801e08015c100441080120812faf0012fc80860803f41008a40816c019e1800fc3d0950007a08038c9044284803a01c45800320d8c5c005a959ed0001608007510c8f94803008005a7080062f0067d5002003511c01c8080b93900043c808e08bea030000788068083c8bd0000588202080f8d10005948048090c6c300003c801808002810085bc801a0864baf0000508058080006505160080062203d4003002046c02000ccfdc005e3aedf8005c047fe0003c38da880012187d140022dc89c00066,
  0x802b97000fb08094095bc800a466b320005a08006a309463c806a08000351e502880b61da17c009c0800c891cd1d4800a0c7c20044c0800ae503f518802208002090079ec83300801e3d089694802c0ae85c00ca080188f000ee880ba03f78c00480803a27021bf4801208089ef002670803008005bf6641108074080bb3d001858804e247edc003a080035b0063d8800e8868c4004e08003b95311c0802a05e24400b4080ed65000784804e084bc3d0000688016101a240032271aa80004607f50003818406000100802b3f044340803e080ea5f0039048012080011b0641e0800a092ff4001e020670001808000ef080020b13ffe1001e0800dab001704804a05c9b00024080464500086880460801337006b7c80081cca44000c08015912f3a7c802808008bd038a9c804404e6440066de2a5001120800829002b14801808006f707464c800c34b98400320807c07002560804c,
  0x4938a800c608179ed000474805408005090935ac80080800cbb00174480780806d7b00b6fc80823bda50001a61861c002e080cb35006f00801a04423c003608006b9013720801c9e5788001a03d924003c0878ead00004c80101bd07400181caa6c00860801c4f002aa080ac8fc4780044080124701cf40802a5f18a400f40800f1700fb34807a3d27f0001c786df8004a080abaf0007b4831808b42db0000a4803029a5d405200801f67000e1c80060b3268000c0808735000b10803001db50002a08000d351900c80120803c890037c8808c0800a9f34d320801e0801c4501ccdc800c08017770076e480ac0808f1d004d34803208006d92cc3f0806a03887400182f9e5c004408022a30568cc802a080442900547080181321c0005a080c4bb003d3c8040080013d0a82048066082de2f00054080185c07300006080017f14154c800808028d9000994809c0803d6f0336ac8036,
  0x586b8005e0995ee900000c80060800e4b02631080080803b1b01e2e0806c0436e800ee18c56400747fa34400f407f71c002c0800b4700adcc80829f3d8000060800209036e1c80b60800101080020b01943900820800e6b036a7484820801ca3004c0082ac0808ecf007d48805e080a3b7006174801a020a38003cc5c4400016060a2c00cc0802cdb000edc80300800fa30011dc800608001b1080026b016831001a0ced5c00220804067009c7880060de174004e5acbd000123bdef4001208003a1a2e958802c08002d7105790800a670f2c00603609e4006608000e320535080182d5880000608001eb00ba54805c080891b0002b480ac089589f000054801802cfdc004a0800c0b0077e0802a0208f40010080076d65dbdc800c08008ef00246c80120808db5000e10803008007e11760d080ae08024d700b28c80b608037df00cec880a6629f940084080151102b68c821e01d9680238,
  0x80cd3d000bcc8502081589f0009a8803001ace800080a259800540803a5b0518808076080015b08007090133bd001e7a014800c22722cc001e2fdda80010080091d108c188002b6dc5c004207e7f00070444b700036080083f02e7f480541192a4002008000613f2744800a0800c5f00d90880487725a800600f89b80048956e3800720c10a4019a0b173001680785e0019817459002c408000e331404880e832d1c8000c080eb07005ac08008080203300bb10803a08002ef004fec802c0800fe9000fa48072207b800024,
]

theorem S0 : RSFrame.seg 52999673000000 52999673998034 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000405141500504455455454100455414455555454555541455554555554454514140051554515555454515551555555515551555545551554551545455515515451551515555554554555554555555555555515555554455554515555554555555555555554555555515555555555555555555555555555515555555555555555555454555555555555555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999672991808 0x0 D0 7578 = true := by decide +kernel

theorem F : RSFrame.finOK 52999673000000 52999674000000 52999673998034 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000405141500504455455454100455414455555454555541455554555554454514140051554515555454515551555555515551555545551554551545455515515451551515555554554555554555555555555515555554455554515555554555555555555554555555515555555555555555555555555555515555555555555555555454555555555555555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999673 * 1000000 ≤ n → n < 52999674 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999673000000 52999672991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999673 <= b) (hhi : b < 52999674) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999673 52999674 RSData.cov b hb hlo hhi
