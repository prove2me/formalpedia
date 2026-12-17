-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065263
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:46:44.026357+00:00
-- url     : https://prove2.me/submissions/10529cd6-5593-446e-9843-df9f0fc28222

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065263. Every even n in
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
  0x8fb78b000024800610000355b3080802a08001af04248c80449993d40070666444001e04648800480824ecb000a98800808001b10249c880760cddc4007a08074410007a880280800b2d004308801e080679100189c806c6fe7fc00b00806b7501615483ee080009d0800199017869006e080000d2d3c148012412588002aca54f4000c0807c190005bc80127601d800222c957403da080028d007b20811213de5c0032080157f0454788046082b1a500093c802608ab3d70000808028080694f00165080260801ec7000e2480702b1d3c0002019c000006080067900eb648064081a7f5000d5c80120800191010818805408b05610000608012100006b05b284802a9010980012080092f004164802c075cac00240a7fe40012080f269000100800a080013303d76480020801127002378800c0857a3d000070800602965c002e0d74180030021168000203bf3c000a9f05d0163c,
  0x800053095e10800a6aa06400b43f57240014024c94008e1097d00062080166d001ccc80220800427015eb88008400628000a1000a99030a5c805455b1d400080810c5b0012f4800a08008e90d1d7880140800a3908ff50805825dfa000780801fe704fdd0809615462c008c080028303c2e480760800119304980803608009432a20f48024080425304605c8110080158304f93480ca094b105000018804e99be5c000ec053e000460a6853d00000c802408009fd0016bc8036080bf330089a0804a080d7d10002a483c60801e4d09950082e0080032b05d8408054044748003806afb8000406e9a0001a75655c0004080124700c96c800808009ef00326c8034080534b02384480f0bb611c002c151da400101e8fc40008082c5d50001ac803c08002770f87ac8060080023b00757c8048028a3c009a599c8800b45ddda0005a0941d8700000c800632ad20002a,
  0x2995a000160820aa900048c80080d7a14001e0816c450007a8801c07e930004204ad24007807faf4009c05231400122f78a0001e0800959045ef4802cc3f59c000a0800805002a78808408003b33199b08032080daf500266c80ea080042d05991883b80741a801b6511c5c020c02396c009c08004a9089fb480be5cded000020800883041a8c800a08010b1000e8880140800083117fb0809094e4d000600d31300034080116f011ad8800c08020e7009690806e080128f00653c802e0806f9b001d88800208098f50003bc80c6080010102b408805e360ffc003808000b503ec9c8052081452b0000d8808408001a3041f10807216d22c001a024e18002408424f300019080ae1d94dc001008f6c400080ee94c000c069cbc00120341f80072081b72d0000d482280802cdb008984827a0800097043ec0801a3b1bd400584d6b5c0056,
  0x64f6b800300800b6f2eaa08800642def4002801dae4006e0254c00054452dc8006601b1840022083bff90001088012306b94006c0807217003ad4800ec5af500022037b6c002c0811d65003734803408000b5164d0c801208a715b00001880060800ef91124f4803e3271c000b40e62a80126084d4d90000c481022403c8022e164cfc0348cccd9c0016080004308002090ebc5100de081500d000bac8080080092f067574800c3f69bc000a0481c8003c7094700038080095511f4e0800a032154003c0805d0b00074480120801b5900777080360805683000bc48012082b3e70001e080120800c7705d7bc802406588c0014080c8f9004fac809051292c013c080134920816480560805713000fc8803408050e3000c608098082f501000070805a08007730027048808080012500cc24804e08001510415b0806e0800f0d015584801603c438000224602c0012,
  0x2c2b000360801583001cec802a084f7ff0000308008021e20001008000712a63c080b408001c10ca728807408e4fad000010801205e51c000608010b102e4c08040040bc0000c080016f080063d00cb59015c080401b006f30800208026f5085f24802408009070215fc807607327801a602239400ca08001f702b21882a6080c64003e03515001380802ea50023e082d09cc8800024080016f0101088046080065b012c3c800c08001e715d5e4808408009718430fc80086857fc002a06299801001665480020d41d78001608007790400bc806002d1a4000e0396e000540a5d7d1000008803608008276c191c806a0800fa7014418802a08010913c43448018080153700135c801a607fc000be2e82f4006e745888000a08030df05049c807208c7ae10000308122507f5c000405da74019a1df03003c408013812618e8829a22bcfc00fc0db3e40032,
  0x80019108002330c5e75005c074af40396080b747000188810e2f0a2c006a07e4380008080013d145af880063c5d640048080b4c100a3848012059798010808008ef01ad98806c0800be10034d08052b345640014080774101225c830c949694002e0804229029bb0805408015971839a8802697f8ec0064080016704fe0c80180745ec001e0f3c48003601b1ec0018cddf640012080684d00061880020b079400160800a5701279880300800e27001de880086a47f8001808021c70c4cd880100800a7f389208801497ab30005a0800853002e0480162a17700026080071f619cfc81121a2da005cc03a64801ec08007450180b080580801525007a4080060803f670202448024080013d08002a1015505003e0800fd1065ab08076080065508505c800c05fa5400b418609c00840803701004ee480681b014c0006080018508001f3009321001e0810993000a4c80940800bdd0016a48006,
  0x8110e1000f84800e24ebf0003408002ef0069788012080010705169c800c080003dc0a4f480180a7c64005039c25c00040809a8b0079bc80380800199982064800a1b339000122a3cb400505d5fec005a08027b90012c880101027980038080064d005f6880220418740054117f8400481a466c00540301a4009c1ecf24008c03c5e401d408013f92b6874811e0737700032c211c400220802077048ca88006080141b14196c801809dc44003003c21c039c4f995c023a0914a0006c0339d8001a08002950055cc80460803e3300c7c8801e0acbd7b00000c805c0802b69012bec806c048284008e080a907001fe08002080161b0b9c84804e080009d458e40804608000fb0f14648002163f90001008434ff000210803e0800b153c5f1480120800b5703a3708046080ada50012b4801a1991b0002e041dfc002608009230870888046,
  0xa5f6c00b608006c51e9da880e408009f701de30802e0807d09011f7c806e08eac8003a92f904000c05b8cc00c2080138b03038880540801d710069e080e408013270c26c88022080334100237c8032689c900184080cef5001458801208017ff00e4fc8078080c49d00164480f20800905bc111080dc0802f410043c8826a08103db0001a481c4080167500a6c4813208003fb0076b880ac08001c9a579e08032d1caf4003417b29c00324836b0001c0779e8000c0824df30000608044212ac80082080016f9a84a48054085f1d7000084801a164a680094080006d0868b08038026060001e08006ad018e6c806003d874008e081a7d1001098803e940954002252bcd8003c503370000e0978bc04e00803ba501bf44804006d7940006a78de8008c18443000b8080121d016f2083560c5824002a0258a000340281280056119bc40100,
  0x80017f016c10802a08018df002f9c80100e286c000e08026650a3d60800a080006b15f12c8002340928001e0827bb30000748072114cb800040800371391260800667d154000246cdf000700802987006b10818e01c00c010206f470000c08162d100011880900ada88001e068bfc003c082624500019c80a80b8303900000480420801127001b5080400fa7100038511220005408007790916d8801008a9121000048807209f2ad500000c803008196ab0009248014084f9ff0000dc800409f1fe100000c803608001f707561880b64fc52c00160801eef02eda08044080c0f10001b880d6066e340276080017f036cc0827c080ca5b000258804a081f03d0000a4816602a948004e08141b900092481b04d694c00081a8894001608005ab0075f0801a080b57300031480060800c95002ff0807205a584007c0803f7d02d714800259a71000421f633c012c0803e770169048058,
  0x80155f0f83d0819a07f7e4018402baac001e080085f002058804e080022300ed54800208005a705dfe880280332e800a80800eb70022988038080091d1b9028800408025ab0025e080a4038a28003c0800c0b0485e080120800b47005384809a0800653005b0880ae080122b00192c802a4ffb78004419b2900022074e7400023c5cc800060820d470000dc8066080032900ef50801e038d64000a0804c010082e083f010a4000270080044502b1a0805a08005bf00273c803608007cd0036008228153e70004a080f227001b4c8006080745d004d3080780801ab1001360801254cd3c000a06af08005c0800a93c26c30807286b3cc00943e5c2c00264934c8004ec4e7540006080b713003670805408269bd0000e88018020f4800120800185144e5c800a0800cb392d060806c0e9328006e77b46c02fe083d47100051081800806e95000390800e080040900473c8012,
  0x8012af0106d8815a036c0c00660800abd0aec18804408005fb018a008052080c72d004c2c80a20c14280110723ed80004081d0750001b080063c8b140024080159700560480680f5af4031e034370012008020ed06cbb083b41e7208002808002650ef3e8801e0801ad7001dac80204497740190080a829003ffc8014083d0fd00049c80660785d8001c0800a3d00a9b0800808012b5001240801008049ab0175e0808a080664d008b8c800c0803463025cd4806209ca30001c08000e3080017516db69000e1c378c005e13c32000600800679002d60807e08008a5166f5c802a0a4670003c08082bd011598800c080012500f600801422a908002208054fd00042c8042871e9000620c4b740060027ba400c40800089080017f0830dd00062e9488000208053fb010f34803c08027d1005eac803a080333500151881880804dfb034d3881b4674f10016a04eb2400721542880184,
  0x81967500094880066882240054080587300498c807203c450002a51a914002c0800529962e8480a051d11c00260804429000fe88012080adcb003d0480341fbfb40020029044010012393c00962699400170c0c620002a09f598f0000148226080378d001a40809845d01001720210b400020805c4b02a6088004260220004a905644034008092f300426c804408005950393c48052080010d19dbe080120b4a2c002610a810001c08001990ee308808c02c360002a08002c51d1ba4801c3c561c001e084262f0002b8805a082438f0000cc8068080026b0362ec801e080abc5000538817202976c0080026c8c00f002590402880800a3d05299c80a2081ac47000280803a2e3dc4001e0741f0000c0c9978021208004d5030e4480cc75f1dc007e0800af3c6d4008070080035b023760802a08027c50009b4804208c91af0000788020,
  0x1bf7b0003c15f3d8005c0340c000ca08002690fe2bc80060801a2d003660801208099d700377480720802069000eb880e408058150069f080500802f110005508118100000b1e7800805408002c5005268803608004070047dc802c080446f000ac4800c08030230396dc803008009a904a8fc8052084075d0002b8821208006793cb3a482bc080e42300117c8194021c34020a01cde00048080009d08005b3036b31003415b4a800360805efd00285c80381254f4001c08002b30ce1fc803c080033b0800515004c5d009c04a2ec012ea3f6d80018367858002ea945d400849273240008a079cc003a0260d000320805b0f017b1c800a0828adb00013880500ade1a1000008805e67fe3c00242d135c004a0814e7b001e40820e08014bd0032ac82720800a6f001dc0829e0800cb300204c801a08000830244f0800a021da4000814cb6400c4080003b080007f296cad009e3947a8006c08002aba18ab08004,
  0x8008f514cd5480260800db701e430821c0eef1801a208070ed0003fc800e084b463000058801c01bf00001e080047f016e84800208019b503acc080823ec9c4004e08092b900e46080480801a87000f308012080a85f0005c481ca080032b1448a880523e618400120219300008080050b12640080160811f6300029480fc03b4b4004e0804a450362408054051be8006c29a3c0004e08073c1000d5c802c484334007c080cf9d00066c801e0804c73014ef8806608055ed01dfc48072080b54b00028880d2080134f007e0c803c0809d15008844802602ee8000580197d00086296204004208013d90dbec080b4023a2800487d55e800a07d4c48005a08009eb166f8c805c080100f0022548276ae1df00204080092b002dc880ae053d3401da100011513847880ea085176f0002a4804e08000a3138f08801cd06170003629c25c0008080014b08007c900b39d007808095b9000424800a,
  0xd0cf6404720589b000b408007d3024408800e30fbb400100216cc001abe130800580d2a68006250e18c003037ba2400040803775042c3c801208221e3000528809eca2f44001801afe400be08013ed001110800c0800fa300dde88038080007f01d8a88046080004f064adc800202499800600800f5b027938805208004ff014dfc800e080c02f004e08809a0802507000ef482c0080201b08b094807608000c5080038b019939417603865c009003052400f408053f3000ffc803cba22bc00740803209020bb48018387b5c00e4a294dc00b408108c7000d3480b2080178d000fc08014080016708004ff011bd9000a08001cd008dfc807e055db800540807e61000ae0802409de733000018800e08018130116e4801008008a50062948012081a597000678808a03af5c00447f3034007c08000e301dab48080081903d00242c82ec080696b003594805a9ad958004a0800c2f1ed1fc8034,
  0x8072d700a3f48004080037704fbe480de03d068019a0800ae53e8b0480ea01c13000e2080e61100012c804e0c1f50006008005bf0027908008080116f002de0825601c9bc022e080042d045348800e0a942c0058851934001e01ac70002c0802c170006f8800a01c6d4001ab7967000580810b79000cc080240800737009378801a070abc002208004cf8bad00800e4d1ca400d2cf95c000ba0fae0402520a1cf800660858abf0000dc811808000a708001370b816502a808d82ef0000648090080011b08002b30b2d25000aad4a98000808001b102f3388024344c500138083ab770000a08046080244307955480480801459007ac480380802c0905247480400a9ebd700000c800c6024cc000805e41400340804ac500a9a4803608001a3011d48802c0800829002d8080a00800fd9168fc080e408024af0327a8800808005d10028a8803413b00000bcd61ff800ac0801a23210390833e,
  0x8000c501faf480f21b71f801ae0800755016c8c801202cf8800362a423c0026250cc0021a89e284004812804c02a8080242900938c8042a58438004808012cd000f2880400d6188005a0802f7d0155ac80748c1194000460a0ec005a08031b1049440805608014d500143c8048458284007e3d0778009608001190135f480060805c0900385080d008011a10387f080c65c9f7c00543d938c0006080009d0381308030080c3d100033080420a1904003008004bd030e0480080e43a400160800ce5460dd080500801f8510ce5081f608010030043ec813e01ac28003203fb8c004c0800239206db481923a7118008408934002e40824c3b000158806608002ab1da8b4802208003a9542f58801a2278e4006021a214001e0494a8004e0edfdc002e63294001bc0800dff005d188014040760000c080011b0c80c88036,
  0x20cb400280809733008d9c805cb2cd4400a00800a97010014803605295000560815ef900022c800a0877d1100015080500806409000250801e081dc5f0011cc8010050b2c000e0800ae74bbc08804608554bd0000fc8018048834000e0806217000580801608002f901886480260648080076d6059c000e02810000780805117000310806402e3f8016807165800320801645002e1c8058080092f003bdc803e080438d00074880120822bef0004fc80060fd468006001fb280006080e92d00017c81260825a63000220807c081d33b000c78800c08001251bd410804acc9dac00248968f4006410de5c006e080089f006a9080540806869003178858608023090b4c84803e85dc20001e080028708320c80160b9178003c080004f080070905490100024865a4015a080031d00589880120806fbf00cedc80320800b89005440803614e66c003a08043a502a8a08080229d200142,
  0x854e7b00002c80280803853001c2c800608003730090488024080552b000e108048080043f09dc80801e0805c2f001164800201f340000a08017ff0127ec80120800bdd00cee8802008058c700c0e880b40800923002860800608002bd00733c801c02e77c002a17f8680012082d1c900078c8038080c4a50052248118c3c57c00d8080009d3d368c818e7932f8009cd9d20005ce37646400500800ad904ee44805480bc64002208085f90089b880060804e37028e3c801808043f900c27c800e080c12b002c80800c0232b800104a00880078080017b2bb858802a3d5e4c001434c42c003c0807969004454803a0800047080015d48c8d10086080bedb000e5c80a88d067c013202ee1000420801b590022e480120a961cb000008800a08007e114136c800c080f86300048c801e080093501abe08072032c0400aa0800e1d0029f88022080055712bdfc805a08004c10b3af08042080db1d004464858808001f308008bf008f6500bc,
  0x306eac0066642cc00042932364000e080044500e020801c0803feb059da8800e0e7ed4001c0813c15001cbc800c0865e9d0001bc811c0fc67400d20bbf60007e12f07c009608075890003588756080e48f00011c802803012c001404efa4001c01f644002a081836d00139880122288dc000c0926ee100000c805a1d08c8001212698400200804b650022dc803408001750b15f48030083c62900042c801a080a9430002388010029fe80006091574100003c807206b5680060080160703ed78801209c6fc000c0459fc000206d4c8002808000970201d8800c0801d9906d080804e0dc7dc002a08084650008d0803602bf140038081172f00482c804208031a9013010803604dbe40288084159f0001fc81060cbe68000808005fb004d9880240802327002a7080540809ce3000f88802a0c1f4c0130080184301a76c812207079001fe,
  0x2e914042e08006850a3f70805e080103900e6c480146927d400460800029080007f199261009c080025900c19880445d5420002a06b33c00540e6efc0060080098500292c803ca2ae2c00340364a4000242df40001e09a5b3700001c8036080071fd33118801e0803cd101405c805ebc1a20004e16c9d4005c072a3c000c082395900013c803c0853b1300016c800a09049cb000018802c08071870062f0804c080188500b808801a08000b502d62c803aad88900042080118d002ba4800e0ed9700294146908002805fef800146f9d30000a080a52b00069c800c08004270aa514804a0800883008990800624f3ec0018080602f000dcc805a08001070800277051ca1003004f3c00106042d5c0134080a535006a6c85282461dc008e4ab3e000381fdc900030080016fbc8e7080040800617195c18800808a493300002880340806fa300969080a802d3c0005a,
  0x8005b3004444806a0808b070003488026100001f620074802e080028150e89080120713c4006c08018ad00120c801801d88c00261b3aa80016080181300d1ac810e080079d07b1508008080023345ce8080160db68400f8a5fe3c012a080014b927b1080e402eb18005a0857e9b0000cc807a3c33e0001201a65400280c1f140042084438010a080abd300044c81020ca7f001cc08264a10001f880f201c37c00cc3ad5fc010c08002c53151ec802a01dc70006c080025700f4f881e008002390166f8802016788800181fa8e8002a26df7c00540800e750ca0cc801e2c3750006a0801e9500344480506a7cb4004e08006f1011d40808e0a3c8c00484879a4016e08003590699488060080fd6d0002e8800e14f4d4005276270800321d5aec0018080253d0589b480a059a78c001437388c004201ed480226,
  0x26324004e13ac1800d6198abc00420802273025e18800c080006108004ff04c8c100200803e2f003800801008000430385e0809e0a1c9c00163013f80012080103f00dcbc8054509b2c008c0803a51041d14826e0801e710152b881700812ff5000268816807a81802ce08005773e1b4c801e5dce100032086ca19000064801e01eb9000720809cbf0001dc80a608024d90925e0808c08101c9000d488040080050b02152880360800281023b8c803e0800925001ae080160800d7913e2ac801a252b80000a0806bdb0081e4803873d47400be3e35800008085ba3f00007080100800d0f0b6bb080540826a230003188042080da3f000bdc801a10e490005e0a016400f2081b817000550826e08013f9004a9481fa181b8003120804d0f009d0481020de808001218ffc40040c23d6c00066a2b88007808000b53a5d68801e04a4840048080644900059480e4990e94002c,
  0x8018c707727480ce08006d901aa408004080006d080020b0bf269001808000b505dac8800c0800cb500f69080a407fc58003c0801aad00391085400800d3d09b150805a080e1b500074c802e02cb2000120624fc00424d81580006091b0c0012056058002a08001330800151064d4d002409c41400900805b7900357c81c20330d80038082d985000758801e0800c9d123acc80520801609001098800c080058108802080622624e4016008033eb000c0c803608175d5001110800c0ff708000c14e680005c0814b4900059881080318e800a208015c103785c80580800977018384800e0802add004558803c0959b4b000010801e4b2bb40030080018508007e100d8a5001c092f4c06da081374d002048800c080015b080089b00d7b1001807e3e0000a080017b010164800c08000b30151bc8026080ab11006fc8800a34893c0050080d7a100398c800c10b47c007c44430c001a0800ac1001c708054080046900e9688012,
  0x3ea468002008048e50004288006203af400ae1909000010404d60009205785c004e3a9d60015c08002a1d33b2881f21c9f9c0082027180002a05ae4c005c0a4f14003a0800059c03000801808003a136e970803205c00c003c270be4005a0801f91029b40803c035dc8006a06aa04003059c904005a01bea0001a4ca404012a08025e1002c2880061c602c000e0800a630367708058244c80003008001330a812080c8053d5000101687b004140808e730004088524080016f52ac0080300801517012ee0800c09fa78002e0800c91004344800208004cd008ee8801e083c01d000454802808014b1001c1480442231d400040aa7840062080384701ba788096029bf4001c09fa740014094fac000408078250008c480140fe86400280801d7100078c80447fbc5c004c080926b000a5c8060,
  0x30394000c1c75cc0006802dc0001c0803b81036d9880420882349000084801a08000d3016030805807c7a0002a080490d001a0480142e4d5c007808001c1947b5481060803119000b2880fc0801c81004050860808013810053e080ae08c60c0016080067900271880080800e3b0135e8801e0800923a355bc80420827a55000538804808cddad000028801c0805383000300800e0807f4b00815c80820801a210065a0801a080013d2a52cc800408079f30002ac805069a234001c02bfd4001849425c000e0802777025b80800a0e394c00d80800a6300341480e403b52c003202d710000a28b60c0038081d65d00007c807c080e431000174808008003715a6824807633ff78015e2cc6ec0244080088300408c80480199ec005a081075d0032a0801408003cb02f9688048279ff8004c7179f000480800047080005305a3c1008c0800dff0070a8825c080658f012db0801e08999050000e48006,
  0x1d514004e080f1ed00063080140802e3700834880120d613c0016078228007a082b64013008099fb000f54821e08004b10033b886041ed7a0002a04902c000c08180a9000594800e11bd78003408001eb08002bd009e71002c05433800284195c8006826f2b8000c01b9e00072112dfc001e0806d3100040080280800209080024b049a110012686f040006318480002a0803e1100a1f4808c180000b1cb2cc801e080007f080017f2981c9006c080004908000592d5901002e08014a100a314800e0831d81000268803c074530001008c2ebd000030809e77a46c0448086636b0000fc8020080fc970012d48018080374501111c828e042698025c114f6000740990680010c45528003808017cb0156f8800a080065317aad480300800e170058a480062ddd58007448ad000018080c7390083508058080ef6300462080800c4ea000165f26ec00b4080021d080048101812d0014,
  0x80247f015a44805608000c5092c48806608005511a5d5c803407f4ac000e1dfe580268080049301f21880360800d3f330954802ac30528003608005770fb82c8078081c3ed0001d4804e0800823133470811a08001fd0fe274801e0801f9907f5c0808c0801c4b0445d880180823d95000c88800c08000a7036920800a080224b0c7344805003055c009608001d3157480802a0ffdb4005a9a1908013c080015d08004a3018001018085e90000c0080010fbcb68080141225880082080008b0b538c80140804e6700f73c80241c8dc40030083ecc008e07a5f800da080042d00877c834c863c94008c29485400420800641033580802a0cdfb4008a080089b01fef8802e06ba54009c03663c00aa19fcd0000a0914c4008a08013f30288d880740322a0001008005cf11580080367becf40044080153d025514806c0bc2b4004e02f4f8000a080101f04c59c809c,
  0x819a8007a08024c500e47c80600c531400523494d00038080300d038a2080a008024df00af20801e085b22b0001ec805a02b290007a08003f521562480ae080b6d70002e0805857f8100038080432502ed80800c0904e8001e01d9d4001219154800a60806f9b006bc48254080015b08b5ec80700b67b400561fb2180010039f78001808096a1000198808408000d308001371d4751003e33b974008e0800607807228803c08008bf01dee0805608003ad0066bc804608002e3013a88812c0800871d222b080680241c00054080147100f218800c03f700003c08eca7d00002880485b76180046020e4401ce4ca010001a084c74006c01a8b400b408002e3062c8480d6100001144103084bc080033718d9c8805423d630001e0808a4100072c800e0802467016a38801208068e10004c4800c062914000c081ba070015348010080094307bf84804a3e101000be,
  0x800257034c4080880811b150002d080260804f91003ff4800438385c004208e918500004880ec043f0000120801cc9005e64800a02cb6800301f42080044bff32000481ca7500054047a880040080364d042228800208024af05bd9c806608138800b404d93000fa08004fd00699c80387d20ac00545ee0dc00060801a4d000e48814a080e171000f7c80460800dc700d6c88180091455d00001882540a80d00010080138b0153f082e401b638002e0dcb54000c0800959045b4c801a0808ec700098080782e7c3000520941c4001e0804e350004b0800e082ff6500005c803608018b3033778800686b9cc004008152050004a4802a1e994800c28e7ec400400800cf74c2564803e0810e2b0016a8805e019ee400c80801a0501d8548460045474009c0800fa100279c80302ef1ac003e08137e700273880b4080026508a5c0801c08003730270188090,
  0x760d002fa080310300418c80a20800de702abf880a00800d2125372880843c07500042080017f0f2ea480029c2618000a08004e106d854802a08e020009c0800dbd01588881e2024ac4001c0804643006c0c8032163438005e080107904848c80560945200052080042501161c80800802fdd077b3c800c0802a2501639c80349add9c005408017ff0285548018050814001e495d9800060800fbb13278c801403ab2c000408099cd001e6c8012080007f0ba2e8804e0800e75164ab4806e08007c30044908016430b0c00bc082545f0000f48004481dac003e0a253a100000881540808ebd00060081340b56d80124212fd0009004f4d0046208006fd1160ac80780801cf3088af4804a02685800540802231000bc0802a080c6b900986c801c080269f0006b480a20800c410298b0800c4090c8003808075bb007768803c0842259000310807e12d594000608dfb230000288054,
  0x7b40c0012135ce00058182d9001280ca060002808065f30041108024080006d020d78801e08000c1080011510ab450014080357d065a048012080490d035f80800a080259301398c800e5786b000608fcb700010100005907437080380800943186a00823e080128f0013bc82ac080052f01b44480140803e1d0014a4800a0804c99000db08024080151f033b88808a149ea403c008870530000cc805004447c002a0a87600018081972f0001f080a608002a508002e7026515007e08066d100b658800e086c04700009480120c450800840804087021c2080404d5320000c0b90280008031228002aa966cc001639fa68001488d450004e41b0f4006c131eb4016871ea1400060eb84001c808551a70001908094080026b0ae46880420801bbf00180c803c080013d7356fc80902d044400240803a030019a4802c0802f6f03584c800c0800515003e44804e0c768801a4,
  0x8029e303690480060c899800100ade98008a747c2400320d9420005a06529400420b18b81000008801e2d62cc008222ef180194a705000016133cbc0006080a76b000bb88018058e4800d808002333992e882ca0805ae500054c8050080006105a87484c209abd0000608f48950000448018087e75d00002c800a828360003008006b9280c80803e08003471dd05c80420800b99020180802208005d1059afc803e0df6400040218ac0001e0859987000054805608000e508b3288024080012508002ef018a11000a0801c2b018ccc80180802a01000b64803c021bf4004a08cb9cf0000408016080007fd342bc80020acdb00084a96828001008260a10009d8806608037df003d8c80da080153d1ef7a886d8029008000a080b5e70007a480060774d80018060af80012194a9c0032080849500032081727177bc001208027b9014748800e08018b90334cc803c,
  0x8085cd0004ec80180800eef01cddc80080cd3f40024692e4c000c080130700184c801eaec9c8002a0802a8b02a70c8052080085305a240801882fe3000241d1138000e080068303ed44802a08001a500d3188052084a26f00033c80fc080005926f664837a22683800185d70e8005212cbf4008a45ba60003241ac74007c088134027c7f269c01ec0800ae5001a7c8014274afc0036080007f07ea60802408003d1008188806646b0dc000a0499680006067164008c080033501e3dc80d2447490000a136944000208001751059c88004449f10002c080672700e7c8800408027370a6bf080083a7d2000c6080febd00412c804602f388013208051c10307a480fe0800cb965e8f881c6089370d0000e480f0031284019a59838800c06bbe68009a080031d08004cd009a8d0038488bfc0144020e84007c08006bb0651548050,
  0xe8a58000808018d703c5388052080e2c1001734800253b390004e49dc0c001803e0d400a885bd4c00240715cc009c028a6c0028080326300060c8042080037102fee0802608008e90019ac8034a7441400a20a9878016a21eefc005a03ee60022c08009f7005d4881e8080b041001d68827c083dce7000040803a0933e1700000c803208826b70000688024097fa0001801e25000160210cc00060801d7d002b9880cc080026b08002a102a96100540831043000048800c08010fd02bb60804e95c0c400180a0a1c00260809e2300552882567642a4003808009710130dc8028080214f0017c480680800985002e1c82c8080076d0060cc801206a2d800240805c050012308008031400000c0414e800300801f49009fb880be08000c702906481a0142b7c002e09e6d0001e0806a870040448018024c9c017c036154018a0800c95085fc881f2,
  0x2f6e54001e080092f00dcc080300819f150000a08094080128f07e318814003a0d806d208002d73beec4801e0800e2f2dd5f8800a080064117a9b4800e08004c1039ec8808408029830c36e0803c08003fd005de8800408002f90201608008080582d0254f0805204cbfc014a210198001e0801cf9001aac800608001b7030b10805a08039ef0012fc802002d8540012039b98000c080051b8d36208028080fe75000150801a8bbf44002a112448000c0859f0001c21a368001e1b47ac00a208013d9006eb88030080011b6efa7880682225a80022414d2c000609cac800ba52ee6400840270e4025e02160003a80807db7003db0819808000b5031c8081200adac000022c34340024a867e40006b6fd98003a0800071080007f1db4f5003e0802051007da88036086a5b50000a480340800191080026b01a25d002608001bb0084b8806608000a3388f9c803a080062b013e188048,
  0x802065033618809602c544003c16064400fc0800335004efc813e08014bd01a3d0836c4290180062080013d0b65ac801602f0b8000e03fb440084080690b00db74802a08008830073d0800616d2ac00100d6b2400120803a4b0502e0804208000b501a64c80d4080ef9f0051f4801e352e380018ccc03800300a9108011808000356ca7e884cad557a4000aa62990000e080015b01b344805808002a10191f48048080415900eb2c8050084d01d00037c8060a3d90c00480649240054025e5c003008030010009dc800c0801ddb016edc80281cf0bc0006083cb110005288084080067f0dd340801e08033470552b480bc6cf0d400ac0bfea400a23c4770011408002392fa46880300808f9f0001c8800603c17400120803d19000b88800c080028d00bfa0801a08004e108006f100341d00122d70b80040096fe49000018806203c7e4005a083e2a3000190802a,
  0x8030b9001048806408149590002408128080044f0047908192082239f0012a480c40803c650247a4803608666e50000a88014083177500035080460801a2f0048cc804e08005ab139278809e0801445001f94800c055a8c002806b2740018d5a83c0012022b30004405ea38003a20988c000e061cb8000c890ae000600802c2f00316080180733f0006a08021fb002c4c803008004c101fb0c821822afb4040c080025101c14c819208088ed0058b080080808f5900dac0801e08002b302d71c80645a3bc4000c0a976e300000c801e08000c5046068804e080029300fbf480140800c2f188a4480721372400036545fbc00be0805d3d0033a8803e080023b07c7a4808a0868b090000588018080127308a7d8802e30666c0038080963b0029b4803c0800a7502078c80400806e450023c480742e88540036197680001022656002400806c7d003de0800e27a90400120803ad50030e0804c,
  0xe1528002044b0780024080021d017ad08216086c9c0028080180700a83c803034128c022a0800755014ec0800608003cb02c4d4801e098838f000028800c40e0e0003a080014b960d5c80980c3d8d30000048082080883d0020b88038081e60b0001e8807c080ce51005310801e0c5c7c003008012d12f664c806665a9480080080235105115880fa082ab6f0003fc83d8283dc4000808024430a53ec800a0866859000120807e0a9d04002c3e377400840203fc004608019c716c93880bc080062f00e3c0806608043bd02cd2c802e08439550000788018080002f075d68808a727fec003008ac9d30000b4802c080051500a5c48042080089f076ef880540802719021970809c0801da5043fa8806c3e7860001004f8c000b0d15ba000406d55a0021203a5c4019e0801aa701058081baaae77c0050080000d33a054802a122a68002a058d8c000408003013502bc801a,
  0x802d3b0061c0800a048dbc001a080011508001c902b4a9000406ae30005408010f1423cd8801402f920002e02fba4001420c944000a53e578001e08003a900e55c800e08010fd002d10802238eddc00441872d400be2958d801080818f3b0002b8839e01ac8401cc0812bad0007448008bbb974008e0800a990d3e788084080076d007bf0804e3ebb2400120801edd00297080148231780018035d88000c08006fd00cd60803a08003592a5a0c80f61ac040001408019fd0028a8818c08001151f2b00801e02827c000608004631d675880d2080071f00556480b86066e4004e45a6680024080b5af002f40802008008dd002080807808031db009f10812a0805cbd01481480780811ff900015c8018080076117d594803e2feb20001c0acc6803620cace8500000482a4080468103e7cc807423eaec000a080025f140be0800e080115f007444809a08175e10003f0800c,
  0x80076100a06880021987b4002201ab2000240fc0a800620807faf000754800a8886c000e0083982100058085983150f000c6305814008c2283c4001e557a50004808010e70063a080040800a610051488020080856f01056880c00d78a8006a080c2cf00015c80421341c000261a2ef4006a3163e000560805cc3016444803c08059990009348004083304005008001eb20670480160d3338008c08004ff00c8f08016081741d0001448024082d79f0002ac8104169184002e08004fd015528800608015bb00c3b4807a020d9801680259a8059207e984003c08066eb0059f4800208006c5003f9880280817c5d00016880020800ddb03c7cc806a0801aff01236080020e65b400120818653000178807c03d50002064c16d40016080026508006f1007e4900023665840042039bc0003c080013d00fa7880d008002f908004810188890032080524300550c8042,
  0x29460000c0801933199f388102080293f00153c800e1b9a7800be08115f1003f54800607fb6000180800de706b1f080600a8e700128087ff7500002082f20891ab700005480140802b330008148028080040700dbcc801a080485b0030d0812008005bf046610838208165f7001eb480a22a49f800980b026e7000008804e08000fb080031d076e15004c08007130094bc802a08024a1040470801e0282e400540807415006684802408013f9015d748014072b8c000a08001cd04a358804a080008b03746c807e08049e501646880be0f2814009808088d30070ac8028080e1c1002ed4800208073df0088d8806a080002f08000c71391c5000c0804fff00213c804e08009a901d5b08002033044000c0802629000a34802208006c5005e50809c080451100a81880ae0802c2f00dcec8126d604d00062080152b00b824811273a658008632a0d4000a26ae88001809a0f390000188060284dd8001808019810019988020080815f0026188040,
  0x3404cc004808310c700028482b00a8a5c00de095a00002a080c665000c24800e080085d0393b0800c080a7ed0016a880460804ed1027204815e08478e500037080cc290168033a080008b0b04b480120815ed1000600802405527800080b18ca3000008801e081694006c085dc8f000064805a0800dc900c760804008023bf005b20804a06d2d400047df4fc00067f1e680056080529d0013ac80641e88ec005a71b170001206b13c004e5d9b70000808003e50065c081080800eb9010070803c08011f502b618811408011a5002f90854a1318740192a8e2c800120803f0b0023f48014084384900007c806a08046df0021188024081c343000150808cd542f80022033a5c00383ae23c003602ca2800060802b3f03bb9480308dd70c00780800ceb302d448010080463d005dcc8048080139d1c5bc480500dcdd4001e0392b00030102d700028,
  0x128fa0003297d5cc00960801639100ed0806408014cb054468801a08016e1001abc800a08000b30800137086ac1005a071c94002412a9ec001403f484002e0281400050b97b200052032cf40074ac4fec00ba641e600040085fb3f000060801e080c46f005f7c800608024c5003108806c095b8000020bfc12b0000048076087cf0012008003050953d0811a11a5640074478d8404da15f68000525ab79c0026038bd0000a08001756cc56480a4021f1c0076080013d0113e88038027f0800ac08001af01338080dabd043c00782e8c74000a0801273001998800c0800b89004a10800e080931900db94802e080040f012318801247370c006e080603700a9b88006080016f1607bc809a0800d55054e28806608002bd0143348012258af8003e0d8e8c00781bca9c001e2da96000224427dc003056e50c0008,
  0x8004b11ed168800a0800c7705cdcc80120858b85000030800839026000d0517680001e080033b05f484803e69e0d8000408001c94d8a4080382a341000300904f0001608012232943fc8068080019900cf8c8030022b5c009c081c73300158c808e1629c001200800107038100811c02dc280060080309503c598804805b1f800d090fd98055a0821c0b00065c810e01a198001e097c9c00720800371006d48800c08f5219000010801e080279b00232c805e080008b0abe58801807093800140825033000580800a082aa570004148048764664000602229000620c6db40016080170f0f88e0801eb9e614008c0602fc002a605b88005804a628002a0800a8b0023948044080010f36a72c805a087c069000028812a0816c0f00101480487ad564003208001370b4eb080840800d03002278828c08001cd6f5d90820c08497590000b8831209af84003a,
  0x39704002a0829ad70000888054080fc59000a70802e5c66040096080430f004968804a383e24005e2823a800da0807853005924810208008514005e08108204a7001ba0cecc4001e81ae60006008009d9062ca080300800b8d06840080180c0330036e0450c4002a134e6000e8138810005a09146d900002480540f0edc0002034c10002808005512bb42080500843c99000280804614fa3c000e08095ad0002c880606abe68001c0802d4302e56080540802e9700103880263231ec002a080098908d5a880480380d80126041144007e08002f903fdc0857659d8cc0010159594006e080017b199fa880701777f80048080026b8f2b78800c08087b30003f0807e0800107010eb480369d3f98003005e6f800240800d3d076ec0802a08001fd030624803608002571e1c80803c082f6800060800bf5219864803208000ad014d988018,
  0x2468c0000408085fd005bf880c00801c270b75e8803c02db4000080809749003f50801e0807ba900056c80167def3800081002b800060806bff00395c803c4cd60c00c609752801b0025348006a080a535009114806c02a1a405060801acf03b690809434bc48006c0850cbf0002d080720801d4b003cfc80a4039fd4001e080141b00cae8800a083c4df0002348006080092f0e6ad880440e2480001608001611fe8c4800e3e3a58000608023ef04b664806008003df095894806c0209b4009a4c1520002a08008adac034480261ada40001608dd575000054824ea082f80088080045d0d9e188414ca2cc000420800a67002b5c80020460d800600801b91047c08802a09201d50000148004080863f0003b48008075c3400120806e45005bb88040d320d8006008000ad7656d880140800371058480802803417001984a37000002086deb30001f48048,
  0x5000002a9d27ec0dc080015d00aa2880200800a1f0028d8856408029a7001c40812c0801607008ab8808411596000cc0792280024080077302f20080369709040016044fe80072375a440024080003b160134803608001b100d71080380505a000360809c97001fe4803608ca9910000388004109f80000631fb9c002a080ada50001e0801217bddc0042080674501e138807408000950aa7d0808e14c4fc00123ea5d0000c080036d13b31880c608008c30288fc808408085b7000aec803001fc5c002601bfc8001008000a306d008808a081930f0019ec80d2da4660015c0800f67099d6882940800eb9001a40808a0803fad001f5c801e0802195000930804a0ae6c4003008001991568b48030080010d08003f1033b85032e0801733003b408044025d78001c66978000020800047b5039c801e08101a5003ac0804602664c0032080217305e330805808000a7048ea080420215dc006e,
  0x800443bcb91880ba0800c2f00164c839408002cf01091481740809a6100027c8060080cb71003c548050bfdee400100285fc000e0807cf70006888048080064d06c4a880160ac1ab500000c8056153fe0003618dedc0012080e0d50045b080540804847001288802e0f66e4008a080242901846880ec0802da90288e0801c080285b00880880201dec48002408002937e69e080223ace840176081dd2300095080367829d4001e355e38002e0804d6b000aa4819a022b880024080023b267bf085921da98400a2080e42b0074e881980614b8008a08004ff049374801e1728180020026db8000496e940000e1621c4000c0802c9301c2dc804e07c6d0005208022090008ac80aa084c2c70000c8802208025f9002d24804208000612652f0806c10627800740807b7100a33080060803a6d0387d4805a02b390004e0804bf1013b4c80be7e2bf8003c083019f0000608110,
  0xdf8b0004e028514006408032290014dc83e6080d4930002608450080074b003800801c080856300034880180800d8526afa8801253bcbc0030d8999c000c048e94000c08abcd3000024803208000c717b580801c08150350003788024080c707000600806e08001eb02c324800c0803e8104197480ea02cbe80072080078b01891c80c4080016100c714806208000fb696ed880a2103afc01d43fb05c018c080747b0083bc81da0800eb70021b080826abdbc000c0809041000f9c803c08001d3080031d00dcbd0018aea8cc001a0800095db1048801045571800447ae430002808005090422a0805a035064000202375802d02b41e8004608051f700102c801208005a7006618801801f788000c074430001208001df007efc804206d068021c043ef000d808009f7001c80811c061a18003c0a6dbfb00001080061ef854005a06f2300040028a100014,
  0x9c12600054098d50b0000188036094604b00000c8002080057703a0e88022080009708000f13023950032041ea000103dab80000c080035b023b38802408006a10af02080060801021001884805603ac78003c0800025080018d0d5611005e08015bb000b34801802cb5c063238bbe000d003000000260800ffb05c74c801c080010f01cc5c801a03a92800060808dad003034805a0d3798003407a6a0003c0800a490022f88012080dd170001a4802a082a8b700015080966d46ac00ba172350006808000a3080033d047e41004e5cb28c016c080058f01ec848026028600001608bda2d00006c804208013af002df0802c0800cb500d05880d0080067930ad888080198778002808000250658388044025e8000642d3cd800200804b7700633880be0800bdd00f924800c3df47c0182080159700c5e080282ca7b0001a08004a31093dc802e080103f143700805c06fe68001c0593d00020,
  0x800191078f00816211345400d8023f64036010b504003201e7b80060048d28001e1427240054160a7400360802e03038cf8800a0803995012aec801a090fd0002408007e120cc1880dc0800a7b7921b080cc0813241000eb880180873bbb000048800ec6eaf40028080085f0072e4801a20a388002426dca0009c034e6800780800a57009628806ca6c120000408002bd06f138803e2ee52c0082080004f045ac8801e08120370021b4806008002f500cc24804839a8cc036208004e100d37883de5d382c016e02f39000460800f6b0010bc80140819e310002cc801c08002b32a177c8006082474b0003a8800c0cc7e000a8526f50001e44b31400840826f810000b4800e0800be1a3f210808a1480f4003c780aac00a008016e10026c48032316400000a08018b3000b1c8042081802b000468801e0804e1700a7ac805408002693e4dd48012,
  0x3b89400040d70c40026108ae80024080686b011fe08022080a3f10011c4802608096a70005508004080097701e8888054082e32d000060807a7980740012241c780024c72dc000d00800a9312fd2080c6080188f00189c80ea6bf4c000085039f00016086544004e0800133032f58809e080305900c47c81e4af6bcc01ac083d1f900029c82ec0c923400980d1e6c006c1f0004009447c97c013a061f10000c080015b080017f0fb5d9002e0542f40002483b48000c0800223080026901b201001e0800653004c84803a08003d10198f08008038a40003a08000f103d41c80a4080494500ff04802e0800fd3001848807202ff4c002431fdc40066080cc1d002df0802c18ccf800280ddda800544c5c6000420800233011c1c80e401f8fc0038c06a3c00c4081bfa70000fc8014020e9c003c15d7ec0112080cd150018a881ec,
  0x801efd0fe8f480060803c1700138880780699380036591d9400a6080010f08007cd00e6a1002c0669c80042080158f0134fc802208001254762808038080007f080010d3eef9100de091c185000044809c08a9f4003c08673330000d4801e080009d1d0e588036080aa3900124c808408002cf0800377013445003a0801e2f012a8081e2022dfc001e0859eeb000080814a12f52c0376080016f5af000803e994acc001608020b1003f78802c29e700001e0802a1d00127c801808009ad06fc94800a08563b10001808030080004f41da2080320318440022bd0bb80092080017f070094809a8a52e001200800ce30b71e0800c08326470000488018083ae8b00010880140800f0b00691080b808047b100150080140800503743548802e080f1d5000c548002088c48002258e984006c0501fc005607fcf00060493c30001c080066501fde8804209dc8f900000c82ea08024a10010a0841e02aa8c000c02556c00c8,
  0x8fba8003c0a645b3000010801c80f2c800aa7e566c00781afaf4005a0808ba9000640801c080bfa1001908802c080055700fdf0803c15d138001202eff4000a2d3480000e256784003a049f500048080041b3c1e6080500801ebb00164080040801bd70164588002187e64000a080326b043620802c796ec80028bbd8c80012080121d01014c802001ad8c005e0aa44800240800869053310803c37ba38000601b1d400080801039035a7c802e08006230235e0802c080098902e468800408000b310a940801e0814ecf0004d48024080102b03f9548018085986d0000cc8026169f40004008058d5000cc0800608058b5000294805c70c7e400060808d004b49967c8009c0804bb300111080b4ab616803cc08025b1022830801814946000060800971004ac4804a0800ac1058b80804c080017b00a578800c0804eaf004d70802608013690011e48018,
  0x8009e300622880183d5fa8002a7e95dc0008080169f14813c8010080e93b003e4c8158086ba3d00020c8202080365307f980801a086cec0018611c2c001208013eb07a82880cc080c293001060812a08038a701ec2481b008001cf0a6614809e206870011e080028701c73481880927d400042f87dc0068083be8d00016480160800427990a20801808007270ba510804a048584019c0801093003f848014080052723acbc802a080ba650009b880240809017002a208046084d1e9000084803c0dfb5400aebe0b00009e0da50c00901725f405be0651e8001008004fd0edbe881e208001a539534480160800b6f074118801208016e501cadc801a0a9340000408016d909b868809826ece8004e75e2e4003a08104bf001608801212fb1c004808019ed03d5cc80361affe8003c0801b83001e60802408000a304a718803c668820000c080079d855ca8802608006a100a5dc802a,
  0x8001c900d5f080c2080098f00290c820808005570964d4802a080071300d15880540800029080061107a101001411670800660802975008e94805a0802821000a7880d2080023901cbc4803a0801a2f0032408122c556e4003407e0cc002008000e50642748006080063d030578801808142b5000ec880960eeeec012a0804ded00421881d034c228011e100003b51e76c8048080158307cf5c809208040f9001fa88006035d4c003a0671e801465345ec0010084dd590001ec80a8080082708295c80380800167303f74807810ec34000c08156bf0013c4824608b3e8004c0801bc500d710802a06f93c001e080069d1be5e0806ecb113c00120800305124f6080061cc06c0040080075117081480060800a9701a2c883020800af11f04448078080716900533c829e096916300001880060ab6e40018080c5c30004448140083c49900063480040ad874002a08002ef00e880806e038fa4002a08000e91a10508034,
  0x56daf8003604dde4000608011fb000c60806e807efc001c0800257102f2480626b9108003008005cb015ae880a008037f101c3c8801a0800aed0212cc815c07f63c000c2be5240004080045d0534848060080134504395c810408029a700192482761b6668031e0bd07c002817b8240096081a9a7001b9080126cb0c4004e363ab000b6080035f10769c80280be884001213a6d0007e0885e130000548054080064d00a3bc803808416b900013480540806073002eb4801808000df080012520bab5007002e5fc000808013df001c4c819208eb02b000070805e0bec74001e85c0f8001e8f9d6c008c080170f001bac81d20826de9000060801a080280d0008d4807008008230a03ec83ea30aa8800120805aa1006d4480140723ac000c090200500005c800a076c80001a3ac12c0094b2f07400326dc3c000b81c0e90002a0800ce500ba848036,
  0x8000951acb7480367559e80090080023b14848880240800167185ee080500807fc90005808028cf0630000e098d740052c3249000a4080454900069880e40800e1760e0e080940d1e98012c0216600036079e0c02a62739a80020508328003c08001eb254d50807c01bdf801380800f4f01aa18806e1c055c001808091bb0062a4803a080118d01ab688008087c999000028808a0804a390004fc800a08001a3008c7080485d0fc000f2040abc003407c974001a02e7c00142080429d00e55c831208049450033488002080900d009d1c800c51a97c0010465b4c0018094be40056096e80000a023694001a1f8ed80024080147501b2b080f408014e731ff688008080060d035078801e0383e4002404f85c0036081b37f000538804c0801f9900495082825b539c01e80800bdd0033bc80ac0804e79000a14801e0808ff90002588018,
  0x80049d03f6608096a8708c0072959f1003bc0223580016088c49b0000548042207d98004a080038f315224800a08012370857408006080399b0046a480c20800b9b92cdb0806c08010bb116228809a080955d011514804a11e430002e0805d3d00108c805a080028700a080801875687000507f4290006a0800abd01241480ea0801b7f001878819a2114ec011801d25c00ea047df00006294e34001403d544002415c074003c08009490088fc80129527c800ca0800b5713a6f480560800c91059e48817a035dc402f25d75600074036b18002e4e8364008c04703c001808049e50008bc802a3bbdc0001c080139f00a6c88096080006102721c800c085792f0000b480020308c0001c080156b055938800208045ef01405c803a02de100090080082322d79081762d804400780d085c01300801afb0008f481040800e4b416d94801c,
  0x8000c108006110213fd001a18000430b077084ce0802e6f01b3dc8130081db0700009c8096080e1f7005d188044080004f307d80801008002bd027ea080ce4502ec01300802225104de4806e025dd80040388548005a629c34006c083f45700012c803208008dd26d0b880049a2e70008608007b500569c80400801e0b007d7c80140abefc002a0801597004238802210128c00ea080058188035080120803541002db48002080103d02862880aca33c500050395c900046b9f6c401583b7f74027c080181309328c81120832b670000a880020800f0d00957480e8081f3c00260800aab06b9188046080083347124c80500800d8d06a9dc80160800047042000808c2e976800ba08076730002848022b4789000ec02d8c801aa0e1c7400640551c40116081fdad0008b0816804a6c0003008048e5029ea08028075f30005008075d1001a908016082abbf00024c800c173b140006,
  0x800581008ed4802a0802a73000e8880020801d7503a72c808427386c0042ccc0b8019e08004b1080059f006095003a0810321003d9880f2080267b04151c807e0814e1b000de88012a4c71c0006243368001008000610726788018556308001e08015c100a86c801a0800097b40de880dcc233a0009604e96c002a08002dd0188a080840800a31002e3882f608007c90074ec83cc088629d00002c809a05f220001803753000080801e0100082080220800da30091ec8074080102128c4cc8046080a855005e38803c11a3f0003c2cd918002c40e6e0000a3c82bc0060080793f00a80c801e080017f016170802a080010762f52c8014071fb4000a0231c000205ca680005e08008f511a894800e0869275000038802e082f51300006c80f608000f1011460803c0886c1b0000488038324da80058098a18006604356c001416871c008e080075508a858800c059220001e,
  0x46545c003c0806e89000bc4804201cb4800321a2924000a0807705013e008006080035f03357c805096a49c005a08000ad094de0800a0802fc301cd0480900816c0300075c801a080062baa77d8802806ad88000c08000c131755080320c03d8100000480b2048fa8000c182490000208006a300700c808887cc9c005a081a6d7000168800c0802a830014708002cf406c005a0f8b18021008003fd0101d88100080c2d500046880cc080058f1c1fa080380915100016080ca5500210c80140802b33001ff480cc752b9c007e08072a30005c8812c08033a30070d080c60822cc900029c8270080205f009124801208184270000a0800a01af7c000c080548f002784804896132c000642d6c8003008004d503bc8880840800097060450805a032e7400bc038b54000408002f982d484810a5e90a800281cf968042e0801df500245c80882d3fb400120800647002a788006,
  0x80dc9f0010ac817a02f738002208000e901b48c80ba1ac340006c0801c4b03a7b881fa0819a2700079c808a08007db008e608058162c90001e08025130006cc802062fa8c002e089fbd50000188014036cb000641340880018080264b0931f882720c5355f000004809c0f505c003c080f4db000f4480901a7b8c002208001bb00a5c080fc29a4f800c2afcba4015440c3d4001802084400660800cf717e6e082d84ab8d0003a08003e50189fc800e0800443026960802e65f1e400146336d4008208bf63b00007880180801421000b58805618511400369cca300022088789f00009c803e036bf0009408009eb00301880061009a400240802a55006c848260450544023a0807507001ba0814a3b91d401320856e630001e8825208255eb000b9c80cc08250870004e4806a08022bd025c98803e081a7050002448004081b99b0005c4807e0814980012,
  0x1afd5000e2080648d0004bc803008001d307a4e4808c869cec003008001b71b60d480c065ad9400d8081568b000314805208007f733c48081d0213b20013611f60400960e28a8003c080009d191370801a995fd40004d78044008c0333bc001c84ffcc00f2116c60005e560cdc00b4080302900e7fc806e92fde0009c0f80c80064081b6a10013e08060080fbb70027608048440c10021222a0bc00122d7eb8004e0c2dc4b00000480640802e3f028bfc800c0a7ea4001e082d4ff000690809004965001dc0800481008188837c080008b7755c080141ce218004e21d5f4007608195170012f08038080399b0008e08040080348100d9e080680805c47000790800a0f072c024e05512000763ffcb4000e2d51980004080023b13e3308054656358000c0800c5b046ad0804a080022300833c80e2c172c80206,
  0x175b8000120800e09023dac8064080629b0186b48036793c08001eca18ec000e08011810e4f10803408000df08001011c3429018e0805917004904806a08002a1009a98800e0824679000194806408069df01cbb4807a616ca0011808769002f0098bb9700001080d8080049d2123e08052088a39d00003c80660800f4f081090800208032f300113c813608000c5696c0080500823600060b6b8e000580432300066080009703b04c80180c7134001e0757980036080398300060c801a0800ae50036e8806408001010196b08062250aa4005848cb64028e22c8c00012080fb4d00036c80080bf4dc000c0f0dcc0028084481f00006c8002086e7a90000208078085dddf0001d0803608032350060348106086538006808007736d1248802887b2f801522943f401a273d07000e07d88b0008a080a71500072480820808c9f000cd880126449ac003c08000b51348a48026,
  0x8064f10180e4801a0804681023f30815c0807bfd0036b8803c08218ab0001c0804608052810012b4801e01f008006c080074f00636080083ca010001883372000487e409000760697a4002a0803bc30021f08018080a4b9000420805a080055100dcbc8092080101f031318809a080910300360c802429d9b403083b700400540809b630003a48418081e887000a5c803222a3c0001c08006f1034f08803015bdd8001e08000650800071036f55000c6b943c004408008a500e4448096087213d000020804c3e971800240804b43006540802c080266f0017c8803a08014b701173c804408005cf26fc148124b7aa7c02f035f014000a249990000e080044904f49c803605a0e800660407fc0088080002f04bfb480263e0c00012c08002e708003fd008f69005e08019b101221c82360806be1000880801608118bb00288c810208459e90001b0800e08002f501710480422a8ab0000a093744000e,
  0x80002f080032b0752790070080041b11dac880140800161080028100d1b1007c080223100a6f88008081e36d0007e88024080127d000c20806613937c002a0809161000880800a1c9f74003831b6ac00a60300f0015802de000048080007f080019906e0f1001209babc0016080095f007da08048080220301ca1080f04a76f000a202e2e4003c01d78403fc08ea4c04920962667000018806008001850d76b8802636b47c003c0263ec001e04b818008201c98c0024089a3c000e4ac8f000066e950c004011841c0014080444b0010948034080526d002ae4800c080083f379a04804e18b820005a0fb3c4008001b5a400606fe8f4001c01b0fc00021b2cf0001c02b8780032080da050068e4801217cd7000180f404000420805e8b0065a48078737e0404440845b7500007c82d608055b1000d8880ba08052c300a6c48040,
  0x26949c004208001390ad4a880020800edb03074c8010063edc003208000653ae2308004139d58008a797d540072080029508003c700741100180801505018de0801adbea74000a048ac8000e0b49f400182ef91c003ad68eb8004e080147107d754802a5937d80054631bc003307c2ea0004e08009350028a48038150454006a254400053c080044fa89f08803008d2380060080016f03f3f8803a0bb4ac001201d970003e04bbb40042449410001e61454c00040861b4f0000848002080281f000db8800602d9ec008e0e0ee000060800977c956ac800e375a8800b4035230004e08023350b336c8052080521b000510802008030d100a4f080e208001a5b496b4828808023a7005274800c729714003608001f7466e18846e08148d50003cc81a00800c91005404800467cbb4001a0800d0f39d4208012067e8c0042,
  0x8001eb0d3c88804808000530a04d8800c066d300060083890000a02291400e00a796c000a0805c4b00e89880620561bc006c08001c908003a901001d000608015c100dd208024080e681001388803a0806ef90002f48372080003d43fbc0800c0d5ca8005c080451300f970804e080b21300016c800a0800e1d0075c0805a080060d0a364480560af060009a08013f93c00e4821e23cc5002562ffdcc012059d8dc00540802eb7004674801e1bafe0000e080018d080020b018035003408244f100111c80084124fc000a020f28000e405b24003c34856c002a080023b025c70801c146e380042144c3c001a019c60001808007b5700d908064080130d004ea8800e36de4c009c0808e6900b69c804c0801fd3019d9482307823840582080ea2f0000f8811403c7d00046080010d01584c80080801feb000cdc801e08007cf01cec880cc0855927000040802e05a54c0024,
  0x25bf4c00540802c230061f480fa08000df30e55080f808018850a99c08030080063d682ba080be04532400f00809185008ab480720793e0026cb5cc4801ba080e6d500147c80060800293007a588032079dec003a0b65b000200803d3f0019f08030ce98d00066080013d0a783c81ea08001fd04a3d0818e01bcbc00e880dc0c001208023c902ef208110080a459003700801e081263b000154800c08001d3066d9480700d0ecc006c30f6e4003e07d37800e2080624100362480540806fbf007dac80441f0f0c001e0813dcf00050880100801aad002838801a0517dc003a08001f343cf808080080026902a58080a0080006b0300c0854608001b7080044f01494d01f80802e39002334804e01e3780014088eca9000100801608037c900bc64801e04b9a8000808095cf000418801214afdc0030035abc00360223180012080d7b3001964800c0811abb00110c8028080000d08003fd50d48d001a,
  0x8028d9001dc080ca04dea4003c0809c6500029480121614f00006081a9ab0001148090ad5d9402160e04a8020008061e100087881d26fb544018e05a3b800782a2a28002a080d9eb003f34801c3e048400540800fd901040480740806f85016c5480180800b23018afc805808005030ef6dc801408408830001cc8012123ac0001608001010785dc802a13fd400006a2e9f4002a080007f01de208014081490f001658800408be04f000030800e080501d00cbec804c080f79d00032480780802c8709f564842208001331267a880300803d9100354880dc0800d6901e4b08048112860005a08001a500defc8020080167500476c8058080a0fd000234827e080003d08001011e8981007c0803457006dc8802c1448f00022107d6c000809a574002205848800b4770e5000c208023d50063a48028084b791000174800c46fc44000e01cbc800180800d2b0014488028080060d07f9f8806e,
  0x9bcd3800880800a1f0d0608805c1775f001a8083e80028a0800f5901e2cc804208022390621388078081f5d90011f880161fba8c0024a6578c003824feec001e03d828037e119c6c014a0e2d1800a220437400a01c398c006208002e363af0080400439800006081014b001d7c803c08016b50055ec800208028df00b9c880700d2d6800440802f4d036970803408004a9013e1880140805a17002600801608354a7000174801a0801d231944208022cf1af4008608008db2f149081e4082d7730003188048080021d013cf881644bc350007808022670008c080fa08078e5002ea4800c081c5bf00045c802408012c1006e1c802a080413300223881da080351700132c846408006bb0366348018085e94500005c800c082934d000d04800415914400020b100800360800959167bf4804e0843181000340804e0802eeb0029a480d60355080026289c94000c91a49400ea,
  0x804955001f40800c080017b0158f8800c096bd43000010801e08043cf000524807e0800cb50cc998801c074a6001b208009fd22f1748028080006718c00c80e4080742d0099fc80aa08006df080074500343100400800b0303411081ac4176c801f20802ed300094c80b20822933000570801407950800280800089031818805a743fdc0038080135d001934816887d4fc008207644000380800ce502887080160800b7b026004802004493c00ae080832100d418804044b398006c080675b00e5b0808a08200ef000a44807e2f0d600378080021d00c27081640802363000e9880060800cc70046f4806a86d64800200801d350096b880300800347146518809a080c307000324800854b344001c21375c01a47c769401c20ebaa0002608001071f2154800608084f70073e8802808000ad1ed12880181573380020618e38007057aba80002082763500082c80420802e0300a1e080540803f7d0027288030,
  0x803b89000cd8816416058000360808bd900019c800408015b501c86c80360841d5300006080440800647009f3880828fb07400fe080a7bf00051882b007c4b801e2080005303706c828822c3f4008208032990019e0800c0f0be80008080366d006fe8802a1b35ec0058080013902dcb480442f9824003a1f6cf8000c0367e000300800407006240800c0810e8b00052880a89c5ad8001e08c09cd00008480720800acf447798801a028664002408002bd034484803a97c3f80002084aa4f00005c809401eb1c002608010a53c09b080ee0af164008c0d847c00fa080a83700259880e0747b68029a080010f08003e503d755001008029030006e4804208004eb02b890804a080035f0342a480300265e403400800ce300ea3c8056444cb00018080011b1bed80800404879800389f713800580801dd706520882580b05f800a8080033d00976880180800b1b05e8d88074,
  0x28ad0002408eed8005408123dd000300802a08009e313c7348002080059301913880ac96bf10002c080151100452880b862dd98002a080c31300024c845c08002ab036eac833608ea1b5000030802a09e1fd500000c80320801b83002798801218f2fc00300803bd10029cc801608111fb001a58805a03a61400bc045d9400120e0e7800520804c79001af4803204a510004808019b10016c080120815f53001b948070080161b000b94805a333bb80020c38078001e080029565b69c801c0804f4900345c805cb446f4001208005d102c1e88034cccd5000800800ef90042d081000814b49000d5080ec0c95f801c046c90800480803029012d08803602802c017cab524c01ce187d380040a4db88009e03b46401b00843c0900013c80c601d1800030c96ee0009a0800c9d053c0480120802c590199c88006080fdf300456c8054088b1db0000248066,
  0x377c4001a08003b306b99080660802b4f09b7d4803a2771d0004e08000b3080028308031d000c08128cf00111c803228070800300a2cf800a001ed3800cc4037a0007e0801229004af4804808004bd5526fc81e208069970003d082104678f00124080f475001ed8810a024b740004021d5c003220aa7800700815d1b000108800e080205f055124800c0800b3f077c548012080008b080015b07c39100d8080161500c2808076089d8c100009c803e4a4058005e1771bc00fc0801b3b005d84808a08003010126f0801a01d15c004e10000e90d6e80814808000673a8450831808005d500b4c0808a0801f97034b8481260a5a2000b42ec93801282d9da800480493880078a87a1800120802ba90007e4801c085b63d0000e48020080993d00d08480360804df90011608054142df800d808015410048b880c6081611d0005fc8024080326f010d8c8060059b84001e08b2a470000888004,
  0x769e0000603a4940054217f7400b00800b9b00445c801804034c001825d83c002e0800685053a3080782f442000260815c19000bec8058033dec026002e864032e25eb28009e42e35c0064080059f0134ac800e081d13100099880066feec4008e02e20000380803ec3000df0804c14cfe8002c06286000226c94bc008a02e338001808001c10142c88012cc11dc0038080204d0c2794806634f738001240b37c007208002510995b0802808003b949de20804e081403300030c80ae08002a12aa30880ce18a54c02ca6c5be800040624f000022ac31c0012b636d8005a74f7dc0088080034711e17c801a0803aa902bd9081420800f53005f94836808001071a80dc81266633d0002e08009ad003a2c81b20196d0000c080560f0002f8805e4139dc0012092a487000018800808030a90016a88022,
  0x2b3ec0042080021d08003c7020d0100360801b2300ecdc8006081ae8d0008e8800c2c5b90000c9af458008008008cb007298807e080050b29ab148034080902300297c8062208570000632ded4001e06879800940803b7100054080428cf07c0308055f54007801bcdc045c0800b8d36a574812a363ff000140800773601cb8800408023630711008008080051b0a7350800a0800737009ccc80c80457cc008a0805f090009b8801e0271f40070020184000c0802b4b001bcc802a0800757008130803c07c6f800444ed7300046080015d02c07c800208002417a8ea08112061d940284460c7c006a610ce0001820313000560274e400360a4288003408056f30006f080063b4d2c000c08040430015fc80c802e3540030abbef40040080048b00408c8044a70894034608031db00b478803e03e6a400120726280004,
  0x74d1140014080648d00256c804e081f7c90008c8809c080005904424080060801d8700175c805a080139d01db0080040808e69001ea8804208001b103f4bc837a11008001a298e164005a080564d00cf18805008014e3000f08800c080009519c0d080180867e5b0000e0818c08000c15ec5688108078158003623e0fc007e0320300186082e25b00041c80041b1f2c000c080032b07e6e480180800a39001f4480127d3490007e42acbc000e64587800103e7a68007401b4d000240e6938002a03f0c40064080332f001134800c09a9bc0036c513780068080b50d0062c8801c080011b04c6808026080059f1c484c82d008745a3000034807c0825ea30004d4804e08004ff088e00803c0800269080033700d189003c082ca250004b081ac080001f07a7c883542b4030005808004cf0035a0801843cb900048080d1950002a080260800aa9001804805a4ec520001208004c15f83cc807c,
  0x2b1fd0001808016e5001920801e0800aed02a6e480380800c250b6d04800c03b8e4003a08329530000a882b4080002b080004f31a60102e20801ce1013a8c800c080006d65354c80360d1cc8005422a7500022080c221002304804808032ed0036b480301827540012122c5800f02ddcc8003e048bcc00580806df7000b7c801e08001bb174210804408004492af3e880280800b8900abd8803e08044590007948046080020b4d5170803e69776c01180363fc00f608031030545b8800c8822a0000c34e1c800262d1b94006608010394ca0308010080011b05df90804a081e1f10002248078136cf400820484c8018201e784016c080059f0117cc80a2080955f004c0881c8080396b0009d8825a071ef4006408006bb00354c80380639640010090ae3900002480860b4f40000408017950060a8801208000e3087b7c801401fb940052080010d00dd8880b00a2d8330000088016,
  0x800c2502e7e880a819b378002014bf180040081c8a70005b880541e67b0000e08062ff009d24803c0805bf3013ae4800a1e2ec80020042758009a080017504368c80480f0e4c002c0800fb3154f2480880a9164002c046a2400be06b688005418e1c00158081c7350009d08064100a580006088a4b500006c803e0802b6d07fe4081200800035080016116370101f65dbc7c001865c9c4007e03b08800a80800abd092b9880860809e47002894801c08068ff0004ec8026156d8800220436bc000c0800ad901ab8c802608152000ca0cb67c0032199ef8042408026f5007c20800e0269cc004c88c8b4018e197e7000c41d7e880018032148003e082f1cb0000ac801201b118004e2e5004002809b2bc002a048a9800fc08002d701a340811c01d558003408188a7001c208086976f540022,
  0xd8d060001e2b1e340094080059909f9cc8048080010108004d5015fcd003c03861c03140be0fc002ac0e798003c08001a3d8e78080220801a230010d4801a085ad8b000028801e13f04c001c080d74d006abc807803798c000e0801a2d08f28881fe08000c702a794849808002e700679c80460803841031ad0800c08023ef0c352880a8080003508001670d5109001e08014b12c2bb4802a08389ef0001688014080005326f1108004099f9a9000018800e64840c0010092a30700002480082d50d40030189f5c000a095178002008154fd0001788034080006b08000c1171cc1017a03bf1c001e2cc730002a080bbed00746480f608001af080037303381101220d012400a2023ff8000c080074f0397f0808208b87fb0000248038080064702c09c80702983ec001e0800029080023b1bcde10024090981d00004880481608780302ccfc7c02320b8020000c0806863000498801e085fbc00380eb21c000a,
  0x7c746c000e02f84000ac0c0df8000e080860f0002fc806a0804ce100055880a80520380012086a61b0001a480200800b99236ccc8076081384300052881f8080026901012883ba145b3c001a0fb5c000760a2edc0048080009701bd7480260802a8b05d028805a0d557400d20ac5a0004c08020b100c2b88048029a1800960803b230007bc8032080061100e76880540800eb91cf3c0804e08007f7002b1c803a08000972b7370800e127bac00180802afb00443c813c01d91c00a81c743c00147bb0fc00f60800e5701fc18811e05c91c024003ec4c01700857e4002e0807e9d00135081f208005d5affe84809811809400f405a78c000608001910772c88056766e5c001c235914001a08001cd0120b080101b2970006e02dc1c003a0819e31000300800e0a3bf4000c08004b13e5f6480120800251048b1880ca081012f004374801a,
  0x1882dc00101452e4002637067800040c4d70002a080074f00c69c80c8080121d02c5548054171eb400480804be300970480d64cd65800cc080644f00657081e20804253000b2c814408084770006ec82ee91001800ee04c62c01161d79a00022081146100399c80440534f401ae08007b504f0c8801208005f30335f4800e1008680076209a2400202aceb4007e15d330000a0801073039abc80180800dc72804f4800e0800b3f004270802e1d4c6c0006bd1c08002c080002b0bf990800a09bd7b100000c802408029c3022ca4803e6a6168005a080c75700034480a25f8820052e06631401ea12aa70015e031f2400e408003770226fc80460bbce0002a08024a100369c8012032bc800060a7c14f00000c805008797b300002c80243b9d7c001608434dd0002e880320653cc00640840d29000054803e3929600022,
  0x60f2bc001c0f924c0006080ea890009f0805c040948003c080c065003f20800a0ed3b40030aa1f6c006e0e40d0004008011c300147080020218e4003a08003f1014cb880125ce02c002a0827ccd000060804e08025d9029ff480840de1bc0062088d40d0000c8804e0c3f94001087527400921b2a88000c080023900a400815a0897f0f000054800c08017950dc01480680800283046bc4804e2ecc18002e14ac24004208007cf007ba8800e026ac4000408131e30007a482e2a8570004a408123d90002e8808c0594a00024080032b05c4f8800a08000b508002650243cd00441a6bc40016a62c3000120802e330634a48002080d355000248809a0805c87004d64802c08004450c6e0c80e24c05d800de08002c505c97c80260805245003970802ab21e84002a0802063023db8801e08002e31c6b948010080254f048d2c8018080eb6f0014c4801408057a1000ff48048,
  0x802f4d0512a08042086a9ab0000fc803c08006f100a8cc81200802479019d7c8012074400009e0805efd00237480a6585018019e0863f610001bc800e0801229021b20808e06c774001a08003df00e0b080520336cc008c081ec31000224810c080048b72207c804403f574019c0800a6100b7fc81046e709400cc6e5804022e02d1c0007e0800119033fac800c08072c700fd3480ee3666f0001414373800040800af31b186080300801d750648c080360800ce50094a4800e032b58004858bf38014208008218901548012cb5200000e6c8b4c004c08004490f2bd4800c080a28900144c802a08004d50209a0800803bef00060080009d0ae07080ac08009071dcfb880c23f475c0010080154327dfbc802a08005bf005340803e04ef8c00223948000114028a58002c0824ec90000808010cd0260002c3292a8043e08001b704dbb483f002ff0c000c,
  0x80357b0177e4802423aa1401ec05c334002602af580016080338302b5e480a2473208000e9f13b400420893c35000068804675af1400560800025080037309d6c1008411642800d808020ef1157a88010080033b008e98800608021c708b4ac80b628cf90001e0237ec003402d0240054587de4001a08001fd1a6fb0803c080bd17004fb88028092f35f00001880aa08004630b72e480dc21e0ac01b2081082f0017688162373a8c029a03bfc0006008683f9000100801008000e901b8a0801e08001a3058e6c803c0800e095313e4800e0442700022147ce400549d53840050077374028208000c103a1808030105260002e0806673001c8c800c08017272201dc802a05b90800020c87a4000a080088300cb4080ae0803d7b0201e4803203cb80000a31452c00540325d400780802f4b00599480740304c40028089511700009c801e,
  0x144e30001ec074e4003a2be060008008005770068608064024888002a16a6dc006e46eb4800e4080c72d001360826e872154000622c96800547a5f50002a08005290a62e48114080abdd001f2c8096084886b000168806c08b37c5000090840a70e51400283f875400242928fc000636c498003815b2d8000a479514006208108b3000350801e05527c005a146da0006008fce000d0080108714ce8080260805c0b0004c4809008003cb029c748382080cc91002a90801e07eabc00447e3394000c080496d0003a4803a0800edb00a8c08014080044f209f18802a08031450009dc8012298ba0004603af5c001433ee4c009a08025190010088042089bd401f408003a104813483d6080007f080016f034aa1007e1fc1f40020019f6400301577bc00060976d8002808003f500de78801e75747c003c,
  0xa6bec001e23f018000a0802e5700fc548002080004f080023b02f59100ba0806d5d000c1c800a01d08800200b72380006058fe4004c0800871379f2c8044082d72d00059c800c08001e701e274801208003fd65de00813e08010792fdba482940811f39000b54832a1fb4b8012c88c7f000660dd95c001010a46c0006c0a458002420823000081c15a000162b08cc00541c6e2400302c8074002a1fea380024849bd00002080775d0003f4810e080275f000d30813c0800133aab458803e34fabc000c08001a30aa14c806a08021c1004770806001dcd000120992c4008a080c2a70025f880bc08013df0224e080225afdbc001e080208916056080f60a221c900000c8176021718022e08001f70405c4816005ca0c00241bf9e4003e080229103f9088034080024b03af80802a080112d000ffc8030084e0ef00023480389ebe8c0006,
  0xf4948003614effc009c20b00c0028087880500012c800208043e7025250802808000a71aa2a0802a07c47c001204e76800023c49c4003a13497000840686e80030322ae80062080549d001cac809008074fb00059c8006111368003c0800e710555a08004080f70f000798801809029fb000018802c080b9930004f0804235c804000a08019b50172f880240800f0b008e50805608022730007948094080332b0012b48036081ffe1000090800208035d500d52c800467cfec0018080556f000444803808001c9080022d01111d00820801a7d04b6008032080401b0006bc80640802fcf000594801e0854f950000d883489dd8f8058e01eec400c00801d21001e2480062119e0002a08211c10000b480082dc50c000c080b9e700062c806c08009f75c18fc80600800a6184af24803caf2e6c001002ca9c005c01e98c001608f8b0000e050374000a08006530134a0800e,
  0x80051502ada8803c08007bb11b790808208016d90025d4801e22c890006e089d7c006c084b4450001348058080028d00cbac8026093700008206360c007e0801df5007500809c080001d08005f307b049002a0800a9900423c801208000e908001075c4631002a080244107c104800836075400842dde040048080dd6900328483be34cbd806480abe28000849bab8000614b2bc00185c92b40006086329b000110804c552fa8000208093e500c01480063bc908001008176b30002e8801208007cf04b5f48008049bc4001e6597f80054092811900001080181bee60004802d910008a0800c91002a5c800a060cd80006095b39500000c802c08006cd0077a480789deb84000608009a33def68801c026970002408001af06ac388068180ce8043606bcc4007808037f3006414844602a6b000ee080139f002de4800209bb3e30000108022cd617c0002,
  0x800fa700250880180801c810056588036080042500c7d4807e01a9400056080007108000d3048e2d002808001370484a480d4082bf15000074819805dd540034bd429c001219a0a0004811aab00006084c6c7000174800c16ddfc003c5c23440014082ee2b0001048004d8b22c00c802a4b400ee06f70801b0023ef8020c07c96000be326eec004808012fd000ec480180278c4005408000252dd3148096bb2bd00038090e9cb000020808a01d1ac002a0805197018238801e080048101661c802408000fb080015b017355007608057c50004f8810e080023b8a05c4800e0469f000300858661000050803408009f5053d4880de09408b700000c802602e4c0004e083b25500060480b81308cc031a1a3e00001e08069c501e5848028126e64003c070b9c02841f9db4018608011830018b8803c0804325002bd0802a5d9734001016cc2c004a,
  0x8005ad0d546c804e08000fb14bed080421434d400541bf574006a041d30007e081b487000294805a19596000c0083e2c7000060845e0813bc100026c83340808b13000924802008006fd002aec801608001b70bd7508018080006d5941208014ce3318003c131300005e085d2bd00006c80a8765264000e033f38003a453cfc0050042a9c008e080175d009c788006080340100a9748036083669d00009080860e00440024080f769000b8c80180801273001e4c80520800e2f0281b8803c21db300078084f9e70001e0805c08006f7006cf8801008c5d290000188074028a60043231279404980a89c400580dd8a4001e0b68200060080035f011460803e042cd40004035b8c00144c0124001e08001df00b2b8802820c2c800900689880060048a38001a0797fc00480801a8902bf9c80520842f6b000060801a2b979c000a,
  0xb69a7000600801e6d019af08016490a6400085a940c001c01a79c00380801aab0e269c8042080017500f5c88078083c73d0000c880640800329ae3990800826fa80005e06ddf40114082ac40284080e7f100025c80340311f400240732e40008082204001e08003591c5e988028080089b0375d8802a37a6f4006e083ffdd000208808e097a35300000c80f808000ad05a334824c0246a400de08001a30691b881dacae83c00400812a51000684800602137800c808afeb9000038809a0800b8907ef6c800c4307c40020310564002808005e702d77480120800277bb09688026080259d01ae9c80a0ad421c023a0808f690009788054471540008c4aaae8002a08151bd00124c80b808001670800233042f0d01a001c94c013e0afd8f300000880244b2ba0001008001d354a8c080422288640048084179d0001d4806e7d3870000a1e1ecc0008,
  0x94fb7f00001480040fa7c4008608447a70002688042080136711221480104f56b4000805740c0004b8fc7400380b9d06700000480162120a00030031800001e08005cb055374803608e8b67000018800808022f700b5b880520a74e400127a3280003086d72000fc1e44e8000c080e747000510803c087cce10000a8801e0800397020004801a3c2528014e0800be900498c80aa08010fd0017d88268080d085001c3880720809c2300b5d4804208000fb020700808c0888f8006a0bc97c00b0144cf4009608020290022d8806408019990102c0800e08094e70029fc82a408023dd00666c80980597d400ee080076d006270801401df3800280800dbd0054d8801809a9680050153668002e0803857000b7c803e081579900139080460802da1002fac8032a81340005209e694001a1469c8008e0800c910068648038080121f004cfc80fa1202b803bc,
  0x801567002e3080240806d0d000a2885760800805029fd4801808004811887a4803a0802fe7006c48801208008db010f8c800609c0843000018803004cb1800440804faf000460800a0800aed5b32cc8008072c74001608001150807f0805a06be2c00180804207008244801e034590000e1bc5d40028878a3c000c53f82c00300db534001a69159800a6080023b018eac805a080f30b002328800c0a3c800096080003d0768e4806e528f88003c0806f6500080082d608001cd0b086481324394b00538080010114a7808032080018d01750c804808005650299548010080874700035480180800b5753658c800801c80400520809d3d001cf8802674defc000c050f8400300ce20c001608199af0004088008705b98000a1c6d1c004401e46c0034222aa4001e080008308001b701c099001272c21c0024080010f08002090146ad009e0801a1700292082562e755c0014,
  0x1138bc0060972ffc00e4080489b001dac80540844c0900008480980800f4708b924800a08044ad025ba880600805fe30036d88078080a3ff00025880c6083ac9d00048c800e09f020003408072a3015e88801a08000c508001af026ee5000a08026cb0e5fb0802008006b901a3908010080002f05f8508048038f400050080085d4290a08018025f10001008133390000f080445803d800840f76c002700807aed007fa0816c0800fd905c74882544784e001200896a5d000020816008005bf02c76080ec0992c800040802acd005b80804e080038b0ff0cc80aa0801ec1002b908030080015b052210800c08018fd15a168801c9b7120000c083b0d50005e88002c62aec002408026150009ec808208106c7000348800c080046905fd6080a8081c9000122825c4002a0800fd1000e88800e360b24002e0800b8906f72080b4080010d01669881a4080151712efd080149ce2a8004e080265300089c8036b3fd400318,
  0x80010d08004a3017e710004080011b0202c88096269b8c010a05bb6800541d144001320c68e400babadf88000a03735c001e080019908001cf068269000c08002a104b300800601b2ac0020082f9d50000648052039db0008063c130001608ba34006008018df040f1480486bc31c01b20f991001fc0815265000f48800c95ce20006c080042d009558801a01c60c00246295b4006008008a502e8748034035bd40066102e280024082b81f0000f080cc08000ad080018d2c6779001808025ab08a2e880d25a81e4043a0c9d1000340801505076d28802608004090433dc801608000837280708044020fa8006c710b300028080d0c1000120801408002f50178a88004095b005000030803e080d4a500335c81e04a13ec01daadda00020a048b5c005e08005279668d080180801d09002700801e080143b01257c80a23dc980005a4f815c0090,
  0x2e298054a080bc230073bc80c8bbed3c004e08002ef04b0e880e80439c80006080057701278c802a0b3aa80026093dc1d0000148016d808d0001408008e90784e88042035f8c008e0805afb0039a8800208471c00340226d4006e100000d080003593b441001808002e71537d08040080006102c9d082d804b0a0006403cbb8010e080438b02b76480bc2f28f4008e0800d3f00aed8820c1340f000ba08000f1655504817a08003a133d6e880883815b8003008001fd024c18802601ea3c004e4ef2b000be6f52a4000608013ed04c78880680800373009cc8802e080127301f1dc80260802f0b007f1080102f3970001808000fb0b4fc0801e051b34007835b65c001201b5d0027e082570f000ac480061eb258004008017e10220f8804205073c0006080c803002c88802a080004708006fd04d3f500a20805aa901c8c080509e6360040e036e44002a,
  0x80013301c7508016a17984002a1b5cd0003c0800061080020b0364f900240801933036c9080c808013453b75e0801e08078d300849482460803865008158800c08010f11c3d80805e08151450000cc80a2080003d080006d065b8100a808027d10009308002080dc6f00125c80340973f3300000c8104055274005a04e988042c080206300451082aa0803cdf00e1cc801e080010708001670ddfa10030080011b0209408036083cbad000204800e0831e4f0004488024080490d003350801e02a94c000a08006a10b03a080384acbd0005802bf800068c3ef50006a08001c90c018c802a0800853002aa880486e2368001e04af04000c08dfd2d0000248054039ad4009c08075eb0002dc801401d6fc002e08083cb00ec408018080835700141080140806fe300083881689c6e78002ed366d4000c373be400420800f95001f20809c0800a81001c68805616619c00f40736bc00860890180046a546bc0002,
  0x4028400267b93280028080dc27000f788050022ee80004120600002c080595d007e8880880808ac100682880c602bbb401684ff17c003808047cb01b5d4802e081e0a9000210815e9170b401cc08004ff003a8c825e4255e000e6041f3c000408000292007fc8056080a3e5000320802a0803037000d1c801e02027000d01b70b001860c0594004454e5240006080d169003df080062bb0c40058080ec51000bdc80782736cc0014cdfffc00180bc3bc00060526000010080730d003360800878cd900042817c2400180800fa7001dcc80a6080011b2de250801a0801b4700de04825c080610f00027c82de0813c250022a88214080004f07d100805408db21b000018817465f13000de0800757044f94801a3cf680000695894c0042086739300005080340804577004fc88092080220f000c7c805a0801d8702d97080060805f09013c4c80ba,
  0x80003b0800061570175003025f25400123b89e0005a08021f1024edc80480b817c00080800059029c5c8064b8fca400720800293058ce080e40807039000378814a0807a1b0012b484c2080013702aa80806e1a58ec00360809cc10027e880e4080109d0051d0804c080b8210001388074080f93b00043081c20801615000c74804e0802f7d060dd0806008052db008b30800c184778001c0800b6f4386c0802a1a133c002c080486d000634803608029d50cea08802e116a240036080055700432080060499d400240ce61c000c29bbe4000c5b461c018c31617c005008011c500bedc819c049d340674081437b00203c80400804ce102b6a480189feff400140802f27002074800c08186e5000914801ecd1938000401b8d0004a0801139002534802e028860001e080276d00069c800e125348003c0808777000dd0804c9e28d8016aa46b04002a021b900046,
  0x64cf400480805ea501ed34804605505000480800cc70a2cc0802a192a2c003606bb80001a1437bc0226080c659001b00836c2ce908001e026dcc029602bf4000c6065a2c0012d63eb0000a08024c5001b9c800e025e2000ac08002230fc4c880140806e150021a08018080762d0009d080100865657000150803603756c00c23899e00010081c11d000900802408023dd00148880380805abb0010b88046080648500c15c8012080083f0062b8800243bf34004e080003508003ad07f67900420800bfb0428e4807c0801b550090b4800e3d4b60004c0801e0701e1388138081e29f00115880e444bcb002ea080016f013bac814a3c2a28027a0806a9100e4cc81580802af100442c80300801a2f044a5c800a05b5900044029f080082080378d00a314804a01bf1000300a6e50005a0800b3f00b91480340699e4002008015cd03bcfc802402d7940004,
  0x9d6f38005008001c9080030501be79000a080a22300294c802c01ed6c020827adc4038a080017b080039704e91902c003c9b8004c080260f0119a0800e08001a3023a4c805808019c71203548018054fcc0012712e00008c03ede8002a0802abb008c2c800408001370ab18c8014ad9c0c0006d12438001e2d1594003c080394d005164807e05c918003a02601c00540596c400140803229024d3c80660801505363fe88004092df0004208008e101b96c800822195c003c02b12c001c49aafc004425f7840358434454002608018070beb3881d408003d701a360830a08f964011c2e51ac001008eaac000208036370004108034080582700088880140266200006526edc000608013d500c06880c602447c00882d66cc007e1287900008184060003a75af4400127bf558000c080094303b7908062,
  0x80030511b91c805a083ed9d000370800a0803263001fa4800c0fc8f400740953fad00001c800c0800de700e7f4803a080062302c0d0800e0de4c400b20800815c7a0108020046e70001e0800b930072a4800a08007c3007320802a080039701032c805606aea000366c70840004085c885000144803c0807af90092c4801a080321d0012808018080103f02c7d0800a060da4000608041f9000cf080429b060400120620b8000c080032b01f950803c08001f3b3d378801e080159b0878ac803cadc85c032408050b7008154840208009c70019c8827008002dd006858809608016f900156c8050081b7c10006ec80063a1740002a080077908fb84802a31989800368011fc00241cbfdc001e0801e2f081d2880360802ce30041cc800a0844c330001f88020081154f001f1880340805a5b000a80803c10b9780008105ec800163038f4004409d554f0000148052081b6a3000c60804808040b10005108054,
  0x80894d0005988034080052914439080e0087ff370000b080340800dd3003a9880c201e83c0012080089f1bac00803008009d91a0c20804608015c5084c24806c08014cb05dc9c801e0806fd7000600803e098f4df000014850838e2cc002a08070570178e0801213d85c004808000f11abcec80200800cb520c9bc8016b59e0000360803c1f00072c80140800c9d03b8ac804808006fda4dea480461e9e70000e3a511c008a08033250086e080783f66b0004e08076030021d4812c080864100067c8288080d745000d648034080021d070314803c087bcef00003c80d2080518f000438804a0803659003ac4804604453800601b38e80018080067f5d0168808a08018c10033248074080036d24d0e4807c118e54004252b0600002087f84d0000648004084400f00015c802c804b8c0042282e48005408010f301753080dc0197b802541fab9000280b62e004fa080080f0639748132080682d005e488042,
  0x8073c90009dc805e080266f0463b08024a3b2e80066609f3c005c084d4f7000044808a0801ef7011ad0847e08021b50071ac804e08deb6f0000488048080006d20e068800c08159b30018908002088611d00001c80220811aef0001388032080722500158c803408000bf03fa5c8012080015d00c04880d2b046b40002080332f0005f08028a58ca0002c02f67800ba08071400b20807c8b00d41081820800a130047fc8024b74594000a5d21900012080a05700060c803e0d3bd0003a6c66e40090041f34006623c8b0006e1396dc004e04b0380010118818000c100005307986080c6026fc40002594c50046e0e54a4023808004a30203ac8024225654001a08d6f67000058801c077a30001a08006cd002dd480460801da71187708036813d74005c5abce400280800c3100ba3c80187da27c003c0802e33003f3c80e6242eb80018,
  0x96e87b00000c801407e7f401cc08004b1080062b003b35010a01e05000040800a31007428800608000ef0da0ac804408412f700007c80160800751002508800e03e5f40004282ec400c8080015102ea248016ac825800c00800a610083288030080002926b5d880723367a401820424a003181a7010001203d2ac0004081c5d10000fc80680801bd704a474802402435c003608022870dd20084380800d87481010802e07c824001e080089f0023b88036080026901de44800e08a94bd0000d080640801b6b0a87088066080099b001a4c8032082c699000098801e081288900025c80760800125080016f021a51000240150c000408007b5009e94802a08043eb0004b0800c37bf48003c0800779145b6080240d7dd8004a0801565001e1c812c0fc98c003a08003df06bc8880360802ddf000aec8012050c28003c080ceb70009908042082498500024c807e081e3cd000150812c106b78001a08390a9000104815c,
  0x8730f3000054801406ff14003608011450016a080060805e490003448040516b64028208018770e5dd0805c082ed9b000098800a8257ec005a080009508000b3059311009e0800067080021d02aea50054080051500322c802e081843f0002d0801210035c001420b52c002408001eb076c04803a205638020a0801115006f6c800e37c9e800a2084f00f00035c80a229227000461b7be40332055fa00016097bccd00000c800208008c36d6fd08004068c8800745d7600012a0800d8701164c80480805419003edc801a080035b4943c8801601b084003e0801ad7005ec0805e0800f0710983c81880806f3d01976c801c0817eb500078c800c080130d002364800e601bf800302e70c8000c08929110000b08196b6a51c00b609c3075000008825e1a8b4c01bc6de1cc01ae0816df3000108802408011d702d06080246b48b800140802ce9002950801c0faff80008080132d0cd0288022,
  0x9505c8000c032370002a02f91c0030092ddf300003c8008080f7ff00043480400861240026080247f02c74080160800d13002e7480120800095375870804808005b32caea081320800ec300cc6c819208018f5019ed8803e08005fb066ebc803ac60c780032021c14008e041fe800141900c0004c91c42802a808092bf007a7881120800a496128dc825819031400aa080543b001ff0806c080dded0012e880041d5230007403ecd800220806d730048b4802601c7080066b5e34c00060804445000a00800c0804c550003b880c6080092b30ae1c80826ccd980050080909b005258803c044d4000580716d000200809c35000230803008070750052908004083d5170002288056085cc3b00010c801008018e50145d48012080016703f4c880440800bdd14d250805808002591425c0825e501a740176504fc802b20801e0100216480c4098d20d00000c8006080002b1b84608036,
  0x2df00004a0e97a4010c080060d0128c480260800ec31a772883d60802c5700816c80020809a7f0001a880464cb6540024080018d10a4b4804408006b90136948006080031301e3b08114080055700f3e88064080219708e80084680819d870000908002067da4004e080033b0107f0802209c70db00000c80f008006d90125048026080060d6040a0801c0800a3d00289880142306c000100800517003360803602d27c001a080076d004d008012bd8e1c003a080d259000168800c080069d017550800208020fb002264807e104c30008a08019310e3324805a080035f009758803c087a8bb000070802a01b3dc00220a69680014097896700001081da4717cc02ca2720a80396080007f08001f3093f95002870cd1c016a039308004c84b6a0000608031ff002ff480060804253004c688044087b6c1000080802e33a80c00a4a466ec0046081fccd000270808697a0d4001208000bf06f4a0801c,
  0x803f790004a8808a3b0fec00040800a9f01e54c8072601bd8008c0924f33000010817e08395d7000294804a080341300092081020802717003394801608000e5080024b01317101821359ac009a08019810149e8806202b09400280206940056081a639000148805a0801c8d0993bc8046080050b08bd8880184644a800321818a4000a082153f000ab0800808046f90114408054c07aa8011e32ad5c004e08052c7000e4082b83a2f9003740800f951a2288800c08000110800409170751004808000bf023cc0808208001011691dc8012080038f0a741880120dec6c00200804ce70057948096080010f0a48a880c6080b70d004e7c8046080016708cf108138043f8000080f4c10003408a5e80002055a84002a08051b9000df0806a08003351b19bc80680801bd90032fc80be0800b650032d080449a7378008408001c128450080040801a4d001c38800608010c12695ec80740800c5f085b4c801c0800d0301ade48066,
  0x6fd360000c93843800660800a850051dc803a08d2f6b000078804860778800da08002f9176b64812603dc880220c0f70802120811f0b0003dc811808004630760bc801e0803e6501acb880240800653005ee0802423c5f8000c08016db066780805a080310904128c805a7c65480050080328d06a118801c7164c0003e0819acf00034c81202f455400dc0800cb30120fc8018080153d039ccc809e01d360003c080006d17ee28800618c214008e57774000140d61c800ea0bcfdd500000481180a8a73d00000c806e38615801004828080390080017b0133388146080094f170ccc803c5640bc007008021c10e3f1c80127a29500006080e5a3000ef4800808d79c0096080b5670002d8808408027d103e14080880656d0002a0805539021f9c80500802285030274805222063801fe08075b5000324812008a5f4000208bd78000608005cb0201ac80a2,
  0x8027b3032ab4802c0816375000734803aa4a1b000380800065022e40800608223d900037480a8080119b000d24806c080ecad0030d4802808320830001a4806206513800060385b4001808328e7000224800a0a93680056080a8e500028480b859724c005c11c77c000a080015d4a7cc080327f39240052080161500166880320b8fac002408377d10000c48006580000292f744c0780802fa50005b0816e09d06c011a08001af00da00811826523002362963a4026408008e90019648022080e22b000798802408002390a5c3080360a302c00424009200048058b9000380801b55012be0809a34203c00080801a1701839480c00801307002fa4801666321000c62590d4002602a5f80016080136d3ad48480121b6d68000856ee68000a080033d042624801e081dad1000c48800c08010fd004830800e01a33c00460800167080031303fdc9006e0804ce1003d3c8216,
  0x801ab9005c588122080a80b002bac809417d98400c80207a4005e08002ef0d806080240b54e8001408000c7080017f061bb100100804a8f000b108032025d0c002e07c65000121f2ef40002068df8000a08063e90005dc8062294a300066a89ae4000c07238c005202ce380144080061f00540080a4030998052e08983ab0000a481e008002f902564c8016080352d00861080680800335052fa0801e0814ced000c4c800402d2f400240803139002a9c80ae1a72b8000210026050046648048700fb400a65746c8000c0847c650003c0802c080cdfd000c6880360801997014e3480400b643c001e178ec00030080bef3001c2081c208001c10800407017f35001208008830a0ff880380800cbb00b9f8800408007271dacc080900e6ee000142f3b88000a080310300327c801408076730001e4806a080162500163880b402520001f8083074f00009081aa7b791402a0,
  0x37c98026c085281d0001308010080021d08004630076b1000e080047f014b3c802a084d3630000a0803c2bb178005405edc0000a080844f009abc80321dc75800240801d89132400802208b36ed00009c800652599000124b81cc007e080316d028dd0803c07e0d80060080c68500403883b6080078b0054ec813608002ab0c2880801ea12674003208000c521a66080d00800a670090c080600800089040980801208a791b0000548062080055d055ca8818403681000b05e00300036427ef400100801e0b0d116c8044b50834007e080121f0333a08018b97d30002e059ebc003211d1100022080044308004cd0037bd000c080191b001b3c800e03e9a8006408006d901215080240800265013e788006080644900038480180800ae7061f1480686604dc00f6027ef001aa03e224039c088525b00003481e466eab4001e624360005408006117bab78802a196a640006,
  0x802b8d002048803c080e615000ee0803a0800be9001c5c80b66cd480006a0220d40162897b58004408000b508000df01efa1002a5b5d0c000617c6000052141a2c00b408023bf06a20c815e080008b2567c880660800841233c5c809408000f10800607012175005431d04c0074080028d0f9ed481bc0800b2d001d84814444e3f40048080036d00481c806c0806751005194805a08004a901cbb880b80904e85000018804e08003e501e3fc8012021918000e11290400a808233d50008fc821c08cf3d9000014800408201670005c4802c08000bf808eec8046056f8800020801c81091f64801c6e3f9400143c1b2c006a080ea7d00012080620800a6712b6cc801608006c500873080363620ac017c080148d02458c809a8e4148007e0837b89000054802a08002ef005f288048bfbc68033e29447c008208035090639d880380800be9016978805a08038a701e224802e0629e800da02419c011e,
  0x77aedc00200800fb300587c801c081456300063c809c080076100b064804ac3f2f0006601c064004c08004fd00d49480a4428644001c26af3c004e0800fd30066308044080f13d0034e880160bff7c003c0801981002184802c0800ab50c6d94800a08003370ab138801208353e100071480020802c0f001870806c4158f800be0802351012e6480fc08004cdc77b748024080055d00981c80c20802803009b38808a0805beb00576480ac094038100000c803808009d903d504804813262c006c08004eb0058fc8184ad1b4c0462080016102ef6880143282a0002a08063050006d4801c0801a4d014eec801801f344000e0802777029188803c04a810004006ea9001aa080008908000b30db085003c3736bc004a0801e890088f0805a1f541c007e080279d003f4080542bdee80084080e81900121080065a427c009608000e9080014b0860d9002808099530075a8800c0834f870000908020a74530006c,
  0x77ff40122ce9e9000181685e0005808008530031b080481b7fe00014986d08006a0800125080024b02eac5003608000a70c6468803c143100001a05652400102a12e400080803bd7015d3c81027c1c08003c0801d2100a960805e08478c005026c0fc006008015430127dc80040800151056cc480b40cf09c00f808002f901809481d208010790b5b0080545482680020080b8b7000dd8810808000c101c76885b00800b7b003e2880320801aa7000b3c803a0800b232c4ff0801a0ec2dc00100f37d4001205902800260808fb700652c8022080015d015c188014080048b0042a0800408386410006d8805401d550002a080049300e6f4801841120400140808891003d1c80180803c430009148030080065b0cd334809a7e1c800018298e9000480800ddb011940823c08173210000f880fa08000a70226ec803e0800a8b45d7a880120803edb000724845c03aea40004,
  0x80c7d5000404802208169ff000108809c0802c39001500801a259964014e03a950007e04095c000e080263b046e68823405e87000340800d2d00f7f8817608006174a581480d208094c3003d2880361cef2c006a080069d0021a880061e5a3c001808001992ff37c80ce080002f0703a0c10613965c001a083c701000260809a4bf48c0026193520004608017ff01c67480120800a8b0024f080380a7fc0001c84f88800800c2df800220806b2701608c804402b85c010008006a101380c8060098c75d00000c801e080110b008dc084340800101106eb88108080003b0800355055ec900460840fc011408033ad004efc8062084a9e7000250802806dc80000c08034ff0050288002224e64002a0b07b000f60800107211bdc8016616a58001a054e44005a080c46f000170813608008f900c8ac800c0676ec00c80800c0b0f620c815408a9d8700003c81f8080373f000a7482e8,
  0xcc37001180800b2d03dd40802408083b9010248800203da3c011808000ad0309548062c95180002808005810040b0800c0bd64800260d04e400160800b4700d4a08012080184300594c81b202d18800300805189010048801c0800665006180801e478e8400ae0802a830032b88044080011b080069d01a92101ccba15d801f4c15860012c0801da50a3118807e022e4c003419125c0002080d7fb0054e0803408099d70002b8817c084e8c5000040814402c2580022173334004e0437880098080ada1001e5880be08002e30076ec8026080235109cd60806c0800c890046488004081d1cb00048080129ca11c0090036d5c00140804fcf00037c80b80800371024684804808000650800119b403fd004a03208000a008001f308003d700a5c100e008000d3080016f0aee81023e0a2fcd500000c80088c22ec000408000a702784c800e097bb0002e65c07c004e020268011608bc7c0018,
  0x59c294004208154b50000e8807c0802ce9021b408410080082911cc20800408046b1001698806c100000d100001d7d9c41003e0833bed00082c8006080dff1000598803632d3ec001e09dc075000010800608051f50002ec802873b3cc001e08032b702c38880243db2d0005a233f4c00063dca70002a0ada9c000803a1ec00280198fc009809c83d100001c806408000e308001f7014125013e18175802000acce31000008817e06f62400080c334d50000048024080477100415c80228c26b000060804e2b00432c803802639c007808092e70001fc8310080a4270024b4802a080c70d0017708030080dcbd0009908020080064da70b70800408002b3013878801e01aa24000815ebb4000a080a8d70002b880420802c9f0149ac8024a7898c00920615f80004080880300d830801e08d60c000ea9f7080028094f6800f0145ba801d60807e2b000d64810e03968001c8,
  0x80b7d10001a4802601dff800100800a7f37d80880aa0802e850006ac82f22e296001e0080042d6058e0803208100b70003f4805ed8e700014608d4d0100003480ae0241d80012080029300682480783eca4c006c1d017c000408202c30000fc80600228b400b0080167500e8b4803007dcec007e04842800e808023c5001c98800c08199a50015c080840804043022b1880300807bf100af08805608023a7016e6480de085790b000050817e3053ac01020800397005cd081100805f770002b0813c0945669000018800238890c000a0801ecb0288c0808408015d71c39688042081272500093c816a079ea002620800dd308e1ac807a08000df080024b13ac4900a00526c8005a08d27e5000024800207ff10001055fd70000267306400420e54a800d60fc5dc001408168cb00046c8150041f44006608009fd07d2a880340801e710029a08030080010f384780800c080363b0022c88056,
  0x87fa0002808000e3050cd0800c142ae8001a05c8340072080481d0264e080100805077004980800e02ac94004602f3580102088f1e500003c809608003b9080055d0082c9002a0801ef70602c4823007aad4003c0875d9d000094805a067f180070204d9800120438fc0038583bc4000c08006d355643c8012081503d00029880d20507f40052080028d1af310806e08016cf041cbc8028080262900f1a4800c02136c00c006a1dc007408004270097cc830408072a3000b1c8206636eb0009a08009ef297c5480ba0805f5d008fe881bc05ad50000e08000710fdaa4800c080038b4ce44c80160800dc9079f5080302f9310000807d420005a01cb5c0016080003b17a84080080800af30024b0809008015b5001b5080340804bcb0311b880080811183003208800c37138000760800841d5cf2480e408000ad0349a4806c0801f510b661c80c002682c00682b50ec0010,
  0x795f00056156c4c000a24879000360634ec015e6db7e800060751ac00e80800fa7028ddc822207783800920198ec00e20398a00264080a943001ff880620801d3901aeb4800c080146b05b0fc8006081395d000110801608002a5598c7480309abda400a41b562c0012a7eb5800828d3d44003e07ea5800421bfed4001e080202900e1f88066080004f089ef480b40801e3d01fb1c8034570ccc001a06ae5800540804ffd003f4080429e817400341f109400c60260b801b808003f1022c5880160800577050a3c80a40801f390094dc812c083c740006cdff00001c080199707ae988032080095fb61b2c802e08000890399a880e4080011b23e8c08038080028310c8b08022080048b045d74801a040b08005a02855c004208007c3430ba0802e01980c054e081ef83000248801001f038004a091bc3900002c802a,
  0x74c100054911b9800b424eac000c00806d4f0120c0802c0811fa50007e8801c08135d7000b708002080129717e78c8006b5b9e000480800fe90039b083e808287450000c080fc0800277052218836c08010a50980d080484ad7e000480800139075510808a080d03d007fa480500802185004244802a08a2d63000058803a05fbbc00020581300006074644000a3bae700032080a855000244802a0800c1102a0288024163d90000c59ada8004e0807b5f00142c8040080588d01a6c4800c082c6dd00006c8044020f14001e0f65200012ab5aa4002216a478000608014450016bc803e08000a7047a70801e08011a7001d5480520801e011aa93080143cdfa80064a0c860006e0251a401c0080121f022ddc80ec08004cf003cec836ac7ebb8004e0806dcf0004ec8090080b1f500185480682d845c00c00800d2d055a1480180886cf30000bc803c039a3c000a,
  0x58a70005495e5a800180b25a80024080006b0443108014085a10f00006881b4080149f0010e0800c08008e9019998804e09dfbc00140800e1702f29c8058c96c3c00204391bc0030080268303e2f4802a08407f30000a0800a6342b4002008000e3375094802e089d30000e0845fa9000034800a117480000c0e2b1800560804c73013fc4801653fd30001e08007bb4678bc80624619f0004808064f7000e00802e4fe75c0006465c4800244f7310002a0801319029c1c805a0805c2f003378806c0800dbd0105908012080062300bc4c803c0813c5d00024c8302080d8fb0008508042193904008259d4f80506080c28f006c5c805a070148000c04f4b0002e0800955312eac80240805f950004448012083a1230003d880de081522d0004a4802408005171a7ad4802608e71800240461500004080566b0002b8800c080025145fe7080080807f5b003ce08088,
  0x5355c003c0815bdb00120c8014763414003c039724003c080014b00eefc801e6a06a800160803ba505ddec803208779e700005880281d5f98007a18781400541c1834000609aad870000208046045d8c0026080060707b5c8808a027e5c000c2e4084001c0800cb500b34c80628167600018080060d005a1080069fb1ec046c080006b0454d48002cee3a80048318d18009608538ab0002a4825e08000531ab8508022081f9db00018c81a408000df01641c80080800bb7028a74803008aa9e100006480360850d05000068801c0542100006b9ef1400480820947000b048084080758b000abc802a04e8e800180800fa1004e18803808018d901bbd88088074748000ecd7b64002206415800a466f8e0001208353e70002e480728f34080036080028705a75481962bf380031408011ef01e24882dc08000bf3937a0802e3a6074005a,
  0x8000c70216a0800409279ff00001880020800335040a9c80040349440012080856d002808804209ec34002c0803d9700110c802a1a47b8002206735c0006080e7cd003108800e17dd64001608095050001e08018080116925df70801e3f507c0026082fa1f00068880120271b401d8075ce400bc080bd6100015480b46ec15c03b80de00c00980800e87010b34814e08b5a350000488014103a300028080413b00b940805018ec20003c081c4630000b8807206d444009c2b96240034224d54000c084967b000054800608004630dfe00801a83d3a4005e020130002a080a4ad0004ec80660853603000030803e0903471000034800a1ea860009205684c00a23463e800b21123bc01c41ff29400160bf76004860c840c002008030bf003f1c802e590bc80246080010f1e7074811a08005db996018803801d0d8000a,
  0x5c0880024080ac4f00015080b40802ce1014538801a08002230b86dc8004080178d00207c802c0806c190146bc809a0a0e000012080556f005eec800810000254f2fac80040801ecb0042e48006bf96e8003c3b88c000060815f5300051c80081d60bc00480817ee10004ac804008054d100093c81ce080004f3f22f88192036fcc0006080138b00325880241677000068080042d05011083ac080222b00217881c206492c000e61c318000c0978a0000a08002bd162c0c8014080768b0003a480180e8b4c000608015d700e6f880540803c1f0058008084080014b014848802a0803e63000ed4801044d9cc0048080092f0184d4800c0f4d4c00140859c4700019c8024080103900e1ac8016080002908000e90c15c100269f9adc021c080b70500038c83880368ac00d208072d900e5c8803e0cba8c00180805209005c0c838e08070630027c0801a0801ef7000acc802808069d3000b1c8038080095f004d448036,
  0x2adc6401c208020271080208010080004308002092dee81005a51daac0078082e72900017480320800943002768810c0d8660015c146a1800680e357805fe0ee29c002a08001010800287010429000c08000fb080015d081631002408001b700f678802c4675f0002a08006650393f4804208023b10401c88138261328001281ef84007850521c00960809c010005788022080a0db0002c480322cb4200010080004f4b258080200894663000040807e0805a4d01d15c800a0ebd10000e02f834003a0802485050fa080320802b310011e4803c0801af30116848016022518009e31969c00700800097080010109e815002a08019930e2c68801e02e74c001a080102b0b25988234081672300079086fc29c2180010081135900307880205331f8005208016750058bc801a076c60003c081831f000f98802e0801727185d3c8014080c11900034c803c080094f22681c806a4a74c8001edb5a240012,
  0x801ba700b06c8076bcdc7800248c0c40005008d0200066083377b00008c803a1a38e000020800b9b00be648030080619300025c8018061c840052080585b0047e8800841bd4800120803a51001d748130cd9c1400363ec028002c3b28d000128cad34002a353698003a081b1b7001b6c85d6080c8ef0001f8807e4176fc003c08011590166d480c609dbd80020080276b00d2c880960800dd500c38c805808005f3342e9480d20800b993c61c880149b5670002402ac68006c2ba170008409c678700000880720800c5b0bab24809a29373000f00829a97000210801a08011d1013e64803c0bdb8400340800757021bc4800e080016f022900807208084af009914807e091bd990000208042082a52f00076c8160090307500005480380801e490ebaec802808017f522dacc805c039314002a4b049000280803a1f0123c08014080137b01cda8802408009a30918108096,
  0x701368003a0801bf701689c801e875688000c0375f0003e081a7590000f4804208006170099d080160800c8301e65480ae08005fb03d3988026048e5c003017875c007c5dc1ec00121de2c000080a249000ea08005150f98a48064029cc400300d24a403aa3701e0001c08005ab287118801a040c6c009008572c02fa77092000cc85886800240802065008c00801cd1296801c40802b3f0062c080160802be704f014801224dbf00012327eac003804ee2c0094054a2c00060485b80066080035519ca948008086bcb70001648022216af8001402e2e00058080008908000bf10b211020c39a5b800362972a4007008000fb060b9480180391bc01803803340240130464001208032f3015c18808c0457a0003408210850000a88014a69750005e0d3104005c0801cb7023e248234,
  0xdcfe8001c0802bcd0301e08048080082300471080380948e000b41509c800e409f2b000600801dd700b1b085be08017e10bcec4802e1dbc0800120806c9b009b1c807a08006ad01c3408004a99de8005a08294110004148090093fc99000024807224690000fc095d20b000018801e1558d40030080008b0787a4801e09af5000a89eade000509b6cc000540800be10012b88004115d70000202a544000442e8ec00c20801505158200804c080396b022608800e6a59ec0084316ba4003a0edff000721ccc8c002a64d5380060080015b0307c8800e0800335096cf4808a09c71d900000880103658980110296a0802ec1380f000fe0806a2b00159484601225d4001405b45c0006080020b00b420805e0803635005e448062080402101586080409343200026080177700421c80289916ec0084d20a740092,
  0x8005b3008800803c23ef7800280805d95003d9880260d68f4003a0e4228020a0a4b5c020a08000f1061410807808017b913332080060233ac0032081929b0001908018080006508000ef04ce41001e0803ee10026cc803a0801795001d70803e9c436c006a0805ced006cc08062080074f0197b4813c09f445300000c81b2082fdc1000160800408010f3006d6880268d89840090080e17f0005ec803a08045c700448880a27ce5f40038080016707ca9c80a07ca4fc0068080492b00976c8004083da41000054803e08034190131f08046036c540264080021d04afdc817c190364002403f35c00640ad3ac01be082c6a700006880067ea07c005a498b080034080207d001530802602786c001c75afa4005c02df140120044a7c0202083d30001e3d26fc000cbe6164002609076a70000108010080254b003210800ca1317800d40e45b0000c,
  0x800aed2d74f8801e080020900b8f480340800161080028103c0cd00240339b4001808003738705ac80140800397005f5c802408016e502fbfc80460800259080028d00690100540800b29658ab88068179a28002e08033fd00389480a4084e635000314803c080aea7004e8c807801d56c007820d93400ac08040f700038480b4080006708001850249b5006e0800a390061d08036083494004c0803d19030cb4816a08d7207000038807008000ad019cc88128080003b080006106c099013e08134bf000a0481e003133c0090081afe90000bc80163ebe60003008001a3085b00801401c478001e0803e0901d71480c0063f14000408000a70190a4807208a810008a0800fa3585804806608001b1014df08032080a24d009a6c8066c795a001f801edd0002802e1a0002c080268101ae588010029d7800240c83a00108080010f52647081b210f1d4001608024d700768080360802cef0006fc807e0805035029d4880080421480084,
  0x8004814c018081fe080692f004eac806c0800cb93e378c803c01eb3c000a080003b06fde08018080d655000210801e74b7dc00380b2ef4001608001d36fd218800c0800d8b04b60080b0080128f04bce080160800b897268ac80300800bcb0253a4802c4b91940154080611b01a13c827e080489b000848801608011fb00986480748ba354000c0864f9300008c80300801b6500656c80ac03fc3c01f40c326c00a2080062b002db880d00800313194cb8806e7b9c4c005e36a9b000600801e890db8d080543c02e8003607a4b4002c130d84009c1a2244011208040f9005c88801408001f3024aa08016080003d0810e4810e9199680014080046943d590803c080004f673628802e26523c000201fb28002e08004bd012144804808003fd027f24818805b17400b4446414011e4046b801ce67a214030608001c900c930804e0583440066080012503aab88008,
  0x4db08005c0870e650000a0807c3488b8005a178bcc0012080b4e5000150800c080061100880880c60800053080038b055e850642bef2480032080003b08000d307675d00104e66b40054775fbc013e08195d1000180806044d6c000421774a400081c835c00420a9eb800ac0d9cb0000e080064700af54808208001e700c69080240803e410560b8803c080020b349b30800825f66000180fe3900042080217d000ea480249ae4f400462b3638000e0801bd900109c80420807d590048e880900813c99003c38800608213790004dc8004080fe7b00027c8050080a3d5000184804292102000c408004bd008c288020080124127d1c88012aa530c003c02a09400660a85b00046081fba700039c806c080004f09b94c8020088da6900001c805a4bc47801e00816d3f00015882a490c510000601e06c02060efd9800420b9734000a08279470000608110,
  0x800329004edc80fa44d870005a023a6c00c00f762c003606f210001a0803e570004348012080041b5a8858801c1dfe2000b44a48b8004a0800f29556ae4816c24ede400381a2234002e08000a3015cc080440e7cb8001e081cd4d0000d4801608029050e4750801408011810030e884b00452180372080d5c10002cc800ca9a7d4001c914b44006008002e3007764807201fe90004208005bf002bbc8014080085f069454800a0df050000c01a38800660814cfb0002f48038025f24000c993734009a080078d008970805a0dc134000610bf30002a080918500177c80141bd8c4002e41392800060802e930318b48030080141b3639b48096080043f09c060808c04d348002805f4a800060801e07001d94800208023ef03b308803408007e10bca00806008002953d0d40801408005cb040f588028080bbdb0002888056028b340022,
  0x366f0001e080134f02d9248066080b43d000198800c08008290192f0803814a0a00004ca6d58058808001750278588008080121d429308802a080007108000e944582d00340801b6b003c5480240983c4000ca126ec0002080307d000b488046080afcf0003b48092080024b08169880540a120000ac080031d9272e880e60267f400543013cc0016da1d0800441800011451e8080540818b270001788058080002b080014b77242900480253f8023a085872900024c815608001af0456d8831a08046c7001664801008041bd017844800e1d48380024080107352f24080040df3c8002c08020b10045e0803408007d3894438806e98438c00ae18adc0036008000d30d0400800c080819d001448807673692c000c057984001208018350bba408024080077909ec58803e22b80c0018cc4654002e080b179004650808c08008f506132881740806d2b00c01080064f51fc005e39ddb80212,
  0x44d54034830d644026408082d5000e3480383cc19c0036021710002a0800445900f64801c17e7dc00260800a7b014168801e08f34db000014803c087b42d000064803c0832e4b00085c80120d476800060800cb3004954805e032220001a53243c006c08003d702462c808841c6dc001a08072cd0005b080580a1fa000440807c81006ba8801c08062950046208020081b57d0000a0817a0241c40006080f941003ce0806a08001370266c480080800a8b08b52c8178081b8cb000144818c080eb61004f74807a0800d0f00d28080108c77e0003e3230fc00340800293040a04814001b91c00640889cb900009c809e0801273000de88076089afc04a008031730119d4800c4f8524001e080545f0007e8801c08183110000c0800c9c550800b010641800049b5d40009601d49c00149c03bc004cb7546c007201f0b0002c080c9050004288034,
  0x3780cc00020800061081fb08048080011b0a7c20808e08000ef080064d01853500a810000a337f164c044bd88b400b40f8714005208008235f6ee080060f2b74007817a834004a25f570017a08012290051f4830a9e8cf80014043820000c4ed2e80028080f859000348800c0232e000242fda08000e04150400280288cc001e08007c3012ab080300384f000660d361402540329bc00f0080033d005a1c806003512c00cc0fc23c003608003050381688070080018d08002ef01504900421057d4002a0b12400024060c780018a0be880002080003d0c568c801008001010a05b4806c0800653005a6c8090087b47300006c829a0800167080017500fa090006080227f07f17c8006080031d00e2e08002080d3b10051ec803c0437d4000a8b1970008c0861871000038803c1712c0000603e78c006a0800065080017b03072100ce723b0c00a0,
  0x8009252257ec80440803fdd009614819e139310039c01e1480144081b9470002f0802e0815967000804802a080121d001860802008035bf00652080120808261004fc4802208064f701f72880740818215002030805a46ba5400460773d0003e082a18700068c800a28ef00006008006171b71408048080302907341080360552fc003c2d9dec006c082edff0004a480488917ec00140803847001954800423e8fc004a08000530443208010034c8000602a4ec00074d2f39800642f9e5000ea08013d5027054844080b55c02da08005e700670880025599e40004085160b0002ac803221219800220842cd100008480a8080098901c14c80780800a3d004344806e027038005437867000040802a2f007758803c046590000ca69ed8000e02df74006001d8e4001e208820006c08200f90003b8805a0803325000af4811408009430bcbfc807c,
  0x80a76500039c80120800a390912a8800c17a240001201a7fc0018080067f00321c804aaa67f80018080139f0877b8801605901c00560802ee700b2708190080ecdd0002d0803215d6b4009608139bd003ca0801c480f180090070818003c080259d007d70802a0b2554000808004cf069b74813c06d40402820803dab000e10803e4f36cc003c0800449005a74803a0800d811935488036083be1f0000fc808008cd8cb0000348192082eb410000588216080cfcd00016c805a0a16b9900000880a04917d801462c767c008808001c908f8a480020813c15002338803008009f700e3f8801287a9b400100803d7304e74480740800b930019dc800408057b50037d4805a080016706be50801e08003d70b4a74805a0d3080003089e620017a135bdc000c09620401e0068fac00060800bc30032e880060810c810026048056083ef81000230805444403800e227e9940048,
  0x1c5cc00600800ed1007c448024081068b0044ac80300805ba301fc14800201ea00005a0802f75001054804608000e5155040806808055f3000290805a0803d790567c48010082367d00030c815608026590a581080620801e13038dc484c808529400a8080085901beb480280805f11002b4480c6501db0000e09a424006a08000290b220080360cfc6c000e080bef3000368809c0800a491b9440817a5483840048080370303b3148012953c480034050250003c178ae8001a036bb4004808119a5000ae4800a080015b757aa0809c0467b800560804a8f0016c4802208e11bb000018801e2abf9400cc0716040030ad37fc002a097b90003008006ad2af210814c0801ea102dad881360800f6b00306c807a4754d8048c381a4000ca100000b08000a3a171ed006e5a91f000cc23a358008223fd9c004e2407f80014089663d0000d0801e06cadc00dc,
  0x8ce549000058801208347810000648016080d6a500385880026e9e240076377988003808890630000b881a40800b2d009e3081f80800c838f3f8083000800e592aaa80806c08058bd0005f880ac0802c0f000870804805bd40004e0810b5f000b04804e080115f004ab8800c894810000c08cec8001a083f11900021480420802fb3024620805e081cba70001ec803c476c64004a091e6c7000038800c1dfb400094386928010a0301dc0028080091d023ae480d802eb84004e9901f8007802cc880006080025902ce74800c08002510800607007315004414033c032408003f50048ec813c080043f07b504802008041e700062c8016074be00002080577d0009bc808a08034af00134880120838bf100049c828e2d86780012093afc00be0804e910024a8802a112ecc007e21955800a808005b30037f8800e0d711c0034228cb40060381954005a111b100012,
  0x2ef6800201e2d5800240800d4f009c5080820814d8500015c810408087c500039480105fbe840092080548f03124080ae0858799000034801c0575dc000808ecee5000014808a0806d93002848802e08411b900006c80ba081918d000ac8824801fda801fe08016f7019abc81aa08595801b0080092535d208802e0800b9b001e6c8054093f240038029b040022283ec0004e093ce4900003c80900800ce50015248006082266d0008e8802608008a5004b1c80100800067131cac806215e6c8000a164424003201d210006c08002654d9338821420a750000217ea84001c01a274001e080653902149880060800a816d0a64802a01e7f800c60375cc001401e0a400160800b1b004038805c29bd20028c080036d4b0fa88276812d6c001840cfec00e6561fa000e209e65f500000c80541f35e40002080018508003b3012431007cb29de80008,
  0x8013c3000c0c8054cfac8c00180377dc054e080289f000c808004026dd8003008002c508002dd0053b90002080618700047c814e0817d47001938802007bea8000a030f84000208001c1017e60801008484df000300805c08001cd00881880180978c800be11b7ac001a1ce5f800527c350c00a23dde800008098f19f000010802e0800c1104385480360800493029238807a264d6c005e1964580038087d323000088805a6b0d74003627033800820ec6f400d408c92bd000014801e4d7880063403dd58002a08004a906156c804e0d8498000e0810ab7000254800a0801e13022e7880e404b2d0002603418c006005293c002808022e1008184804e08013d5002748800c45c5a0000e019954001e080102101797880700800a6100ff7880aa04e41c002a0800d01006440803008001d30cec20804012bd600006080276b012f0c801e,
  0x57818000a08559c0026023138002a39679c0012080ade70056c0801e0815ffb001f34801e080161507139880060809c4900045481b40b265c001a138260000c0822dc3000358806408007ed00ef40801a1205bc001008007d34d436c80080800293362f7480340800a490951fc804e0834865000378807e07aacc003e080e7f1000be0805e081478300141c801a0800b6f154ff0803a045234001e0805fbd000540807e080274d000a2c830008060df00b85c8330108264000c080023300713480145a814c00dc8392bc001855037400089a8e7400241a486c007202c780000c6a16080036b964f40006080164508b1b0801e129064007608063b3001218803e0b84cc0040c7e834007435351c013e28c448001e07342c00d20bf258002e585ce400020849f5d0002f880126802b4002408006ad00be548064,
  0x883d8007c08002f5048360801a080c73100689c81d493436400521e4ce0001408097c300039880120384d4005a3a4320006008003ad67312080103d5cc00584060b3802822f6d8c002e082040d000168800c080035f0063c08044087cd6900002880280800a630d56d8800808045410139b8804202bbac002e1307b80032020e54004613c7e80032080118d002fe480400800943003384800608001bb8437f8803e08522c000c080565d02bed48058080949f000594802a08000610b9100804201c5fc006802c174003c4de3ac0040378fe40006080057713be288026499f24000a0617b8003c0338d000120f2c4c000c3f948c0120082b249000c6c802a03810000120841fe700012c8012147798002a0f1a7c00bc084058f0000bc805208001fd058db881d40800bfb00642083ba0800133010efc829a3494e800b0,
  0xc10470057e1694b4001602fbc800420467dc001a01f330003a9b62bc00383e4f34003408001331650e4813a081421f001370806a0800b474b918c803008007ed03a284802407ee7c001a0805815005e608046047ff4001208000471cacd080360809d27009564804412e8dc0058080206500207c801e1219b00002096fff90000148034080ca070062c480501aa8b4003008003b300fadc8072277280004e3c958c006401e54c001a0801003007e98819e080059f023d1c8046080013302aa20852a06307c013608000e50191a0805008008c3001ac08004081208b000498802a08000c74b13ec80120462c00048080122b08ccd082a672cffc0014173dd4000c07943c003a0815503000210801a080399500e384803a75895800067331640006080041b029070804a02d28400667cbeb0003408fdd800060800043080018d6d34ad0002,
  0x2d00d80014080408700250083dc0800515003f48803c023190000808694a50000408022a9f94400a88b536c00cc0800b6529e0bc815e0208b8002408449c900005080040821ce5000af880a44122400048504790003608026c901c8c480ae08418f3000058805e075b1c002a081244500145880120362c4003e0805f5700105880960e4e1400ee08002cfcbeb9080060a299c000e308768001c080fccd0002d0806e0813429001e6480b81d7d4404520800f0b001d60817a02772400480807183007c24802a084ce35000038821005c0a80096c9b5e40052080d29d0002b88002026744002e08015f70039a88008022738000a01c3d4004803eb5c001e0a6d8800180809b1d0001f880fe08123fb00056c8096069f10000401b7f8002408066f5010320800608013370027cc8024080025156ccdc809e08017c9029dd080900800cb54d52708160,
  0x57eadc001e08043cf02fa9880b20207cc011a5a174001da0801b73099a14804a0803b0300116880240800a97013a5080720603d400fa087b74500004880f2274e6401a240fd7000c80201e000600811b67000620802a08004eb20946480040c04ec009c08000e3035fac804a702b080022082c70b000b94802a0814287002ee0806c7d707800203e1ea8007cc029d00018080394103bbe0812e08001b70116d480c608011d1002398832a08025cd075f3481ce0e57680028115008002a146d0c00441da844024c080084100509c8006080013d18414880040804cf1000390805c404a9800160db42c00120800935024a6880120801aa700192c8090157bfc0012080010108ebc080e408016bd1753f8802408000a7023130809008031f70012f08078306960005008009490034008066883a2400a008024d904ce3c800e13f6d8003a08033410029dc801e,
  0x80013d2e307481ec0805c7d007554807810e84c00d20803a79000c78805012aaf800160810e1f000354802608031670004d0804cc505c8004a038e9c000a0807207003030809208004450f57d4803c4f229c0046080007f06fe58801a,
]

theorem S0 : RSFrame.seg 52065263000000 52065263998174 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410100110514114110514104500414514514510514114004114510004414414514514514104010114514414414514114514514514514454550555514555154554545114555554455555504515154555155515555554555555505555154555555515555555515555555555145555555555555555555555555555555555555555555555555554555555555555555555555555555555554555555555555555554555555555155555555555455555555555555555555555555555555515555555555555555555555555555555515555555554555555555555555555555554555555515555554555555554515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065262991808 0x0 D0 7560 = true := by decide +kernel

theorem F : RSFrame.finOK 52065263000000 52065264000000 52065263998174 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410100110514114110514104500414514514510514114004114510004414414514514514104010114514414414514114514514514514454550555514555154554545114555554455555504515154555155515555554555555505555154555555515555555515555555555145555555555555555555555555555555555555555555555555554555555555555555555555555555555554555555555555555554555555555155555555555455555555555555555555555555555555515555555555555555555555555555555515555555554555555555555555555555554555555515555554555555554515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065263 * 1000000 ≤ n → n < 52065264 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065263000000 52065262991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065263 <= b) (hhi : b < 52065264) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065263 52065264 RSData.cov b hb hlo hhi
