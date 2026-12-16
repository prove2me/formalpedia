-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065122
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:24.643604+00:00
-- url     : https://prove2.me/submissions/22381aa0-86b7-4889-ac55-ef489b015a33

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065122. Every even n in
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
  0x8089230056d480660800a7501ea788018083d043000128802e080006b09d1ac80260800a810138a0806011fae0005a0801855000fd48004080083f1ec2ac80020844e2d0000a080520a03a4001a5101d801ce080087106aaa4801c0814831000144869e0801d7500f0e8808a6ee114001608049df000c1880b6c704540010080058f056e148008946b740028080489b006984802a07ea680066080cec90001ec8062080007f01c86880400803ffd01b018801408013810077c0802803b4f0000e5c666c001e081b3850000e8800c08004cd05cf808022080ab05007eb48030905a54001408040a901b604806a086be390000608038a8257000100800b23067c5080482fab40000c080002b067a5880440800dd505a8e0800c08000c113253880400c16f8002a08015291501bc805a261d80003c0ce1a8003c080175d0a1a90802c36f9f80004a2d53000480880e0002a77aa5c162a,
  0x98e18500000c8008123134002e080251308a43880c0492e88000e0e0bf400220800abd014b9880ba0d62b40024080224b001554804a04cc7800180994d80006080614b000374807c0d28f402121d3480000c0804a4500d318819c08004eb004890826008001cf3895f0821c0803b5f042ce8800a08000e3054bdc802a02a09002420ff94c000c6284ec000c08001b701ecc480280801b9d000984800e08003770665908006158824002e08007271ccfc88084069240000c080872b00da88801808004bd57bdd8801408008db3642b08034272b08002c080403f029dd0800a140acc002677aef0002ac08f2c0004080254f05ce8c8084080392303db6c830c0802fcf055104841408012b301155c8006080008b181500809e07e41c00241b4564001c0a6014001401e0f4004608111e50012f0804e0668dc003c080017b0fa17c8020cc710c009c,
  0x804b0b03cc74800c144d1c01020965fbb000010800c095e293000028801e55184c005a080399b000488800408027b90653a081dc07fa08000c08044090013908016092eb1f00000c8054080034708003770149dd003e080229f06f680801c0420780066080015b0199ec80120800607009708825a0818c65000f1482aa08008cb44e2908032d8379400460808bf7008a608020080eabb000b6080061b137c000a0800f5300780080364594ec0054598e6c003ed045d0000a08007d3006144812e08433c1000400801607b5dc005401d8a4000ca79004003c08000f10c4644801408109e700076c805446809400040f3bf4008c01db4c00520c028801ee08005e70371fc806a0801c33000ac88450954fd8000e6da624004208014992684a88040081bcb30005e8802c080028107514081747e4eb8000403bf700020034b70008a08085ff0031ac8028080082700c3e4809c,
  0xc2af7400280992dc00440883fc300004c806a0841e9d0003a88024221cd0004808016a9000fc0800c63f558001438ba0000220800425006f0c803c0800a31068c64806009597c001a080d873000d70807808003f5008f20816c080f85900058880e0027458015608016eb07f3b4813099cd2c00261d90f00066ca5fac005e050e98002ac6249c002c081393100115c8054039d4c00400801aa7012bac802063ccdc004601a41800120815fd30002dc801a08010b100101080420800a8137cd5c803616240000060c55fa700000480600803983000d848052c589500038080004708000bf0540e1006416315803b613ed240214739b3c00e0b76634004608007bb8bf2a8801808105250003d8803c08004a394bf908050020e30005e202d34002617121800340800e2109ffc08024130638004a0fb61401480665940044,
  0x27b4d0002a082c61b000104800a08001512ae56880c0080007f08007c9021f79021802586800fa0800fad106d4c84e80800d216561ec800a0832e0002c0a9ba51000008807268dbcc00d008000ad03a9448002bfac400030080035b0d08e08012080090500199c8046080094d00ac50801808001cd080025f03a80100a80803be1001b30800890b4e00036080159b01966c805a274d80000c2f86e8001c085d7000480801433002e2080266520f400460873a8002a0800de5314f4c803c080055128982480aa082a8390005988028052b1800a808001256d4268805c051550001e09688c0042080233506b170819801e0e00150080269f05464080820c7be4037a0834b910001e880240800139961180804611135400de080029503bfb88008042fb8000a080038f1ab65c801408000f107939c809a080062b006618807830163800683d889800705052a800900339d8001a,
  0x8001cf080060700cc0100141960d8002a0807b9b00023c801c099174f00000c800208001a3080070900b829002e01bbac0062235da8001e0840f850000d4800c26479c0064080008b080015d01abbd002c094f1bf00001c805ec6b8c8005c082451b00104080220e9b1400680813a410006c48004080010f08005290105fd003807577c002a08a020001c0837c1f000318804a1d51bc003a08000351b79208014a773f800360820029000494806008000c70e8ef480d208002ef0246f881f8088a81b00003880f00ed4e8025801a82802761367b400ee02496000420a3074002a0804e9100f528801ec4e924002a080181d000d68800608903b3000114800e49fa30003408521b30000a8803cb9223000449a06d80034080042dbbb180801e0345b4005608002bd131f78801c080139f00a920805423b2a8004814f3280068082309900128880a20811ca70016e480f40806343017ed4800e,
  0x811f8d000c4c800a08164e7000378800e0818e21001ce480be0801ca30b115082de08020ab09d3cc81c208419000ee09531c0252136e30006010fb30003024105000142581e80018080826f0002c880100803e7700d158803e0802fdd0067ac812a2f1ac800383442d8001e0d67b4004608007f7240e10801e2178540014082bd29000be480060801c55000dc080401383c0001809e2b0005c0ddba8011808001f70c1bd8814a085fbaf0000b4837208030a9000630808c0aa288003a03d644001408394b100017c801e080048b4de54080123dc7ec009c680e6c0012080202d0070c08012079d9c00280806cb300cfe4803e0824d2b000130801c8429e80266180000d16297c802e08000bf0800101212191004e0800eb162801480ae08013691368188024046cb001e00800bb906b790807e4d94e4002c0800371032e34834c1bccfc01aa7519500018,
  0x1c84ac00a8088220b00001c802a080045d4e60a0810cc3e8c800a2081bddf0002ac80120802485023ee0805608771fd00011c800c083766100008c805808008c30037ec80020800e3b001ec88078085d8f3000118801c080018d01c380804a0cb1df9000004800c7f1f9c009002a004004c04380c000e080028d15be008048080018508001bb02dcd100540f6148001c08038dd00d350806208000473a837480fc0800eb90ac42480fa08005e7006d20803889a6500004080050900a30880b6080ab110004dc81300a37df700000c809808c5dfd00001481c6090a2000da7794c4039008001df532bdc806404b87c0060084593d0003fc80c68f1dc80038080abd700018880060869dc70000648028c8841c0054080065b0024fc802602430800ba0b2dd40006067da8001251097c004604435800d2080013d01f1c4800c2cb674001208008e9023a188066828c0c002408002f94b210c802c,
  0xab0d000240c06e800ac0800989066f908084080015d080033b03e83900784f423800429f018c003e08029d7005d2880160814b3900039c810201c938002408001c1b5b060802c0801cf9017b48801008058b5001908801e080580d001c7480240801a4d00c1448026080079f4f0b98802e082bded000c24808c0807b55001f648010080dd1700018c8018088f10d00009c8024080b5ed0028748006080002908001913b9e81003c92ac4800180d474800ba74d72c006618d458021c526e60001e0803607002fac802408030df080784800e0801f7b0429408006062dbc00400801d890e882480240800e4b3f5424805a080065300517880568b817c011e123db003480809f8f00a8c082e228a1e400500f002c0066084c9b70002308036028e7c001208045c7008600801208000b508001990dd20d00120800f7f26bf488042928544000ac1c6200012083abf70005f4801a0b096800360804445008e04800c,
  0x800ec303e588831608068990066cc80380809373002aec804808017f3232b3480460d9cb0000208013d5002a4c8094080008b01bf6c8030620db4000c0804c8d001be48002080013700b8a8808e08062db0220d4803603438000023d5d4c008a0800bb70013488046081c1b30000cc80b608996c7000050805808005a700d2c0800c08002bd08003590290b900188d271800600814d0b000258809e0800161173564806a082dc1f0005b8805a0d458c0254079c0c00be03b97001b208004810a293480c4236d9c00f8b20db4012cced34c00281cd904001ea2e430001850c0a0005c08132af0000e8803a08204970004148080323aac000c036dcc00580f6144001e22191000180801c19000a8080420801105012444803002a09c001a08008a5030238807c034d10001a0e353401f2c388e8007e4a0e04037eaff8a00132080022d033cf48006,
  0x53be00002080a07500016c803c080919d0012dc807c080609d000dbc801808176f300009c8084081504002408003d105dffc8048080085d41615480c81f7a6400c40ac1040006023e680042d3d1b400a811a7a4006e0806f3d003068806408009a91202408084122e380036080138728f6ec800608009c708124080783dca70004ecc825c0036080164f00733880ce08025b100de1481aa06f72800c618c13c00f6080039786faa081b408024fb02bf388212081f16300119c8010080089b91800c800c0811b55004c748012031308000c08005cf01e7e0805609d5c4000a02052000b40800a7f0409f8806008723a90000d8805608338110001f480ac02724c008a080002b064e60805a216984002a081a08004431ae70001e246044000c26272c000a26ebd8006c080001d9664508026080116f000f5c8234080146b0047fc80ee08000111e0000c14c,
  0x79ddc001808004cd2a6474803e080267b026908805a0ffb5400e80844a8b00009c801e06aed8001a080b6ef000254800c22ee6c000a19af2800cc0e7150017008006f700c230810208006a307ed9c801c08000c70292bc80240f52d400603a4ae40032052e68003a080066599cc3c809c7d6814001208000835909b8821e0800a3d004814805a080067f2f8838842c080122b00a810802e0800fd10064bc804a080026b455ea0806c0b9758003a0804ec1001cbc800c080006b080021d11b855003e030dc00028048bd000600802cb30184508050a039f000220800151029064800604e9c0001837b33000660800329037fa480800803a13006c9480c459d4d400ae0809f050004e0806008000170bbf208032080335b00256480fc08016390039448022c5c280002608001c908001cf03f9ad00ba080187d031e408016cae39c001293d890006086d630000608048a10120fc80a2,
  0x800f07025b0c805c0800d7923025480346e4ffc0012050b20002008de600046080800f00036c8024370adc001879a9f400960800c73548b5080da08000bf0384f4807008493cf0000cc801a08020e7162358853402ec400196112c44017c08026050a101480d80820cd7000224804c535aac00780800bfb08109c8008283c1c00160800649015888801e090393300003c8012b3c32800360e7e7c006009536290000248002080de970011f8800a080f5170001a480360804261002f28804a107d94001e030658000a0809c350047dc8098190654008a0802f09014990806a08554c50001448122027a28001808027e300399883240800dab003ce084265c4c2c00e4080d715006df4804c08002931ae7f4802a0be6e0003c5ca828001412f3400022080095f0abc9c8006080022dd687b0800c0802f45002e38802408882a1000030801809ac20002418000073929288042,
  0x1e6e4001e08077b3004b4880420803b710007bc812e08eca8003c08087c7003bf0810001f470004808015c502f580801404224802145221b0003e046184016e4bde0800d0080148d0a9ea8801804eb58000c0832ca500021080320804603006fc48024080254f003a84808a0802197006530802e625c5c001a080020b08008230087a1002a08002a5026f5482d60803c6502786080ccc785d80076080e177000294801e08004c7024ea0808a0cfe1c000607eb400060080002f08000a709e701012e65b844002e0804fff011c288050081db070005688078080121f001b9880222c39ac003013c6bc008c0801777030fd4807008014d5000e9480620800df30076e881ba0802af10021b4825a08022e10250f0803008001a305b610800c87492800049210f000ae08030cb006bdc801e080bde300a27880bc0802c2f0006e0802a5ad1e400061d3b4000160800c954b182480500e02f40028,
  0x8bb393000030801e1f8edc003811402c00a8332314000a08035810006608018033f3000300802a8b0031b08048080015d080016700cb41000825ee50006c21d76801a41c649003180802d4d001ae083424f713400a60806053008250801202ca54002a08008f9021d68800e08152f300016c800a0800373011298803c0529b00072080007f09fcfc80b4b281a400ae0938277000018806608001010357e4802408001077b878480186614dc001a0ce1d00012116474000a0809fb3001728800c0456000014080264b0bc6d880520800f6b0012b4807e0832f3b0005e880720800f6714ba4c801e080760f0014888038080051b12f2d8802807c2d801da080007f08003df03b49d004499de1400663a8970001601a75400060808df700a848800c59a90000420e3664000294fa48003007bb6801f009aa9bb0000188012362b8c007a02092000be,
  0x80835700a594801c03af2c003c11b884003c0562a40006080003b1d1f60818c08046010004c882480873a3b00005880b8dacc28012c048930000601d0040054082072f00159c801a0803e5701d458802a0800ae700871480303ea49c000c080014b0337348040134dfc00b4080024badb40480263d9378002a2bbfdc00220803c5b0083d080780818527000d808392b2af3c004805e5bc00120ae49a5000008803c08001b7198970805808007730c91808032206c1400760855c2500003081d09ff4100058083c4810005a0800e7a03ec0024025a6c008208003cb908aa880025a4e640010080135700bfac80560667e80154bdcc0000180801aad000990805a080028d20040c8174074a54000e0807039000a18802403877002b008068ff005c1081c818dc20000e0800e2725f94c80180807f61001a8c802401b67c002a5afb680004,
  0x8008bd00e244801e080068317cf70807a0808d9b001f7c806c02038400520210c0001808001cd4d09108038032d200034080205f0067f880244ec45003c0080026b00cab084bc08015cd000ca8803c08005ad232f80803c08012470094988008022708002e1fbccc005608027c50992f080e4080346d000f58801008012410075d8802c0801d69001030801808008dd353f80805a080025700d3e480122d4c18005408014bd00b3008006080003b1351dc802208007c9313ef0806008001e701fd1080120801051000f9c807e08000bf08000e5057931001a2650ac008a0802c690011c880100801381098a1880501c2fe8007e58422400dc123324041455d844008a080062bd9c2a880b046452800780a3c4d7000008800a080077960cb04802008014330028dc804e031e5801ce0800aed0966048082080a49b000618802635590c004c0800dfd002ebc800806e98c01200206d40012134ae00006,
  0x80684b000924800c08055b1000d7480120800dc90beaa080e608013ed004a2480840d1f84001e2185d0001608055fd01b474801a0801237018dd080b20805a770078cc803208001610d097880420853f8700002c802e080062f0044e8805a08014e30265d48014ba421c0016082c8ed0000c0807e080007108000ef09a8b501be0800b4700164881f814e3b805160524a400be0800c3174af90801208004cf15a59c80ea0801e4d022c08800c04656000080802dd30004f08016081ac1d0002348012080031d071f4080260197e40064081b34f0004ec801208000a708000bf07d749005608024670012648040131c04000c08005cb01da9c80620800083024280800c491d0800541fbc400004080c7f9000dc880360803701000da48014435344036411117403c2b54e28012c08019811f3e808060080005308004810863c1002408038dd00d588801e02753c000a7e5d18013a08005d51325ec80520802ba9003b10800c8b18080006,
  0x112270008a081ee5300008c80820800923003408805408007e14fe6f0800808002cf0085408016031d64002406a554001e080425302e9508044080310902fcf8801808001bb812bb8800a12135c0008081e34f00008c800a0801b6b00186080720800c250092648056080013308002090122f100285913c000360800cf7006b04801e08005570121c880080823efd000328801c08001fd010ef0808606b9e4003008014e701feec806ad70f70000e0809f7700ae048076080189b005b6880200a2addd000008806605cbe4000608c410005805b140001821e6d000ec0865af1000148816c2c9ee0012e08007790a5694803008132d900011c801612af38001e080329900897c80aa081589f0025e88400080092b00472882820801c55026c6480260802773003008800cbd3f80005401caa8000a080789500929480320888e0001285f15400061c09f0007e080238f003b8c80240803a3100049c8028,
  0x8013670a652c801e10641800a00e72e8001e37d5d4000e08005db58df30801c27fa08001e08000830d0fec80de1713c00182080440900bd4c822008061c002c054494000444067c000298f10800403b7558003c080044900c1e0803c080089f0111a8800e08146f50001dc800a0800611022a2880b008005150121b88174080f7f100091083d208018ad000c2c800a080363101045880380805eb7004798803c07bfd000220801cc918df5c8060081e92f0017f4809e026a10000a0724a4001208009ad6c02288018080b387000dc880182434f8001e080332b0021e4801a01e9280088100ba80030080fe05002ce8803c08020770029a0802c0f474800a00800de70164288006111c840060080001f08006f70ca59d00800834223000314804608001c93a83f08024157008004a08006d90074b4801c080c8e70001a48054034ee4009e62e358006408105730008d08050,
  0xc0aac002408010850760cc800a08001bb0126c0805008017230097a080060384c4006a0800a67748ec0809008001c9676320859c820e38002206116400080887ec000607d7c8005401ece0002e05ce14011008017b90038cc816608342910000a880f02accd80108082a8c90000a8800c9c0570006e1ab5f400120800fd1026170800a1d8104001208007c3053778801408015bb0c78d0801808090b90005808012070244001623379000300800e17005070803e0800c5f001a14804001c89c00240d4afc008c08cc6a300001c800a08000290800049146ee1003c08034550033d8826c09122190000108210100006736e17082280803df300aca080ba0811545000884800407c80c000608000590800355076099006e06589c002a180a28003a18bdfc004a080019103f56080b8080009d0282f0c03e27130c00401134840012080490d043890820408013ed00ece88002,
  0x8004fdb8b038804203577c0028081039100318c80120801b9d1b82208008207d30002808014a1028c808002cfbdc4008a02aaa8001c05a210000608001af01b7148024c1a12400480ae834002a080521900f468817c0818ac7001c0081800800e21031d008162080360506e164813808004250098cc806cd4bfc4002e080040704507880d808002411085b8803008010250354d880306f3d0800145230000016080100300aca4802a02208000860800359011a8c8022080103d46cb90800caf7b380050486158010e01a83c00041d424c00ae0801d69000cd8808028ef380144080d1690017b0803a094644009c08010af05d21c811008050290008d480cc08009d9837f4c8130080217300125481b20ad65e9000008801c5444d00048084726d000180836c0807489000318801e0808eaf000e1c80027e0dd8000c0800347005b708046080986b00dcd4800c2079540008,
  0x8221e9000b108026081b14000a080006d198b1080cc01c6980038037258009417b5c001ce080055133ed0c8084080027700f81c80560844bc30000d08004547218001a08002ab1522ac801045d41c007412749c005208020b10642d8803e3c401c00064000002af3714c01808152470009d0807c5a352800025ff9ec01240d5654010a0801247004c8880ea257cb402dc08062950008e4809408c169f00002480080801e010007e4808a5615e000224ab404001264ea3800140848ff100005080044a1408001e14f8a4006e08763370000d080400517b00086022b94037c01cc5c00060800209083220800cda7a98004401c0c000900800fef00d1e080768c559c0012080003d08000530548d1009e02558c00241313ec00c408001b11c938c8096080455501df88802c2dad00005a89266c03b208026530474788008,
  0x806b5f0036c8808e080061f00f83480480800593023ebc80f208010c1003ce88004080356500540080b40806a6901c78880140637f000f408002f903cdc882d20265f4053a8c9ad00006080430f0007ac80522ce5c00008d914100018080467b028b80800a08006cd7b257480440be12c00a008089b90039e4803c08049d3015edc803ebd5d1000520800cbb00207c80140800b2d4bc17c80280801a8900294c801a15b620001c12de18000e08377090001fc80580c09cc005408000672d654c8006138198001e97c3a400660815cd70006608044c7da08010c0800599604200804808004270b04f0802a080045d08007b50054b5007e08012bf019fe0814c026bd80108080cd09000ab88042066cec001208028db003e90800a08008290e8df480060254d0003807b5c00064080151f1bfbe8822e08cae4043408005f30ef12c8006b3d3c8000c08088f300119080840801471087f88801c,
  0x78320004e0975340018080052f006ca4805201c4100032089b7c0004020d2400180804e9100165c80f008001f344b32c806e080028716161880520b7984007e080045d2a93d880c608059990024b480060805f9500042080540a2d3800fc100001110000290e4841000288c24c001c048684002008097d3010b6480d24496e0001679e54c000e080227f001e888022109e54005a0490e0004208001af2d0bdc80060800fe9005df0804208029230bfd9c800c080079f032034803c080226700291c800c08229c00060803c71002148802a08000e33debac80240800d1f08fc7c80480800f470896ac800c0624b4003cbcaf24000602c130004a0804e1900ac0c801c06183c004a493d300006d96dcc00040808e63005454801e086f4810000608012080026501148480205c5eec00d63db9300072080018500cd5c804e62e170000203223c00ba,
  0x40da14007e08009712404e880a60805315012fb4807e08010c9003cf0813e04746c000c6a9d34000203d808001e26d4fc003a2850780174080307d0354008008866e100490043410009c08010fd3068e8801a5e7e3c00120800bb900364080544648d800420834efd00013c8064080314507b48c80c2182e88002a0801c4b005d74809a0252c0005459cb38000237f8bc0024080da150004c48052080307100ae1880264298d4008449a71c00420834ac900053080480831193000140801c08159130006a88038189118006a084510100030c8078cdf35c002608017d518a558802a0863bc00960801fbb0011a8806608004d50250548048080337f002aac803a49aa180032081807d00013480e2080076100d8f080b053e0900054080074f01ee688006b586ac003a080015d00f048801a32e19c00480800959027ca482d03be44403a2,
  0x12081c000808013eb037ab4800429f49c007467bb3c004010000710d8564801a04602800040803bcb00d1d08018080ed2f000c00802a07fb8400f0080006115bea480360802231000a20803c5eaa48004e0801fff001f7480140800eef015cec808e37f6c8001e1dadec005a047b980030080006703dae880801b497800227adaec0038c855dc004009dc74900000c80c8085fd5f000044801c080276b003c6c80bc080f96100076c80d0125db401c408001cf044da480fa0802e85004038804a08af7dd0000748006080063d077b78801c28fbf0000204720c003a080d321001788802a0802a25011b5c80787c72d40350aaa50c009a0803e57000e4081100800b8d9b6f20805808000351b2070801e0272340002445cd000280800d3f058da0800e3d1a5c0010080224f0037d480b0080c56f0088f481c2586c4000120814f3b0021a480220800b5d0214988032,
  0x80d0a3001b8c8042083701b0000508012977d74003408081df00a1048008080042500c79480060e1a480004080002508008f906af2100c006d920009e080063d26a47c808808466b10001448162085f7a1000030827201a70401501937b4002a0801da7009c98806606b2dc007608000670dce00800825e4f000760810ec1002604800c1cc884003c06ea3c003c080040f56e794800c30a65c00085fa26c03f408001fd0683dc808a06f2e800ccaf41c0006808036b900155080041374d8000242742c00304bf6bc00482e919c001c03c8dc002413d5a400381685cc00040800a39012bf4804a080122304aa28803c760bd0004c55e408003c021f60004202181c00e4733b6c00200802f0508630c80b80e4204031a08075f50002508138080892700394083c0b131c0006c051c0800960c692c0028,
  0x7e234001e1eac0800e6057d3c000a080585b01a838801e19b0cc002601a3900048275ec0002805aa50003608122e7000cb4809216b5200076080425500da94805a080038b025740806608bb3c018e5d813800a20801279006914800401a31c001e08017230044108074083f8530000c88036080c6a900016c80ea0d1a680126100ad4017a089aa210000288078d8dee8006408063d90002d080120835dfb00057c809c08aab3700009c8012080006508002ef030e11002408281cb000cd8801e080015b18003c80062d8220003808085db001a90800c08154090033e88052088dc970000fc80300800a1f0627848006955e7804c402b180000c0a9cb8002208003fd24fd148006080493d00ddb880182c58180008046f1800dc080025f4793a080480801edd00303080720801ef704feb4808c03e0cc00425c9bf0003a0805c8900b04c81ec0b453401b8,
  0x181c44013808001c12b803c800c0199440036080864d007bd8802c58c030006001ec5000fcb3828800a0b3896800e008019810060c8802e98c2a4006e08023ad0d7e60806408014712d610881b20820575000094802208008ef004530801e035cac0074080080f00901c802208004cd007158800608010b10042e48044080015108003b3036995000cc2a6bc005a080e2d30019b8810ca898700146080067901c0f483340688a4008604b0700100080010703e550801a0803c7100040c801033f57c000c080071f87bd6c802003ff7400dc0c2f7c007408025b100f7e4802897e1a4002695db780010335aa8007e0a73dc00e408086b300a37480aa071db00036d0772c00ca080006b08000c704e271003208846c00287f24a400da080080500dbb88078080034734a6a881fe0818b590001e482080800d6901a2ec81aa1f4bc8006e8a38140034,
  0x801ecb00dff8806e25bb6c00300800463003df480e46baba4014e0802eeb00fbe8829a080031301335c80c2076be0003c08019a30b73e8803c080aa35001c90800c0825ef7000c388168080ae2b0003f88172080075700234c8092081787900014080b2077154004208008715932c88032588944008208001fd080025101bf91006008004a3018c908048080046900e46080de04287c00920803fdd0015408016c5102400320803bc30015d08060424990001eb80d14002408001d312b33c822c0e5ac4028a0800185691b80801eaae9ac002808000a7080033b0d6ca500440feb340022056da801dc211eb000a6080134500615c81ca08005a7006890803a0a3a3400260800e2f0104908028552780005a04eedc007808000438c2014802408000c70352448050021614001808138c70000f4800a682d700020080014b012070805e28742400361a5488006804592800ee,
  0x26eab000160d3c7400380808ecf001b9480961000053049598800a10791c005408a25ed000024804a18e078000c080236b003200800c4da6c8000ab88bf40008080668b021df48036026a0802da6f216c00141bdb74025608003f1005d90800808222a30010408012080023b65fe1c81300864cc00062974b0005c0800737042158810203358c00c408000c103902480420801ad7000f7880020566d400104b540c00b04d4c1400060800b8d0411b8800c08002836d9640802e01dd9c009cb2911c02ac08011d10dd99480ce0e4328002e080238311772c808c096d0c01c20c7c4001ae08006a10021fc80a41508b4000414eb6c0060080af2b000f6c806c2004fc005c3fcb14003a0d25d0002a08022210017c4803605d9f00038080088317a2608028d5cd50002c4135b8000a055be40036,
  0x80010f0583088038035338003c080003555d1508006081116d000124804201bf8000660808a4900b86c803a0800b1b006cc080020800347025dcc809408001990800283009f25006e081b7af0003e8800c08002b3cb2ee0801c08005ab020c88805008008e100b1f880820610bc002001c4ec006c126c7c00a00801ddb023ab48278083105500007c821a268f6802784f3df8003a080015100ea9c803e08015410370d8800631811c0004147eac001e09807bb0000188002080007f08006fb03d2dd000608029110020a880160801d7b0089ac80440800b650055b48028080c065000384800c020dfc006209d6e8000a080177700a884803c08003fb048e7c802c144694009608002a51b0028805a06a094007802212c00287a2764013e02920800ce0818215000a0480b408005fb0647ec80700800593008ebc810e0811c8020c0815b1d0004f0830a11fd24004837c824006c20f73c0032,
  0x8010730020c4804a1757c0004c08949e100001880aa01e8cc0394080022333d254801403fee400de080015d071d58800608bc5af00003480184d5d5c0058031e84002608004c7522370801608004693b559c80a4080013d59d8e4815408004d500b15480380f733c00180804a810026a4809404aa84002a0a52e80030106ed800de080026518a2e4803608000c70431d080660800b1502772c801208049e70082e08018b5dfd00026080006d7287c480040498b4074a1a4bb8000c0c9930005c1a77880028080003b094218808608008ef0e8f5480060801f9d10ff30801e0adecc0090087d51b000184805e0800f67233718818628f584003208007eb001f78804e16a86400303feac4000c78067c00360800eb9000f888010ab2e08000c08003130302708014d07f480016080050b514bfc802c08011a500146c80520800dff0cb7008080080041901c4008004,
  0xc5b05c001808650530000248054080042d0372cc804a0800025154088802a0800ce30035b4807e05cc3800a80bd11800a60802b1300081c83c8080009701d3cc804808026830049b4812002fd34006a0800c950049388002080003b371a04804e0805a0d0002d88006159034006a080002f0af578805a08039bb0512ac802a12dfb000140808207000b4881b0080a7ab006f8881144586c0002a088e72d0000348006087f9a5000160801008002a100d74080060843aab00029480500216740064080030500a17c80a83899dc004201f7580018159018003c08008e194a2b0803e02399c00342b6aac006c08057b50005dc801ed4e24800144c1170016608021fb0595a480180263ac003c27e8d4002a08001e70f32e881620802b6f0013d480061d770802b80f0bb800080893713000038800cc8a500001226560c0048080011b00fd84806c87faac0010,
  0x817ab90000f0817008e2b89000010806608006170097f48036ac436800640801d6901689080267f75e400240801b8300085480041b5694009808e016d0000348010080014b0e4264801e080c7ff00052880540800095041d00806e0825cf7000d0480600800515003cdc801608039dd0006a8805016cb880028080019904c008807e27012c00920808c5d0063588036085ae410000ec80e20800c3143ac2880621ea91c000a2b60e0003846af90007c0800a9901216880fc08015c1000fc081a008003a902468083ca080047f012c3c80029288880154a3dac0001a08002231e5314804027db54003c1c802400080803df300a424801e02c678001c0802e03005bb0801a080690b0006dc80e40863e210000c4806c33403c00a00800dc90061bc80183e0fdc006204f348005a08047230186ac8060108854020e03b74800140804831016bd0808808019a301e3c0801213c614000c,
  0x8001bb080023b02d89d01da080247f0013d08378084aa4f0000a08058b3d390003c026da8001e088298b000024808429b56c000e0803023000e48800a08018f501a3ac806c6f522c00147a6e340016080178d000af8803c42be20016801977000324bddec001808002bd02925480643a286400480800c25266664805404babc00302887ec00080c7a24008e08005e7003e108012abe8d4000825357c01ba080099b002508835015bb1800420ff32c00ea0a0d515000010811a02941400c6024ad000e8080c57500924080081225700040083d8610001b0807e56feec007401b1cc00644cf56c016e0f1d880014080001f370000801c080023307e678800e0fe2b400160804e79012d808018331a70003608a5f4300005480b6080775d0064d8801e0dbb0c0096bd09b000d808a36bb0000a080a059d4e00438,
  0x8015bb08a228800e0800d4f00370c804636b7c0000635b3bc00140801eef097b1c800a08004ff016a58804e06194405667cee3000400800191039f908008053b0000640800e2101fd58805a0800683acb4148012080098f631e60800c08058ff00463880200802275000718800a431c4c001a0800329080038b015a4100b410524800469c6684000e080025708b490801808010e70060808016080004f07ea2c80800ca8ec01f808003e5023b84816002f9dc003292e7c000120c284c00242bb004002e08e0980012080025701cca4811401e15c011a0800133080042501141900020b339c01660804c4b00052880480847da9000498809808038cf00060882bc0500d0005608000b3080015b087eed000a07a670009008002830314d0804a100e5c000a080004f080038b11ed29001e099033700000c807e08002c5015510804e3c8ab4002423958c00140ed8ec007e25f7080072,
  0x8007090314108020077bf0001e1281bc00160801a69008718806e080020b0390d4807608004690b310080a40800c912bb668809c3bf3800294088e525000028818a080064dd2cc5482a812ce8400580801f910162e4806c08054a9003ad4806e08002bd080049300b27100941159f8000e02732c00522a4bd800420864da500003c804a08012cd02cb10805409a02800280804be3029e0880361e6a5c001a08012bf060308818a08047350005c48008a389dc000a1296c0000c08001919bdb58803e77fe64006a14f4d8009e080067f0d6bbc8022080238f001de880140800a6f0bd250833008292090000b082c808008ef45e340803203affc008e2efbc0003c0802f4100b41880601646e8001a08011a10011d480b20850f030000308050084f16f0001f0812032bf90000a0801a2f12b9ac8002048268003c08004cd0d6000801208e146900006480041d9244007e0800373006f188078,
  0x8005ad28e96c800e0800617688ac0801e0eab6c00340810f75001cd48054097c440090080044f1f39bc833603d24800c80728f800dc324420015c2a1e48002c26f7b0007008007792bb1b080bc080010f00f21880424145fc003408017b91b402c800e080085f002930801897df8001300800a7b037b6080207f64e00046aecc54006c054d14008acafd28000c0800a49b529f0800289329c003c05595400782e7b0c0072080963b010a008090080819b002360826e08079d900068482e2080023b006b40807408001a50106e8802408088d3000350800a080011508001372a989500444c07cc00109c31a400e0083817f0005cc828035d45c00ba08000ad080015111376100380800e71206a10800a3c0c9c000659f0100050352e10005a080410901ee748036095bc0f000010800a12693c000808004b100824c80840803745000ac4805808028c10026948042,
  0x8012af00c3d8800c029eb00134080064922bc688154289b6002c65dc0ec0064124d0402063c3e8002d4080521f00172880680804613017ca8804003c048001a3f07cc002e0800a3d0566b8808c0803c4f013be0801e7194ac004002379c001e0841aa90001988032788cbc000a57a3b0001e6c68040002044ed0000436eb9800245bf860000e02021c000a081810d000bd080140841dd70001288040080399b004f6880b608000bf08000df03091d012c0806155002a44822e0800ae50298b880280800c5b0021d8804a08000e5080017b2a79e5006c08cfb41000014807009fc240048167604000608009f52f69d080322a45f4004608102ad003840804e08021af03f11480a20800133192120800808012530019d0805e1448dc01100911e4007c080092f00b81480c22d94180024098326900001080220846bbf0000848002088e87900003880223384b40024,
  0x8778d900014c801c34dcf4001403770c002e098817900001880500a37f8007e080e9b9003d6c801e08001a300ab108058080035b17e740809c08002a508004b1007309005a0800053158db4803608002bd005a4880f805318801680549e801e00806d80342080139d2bd5fc800a45f3900030080283f00acb0807408176f30000b880160800095080065b025045002a080013702d678800c09bbb0003008033ad024930801e02546400b4323f6400600d626c006e1645f0004c0804283017988800e0846e8900004c80060e49b0002208002950c8454800c080179f00111c80a818330c006e427a18009c0837ca900067080b816ea20005a41cff40006109b600012080103d045e64802a08008210a26a880180356e800600805fd5004cc8803c080565d00324080420800191080028103186d003c108eac003608fa31f00001880620b48a400101626e40014080120d0025cc8022,
  0x8000e5019a64809e8130b0002a41493400460800239080032900e1f101263cd65c036c058b2400f20800ed500fb98803008025cd001a18803a080594500060c802a0804b6502fee0802c879e78006008171e50002f880a0080002f080004f063679008c08002dd00b9508084020258001208015650a191480180800b3f11168c807206ea1000068728cc00461c2288005604fc54003c0801871000b2c801c2a2d240014081df450007248010080010708001df08f395003201d53000be1652040006080006708003590f5f290174080019102f2e0800608006ad028e3c8066080a0fd0017e881da08026dd0113f4824808049ab00703c820e0800bcb04ef18801408032d1001840800625cc0400122753b0013808032a700fbe0801808013570026b0805408001670181588018b8b2680010080030102e1b88018530748001e08008f50036fc807e0801c4f01b750806e0940f4002a08017770015e080220802e0d00fe7c808c,
  0xb5be40012044d00005c080024b00e678802a94e11c024408030fd001fec80624318b80340200bf80048081215d000228800608027a7006b948020b3e784001c0df3a400144292e4001608031c7005940802008041f3057880801e2eaf5c000a2aec1000080801de100a5e0801608001b102250c806e08000c70800359013a4900baa37b04002811b0d4006c0800d3d003e04802008008230068ec8016027f90001202754c04100800dbd208e4c835e08003b936b85080f005d210008c02b7380024071b3000d8969ee00018080d77b000350800c42ac4800188e466800220800347007254800607201800d271c34c002608c96d70000388042080061f02b8dc808201d0a0000e080051b32ee7c8012089809f0000a0800a08007bb21ebd4801e08001a311da5080081abdc0004c08001670138d8801e08023d50047c4800e08012b5005dd08052,
  0x80f1c001408018f500e174801258d9500016080075700993c8048426f8401a41f71b401400f3f7c00ae080a4630001f0800a0805b0f0021b481220eb2e80016080139d057d8c803004c6a4002a0333d80032095164003c0a5e9c0072080009514b9a8822008106eb001a5881a60393dc004099ed9c002401d6dc0116080019900ff8881b4105c3000260800cf10512cc80343fc05400120811ea3001188800808007f7253bb8803a0802923001d648372093210002698e30c005ec83b9800664f4fdc00080b974c001c08000590301ec80200800d2d009274807045a5fc001e027288000808006d97f2428804608025f9000fe480380800f4700bcbc809608013910012808054033ed800127076b4005a08000ad64960080f0300520014209941bf00000c82f004e0f400360857b000102297700006,
  0x800f590052d080cc0640d8023a03698c0058080751f001254800808003552679c480120967ea900002080220804a81002ed4810205bba8000c400bc0003c08001cf03d00880080800c07a23a28808e08a9ccf000054800c6dd694001e996e88005408001370278a080aa2aabc400ac0803d030010a480da04ab40009608001bb00c8bc80640800c0b00162c8006a6cec0007e080183519689c8044080c665001eec801808009e30cd60c801c36e21400140802665030a0c8022029f8800300800445363348803c0810a7b000b10828803a980005008001c100c9e081680814b79000410800a0861b4003611a39002ea080280700445c81624835f8008808001f78dcc78800c080013d068df0802a081622300027c80060823de50004b080800752f0007e080cc5900232c80ea1413a0002e150804003233f6a00028276d50004e080187d01644c802a0385200012,
  0x56a7c003446a31c002a2ff82001084929900048c50d00008c02438800129e1ae400780c7e8c001e3d6598005408032cf060d70812005cd5002bc01d53800f0109b18004a503ca400280270e400f831acb4000c034fac005a0d7a380118120cd801941965200010065c40004e08004ff04ce5480d2080654d00030080e60805ed900e8ac804c08036d1003144801e02e0200002080037100d804807608a1297000090800668085c00b00810bbf003afc802a0801df9083a1080fc0874e7b0000e8833a08f814900003c803e7bf83801fe30616c002409271400b8080004f08001df0446f5001e0a36c8003c080187f05ee6080260196f4000a054600012c080b327009858803008001cd0193f880180f7f38002003599800240800137080013910789100280813c930003c083205000002d63aa8c078,
  0x8007c30035f880100800f670d07288086114ee4000608011ef009bf08070085707300027080660802fcf00069c806208085cd0004c080d8080007103031082b8080b62f0002608384080191b06293881bc0812c490003e081080827dbb000170800a0802c39025d1c800c09ea22500000c8008080035f00f2cc80a604db0800180527280012141d7400080800ae756e01c805e175878001e0523d4004808097390078cc80420805683008d188002080259d000a2480580809575003b4c80780800d85009204800e1f37980006604a3c00220800ae50038e8809c080002508004251d9bb1000201e94400960c90a00462a57f640004080022327726c801e080188f002a18806008393d900004880a81f2f18000c080aa5d000630800e06dec4001608005cf0063d8803c4c2930001208038d7000fcc806e080011500d4b080b4086a0801a80dda48012008000fb08002d7022b7900200809c6500f03880287098780026,
  0x8000b508009c7014101000853c9b00054080562300d6b880cc08007610044f0809a79b17400da080f94f002eb88094134ee00018080634102691080c01a6250001808109f7005340800e0800649d83a1c8012080042d01dd80801608000c1128ba48006080e1fd0001c8801a1ea0cc001e08047390029988040080006508c268803852d5d8000408001f30bc0a0806eb7932c00246394340030081d9b30000ac80f6080276b009710800a08005cf002a3c802a0805171000528826c038090056e294dd4000e4e0178000461f65000020a14c6900001480160802e19011100800208006b9008bcc8012080721900056880c408a0093000030802a03c6cc00260805fcf008990802e0815db1000e94805a080071f963f6080bc080002908000712f48c9006a1689b40020043fe40018843644001c040bcc00d8419034002a11d6180008080ca01005158804808007271452f8802223c604006e,
  0x8000e3259014800c580ddc00902fa78c03fe058b1000b28df2dc00480805761003b4c802a0823f09000a08801208001a5c8e3bc80c054cbac009808136bd003f1c80100803a63031a4c802604b1e800400802beb007bd8c0b60811a73000f4c8280080388f01353c80087496e40024080de290001848018088618900001c800a08002a19a70a0805a0802c0f000cb4806208004d5019d4880c620b93c021408151e5002094832a08000fb08001b70628e1008008007cd010120804829eeb0001266e8840064080016704b78c801e08000a73a0f688018080070903f168805c08011054325c08042080010f0541dc8030080042702b1cc81d20802ea3012858810e0802c410019ec804a08029d5001be8801603bb1400300800aab0018fc801e08054f7015840801a08003fb0071448030084815b0000348046b7e820001e0d9494005a0802eb70045f0842e04942400420800f4328fbd0805e0b5df40008115f1c0142,
  0x8002e7a334dc8086b0f5d000040800641005e6880480805383001ba8805c08036d100a8e08010032940006e692c1400340801c8d12e88c805a08260f5000078800c0279f0004411fbe80004081509100012080a80d0a10000202767c00300800329006c74803c08002ef1ec434800a0804e67023a6080d40802027038cf8804608016971faa2480560803ec9023000801e08032f900e2cc803c08001eb13408485e8083d65100004c803c04661c02e2080001708005d10b39c100300800e9b0050e0806a081b01100008480626eb9b80066cf8dbc000408016550019ec805a06744000140ddcf80022081b99b0001bc801a080044500cfa08010081b6dd0009008030053a600002080803f0082cc806a1a37180008081819d0003b8800401fa100024b096e8002a2674ec00361df388000e0800a5710424c80466b0a00004801ea50003619d93400180957fc0018,
  0x8005a7bb7ab0801e080027705515480be0903a8012e08001510453a4802e080082705ca60801a034f4c003a08038ff000af880da08078fb0028648012072fa0004608373c100018c803c0d638c00360800df32716b08006025d9400140da8c4003c08025cd00434c807c0750fc00e60801a87003b00803ab699dc064208000c1533598803ec9d42c00123d1b78006c0a04b000224ad7a400080470b4000608068d7002630802e071184002608008c3002708800c08003a1004f30800613234c00120812701001640802208007f70049ec8050025d8400520800133080050b00de19003c08000433cb94080540b1798000e0869b40030080077900283c803c9bfb0400400a020c0224081b4e7000614806a08240d7000888802a0866a930001a4801e0801df9003a98800c0da0a00026ce10bc001808023c9000fbc836022aa6403b217d8400042,
  0xb9713000160800061041d8480a21490a00012080983b003f0c8002082538b000128809408001253b367081080802345001ec084046ae7b8017a080187d02ba0c80120878d5500002080060fd184004c080835d00038480180800b0300530480aa022928016e0578b4014a08073c1012bd880fc08070c3018070802804b9c00042080050b01c6d4804a08004093aeab8800a080112d03815480240801e1705f4cc80684c975c00a20800fb500ba28800a020c340042080059300db60800c3e998800060800b5706e5d480a2080c82900016880848b6290018c01ecd800c802e19800e80800cb9006e2882460800c91264444804e080035f33c1b08036080101f00ab248044083190300065c800651c0500010080013d054b1080560ae22c00460800dd5005a7880860800dd323fa5c81000806c0501f91480a20812017000138806e1aa57400a80820135000f6480180759ac022c08012230052448032,
  0x819ee9000a38809e080018527b08c80305e67a400104bbdfc000608001af02c1f08096082c44030e0801aab03c0b8864608004ff0206c4805076034c00040ec994000c09371b900000c800608003a100cf3080020832b9300010c801610001b10c16e08050080002f080026b04c94100180242f0000a080017502be3c80600800517054834801808016a900687c80381b1e2c000608028d5000cd080360547c4003a080d235005f70801e0805ec006c13f3440012047e380054080095508643080300808ce30028508078a6b300006208044510038b4801808005112737dc816e08137e700281084f8080021d031c4081180803e0f00483081940801979159a588024080026901f5e08070080003b08001c12baf4100240800a6168e518800e128d2c001c080e0350015548012384c00003608001390159e4805c7fabdc004008003370195cc801e080b28b0019e080840803b590006188032080747b0123f480043c7884000e,
  0x4a3c58001a08036bb00043c80240820c4b00089c80040805b1f005fac802a080fa9d001ef0803e080321700551c80489aab0c0006080027700b4c880540800a13008b7080ba080443b000a64801c08048e503a38c80fc08001517f21148020080174100a28c802408046790453c48046080052900fb28803e149b3c00be0800b23088c208002080037701fdcc807e05c7a000483d7a700036256eac005a044dd0002208004d502a48c801e08006530114f0801e01c11c010e0802987004fc8836c26d240002c08012730021c8802a08008f9021c8c8046039dc8002c08033a1004a30816c0801f670101b8806090f52802060805bd5002fb4801008022e501b27c802a08003b314cb98802cc0d6c0001204268c001289ca88008a956e54009c080215b059aac805a794f0800cc32e220003408000c501b648804a0800b5d017c8480063833f8001608005cb0197348030455d6c002a,
  0x8008f9b387ac800c080539f0096e480620815d630011008064b05c38004e2ab3f40012080315d034c68802408006c5007ef0803608943c0132080040f01bba080807339a0006008006df00fce0805207f1340036c536d00026069704001c082cd290006548008450d84000408e2fc004e086becd000168813a08001cd05450c806c10649c002e08000bf03cb70807e0800ce335f9f483aa0800ac10ef0e0800c01f718001c1071f000ba024174001a0adb995000008804c021cf000180c86a0003208b174000409b247700000c806e08072c700ec98800a08000e5034d3480360e4798005642c694000c0800dab024d4c8072082ea2d00013080280800c9d004aa080540dab0800f62015dc03d26330180024190b6000384a22100006120d0400180800a9900295c80a6080075503040884620800751002d848002080402b002060801c,
  0x485c4004208001bb00d54880120fa89c0018080206301a4548030080122b012cb480180800abd03135c803ca54c5c003c024114003c0801e2f0147cc803819639c00fc07d2c4008a027010012602b9cc00cc08010c911d2a4807e08000d312563084ce4ac4a4001c0381b4005a0a936800240801ca50008a0801e080166d088df4804a42a550012a080006d06b274802a0c14e80012080004913c02c800c12b7e4001e06705000780800dab001440803819f5d0001e03ba1400ca08001df02b98080184a19f0005608479c00be246828001e07cfec011616e1c0009ac6a0a4003eba5d50007c0311e80020253e8800940aea5000201ca750017a46a29c04f808260d5000d0c804004a604008ca68644005e080210d027ca8802405fe5000260804640064,
  0x8369a000560766240018d9525c004c080010d04bce4803c080181d037884809ec4d698004c0c4e6000ae0800095068244800208006c528f280800a0801f0103096c805a08002ef0453a88086078b44005a0801565038db88046025bb4009e5407100016080006d08000ef03596500ce0800a4900426881d40907fdb000040818a2d20dc027e080013701ccf0810e08001b175e75c800a0803067014280808a096b52d000024820a0800053080006b02ce99001e0842ec500003c800c646d94006608013f9095b68802c08000b508fea0803603367c0006080094d056d98808e080135d02088c8020935fd400460259800026095bcad00001480300800b9b0019cc80520adbb0002a08001ebbe0ddc802a080ef270002b88026074bf4004e1f81a002ec0cbd78014008001b103a94881684bc778005a08210b30003a482220800175052d8080f60395bc00220801e3d0939f0803608122350009fc8024,
  0x312ccc000e0800af1004648809c080020b6a1c50806a08000ef080017501f3ed05580800119080024b085ac500f20800d8d0e52688022080378d0004bc800808010af009224800a08056ad0009c0800208059e90002d4801c0800557002c0480300800757042144806608015cd0028088050080253d003398806c2de56000549006e801e6ac81040004080463d00066c809210cac0002a083784f000044800c2df8440082aaed700038046d200030085b44d000080804c0800617008a18804e081c73b0005f4809608beb1f00006081400817d2f0010a0805208031ed00d4c4808a030a080014084dcd70000408048080008903943083be080164501581c808c1e31b4005a2f076800580800df300bce8801808000ad018cd880420800af10024cc80540801093079c7480aa073a6800122bcb1c00fc0809ebd000464802408018eb006cac80e410e98c008201c5d800cc080008b08000f102a541003808012c10021b0821608015410698448142,
  0x8c6b4005208002830b4bb8808608014a101f31c8036a64e30001608f44ad00003c803008023d500b394802a0801d71015270800e0807e0100cc7c801e08011ab002c4880600894b8003a0800c2500cdec80480277a4000e0801871039ae880a00618a8001208002570164c4816e09f5f8900001881440800239080043f01afd10050080026501ae708288080017501d420800410f008053cc76a20001008004090cbac08018d5e310003228f6240018021b3c001e01e2c000b4b17f480010080149f014da88018088784b0000a8801802aa98000603330c004208002650800347006a090068317668005a0800269aee90c802e82f33800120c96cc007a0591d0001008058030002d0804e08053fb00d0bc800208001af5b47d080160550ec00bc08024df02948c8058080020b035a3c803c0801ee300237c80660801fe7005b6882469c0564004808121250020ac80140805b0f00b7ec8028,
  0x805ffb01fec480a602fdd8000e07c48c026a184fe8001ca935f0000c08000e502659880180804e5f0231788024053160002c1e5e18001c080015d00c81080a81377c00138080010f080062b010891009608006fd04d85c805a01fcb000480801229029820806eaa138c00280876e400720800065069510805a080058121da6483f826b514003a16c96800141964300012080264b0028b48016061ec000020806193002ce48004080f4210006fc807a0314c000a2083e0290003648060080836f00fa04819edbb300034008035bf000480802c08003773a06a88034083f4000a80800fa7011c7080029f446c001e0f4970005208051a100f2dc801208020c3045588800c08760f90001508020446ad0004608001510b7a8c80421b1200006e076f8400660800b51101a3880a80b7f980444080881f00b38080100802c0f001da0809c09debcd000018800e,
  0x804b430026708014080337f09044880760c8724004a02b1a8004e082b439000a6480520a510800a808901c700007880b60227bc00160800b51007f2080260891e1300009480ee0800515009b28804e080195b09f8dc803201e598025204190c02222a7ff00034080023b040b7882ca111a8c016208001a301f53080200813991001c70801e080723b0038cc800c080023b0152bc80060ec570002e1a49e4005a080c7cf00396080180805455008fd080d84c908000084821d00012080363b00cd3c802a08009d9415c28804e0cdab4004871f5940012a65658005e7612d400060801e4d003de081ec0802ba303ba78825a01d0b40024080032b0af2bc803c01b5bc00a2081d8bb0001f080b407d24801ec0802443037e708058081b7d9000420802448355800205106f8001875d6e8000408009850031e080180847d530001b080da0800cb33c54c4800c,
  0x8001e7010b9480ae2cc330018a0800b03008a5480380801625000d5481e408017ff002ba48230080031d0174348180088d540012db6fa0008208003f1aefd4480aa42e348001c0234f0002c08023d50fe788804c08005b33028e080240850dd1000318801a08008233d4384804e2b6ac8002e080323500063c801808029e300132c801e044040000c0801cb50341e8802a033d14007e0800b150064988020080049d009178800a061e5400660802e79004f688012082061d00012c807a1394e000b203b8bc00bc9f9d0c0240080674500771485080c1554000279049000a0080d117003d508008080069d008aa080060805aa9003f4480900800eb700f0ec802a08040eb0005e08082080634f007194800e057340000a05081400542b15bc00480800265083de4801e0800061072348803c06ec400146081efe500008c800c09d9240016081cab3000270805a027d140006,
  0xc1f5c000c08012bf05352c802601b8780090045a18001208044230009a4809c2ed7d401744e38ec000a080205f0863d08090080013d080014b2122b10006080a1b700be14800808000f12ed08c802208020ed02649080141141d800460800f070036fc808a0e1bb800ea056c940050087ee75000164802421f23c002208003df004578802c0801a17001910806a0ea1bc01020802c9f00091881dc080008b080080501d0c1004001e240002a0801a2d000da4800e08004070ac8d080640805d0501b858801a08126d70004dc82b608009a302b87880f60800b65014bbc805408007ed9b09ac802a080008901d880806e01ba1c00040800a99c5a894801a0802a13000c0880300b0548008408036ad001900802a08027d10ca004801001f314002022f63c001e08ae4fd000050805e03423c00d2afac10001a080006508002b314c0e5003a6a102800c22a388c008408179e1000cd4806a080aced00a758806e,
  0x8006490299488016080028107092c803e022ae000660805f47004d5c805409e4dc00ba08059570009b880a00800f0b2e08788108101a48001805ef6800ba0bba640068523a74004e0807807000a288004080052f1345b0806201a764003407a664038a0800fb301a4f0800e08006830079dc83d008008bf06a6bc80500800c89009b8c80300802a730005a4800608001e706555880220800925021bdc8002047900002208245830002ac802c0806c2900074c80060807151000d288042082bf8100008c8070080007f13050c8026080016f36d1488040199d28003208596e900004c802e0802fa50057a8803c08300f50002d0807a08019ed000afc80640693e40050080015b64590480b40801147015f5c816e0d9e70014408000ad03c6f88624478280001c0821d790003a8800603114c002a021f48000c027bd0002a080ab19001a648024081656b000ce4804808021350089c4804208002bd008760802a,
  0x8f28bc004004aebc0438303ec4001a0a3f66b00000880dc5a7c20013a020d9400060804fbb0081e0800c080082700c1e880180800fd9004b988024019ff0005202e7f4008a043ff8005c08020270015a080641efb880030034698001e08f124006e0800c2f0506e0800c0a5aa1300000880588ace880054080d2c70007b08150081961f0000f08096080c7f90040ec83c809775400721acdd0003c0805da90291b8800a0451440084096f937000024801401abcc0030389c74002a72d280001c08f070f000018801203cce4002c080043f0e6b34810c38000035ca81c80260200f800540801723002140812a0803a1500171c81b008026ef00456c815203cf58007608006b9004524817c8f8edc00464aa498002c6bb0a000900802ba500098080220801b6b02c4e480623445180058080128f06eb38806608006a304796480da,
  0x9073d40042080061723d66081344926f803224ba26c01f21ec2d000860804d8100529c800c4b21940096080003d05d680800403805800481f18c80054080092b19e0c08044083d6e50000e8800c8925200024080095f009d58805408037d5019c7080a0080e83d0006f083302dfff0000c9d450800789d7418002408004c19d6ec08014083eb3f0000588048043328002a19a11400120800503033c70813008111df000930852e0800fa302cd6c802a08001f70800599017b8100307832a0000c0800dc70054a8801e08023f900608480740801e710127e4803c01cd9c002a0809acf00eee880840e3dd00024080032902808880040804339000540800208002870119bc8036080118d002290802ebca2c400324391f0001c08011f501d748801a14ab8c002a08000bf040010803c147c8800460428c4006e5bdbf00160053eb0007e080028103c5ac817c,
  0x80a72d00024080ae0800df320abc48044086db4300008c802208039e502125882900800869002a58806c0800773004360804608328c100005480686e2d4400d008005150a466481f449ad2c001240b29800100800851006b88804ea7e2cc0014080a3fd00140c80280a0d68f00000c805c082b9390001ac801208009050027b8801e09f6a400340802543062604801e0221880012097ab1d00000c80200e6144009c283afc00a27bdd18001c08a93000680aaa40019602f6ac00780883c0500003c803e037538003a08029c30559ec80180800be97f224c80f85c9ef4022c0800c3100d26c819401c94c01cc08228650000848032080c07d000f988030054e48002282a3f401020800bfb0053d080843a28b80026080349101ef44801001f1c4003e6bbe80001695b0bc00568f8e980048080071f0094e8802816a8c80032080159b000b548040,
  0x80a7d7005c348362264038001e02681c0046080020906cc608006080082747d81c806e082629f0000c88034080079d0474908042026f64008623080000060800dcd00c2b480484652e40054927a6c001205ad18005807c3f8005a04734c0066428d48001e0abe1c007e0df41000b60a94fc005e0825bfb000dc880e408011270b91c081ce080043f0396548164083404b00017c809408002570249e48104084e91d00007c82f8080236b03081c81a601e190003a0800fb515dbfc801806eb74003207e8c80012082df0b00094c8022080006104950080080800aab006970800c061688001c55c56000060566ac000c080428500137480fe0801147007780800a3761f400140801e6d005a5c802e0ed1980002080696b01673c80c40806a2b00144c800c0800745002cc4811a6f7170002008005950043908078336920009c08016250473388274,
  0x82e57f000138802a0c7104002408003591175c481a43c4f74019a0800509018010800cc3eeb8000a08032a700390c802a023610002c3001e80024d23fd000581aba4000420801bd100c3fc800c0848dc0078080008b04fd948048a3419c00800801933056f5480120e480000b40893d67000058855608bc5c004e08121430012f0800808007611930c0802a091634100001c800a080031305416880140800b930040f08028162de000660802309026f7c81c8080be9f008d5480e68afa48005a08013bb00800c803a52533000026947a4001c0816a9f00039c800e080110b18a9588028144468007808089db0012a8803e592fac00b80860b4b0000fc80424c98a80068080033700bf388028db41b80050c62128002408013eb00470080460258e401da0801253064ec080fe03c454002402b484008426b1b4015c08024af001d8c8028,
  0x381928000c2072e0001c25f068002c1ed4f0002e0802ecd00060c8078029dfc007e7b2538008c08004a907fe5085e60a25dc00320205c0001c1d6508002608045d9000dac8030080ae9b005c54800c0fc6d40022080006b034980833c0807e910010088008081cf3d0001b880280853d53000078805a06fe64000208500bd0000b080100360f00018021d200014031568001e12781400060ca6f00034080055d93d0c8802069c448000a180744000890ae3400c00bcbfc00480800a6f008d1c80ae0710c800dc08002e7080041b00f6c100b6080021d03733480460801aab01c818801e080003b080016f0ed86501d6022e20005a080040905100485c2083157d000048804210020c00260801087001eb8800c0800223014b4080a20358ac00a003d7dc00386f599c001013f20c00860332e000540a77280028,
  0xa6ae4001c0833c0b0001a480b40800ffd01352480441a2c1c00181ebf5c00060f4280001008001eb3dec60800e08f8fe100001c803c06422c002a08088cf00179882020805c8900ed3c81220812eed000f70804e4d58d401d808000a7720edc817c01a06c00180d381c006608024170023f08054080139102441880cca3abf0003c080046300fd18809608000a31cbba480ac080011b0c4914801203d6b00006826794004e049308000c0426f0001ec1ad2400b4192dd4001e080009d016b30808a48986400660805fe701785080ec08003130dbad88016080680900249c80080ee1ec000a01bbe8000c08008e903ad1082b4135248029e2c970c01fa081863d00156880040282f00024081b37f000168800807b1e800040920a91000030801a043654001e0800cbb016e2080640fb3b800186ad68800140257c00024,
  0x8082b50083b0802208000c1080014b02d1d500ba2b8468001804aec80020080045d87a43881421f128c00b0045bfc00700847d4f00003c8426021798015c08001991c3fe080b606400c00d0080386f02c39480d21aa9f0000808000257dae20802408003b3009db8805e0a9444300000c805c096dac001e083857b0002a8800c03f7d0001e080f227000f448012c8b450001808006230614c0807c02b428002c0c2e300016019fbc001408003f1050be48018081d7730003dc80042e938c002008000e50103f4804c080057701e6cc806c50aa74070208000bf0623108026080101f0755bcc0b20c498000900458a00030080580d000f00800c08006bb2020c8800608c6dc00e008331450000d4802a037c18002e08000ef08003f5030ffd00200aaa1c003c080178d03928c806054aedc002a0803bd104c9a0801e0806c55000334800c0803b1b025aec8028446c4c008c,
  0xb2e870001e080843b01313480261a481801aa24e464002a25f76007b60800bf5169b648018084854d00034480422c0840000401ca580018026b0800140812d9d002860808e0807a6500077480060800a49049db880120803ab7040c1480d2080060d060ed0801e08112250003548018080023b58a0dc8026080074f17b268809a02bbfc00120808d010002a08030080151f003c00800c080023300661880240800b6f0071a08038080184301219080040ec77800a2cbceec00080803119007f848130080413b00078c80620800fbb00cfd085a02aca1000a20807b8b0003bc801c08be84007a08016e1007900802a38c0e40114080478300062c81661e0f4800060800d3f00bd3c80080803eef000ed48084108364002e07f1e8001e140dfc00141dcb1c00186cab04000a080003d080028736ec7100120f69e4000c080ffa7001ecc804e34b88800060307ec00ce,
  0xd1cb40010d4cebc001408026810053ec80460805dc100682880540835b6d0000c0800c0800ceb15bf58803c0341700018063a8000f008023ad06312081261abe2400ae03bf5800d8438288002477c70000325fca14001e080a41d000ee0801008004930030c0802a08194990004d4803c080134302d8dc801a0801b230034408006084b34900041c801255fdb000821678d40014038014021a0803e6500087083725466e40020081a1650012748018708cf4006a0808bbb000ee880bc3cdc9001ce0808eb1000484800a0803c530170a080380707b0003c08006ad006ab881082f90480022c7e99c00421de6e0000e3bf8b4005208002390754e0801405cff800520803a6d0007148060080100f002de48024080edfb0041348012041aa8005638eb9400160800e1748f7b0802a0803d03000534806c080004f184b24809e0802fcf055f18804c,
  0xde2d8001e02ce0c008e058ef000380235c0007c080077331081880120882b2500012c801453b3e4003008036ad00236c80880800665379194802c291484005408028d900907c802a3053d800105f9628010408008dd0023f080161ab05c00b410544400b60756b0010e083c1510001e48334080201b0c486c8206080006d11330080d008000670b2b60800808067df0012b0801671325c0026075f68001807b058021c180000b517810804c4909c800240800017266fd080382aa3a0006408013571bd758802605435c00220800c5b02f118809605a41400026f84f8001c0800f25043560800c2b33c800620806cfd00820c8034020e74006c367a640134913f84005808dd5c003e080175d018a10847e0803ec90007bc803215ce3000121a04f403120a386f700000880300806fcd002ba8804808035b70186f880ae,
  0x8009a925c508800c02c440005a08252b900010c808201e9a800900801f0f0016c88020080243d009e98806408001bb09a1a08008084fe8f000110801e080015108002b3077d6500040800209080032b0089dd00209f42d40004021bf400920800409736a6083dc74cb0801b613e624008c08003976087a480d20803e77002bc08084080390100120881b608203090001cc803c1a67ec001c08001cf3f06e4801a080179f03a658804c05e290000e0608fc001c2718b400a808004c10035ac800812e2fc00160804eb302cd30805446a238006e50d76c00220330480024a98a20002403f6d80044057b300024546f08002801c6f80008d5876801200822555000c58817a08019ed02c40480220800175094f5080780800049063300802a08078d3002ff4843807248c02e2261078002408007c903c810802c0458380016046b24006c0802d4d02c67c8026,
  0x85ee950001f8805608002650563bc8010780d8c00d208008830efd48801813fa2800060800e75002d2480080c06940042258e0800ae08020c300500c800c0802e0d001a24800a5ad410001e0805e7500e154804408002935fb83480ac080025f006d4482d608013d5008c28853a0542ac000e0280a8000a24fef4000808008690026fc8012080003d041450800607ace400d208009ef003140800404e708000e08467db00013c805808012d1094fd48026080238f0042208010080867d00030080b0080788300032080220800577c58df48086080178d001150806608038cf00d64c803a0803029028dd0801e10998c001414a9dc005a02be28003c0ccc80003c0e112800e80210480458082d01f000728800a2495c4000c670314002608ffaf100001080480800dfd029d8081c008040f700660083121170cc002001da74007c0827c5b000a4480120e02800014,
  0x80009d023acc8020026264000c08093c70024448006080ac45001648802a08011a700bf2c806629306800e408013f90958d080dc08011590be84884fe111024000e14996000306c098000640800b29001ba8803208000c11802cc80461c68a800080958e8001e409fc4008220a2e80050c95968003c080332f0213a080d80d98b00030090490002808008bf459f00807acca0fc001c7dbf1400060800cfb29f268803207efd4001e08002f921f788802e26658c006808d46a10000448138080240b0c830c80acc42e4c04b2080079d0252d080941af95800fc0801b250043b0800801f160003408000b523c89880140829ec700097080ae2b94b4008214be900018b6a180003299b7bc003409c5dc00080803cc700614c801c0deabc00180801183014fc48068085c8cf000034802202764800ce4268ec009a,
  0x804f7b01331480562735c000a8803fb0000c01f648006a08004a306a644804a035d7001fc0806ccb00a428801408003fb0466d0801208003e5ce840c802a100033d0163e8803008009f70202d88036024ab4001883f99c004ccc156c0078080580302d4d4800e327bf80036256c1c0006080055d00b6c080640810f5100334880e6082939f00007480a02779bc00f01500b4000608004fdca8c00801449c9280006081a4b300062c8016083d843000060808021a2a0010806c9100238080043f6e53e080325044cc000c08002b33d8d7c85080800d3f05d95480140804223056b048030080220900193c801e99895000300804eaf037630801008024df0099f0807e08004ff008034804e0800a3d02c478803e0300340054032d7400580800025080020b1c260d008a08002f50800347005551010808002bd010d40801a4213b4001603d3e0001e0808641001b8480b60802fa50087e8805e,
  0x8a145300001c802208185e1000eb88012084159700003c80200800e9b5335c48034085082d00008480420800b0383e848805a2c919c001e2bab3800982114380010181ff800027c94e4003a0800bcb0af1a08054322d8800080ee95800044c0aa0028e080132d00234c80780801505001e5480924a0f30006a08012af0035ac82e208001a3012b588168082ea5f00013880600801a8700b0e8801e08dbf40158117c9402aa08650ab00007881040800b9302a940804e4b70cc00220801a891a9220804208005bf01a334801a08009850045e88036080d96d0011a480100812907001b9c801ebede2000066514a400326e50f0003c082f2800126540ac00040831801000084807e06e67000020ffc1c000403d014004a0dca30002a08001c111083c8018643ae4013c13f7f4005a12f480034208019810131f4808a58f0f8007e,
  0x425b0004c08032170025f880b6283f64003408026590605648056080014b15d6288028080529700c0a88048170088006c08000a70800115027061033c50e1e803e4080151729b3e080ea080042701a19c8138035034006c0800ae700ca2c80062540e80038181ca8000c080618b00dc10806c12ff98003c0800751046460800c0227c8004e0860ed50000dc80121d672800480eefe8002208007c9619e0c800603f228003c030cf0003c0882b37000168802c08133330012a0806c04d798008208003051afd84812e08cdaf3000038801e080269b00ce24819e5fcb9003e408026350cbbe881f202b9fc003402fd24003c08003550c21e48096053aa8004e2003340026080016f0988f08046c52164000c08019310031448048067cbc00540800df300540c802002be9400222000003a5969080600801993020670802c0806727018cc8800a02d594002c,
  0xb5b8400606f7f5c000c0804cf1000f2480060332b800963a32e4003c2a52a4007a167dd005aa080358d04ee1c81ca08484390001e880be083dd7b0005348006c1be4000382023d000161d84dc00024823e0006a08018d10347c480123298380002c37f6c0004081387d000264806e08115430001c08072c4781c006a1576980038311b18007608000ef08003df03defd00900fee8c00b40eb02c003269f2c000c6591bcc0030125a94078608c040d00003880282d1ed80008030b480016080534501ca648060917ae400083f308c005264b5b800260e37ac00181e2f9c004e7796b0000a080051b07bf84805401c5240012080006b080077902a0f1003e0801b37002ccc800407b50400600802513006da4801215c498000c0800b9916e9908018058da0000e1a35b4002a,
  0x800d4f00a344800c0230dc00e0080514900091c806a08000359ef07080500819f6d000230816c080013d080028d074da904e8080314b003278804008009ad001bd8802408003970bb620800c06a3f8006608000a32baae48036080061f17c3d0802c08000f108001cd0507c9008405a3b000120800101080017f02914d001c0a3944004a08756d30001c0801e080221b0061b48054080162506571480041173fc001203291000f0080403f017430800c08002cf0800373012079000808511510000c880c01922f8000c0800a67012170805408242b7000148802e7f4244004a0800d81011548803446b090001e156bac002c08012d1004d848024080006b0db0ec803a08052ab0015c080de08001b71de584832c0800209015f348244bbff8c008c0801f39036c6480120800139220ad880400810cff00085880680807aa50030b88072080092b605774802e0846d8700013880562357fc0108c2a07c00f608021f5011770804608023f908f1e4801e0800da3005bf8801e,
  0x80958f0053fc802a080184302d7188082db1cd4007a0800d69080c8080ea08132b500085483cc0da62400c009b880f00001c801e0b9d380016096e640024080025f106ecc805404f10400060805b870002d0803c0999a8000c08001f701cc20800870e590000c045a78001c0800bb90828c0800c2ef998002008066d10041f88022080531d0039cc80480bbf44001e08008150431e8806606837c00b024abc400101fac9400420800fa33fb8f8802a30417c00740b149c0064736ecc01f43b840c032e0800e9502bbc0826c0802e19007318802402ff60000a08dd84300006c8048082d4f90000b4805c07a3cc00302c699c0028080224b002ae48008080cff70001e4806a08919310000308080d1bed000880801c81005d60803808033a3031250804008db4af00003080d808000bf08002a1014701001208001a3008c1c800cc57a140008081a33b000a4c804c,
  0x8075a10037dc80a801b494000608001b70141a08028080716900c9f0807e0800a4900af14815606e0580060a3fcf8003c0811e4b000f90827c080137b006618802cd0eb600006dc1774001e128738002408127fd00023080ea08042cb000694801808000ef0224cc804208003ad141db8801e08024cb00180480180f8cec003608006490218308010080021d4e21308020520850002a693604002a1aaff802d40800067080013907038100022ada14000a116ef800ae0a3ab8300000c806e2f01b00054046c48001608011a10022ec8050037ba4002a0857b8f0000b8806a08001a501284c801a08000e9045260805808eee3b00003080ba0dcbe400860806a37000850805a0ecd7c003c02faf400060cfe4803ba0844a670000f480640800af3007434800602c4f0002a2a4fa4004a9f61a8002e0800053abf66c802a10fbd8002408000e9017df08002,
  0x80062b1e886880020808e7500190c800605d3e8002a08004cd6f93ac800a0c4fe0006c080038f008f588006080138b01422c808001d75c00e81a61cc008c0849f9f000134805a13eda001da08005d5220e7c82860806511006f6081d608023ef0eb5748096081f42f00008880420800b650c259c8022080025f02f640803c0800af1002b688062080026900773c800a080221b0010b08062081d201000d0c8016080002f13a700802408033f1003d08802a1d68d40198080076100629480360824cef0001f880c608014b1372bac8012084530b0000488020248a8800cc0a1d40004c080080f548d78804a0800233bb7c0c801c080b047008cc480620948b802aa08009ad18bfac82a60d03680020080223100d828801c187e00005c2789c80028080006d08e608805a1c80fc002625a7380012082773f00007480240801cb717ff6c80f62dc620002203f324007e1c29600020080229d01de608012,
  0x80329f000cfc8108080010f07224c8048080024b056874803e021ad801ec080119b000f108012080e3fb002d3486f608005fb00790080d00800e1701a52080420800035080008b07b1bd00200800757339f14800a0804e6700a0c8801209cb95b00000c800208300770000a08078080052f940610800407930800060801c990027248014080430f0035d4804002d36c000e080051b01e308806a2298fc004201f2c0000c080322900b268802408a109b000060803e080094f1bcefc803a080004303fbd080060809f2f00027c80262be6c8006c32a64000581810b00042080ae400800800af1066b2480641a1804002a0800851008670801e09eba400320a43b0009a40800c02d22b9dc803f408002bd1f371080325393840016bb1b800068315050002408004a303764880120801ce106d00c80100800fd1006a74807ece8d8801580803995004d68800406e8b00024081309f0001388048,
  0x8001cd080040902d96d00380800377019a448048133d3c00720801c8d004f7080240801c81013d088004088e043000060801a05df5c006c08015670010dc8006ca39b8005409668af0000208066a42234008a080028138d800800613954c000468c15400200801655001d9c8018133d44012c080529702f834806a0812eb10020d0805001a9f0009607876c009a080a0ab003c3080a808011c526a000800609f36a900000c811c25fd0c02da080cd09005ec880925e75e4007e08006f708d6288078698f6803340648f0002c080254305b348801e0800ac100bda48016233d90004e05787c005008000b30fc5cc803402b854004e3253b0001802bce0015208026c9009d1c803a080040f0484c8800c0803a6d04da30807817034000020813f87002a7480100773640014048c5c00848ce72c001608006ad04824080b608233b3000224800409dccc300000c8024,
  0x8020e315ec148010080413f00c60c803e0800fe9012220801208001e738b6fc800a080093500d908803e0802135004d0c80ee080136903c2d0811c0810d230001e880600801b7300728884240805d5500069080020808b570001fc80520800137017bf8800605e7f4004e08002bd127f80800e08003552b571c8048239e940112655f500002b2deb4002808000171d2eb480c078cfb400ec08082930013ac8144080061100a09c80a608000b542f990803e0800bb900fadc804005e79401520562300094080002f08000530dba3900443561e0001e080d71100055c802208b93ef000060800c085a103000048808c0a1b77f000010820e0802b69005ab482b20e0f1000020800cb900121c804e0803109002170805a08000a306c2148070082caad0009b4816e08001513fc36082ca080b2a9005c648020035314003a08017a504cc3880b6080038f00446c803a08025f900130880140818f5500013080280800d8500d500802608037ab0019b4800a08000a30c4c208066,
  0x119c1c002c0800049080035b1335dd0034080ae9d0001d4808c028264003008011d7096374808408037f70011ec801224b3c0000c080040f188ba8802809a668002608289ff00005c80240807267000214804c0836c400080806f3d000b448042176ab800240805e8500da90805e1bd0a400020b5e50000c7108e800286b440800664f469400600800805d7670c80622b565800843cc170004008010c1000e70806008031c7000e1080c608036cd0008dc839c083108b000054802655c30000a8446d70016c336c7801e6062c34007e080002f080028d19185140680805afd00f940802808008273629108066080f08f00083480200804f75000904802420ce9c00b85bc95c00620813ddd0005788066073ae400060418f00018853ba0005a71908400120808047007558801e097e6a300001480b4080008304ff4c801e08000490d0b8880160803d37001a4c8020,
  0x9500a400100800db712e3dc8012080195b000d50801a1214cc00be3e70c00284080d0ab000db8816208b59fd000034847a2bd500009011bd2000965b1b3c010c032dfc000e697b8000460809bb70011c480240407040014080028708007eb0066bd001c04ca1c0018045924004e08012fd30b8808018484bf000087f4240004c6066a80002a04d94000a2e03b0000c0465480006080602f001f74802c080050b0c6d3c803008027c1028c1c801c180000d59f6948006659d30004e01c8fc001e0800bcf038a4880420806f790107f48038080189b00538c802408bf77900001480403fc0fc003c0801a3f1115dc801208000830587408330080025f0800595006c6104ee080158310444c8064080016f04ac048036463230000608043e10021848030085505100006c8020050a14001801c66400d608072ef0005e880660800d210051cc805c853afc0010,
  0x8005ab91361c80220801c2703d20080020d6e5c0034c193bc00020849cd90002f0805404ad680010080081500220880180800ddb11ff88802a020b5c0030162d14001a0385700022081fb9100168c802a032b68000808002650800463020079002808004bd00493880c20802f57001b74803a040ec0001208000d364112480180801a6b153f84801e23733000062ca2c4000e6059f8004e2aa97c00400a7b2c00120801b4f004878807e516d5c00d208177d3000e2880360803143087bdc80de92fa0003e402f5f8048c0802861001020801a08020ef0019b480580225b4001408111170003f480724c65b000060c715f5000004800608086170044388018080438b000ba880160806b2d000b7c806608001bb03711080bc0801ddb07aff88012023e54000608018b900abe880460819bad0001d4803647ad50007a057314000c09889c001eb22068002a,
  0x8ca1580004403dd0000c0e0808002c08079c900602080040800eb900f318801e452ebc001a0812761000238802204b57c0036080188f0133c88066080010da2fbdc801a053cc8008a024e84000a080340f077cd081e008089d10067b0800e080074507430c800a0867b91000060800812d9f0001c40c7b8001a084032d00009480180802b330008e4813c6b9394073808086b300090c80080805e75006f0480280801aa700bb44800e6e09f00028080092301fbc080380d38b00018080027703faa0804c08009550082c8809e08a141d00002c803419871400207e9254008a080011b00fb908030864010000c0ad138004037c99800c602634c0002082719f0005a8802808154d5001458800608d06bd00003c80f202273800101d551801400801ebb1312d8806608053e901976c80ea039098064e08002572042cc800a26a0180066080033d0356c480a4,
  0x99ca29000020804c0960f8b00001880b40802fd108c9a0800e2e36c4000c164a4c0004080b11900033c803c0800067028b0c802408018d11560cc801e0806ac900187880322d97e402c40803635024ea480e20800751a0e138803201a4c40004075c5400de080011b0188108050080305b0458b084000800fb300849080380802ea5052240801c080026b01cab8809808028310108b8803608004cf3c06ac800a64f0680038d866080006080004722667c801608001f71f6d1080740801b7f0021c88040024eb8003808001cd08002e305ae4900420801079004ce4804208000c1080011569c491003407cff8000c02d7b0003208002811cf99c8054041b24004008008ad0026dc804ebbaf5800180812f4900235880320ee7840006093d17900002880760e08d4025e01f62001e888e130047e08006b9002c7c8164031f8400061bc340001c2ded4800800809d970003e8800407cc800014,
  0x1acd780042526a4c00d26de33000da43211c0228080040f02674c809404cb8400c824289c005a1ad1c00012043d8c00220b89f800ae0800335008f1c801e2f25c001be04c834003a081124f000150801e022884002a08409510000c080aa6a159c001c26574c006c080048b00af8c800e08010bb005cc080b222dd0c002a1acd4800740b77a0007008005fb126540801408000c10767188076080539f00666c801e080022d04be1080c008058c1005df0803c0af038004408046d5009a108030080556f003fb08022054564000809399f9000014847456785403f00800d4f00bffc800a08006d9007aa0803809f5f0004c080cc8b0027d8803c080ede30001e0802c9f717800365f7674002476c4b4004c0802ce1002cc4808a0800025080033712b20900180800a75184ff880083185f8004008182ed0002e8801e0842a070000fc8026,
  0xa7040007408515c5000398805e100001d13d66480ea08251d10004c88068450b98000a027ad4002073afa4007e0800d81321b0880360656cc00060800647010810801806ad00009a0273240020054434006647b0c0001e0f3e84002e08441c50000d880ea083d65500018c800811c614004008371d50000fc8044098ffc008e080006d08000951f5de10146022b6400721595b0016608078350012b4828a0fb710022c162eb8017647b064001608099910003608042080a4ef00722480780803e8700111c806c11ed1c00540800b891ef41480260bb12000181cda700012081a1f10000f480780801f51004c0c8012080001da803b8800a080083f003174802a08011810174f0815205af64005271f358001208002ef009f24800208010c10390e080941f2a98009e1977f401da0801085000fb880f61b3224004c813e340036,
  0x26e64002807554c00240801de109a17c802401fdac00440805ced00218c80340803bcb01749c803c08018130010d480740457cc00289cb10c01ce080023b010d28809e0befdc00120802da90195f8805e08000e94cc86c802608007dbb5577080127c8d040090070e44005a0a0db69000008804e080001d126ed480840800b650f12c48030858d2401ce0802531005c6881a2080044f02529c81c406e4d400ba080645d00fad88096087994000a08031d5000768802a080049d061b0c80480801b2f004554807a08108730000e0800a30cf0c007e0883a650000f0814a0394a4007a085ce8000a0802dc500096c800808003130523648034080c37100024c802608007130046f0801c750708001e1bf38401266232b0012801e3e003ca08000470422f4807e045990001e04c67400ae083508d0004f880380802ec3004378804c08006df475b3080140426580004,
  0x8077e100a15c801008000ef7db6bc803e02c9f0006aa8830400aa02e618007c086109300021081ce03af1400aa2bb7c0001850a130000c1041b800b2ca6d34003c0801d6900f32480024925780058019ff80138083714d000078811a13017c0080080012508003d702d49d00c00800cbb1927dc80121c976000acc6c8b800e6080062f67e514808e08200f900012080da36c56c004e483f50000a08008ad05ad5c803c8451fc005a04b2d0000e1776bc00780800611616e34824009b058700001480488ea00c00a813775c00225620e000240b3628001e08073c100855c803608012cd257c108092067e440004208ac4004439076c0012080010f080024b07d2590034315bd0004e08000b30b8f7480c801ca0c010607954800320802c41027e6c844a100003b15acc080821f020c00cc08023510edc0c8008,
  0x6d6d8000610816c0010080edd70057cc803601f5f0000c01a0b800660802231002d24802a1f89a800184d94180084028c800018080ecbf0033f080720809b45003684806e080357b000a3080dc0ddd1800aa529ae402daa9ee1000e0080413b03b21080100974d0000c0eef9800720727d40086047f3800ba08006170ac72c801c331824008a08001990fee988030080042dd508e8803864c8980018080f4af00030880040ad8200026ae9dcc00721bf3100078080026b01a800809c080003d03f3b880125bc6dc00709b33f4033608041cb002028813e244d34049a045ea80010786618001a84317c002806e9c4002608459670000f88018493318007808001990817d8801656a624005602ef4000660e3554000a040fe0006c080076100b1a88002046874000c,
  0x21f318002c080bc9900a4c08054085b97b0000588052080008b08002ab029b45008605fdc8038283ab04027e0800137501658803008103e5003488808808000c12f87b88012384024000c093485100000c800608000b3aaded080022d811400761962c0007a080ac63009afc80a80800377008da480ee17f6a000e02886e00012388b8c009487ce34005c64164400120431a8002e0800305032acc8030022494002a08024cb001188803c08000b508003ad01b3910078656c40002408049b50434b8819409165af00001080460801a0500095480120800d210118e0803e365ad4059a0800595004cf08010ab60f0001204ed1400a208c767b0000188044bbe26000960acf04001c01cee4000c092a05100002480fc08520190001d48018087ae9d000054804801a874000208007572391f880300377f80048080086902912880d2089816d0000ec807e0800cb507b6688108,
  0xbe2cc00a208002a10800469019f51005c29f738001c0259e00014080205100dd6880121733d4000a070b000014080110b1273188024043810001801d1e000340800e6b6b1c78802c60296001f0100014b092f4081f8080153d0bc79080e025ee9000a00805135000330804a08034e103f844804c1314fc0014084f0d90000448042080074f00344880d80800209420338802808002bd81f1c88014af6090009008076df000a1080100800833008bb080fe080177b0033dc808a0800bc314e5808064080161509ffa88098080634f003d28816c05b7d001b00804b5900069081020804db1018cfc81c80868cab00005482167b69f000c0081dee70004b0802008e5889000010800a0814dc700045c803208003c712968880240803749072370802208050830015e48026080017501ce8080122c7db4000608190930000b0803008007cd6df0f08006083215500005c806408008216b7e64820016dadc006c9345340016,
  0x3cb088000e081977700040481360802b9901eba0834401ce88000c0802ff9054c40803c793a38001c08000670544508050084600d000070808401da38005a09248c004808002cf00ec2480a6043de800600801391088a8880bc080006708000c50399a1006a063e64003c03fec40072219090008c08019db0739b8803a08d7a2900003c8108080f21b003744806e4aa1d8001c08000ef2427c0817c01cf5800fc5a42700204080010728d098803c497e10001c0303480042081bb5d001c8c80422cdf30008c080844f006c98803c0818b290023008028080017b009ab08084082834b000108800208028f700881c803c08429a70002d480780805e2d00cb4481aa4bae880154080006d1b60c0803008083510004e0804a97cb8c0016080ac390040208072083c1e70000e48018978d1400080882d400760812479000810807e080201d0194ac810e3e1dc802543335b001de,
  0x362338002a085dd4002a8c7a90001808003290c676080180800f5b006170802e030f3c0018affeb400320457c000280487500024360dc80002081fc1f000244802a4fcf3000a806d880001605667c003e080085d0061e8801e5773dc003a0803121001d58801204ee940018080016100dbfc801a080008b0bc660803408000432e5138810e0800191036d1481c210edc80192080b1050037bc840a0803ff1047f20803c080042726555880280800bc303a1b8803e08cf9d3000014801e0803ee70037a080fa080009d01fd4c806c08038dd000c2480180802417000a5c803208012792331808064168318001211e0a400120803299027210800e08011ef007a2c800c080238f04afcc805408027190008cc8066171088001e149894000c563b2400482aaf3c003a0802149010dd0805016219000c0080094f014bf080c608007b5c860fc800c268e040022,
  0x673f5c00620331b8001008007370980b8803eba41cc000a0307c8001e06f6e4002c0817ef90003c4801808018c7003a24800c080015b0303a480b80800b03001adc8074100001f7cde5480900a2f0400726fbbd0047a5aba9400f62f37d0024c08006df01a818803408000b5913890803c080012500f078806e06d9ac007c03692400060750a8005a080013306903c800c394f44002a080b71d000138801208040db00039c80ce0812d80010710838003008133d90004f880140800f17043190801608021af0c377480800803f67002b7c8006082135b000868800c1c08e000ae08ceeab00003480a60805093008688803e080038b02194c8016085d1c700015080122228ac000c203cdc00120308d0002008006cd54df7081d201c67401b6080044514ec20800e080b4430002a480b408005a7010064803a080023b006f1885120800511002e0c804c035484001a,
  0x801b910015f480703aef24002002d86c002e08007cd3a6bf080143406e8008a08000c708001af04a0bd005a082b6e50002208214433578061201b27c00140806b9500234480125246380028023448000608009051d3c7c8024091ce8b00002480360800dc7004f98804808000b3038b08803e0807e9d002c54801608004a3004d4080aa4a3764001808002ab06f76481aec7d5e0000c0800335026688801e0d1fc400140e6dac0016080065300a248808008777430001188070080002f08001672cdd09001e08011691f8d1480022bc2c80042080004906002c80840895a05000034802408012bf33e73480ae02c1b8000a08083690002dc800808003d10321a480a0570b34005408030b9001c1480260800f07099a3081c804fd00002e2edab401d60801511007978803a080022dba179485be080091d9f75d880ba1c077c0018080365900180c801a08028610339b0801608034c90137f4803e08139510006f88016,
  0x2f9ab40026080014b08002410318090004c97230004a093284000401cd4c002a3a7ee0002445c4c800e6080055d09525481f20800f2525a30880a60807b3b00032480ae2f13c00050077c60002e0b9664009e1b29c8005a123b54004cb697cc003264e2f8004c08586f90000c0801e08013df01f1ac80cc07659c00140818d6d001d0c802e080d2b30088f8803818071800040801c3d009c30801a081451300044c803a0803c850054a880c065b968002006a3e8001c0804ecd02ffd0801208038e1021cfc80140802c35010f348048056fa400d601cd8800f60800eb701cd7c86d80802fd1042864805acbf658006c3c23a0008a0800b5700a0a4802c023d74000c31294c0028081c53b000f9c80680881c8500002c807e087989500008080180a24ae50000108036080623b00563c8010264da4000677fce8003808016e1005078801e,
  0x801f8501485c802c386524001e1454c800240800607032ff0800a08006cd0021fc80c84bd35400460803bff006900801e01ca34005408014e301e81c812647835001c408000b3027a8880526eb7f401d412620400904e5a9c0464081666d00039480400b534400202f11e400720804549005ab0804208008cb2930848006080092b059ba080162aa11c0002373b70002e345d14004a08081af00d9c080461ac4cc0096080293f0e0328808a080050b01152c801e08119ed000a988030081fdf30005288020080085f117ba88060079178000c08001eb05d5c080221fa6ac010a67c34800dc08010e705ebf0811008043330021d0804208033f10006d4802a559df800ac0800fa3000f60804e0c042c000e0807d75003b48809608003a103c3f48054784c94002208000f102bcb08060080154910c7d0810ecf9bf400500f4fac0444080016f03d7d48034,
  0x8008bd06a73480680800c5f005b9c806a0800bf522f8a8800e083488b0008b4801e08269ed0001c0804c062e08001208001330aee0480b002b25c005e080762d0001f880aac34bec007e0c01d8006a569b2c011008322730001e4828c0c54b4026c08015bb0dff04816816b1b4019e080027700b3c8800aace12c000e089d01b0000388012080006d046244801e827eb8002808003b90e75b8800c08006a100beb0800c08004cf3c76f880421f190400140801ca50252c4803a080adff007128801811674800120803ff1003e94805442a10402de08db1c100004082e80805afb010f30801c08000bf0304f8800c080005902ee608008080008908000d305a7d1005e082b6af00024c8042099390003c0e36e80030080025fda02388096084d2c100017480f6080017f00b16080120800f4f409734809e059600001808001f70800301007e71003a08389dd00020480420c0c48002c307e80000c34ef08002e,
  0x80088304e34c80062fda90004208000c708000e903f8a500360800d3f65cba08010080000733ae0080444050f800ca080065303e9f480840801acf00630c8006cdd9100036086fd03000054808a6900f0012e08005770192c481001c179c06c820ad4c00226dd6a00002080204d00193c80180803d37015d3c80283366e40008020b1c0042c655b800340800281b009a080321219fc0028081d23f0016bc801e8c7030004e08006f1012b94801e080146b00100880b6080071f013b14802808003a143e66c8030107544002419854c001408020c3000ac4800a600af800420800a9303681c804e0bb848006808153e50008c880600a81bbb00000880ca084f5070000b4819208a98f1000030835008002a59da710805208005c900992480f81ae38402320801a170442f8801a08008233c004c8046080085d016ae88014080f0e90001f0800c08000e508b9e8807c037d40002608003d101972c801c,
  0xdb3ff400ac0e8fec009c01cdf40068080134929de14807c080fe5f00521480500b239c003c0800de70a0b44800c080010701007c80340802ba908efd4800608001a501fa70802c39bed800700643f8005010000135b85a880040857f4f00003080180803a67002f40809610fd94018c083ec63000594847a0809e87001b488032077384007e0804c21002fa8800408000472c00a08068080b3770006508016a8e3dc002c02492c005418a28c00a0080071f0355bc80861383f8003c0800095060560811a084f2e90000ac801c9d8c3c00c60800287680bc8800c0800593003f30801a0bd417900000480a62bdf1000686c3880003408044ad000ca8805c8efba002a02d0b6003a001e060009c0d2d68005c08a3cb1000050800a08000e308006230116ad0044080446500203c804c254cf40128080a759008b4c80160801a3f08c340801a084da7d00004c8072080e3290007b88006,
  0x3335a80088080227f01b318803c080002915ae608092081ad77000bcc80d20800641200828810219fd14009c080b48b001ae480640822d4100066c8012043a1002540801e17001e38827c0c4cf000cc036028000abc4bdc00720ffe400038d5275000100848d000060801993007044805a080094d765750803c0d9b48006c085507f000120800c0802f4b06c138803c05163000185dd560003c0f01f8006883f7380054081b5c5000790812c1ccb98004669045c000810624c0022080e5750008b88024023550001861b6c0004eb608a400060469c8003e0800b114a9c8c802227bd780006080035514616c8012b47de8011009ca180028941178007240719c01a02c7824001c08002ef16adfc84761cf610009a47a4bc0032080465d00164880b4108df000040800151043848800e,
  0x8009d9243ec080120802cff009514803c06d1740024080bf7b0002ec80361b737000720811f2d000ea4801e0ee850013608000fb05ee2480329f238000e408094e100980880460d1b140048080048b01ae44807e080004f115b60804810b2100158681020000409577800a206f39c0014aac404004e08211a9000110802a19b20c003c080002508004e108f855001c0801079010974800ea1873000480808fb7000260810008003fd2a01208414081f9b50000a880ce0801d23010874801c0800f5b341814804a08001e70123d0803a080f863001464804e0800a39017400801415f628008208006d3097e5480500342bc002808004817a2ddc801a082cd29000950810208003fd00fbec800650cfe0000a080089f00a1dc80200218a400405dbe44008001a1d400160800dc7054d20805a08029e900fe048018080015b08001cd00de55003218def80004080204d0669f0803e080285d000a048036,
  0x7eba0033808237d1000cb080600801da5002ab080be14ec740008080074f00200c800a08003b93b7ab0801e0804bbf0004a4801403b78c002a2152b8000a080003d2b99d480685a6724000a080245f003120800c080049d006c4880c808003a9026188805e612b7c001e08009a3027180804a02d3dc0016164040003e0ed9dc00520fbbe004700814e67000140817e08000a308000b34a4b35001e053358022e08006fb2cc4b4809608000ef09c9008026081a4fd000dc480ba29bac0004c08050b70008e88012034d7c000c08000fb04185c801405dfd4002a05acb000423ad174002408001cf08254480063d2cc8002abb5d7c0024080594500031480900802b6d00b5ac81060804d6500039080c6080681100887482540a7c84002801977c018208053e90003588054080a987000860802841c430014a080ca39001524800e0304600028081f1ff0004508008,
  0x171ba00008621c70003c077138005a080280d002d5c80e8080095f02306483d2027a5002c0080149f24aa508030039cb000160800c8332efa4810e02f628020a08007615f2ee4808a08022090061e0801a080568f00fc5c8042080032b4658688006081bfd9001144803a2120b8000208086b3003aac8016036a680020080062f05bf888054080107b00a5d080460802ce900bd548018080606b00228c8014080007103527c801c0506f4006c0317ac00142720b40036080013308002dd014459001642c42c02229e0e0803f008075fb0008b8801408021730558d0800410a3e800c8080510b003e18806c09f920001808006df045710800a2047140006080001f08000c50c0b710002080017b00e5b4803008059210005b48012080e0f90001a88024081c693001a008006081117900044c801c09ed24004a057cb8004608009050a742480ce080417b04d90080e81d4b10043a080080f059534808e,
  0x830cfd000498848c03de90016201e96c002a91cf3800445d9a9000e21dd294000c080006112e904800e080083321fc88801e080033b197e0c801808093190004848028080015101302c803e080008908000f10a80210016080068512d9bc803e0801fbb001318805a081e51500014c8148080ca37002bec80bc6e431c0048081162900019c80461f4760005c08005bf0090088046080026b853a1c80246aac340014080bcab00035c803015b5b4016208005ab81e1e8811a08e0fdb000044813e08014b700bcc882da087b997000024809e080085f008f988016598d1c00e4853f2c005407a13c001e0824ac100009080240803aa5001d88805408004e1bf0a60808a08003ad012dd4803e08038b70023308018080011b01b2e0801808000df01ac3080701205d0005a601194001e275be000806fec6000a29a9bdc003c08039a1000fec80280801c4b018684802c080015d02a994801008005ab00fb64807e,
  0x812c1f000df0801e3566d400060800a81033538803c0800059080007f02a4d10018080b0bf000920802e154e6c00180801df500d91480ea0832e5500018080b6c135c4031e0c98f8027c0838cb90005e080660800b51035c14810e08025730635d8818014e738006439213000120806217000324800801cc3c003641585000100810e1d0002d0809809cc400034100008944e1b8800605148c002a01fb1800b4080100f0415b0807e08c6281000024804895d2c400120862ac700012080241b95580024080122342da10800808010c901dd40800c100002fa323e8800408015370288608012412a040062523ca8000a080042d036dbc8018080089f1238dc800608004c707ed38803c08000a303e8508036bd6774007210faa0003e08125ad000424802208001af08001c1019861006231a0cc01c00800161109cbc80800585ec000ac6eec8000c080043f00a410800c0800301161b688048,
  0x8f02e100001080700803659006b10807409cbf800460800617a17e1c80020800e2f0321e8803c08018850d4420813840a590000604f09c00040c2004000e01e700000a08000e32be30c8002058b88001e080018dcfa97c80160800ad90670808002c4916c02800bd6540330240234006602c310004e037794000e089a903000038805812d69800140807ce5000440803008007370cb3e0803c0806791002b48801c01c7d0003e7b442c006444d2ac00e436f0fc00143dc61c00188911f4004204f408005e01ab74009e07c1f002c40850b7f000158804c17f85001ca08069a300793c80fc080015b080015d00a9f5006408000b3056cf4804408f072d00004480be080100300442880980800e3b04598880a603a94400cc09a8feb00000c80260801e71001fe8800c0800eed012ce0801021f84000840dcd88002431c8f00050,
  0x1b96e400542a8acc001408001670f3734811208002f500723080e0118bd0028876eee00586080090500705c806c082414b0000fc8044080653f01a914801c08025d9000a5c800c0800137524bbc800e080e1970048b880300834ab9000058800a08032750033e4805c0beea11000004801801a5ac002e0800a1330459080301799100024080065b027288801a08122470006c480780f802c001e08000e500fd888010054678006608000c10800185074e2d00749fec6c001605e5d80002081f9d90009ac803408001c10188dc80620a79c8002809ac080096d58d54004804bfe40074dadd9c00ee080007f08000b5191b990686237a2400820202980066473b8c001e01e4b00044122e5800540800aed0016c0802e080032b041844802a05f730001808003ad2abfa08012080033b22cb3c805007c304003a0803d03000708801e0800265121ca4802a0804d9b021f188014,
  0x8007570032a08386080036d00a714801c08023090040ec80360817263000150805a5154fc00cc086acc003e080f17b00020880120800ec300266c802e080396b0005e88044080051129f3e0802a080156700a46c80100808c3b0004ec800e08004fd0b8450808a0888c6900005c8010080163d007284807a0a4308007008023d5018408850a08003d70158648008037d84000c0d13fc0016080146b1b6720801408043f9009248809a08003730c7fa480140656d400907635c400062bf3d000360551bc0042058b40002a08033ad00350c8004080d1c300480c80380800d2d1035ec803408f9340206b63f000004080d387000198800810000679ae1588066618a240004091c70100002480140800d0309d00c807869d2ac007e080074f0aee0080286cdbf0006208004c10030648042080813101136880ca035304001808098fb002b4480080e474c00460812323000af88006098d81f00000c800c,
  0x32c6e800180803571007c088050502e280030655738006c08b6a00012112e9400040e73e4000601b108006808092d5004a4880d00804a450128b8808008011d705718880280801d41006dc88002086ab070000dc800a294c30002a075e64019a02202802aa080009702283c804a088dce5000020839c0a6e6c7000008806a06a9bc003c147f3c003879fb34000408048ef00f17481042506c40006059d10007808045ef003fe080580800bc3001f50800c081635b0012d8800e52e14c00d60baab000060802ae301554c800e08000e5048fb88010083c1670000a8801808000df2b7ef880740800ed50a9490801e79c40c00960801ec100092880401928e8006226e544002808001a506c35480300800f0d0088ec80ce08006b90215d8829272c36c002a080569b000e408038080416b000d70808408035bf0127e8808e080020901a064815c03fd44008a,
  0x8000b502f86080580800b3f044b508014080051b007798805826e69800440806011002e10807208026050245fc8066080189d0030e0825608000e36e9454803e080003588d8e88088080568f000528802c080068502281080100800047080015b033091003c215ef8006c08001990800257011821002008025d90443e0801241110c002e0801a17050d608152024c7c0460060b64013e03c780006e08019db07b03480721576400024110f08001e087104001208164e70001a880160878e0500003c80481c75d40098080e54b000b24812a0827bb30004988026067c3c00180802807031cfc80060800223080034700f5510016080141b03cf24804405977c002a01aea80028055db8003c0806c19013680801208040bd0003848078356c040102080038f606b588074084411900038080580809d270006f080480800067080018503fe410050080089b03dca081c008005e702ade082f60801d75001c348018081707100016c800408096ef00726c802a,
  0x1a60802100803f590064888522069f7c00481af2940004285e34000c0800107050e748036080489b000678800638e17c00b409a4340012aabcb000140ad0380016080660700029480180800d4f00da64806e080003d03ef9080a0137f10005a0800511012bf4801e0fb580008a05f91c001408010a338d82480060807edf000218805408071d100d2d08010080033506fab0800224f7ac0018292b8c00100801f97007bfc80d2080019901a38880120a1eec003c6366240036086a1d7000030806c3d5b58004808004cf003f7880240800a1f0d19408002056d74014e143460015858faf000c4081d3800368f565c00cc241d4c0024080281b00a554801e08009ef003ea0808608005ad006e2480423c739001a808025b1015a808218259fd001ae61ad6c001a0807bef00c2c08040080819b00084080840801c99000f78802c,
  0x80599f00286480fc089f60b0000748046029418001a080715d00561480360800493007d4880be08000b501c38c805a0810651000948807e0805093006cb4801e08079910002a0811007f580009a08059bd00497484e6080006117418081140375d8000603ddc4006e10000111000017b02751009009c0d23000010801e08147310001b480a6080044f0443b880140407e000181d941000242b6bc8001e052bd40018080125300154c8046048510000603690c002c01c184002e8036d00002082d7bd0001c4803c04e1e400ba08004cf54d2808036cab47c00100830c6700057c802a0800233107160800c115c08000212a85c002802cc6400ea0e62e0002c7ee6d800de05bad400881a5c5c003c08002a502c9ac80e001e2740018080052751527c802a080009534f58080040803edb001848803c01ec000060080004368cf40804a96b2240042,
  0x14efa4005408193e7000174801a52c2a0004e5fefe4007608001a33ae19880369a7f3400600800829069ce4805403432c001a0803139005230801247b334000c6fe744001e055a7800f008bdf8020208002870388448030080bedb0049ec80e605f4c8019008000df080017b0b140901b80a3e2a300000881de7067dc012009c294007e047ac0000e0800b0302fda480342a34ec0104054394001208000a3032ab0800624ccd4004208012b9018880801c0828757000678800e08086170002cc80480330ac003a020028002008083a7008258805e0803cf100d1f483ae01f59001f2059694002a0835119000078800808003fb007cb8803c12847000b4b8bd180042080c8b7001e7c801268000026f67eac01201ea64004e43ad40000c5c87a8007208001af1bb1ac801e08004691dcff880eecfc4bc00140802acd0985fc806c,
  0x8a913900004880185129b80062470fa407f6080d48d00199880140365e00024080094f104a08803008006ad0161d880120800377018de4800a0288c000a2179e5c005008012791b6cf4802a883b58004008096a700085880600802fdd0309188078182178000e093164000408f31f900005480420800823001fb0802a080020b0259a4801e0800f4d0e06a080800803bb7011720802a256624001e08036af012110802808005ad015540805a0800977005604804e02919000060805cbd001f7481aa080fef30002d0800808043eb002480804c08095890041b8807201c5cc002c0850f1d0001ac804e0258500040020af000180239a0004a84ec8c06b818cbc400803c4a9c013608002f9148c50808c082373700020880040808b93005430802c0a8b4f1000008802e084c361000084803c01f164000608018770038b8806208008dd0764d4800c08038e100535c8034080594b0080c4800c,
  0xb15ec000a1308600086085034700004c80700800e75004efc80d222a790000e085a13d00005c809a08004bd0800593003d81002408041ef0026b88018080279d004e78801808114eb0039488060094c08003ed5c1cc00120840ca5000508802a276fdc00a80800871001a5c81ae08007db002b688234080032b080063d0081f10002bc87a400400803b4500750c804a08005cf0029c8802804d028004e08000c51401cc802608061790172408042063ecc000408058a900117c8050081609f00056c8072263fb0008e080139100408c82d80801387001dbc80a2080521501c96080ea18706c02f49b6f440012080010108002c5049dc100ac080cc590015a8807401c4800016082b97f000b9480849ea9fc001a085e58008252d064002a08064f90006c0802402b6f80018210b5800060800841cf18848002080016f0157e880b83aeb28003c0800ef900b550800e080782b0041e480240802f2900ab1c8022,
  0x474b0024c081d2ff0005c882820800b99003e3c80660e0488001008002ef0f4218800c080002b0a8ff0801e0fb304001208060650060908002080619d00142c801008006cda1d804802008374350004c4803a080187f06fdc8802a080042702fdb4802a0802db300303080120803ea100ab54800e06965000642b62a8012008011051c276882963a1194005ea252e0004a08002ef00b5dc801e0806a2b0077f0804608006fd00221480aa08011fb42c130805201f524003608112a500342082a00800be902ac60800203790c000c174de400760803463035628815e01c09c00e2080049d12f468805603e96c006a08006d34d9bf8800e04422400361590100072027cac000a11bd2800060800dc902f55c806e06a570008e0dbccc0032080102500ebf080f404087801ee01c66c033002170c000408030d700599480e625d098000c08003050ba8608036,
  0x373808003a2a95f4002008004d5080063d0053bd00f6273908015601bb0c023a08034af01cc78803408002a50316e080c808019fd0646f08354080c1e100027880640800e3b0017a0801e370e5400240800ce50130ec800e2101c0007204a764007008010790050dc801e08000290c33c080c001a34000240800e4b0016988042c5a5dc00140f89b40120080028d03f40c80060808021003400804008010390d2a808020170140031606387c01280c874400160804fdb0160c8800c0eb680000670083c00120800e170124b0801e91c85400562c40f8009a376854007208823c700003083083c1dc0018a08009d901f854803e01d7500022031dc4000e08001a508003590193f1003a11f9f4001e1a0d6000020845b110003c4801e08000df04aea0804201e4ac000ac4387800720805a5b0014ac800608053ff000918807808078dd0001f8802c,
  0x541c80260080b24900014880dc1e47d0002c081b6a100018880120800f0d00116c809461a85c002a886698003008006ad023718815e9576d401720805cdd000d6880f20807a5f0006048012080786d000a9080727c2c1c002408014452bcccc8052080007f08000832b0021000e1555ac001066716400140808c8100d71480dc05562c00480800089653fdc812e080468b001f28801c0801231119160800c0809fc10030188012080018510b3248084d7bc44002602fff0001e08030e501c36c816e08c9a2100005880a2080013312e51c81920817beb002ab0851a080006b2a246c801e08006fd02c820802a0805245002a6c800e0b07b0006a08000e9080017b02ad8d009e08006f10413e08028084810000c08007450362b88030209d18000c79d10000c6080002b0eb074801e04a7d8000c3e922000360546e400140806c83001e948054147d9400040802c59002a3c80a2089dc930000188008,
  0x8013ff3c4e3c806608005510596a0803c08045c70052f881d0080011b40b7d883280833c9b000108801208000350982748020080013903df84802e024ca8003c2ae9400018082090f000150806e08000d301fe44804805615c000a03ecd000084bf0800024081de67000f98801603c3fc005a08001850106f8803c08155f30001e0800229b67c00d20801a7b002398810234fbac02e20800cb51913f0802807a9a0006010b6600024080009708000c70511f9002c92b3400010084120003e1327c4000a0eddb0008a080018dda9ea480205ad85c032a0800d69007b68803c15b23000be08043af00135c80028681f000583b4b400078d9a4f00080080081501829080700e0bb00032091fcc001c08008bd08aa5c801801ae440030036e7c001208012291852e0801e08005570cc02480ae08000ef39c7f880ce86518c00300815540052,
  0x21684006e039a90006a080025905be3c806808102fd000554802808016b502112c8014036bbc0010080047f23b11c800e0e67c80006caa8b400f40237cc00120d5a80004e0801f010a3584800c08001f3080083f007435003c0803c4f002d6c802408001850e00ac800e08002e3028cf0802a08027a700857c81140827c9d000064808408005d5003b5c804804cd4400ae080244103b780800a0629ac001e08716350000308692bf9f140126080043f04724080420278440046081c4510008708020260c30001608095350014ac801208015430effa080261340fc000c02950c00766ac2f0000c068148005c080035910fa0080ee0808911001044803c080340f0019448012080bc99001f6880e6b10454005a05dae800fa08012c116ec848002084230001e11b3fc000a0803ba7000540801275ac74002c08b5bc7000094824c0812be9004094808a1c4d280076,
  0x174774005c08004fd00a3e4800c0d6594001c0808f230036e480203f393400e459d35c00420801e07000ff88036020bc4001008004cf173604802a080cdfd0009d8802c01d5d0005808019a3019b008020088bdab000040801e037e04001c6366fc001a044df8002e080b2f9000a2c8026030950004c5ee1f8007a066e5400d22f404000b808009c7c850b081640800059080006d0af6b9019c08004090c30308044080611300048880e808004c100f1f8816a02b1b400d002022c0102100001119c80080200874c05000040809608229cd0000bc802e20c418002008001cd01191880ee01a994000c640f8c005c0fc8cc004e04367000820800b2d003ad48062085d46d0000688024080a03f0002e0801008003fb37fc80803008000b308003ad01686101040b8108020208016af000ef48074080ebfd00032c852246b008002a8383ac005808cf94000c,
  0x683ec80018080271702c1d88018cbc688000cb960100036082b29d0003b4807408ef34005e4ad0600002080024b00b0a4804824de44001208030cb000b6880300801d09084fe880280d8cd8007e37958400b00800377059164801c083fd3900048c815804fb94061e032e58006a080e1d100087c8056b441c80004080d1710009f080780801d9501f500802409535800140801b551330d0800a080006506bf94803c09854400840801db7126fe4802a01ba6800682621c80036027dfc004608065fb0002a08002c5a15400103829bc008602e0d00022252c3c00380803d7500187c806a08000b508000bf6a24f9402a0bd42c00320805c6f000c1080a80800139023aa08250080075102118080060805d17007074803608000356e1fd8807e0803a6300b8bc86e008007cd00703480061dd8c00004081225300187880060a4184000601f0e000d2,
  0x800509058558801801ec98003408001e707fbc082de098f84010808052b10082c483ba4bc400001c08005156c7de8802a37467c000c03f48c0018080031d0d0af4805408004bd08009890033b500444fc48c002808004b1057f6c801e080009703435080300800d7900a11080ba03243c0012be4dd80026080016746445c805a089444d00002880a2080067f1d069c808e080279b004338802c01e940001e085d425000074802a0801aad0532f08096080275f002404800408002a529eb84801804e59400480801d9f00279c8284080127900178c8490193c2c010a0801ff30daf00800608056890002fc805e0826b49000228802c083e1010000e0803a080004f08005fb04d79d007a0672b800282fc508003222993c000a080052f0139b0800608015c102d204805c15db140004080036d010ddc80180803419010d64800608023350284288074080274d044fc0803a0e7114001e03bcd000fe081abeb0001248016,
  0x8000950323408060395d00001e08000c508000d3a40e5d000208007bb1ea240801e0e57ec000c080e61d00246480240816c37000b2c8018291d84001208001fd011cf0800a2e9d64003e08004250f7dc08024080092379e488806c01a020004803ccd00018080568f00922080a65cd8ac003c0a7b5c01e008001fd00a08c828808003d108005770064a5007473bf1c001836e9d4007e1256c800240820429000190801e083a853000424808a08001f318cf2080720803e090174d4803c6b6a4400c6080071f008c7880902a98480054282b30001608816610000b4801408027ef014014802a03dc7800122600d40034080090700471c80420804c210013f880841448d000620ddbf400060ae32000308a4180000c080be750006c88042080038f4db87c804023b65c006e54bea8004608039eb0058a480360800301080045d0067b1002c5049b8018608000b503274c802a,
  0x6940740194044c2c01c00528cc015e2c546000e8080078d0165908018145560004204e9fc001208040bd014a18807e237a2c000c096a8c000e0800511080074f00489900fa04abbc002614621800a808009d9b420a8800a01d934008c05e31c00480800c1115e41c80c60216b00040033c3000c2080018537828480d608013932a858082d20801ecb00130c816208001c108004c7011f3901625c656400c011d2cc00dc08254bf000174800608080ad001b30800c1f7cb8002608062db002b84801c025464000e08010c1005f0880b20801e6d01e7bc805008bc09f00001480b4080002909301c800a0800e2f192af880120800ad9313c44801e080118d004668800e04f0cc000c25eb5c00220809793000300800c0800eb90550c88062086f0c000608002590ba458816c08001cd12ef4080d21fdbd4023404a184015010d0ac03fc0677ac016e,
  0x39a5000aa05836c000a079878003e01a644010e6680500016080029327d5b4802a080014b2992508042038e8c000e29f0b0002e0800d8b3391a480800419cc000408005f3080097100276d00020802113000878808a06d1fc007608527801e8081727900026880c05c5eb8005e024a440024080dcb5000ec48018046dc4005015153400400800b2d00c924800e080a9eb002b88807008003df010b1880560839e6500062c8516080b381002b1081a2080079f004d1c802c115894003a0803fe9004e008002080c02f000f74806a08014e70016f880300b3d7800060b5cec000e0984b77000020800c25aaf800e8093e641000018800c10000610ae5a080cc09d6c8007a08024d901cebc8054080c0f100212c81d45c809c00280c075c00020c2230003c547e08009408003b308e2308008080060700e9c08036155e84007c0801ac900f9b4800c,
  0x8d12eb00003c800e4abd6000be08019a3001f44802c12bc5c014401a41c001208008e12701a080460808af1001a04805c08690ef00014c80a2476098000a0821acd0009e480780804dd7004f8c803005dc54001e080122915e838800c087c601000060801208067c100f3e4800619dcd0000e14e15c003c080004908002dd0dbdad41368bf8f0008a080013900b70c80fc09d3d9500000c8012069f00049e08008bd0762cc80fc03a73400da319078004e75439c01ea13cd88000cb8daf000323723ec0028081bd510010ec801e0a4b20002611b124002a08000a302f000c096358f9c002e080123100556880200800cbb002c38805e10fd7c00260c221000120800e5d005dac80120a856d7000008803603413c007e7fa38000e248b36400540809ea1002e8c800ea14dd80060081e239000e78802a034e7c0258080040902948c8292,
  0x8c7b48003c080006502e4008058080015b04de5080240f2b0800440800cc7381280833a2c0c4c007818b6ac032c080cae5000cbc80403255cc0044080652f001064800c080009503502480a84f5764001c0818cfb00012c801202572800020809d31008d7c80b2046890000c8a0048005c0817959000340802a184f040006080010135b2e080401dfca000301e4680002a08051f5000954803c0800529003e04801421a7e400a0080006102e80c810a1adf8800d20637540048880fe4002a23f03000580801253024300808a093d1400f808002e300dc24860a030648000608040870048e4801e080014b0800209026521001208025cf005874803813123c001c0b51c40020164b64001c1d8e9c0030080048b0478ec800e0c20e000400c70e000ba083350b00009c805008005cf0043fc80040800c83002424804a277f10003a,
  0x8025930420f0806e0800ae702adfc81ec67900c01ae0840a3b00054082ea904ffc02443f43140002081b37f000ca0802e07c65c002a08000952514308018080004f08000f10c930100361018d40020080124701214c813e0800be9446138804008020110baee88006080949f0003b4803c41987400560803eb90328d880044e4560001401dd380006080042504d59c806c08849c002e080009708002f904402900840449d000f208b61af00001c830c1384c4007099f7d4006c0800dc9001e54800808b6b400729d21e8000a247e54002478210c004e080269f0b55f080060800557153e7c8054080045d15cdd4801408444d1000344809c20000079b4eccc0d2b56a9801aa080f52900044c81423d54800006085e44500015c805608000671867b880180801a870859b8806a7812b4007e08000a7018ee881bc080491f0091b0802c1edd48003c080098901ad80804008039cd0015008044,
  0x83094100009c803808049b5009794806a0800869001b30807a08008f54121b4801e08004cf120ec08042040714003408004490a9a4c8012080033d012c90802a080009d04e3cc800cd44d140060b0d75c0056a776e8002208027ef00081c80240801051005a848024080049d0059c4800ca82f040002080009d080052904bfe9004c080156b002850804a01a60c00121806b8000a08638ef000024801e08139bd000138801e08064ab01866c800c1000167028944806e531ab800100830049000168800c0809d15000420803cc772f800b4080009d08001f701b00100420273b400360800c110e61308084205f9800440e458000ee1159a4015e080285d0d4558834608238eb0000fc802a08004eb1051088020409bb80048080baaf000368804c40a2e000f008000e302f940806e080d9330008fc80120800a4906b0c0804008005510593408006081e5890001ec801a08029f301490080228575d4002095c0a40016,
  0x50c608003607d14c00460827c250008a0801a0803ed7028d2c802a078f28007c08000a3068d60806008111b30001e0802008049e10003e0800ad0de2c008a13c428001e27b67c000e14f020001e080056504e43c804c08000b576a124803c05b19400300800f07470d3c810417a0dc01440809aeb0010948024080d0bd00014c8034080016f0ca3148072092df0005a0a1cd2100000c80180800d2d001314802451f69c011693218806840801db317bab080340800e4b0060d88008081683b001838801e08000c108000ef1aae8d00160803b7100a950804408006410093088004045c0000540800469031d8880664a71bc003240edb800ca080d415000714806002b62c000e15032800067248c40004080001f0b15f480a8080037106813c804a125540000a2efa1c002c087724900005c803c0b2024001608004fd0289b0885a08016cf0bbb148010080c39d002f348054,
  0x1b5f34002c08010b100523c80180813ab7001634805208002ab020880800858f97000b2080cf4d00012c803c020364003e0809a4f006208803c0255200016092767b00002480240800f4d06bb5c802a080107b000df8805a0856e6f000114801408000e308001c906135500b20835a6d0000788624b02a1002cc065258000a7857fc002c349d5c000c8b221400061155f80012accb1c002e05d648000e1ece0c00420819c8001c08000593105f08062080040727c5a4803a284988000e13be14006a080069d019008807e08435fb0003248026080044f06ac60801051744000ea02a39c00b40800f7f008664804808004090358bc803814017c002a0800dc7001570802e083a9c00563de2380022080122903b79c801a09b20cf0000108064b52ca800561af5040058080027700789c801821149400620800d69011b4886b8055b180008,
  0x80102101151c801608000fb1c47c0822ea85c6401987f6d3400b40b5614002a080089b1abb4880140804d950052d08052a67e2c00321e833800240801e01000980802437874800360fea2c002a08010fd001ce8801208001f7826834800608000f10800481039cb9001c0802cad00acb08008080001749b100801e080032b0322e4801e04eb38001808eaa7f000038809c9ba6e000362321cc00220800b110062d0800609ba54002c0801e8901103c80360815fd300146081900e83800386038b9c03dc6119340030080279b045aec80020800e17002db88030080585d000848808294adcc00020b97100070851f70001207a91c000c08c304f0000548036080380b001a58805a57057c000e08014e70442a8800c240e80006414be18001408148990002b0804e70bf040010434e74000c08005a74ac8ec805419104c001447270c00a0,
  0x70d804000a08000fb119cd0802a1b5d3c00140800ce3011d64801c1e6d8c0036080008901afd0800608354fb00006c8020b850c400160855ee3000288808008001f31dfa3881ba02c51400960800f0d62b9f881142a051000a20614f4006e080006b1649f0800c08066010014388006080cbb90009048054080ca3900087480d0080480b00fe4c82e808002930e26a4823003682400a6a382e8001808009a9005ef8802c080cdf1001de0801608000b3080031d075ef500446f9e84001808001192aa18c80281d3e8c00808bb514007c57aa04009e08ca26d000068800c0800b89018aa0804608003b30eb92c802c0827c49000b6c8048d82aac000c08176930003448058080003b08000f1067ee500683b51e4008208000b3019a10832a0800185080026908103d00aa6cd2b8001863c5480054027ef00012080142116e734805802e164004208001c901537880801cfc18002a08019490082f4809c,
  0x11f7b80006ab93bc002205374800240434d00054080134903b0b886002db77801e608003d103a4ac80261ae67000120806641001694808208001af1034e880324168c40064302514008008016c3024794804608ad42f000090805c0199d80012080762100706480160fcbe8000808050ef009fc8801821bc780012160bac007008007f7010b84802a049a10000804c8800012086dc910000648090089152f00010c805e0805c7d00eb80801a03ecd40018251bb400101243a4002c0809ebf0053e480060cf2180042080047f00475480a808562ab0000448004080024118b9ac801208016e503b26880080cedf8002805ca4800020800d13008d2c8018080031d9bc32c82b8189b2402560fe3b8000e0742c402640b311c01f808cb2400700425040116243b380088080ab0d00112880304875a8001a,
  0x2c3cb4000c2e075c001808021f102aa4c80120d1480000a05994c0012358e78003607bce400420800191080055d009c190314b7f41003f4080d2a3000168803e080188500baac81146adcec00160800097211b78807a0800e8f5bf06c80120800fa33e3960800408000a30800851019d2901980800fb5005b9880440802f270029e0801e304abc0012080019908002ab030a4100100ac0e0005a42c7ec000eccd6300006083ed110002a48046020bf8002634117c002e08002b30083d0811c04bc88004cadcac00024031c08008a0809dc3005c4c85c60800223577c1880fc050f20006008000bf0a51608024a54ec8001e085959f000134809a080003b04252880560800e21001cf4801008003b30bf694803608045ad0003908026084fe5300004c80e2080bd710002a080020801273004eac8012080146f008248802e080e16d003c9c801e082c61d0004e0807208011270355748018080076102fafc8032,
  0x803d3700213c80380804b7700038c80101234140066d29f900026080004308000d35c5a45003408016071e2d84808c9210d4004e03365800660bdd040070aac12403004edca404760758b0023808002e7009300803c033df80006061854006608009e30575d080020a799c001c07deec00c60801877008178801e08028f700606c800e08023d500d3f0801c0801079002d78802681193c000c082929700008c800a0800011268fe08050080004908000bf07c4c1000a4550c4007a080193300e788802a01c2ac002208001cf009c60804814e830006e08311fb0000dc801c02f82c000ea0e76000060947ec0040191c94007e05302800324c863401f00805ebb001e2484ac08006550a5b2c807802510c011808001a502385c800c225c840218152c54002808071f5000a44802c08346210000bc8016214380001808071cb0044108032,
  0x80b90300264c800e0803cdd000c70802808219790002a080a40a5513d0000088048b8e3c800120803ca705167c802a08004eb0031d080281c6c80017a080025f0800295016b3d022209c8e800b408000710620a0808609010dd00005c80160800925016458803802915800222f8b84008c080149f00216480f604669000280804e85025da080980805d55016310830a10000590c8eec803e0803ebf00f6a0803008001cf012e80801802c750009c1138e8001220c824003408013d515bb5c800e0801697009530800a878a240032028a98000a08005d500a65c803c9c0e7c00262c6c60002808074b700db90800c0800281033c1880c808022870153b88088088ab805a8080084101455880de0800e8700529481860800fbb0faa00802808346eb0004b0802608025d900203c804c98a30c001e080064708dd508026081b1c3000344808808033f103558c803608169870001c88008025eb8004808286f1000ce8802e,
  0x8000ef1e3e04800208001a51abf18803c0ab430005e08039830008dc804808016a9004f7480780801f9900198c80182c9ff400860802b270023388028080e2ff001cc8800208029030010f48004201414001e08a3717000060801a4ecba400cc0bc63050000048022080096b001890807e08009e3002acc80500381a40118083b25100005480bc08003fd009c1c800c97738c00540801271001c7c807e081dc350000b086ea08005bf003284807e278f800046085062900003c803c08001a3c38fac8030650304000e0800035158800800a024a14002a0800eb96d21688036080044504479c801a210328007e05df3400160801cc90024308024080048101ecd8804209ca4400080c719c004e08008a508b448803a080017f1e956481100801d63016c24800c080808d00492480101236b4005c049624014e082b2490006a88378080070900a008808a0846e8b00003c800e2717c800280802aeb080418801e,
  0x10aec00046080524b002d2483ce2c906801ae31784400aa0807f390002c880340280800030080074f001e60802014cd20000608001c1061b34800a08003a9189840801e080009d02da1480362266f8008c08006d921eb00806a0801327375474804e6eee90007ea86954000631495800a2081db0900024c81fa305c30006008303e9000070800a14c22c000608038b70170708050031d3000d60804ea10089c48320803ddc004208008bf011c608012094a20900002c8006080079d004f9081e0083b7000640212b8009c092a90002aaed8cc000606105000680800eef005bc080881f1550004a217174008e08000e3010f808038081e0e9000cd08190153c90011a082f617000444815e81250000064ad7f4000a21b820004808002e7008f708086081556b001fe4815c1d5b94004c42198c04e286bb500022,
  0x2a22cc001e0801c19002080804e0800b291519b48004082153500006c807a0856580054082a1c90001c0801e02596c000a2046f0000208005a7018a4c805a097c1e3000028803098183800100332580006457a7c0020082c755000a348078035abc0042080274d00272880ca080006d03645c802a666c900218b99020000604e70c014e0801517050598804a08105cd0006c483b808873050000248168d4aec4013e080010d013428809c5d7650000c01dcb8000207ab54001271a6b0001201b85c000a04c8780002046744006c088aaab0000c4807e0255a000f40801ec50d54c8801a049b7c0006080121f02460880820800b1b00f7bc803662da38005608059bd00166c801e08000ef08ff2080160802605005b448042080337f0016b080200800e571d4f708066080157f013f0c80d2080a6cd002d80801208002f904c4b48028081bec90006548026,
  0x8000bf08001f3068e4100ea0ab904002e0800d3d177210802a02bfd40014080090700dbec802a09a640000cca3f88005e086420700024c801a08011c3001948802408001cd080028300e471000c7dd7e80010032ef800320b5e5c0096dc0b2801d8080685d00160881e22286740010080fd9900116480420801eef004f50807e080025702d0b48048080065b1ae76480086ee7a4003015a89400360804f6d00254880760a215c01f208000890ae828813a080283f002504819002a2dc003c08021d700078c801a080a41d0004a8800408001cf0102308020063b30002e0801c2700acbc8032080006b0d7410801804fae0003a16709400600806d7b0010bc8048189444002008012370013ac80240c6eec003c0805b97003a5480ca019de8002c0800f670fd4508592080c02900102c822a0804bb5006e18801803ae98002208f6dc0012081297d0010e0801e613e9c0014,
  0xb608d8006a264834005614604800d8071d68005817bb4800aa04fe8c01ba0800fb506bee0827808001fd019c90815008145f3001490801002f19000740800a7f0097b8807c2a4a700030875670001e0811e4b00399c808a16a760005414cef8001e01ed1400060388b0005408007cf003e88801a0800cfb0dc1cc800a0800b93023a00803e6f9c7c00a087831c003c085033f0002f48026057080006c080002b063db8800408016cf0047a0803c1adb8800500800c5b00f2c881e66d73d405320827ef50000d8800c08001c937a64080440801f6704e398800a080c8e30005c4801e08033c1005748800608004c1003b3480189b6afc000e0805d3d0003d080280de2400084080065341f598802410f1d001a60c95dc1000004808a03d630001c080015d02d9188006036d8c0014041a340036088207f000088801e02144c001e,
  0x8220610003f8802a494b7c0030080b82b002a34800692ee0800180806217004e28803001d498009608005bf01444c80820803a27001338800e0806113000f74800a08025bd0e31a8804408016ed008c3080767ea5cc005458e30c005a08aa2b5000018805608000b302ec84805241a4f8002a02a474007e080123100fd9880260b73fe700000480345b5c84002c0bf084010208060ad00add8800a080426101026c80244d8c8c00c208255f1000d2880be080031d10866c812e0b70a0018a080170f002b4484f80801ad50025bc8026095c0dd00001080060997e40058080067900537c80260824fd30000c8801e75cc7c003415510c00063390d800de080279d0007bc80260808a5f004f30801e080399b00100c8064020ba4000212d2e800360800527077fbc8198060c1c008208000b5209688805a189ccc00420a7a900024080043f08eed88008080127103e7088168,
  0x80050b20ef64848c0800017184a44c1de0801bd100b56880a2027d74006059472c0084132234004e0800d013784b0801804adc0000c3fb0e80042028b54001208011154f2480801e2fb11c000c080060d0100a4801e08009350022b0800e3d7b84005a081234d0002e08030258740003a080050902718c8014080049d1617648004082f74300051c80da08066c50003688066080067901a72c8006080189b009830800c19eea800b20801c9901f7ac808c08001251bdab4805408b09400040f66b4009608010f12098e080500803e11000b808676080050bb5fbb480b008574370000ac800a080022d35df60802c,
]

theorem S0 : RSFrame.seg 52065122000000 52065122997626 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004414500004110504114010114100404514510514414114114100400110404014404104500514014500104510414400414514114004100010010510515155510010545500554514554414005555450155545550410415154555410055551554451555555451415555415415051545541555411554555555455411451545551455551551555551455555451555551451455555455555555551555455555551455455555555555555555455554555555551555555555555555555555555555555555555555555555551555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065121991808 0x0 D0 7678 = true := by decide +kernel

theorem F : RSFrame.finOK 52065122000000 52065123000000 52065122997626 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004414500004110504114010114100404514510514414114114100400110404014404104500514014500104510414400414514114004100010010510515155510010545500554514554414005555450155545550410415154555410055551554451555555451415555415415051545541555411554555555455411451545551455551551555551455555451555551451455555455555555551555455555551455455555555555555555455554555555551555555555555555555555555555555555555555555555551555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065122 * 1000000 ≤ n → n < 52065123 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065122000000 52065121991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065122 <= b) (hhi : b < 52065123) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065122 52065123 RSData.cov b hb hlo hhi
