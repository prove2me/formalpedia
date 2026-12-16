-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999679
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:19.031098+00:00
-- url     : https://prove2.me/submissions/68ff66d1-3fb8-4784-b653-90de29832776

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999679. Every even n in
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
  0x814be7000ec880e4ba310005f4620738003604492c0016080a493000780801815693000120801a2f054b94801a2f29a80022080047f085c2c807e0804681000ee880aa080008b03fd8480220800ad90062a0801a081727f002b1c8036acfd800034068688002ccacb4000b8080060d066750806c08098150061f8812c082cf450005a08008080d1990029f08016081a95d002184806856486c00460888480026083336b0008ec8034080098f03f7448008081157f0038ec806408001cf2cb254805c093ff4002208038dd035100809c08008f5066fd8804a236ef40088047394009034c8b4001802340c00200800d8156a88c804e08005510135e8804608030710890c4804414f97400120800aab22d0c0801e0811147002d048054080281b01a06c80240802d6100077c804c0934e1900000c806e6bea60002e01f824000e08e97800cc080090763b6508024c316881628,
  0x21c89401be01a9780046080f7b10032dc800e1f012000060c317c005413bc140078033ac400280800097039b94809e044290000c08015970df5b8803c13df20001c080684b012618802408010a32e5d20802a08010790538a4802006536c001c0920f4001208002653a21b08014082d07f000298809008002390bf37881d2080377f0057cc803c0801f99010c44811013a95c0364080d2f100026482b804ea14001e080612d00088880500ac658003a5295fc0056046508007e0801fbb01b7cc801808171f500089c802208000ad080010d070ba9001a5079c4005e568608002608000651a27148082081f205000ca880260ccadc0034020bd4004801fe0c00a2100004f08000e50482410030cd75e00092080a231000844801e08000f1027e00801008000b508b9e080440806a910002188046080013d2c9c948066282c00000808006852e1e70802e2932ec0266,
  0x801073210d408070080637f0056a08012080029500f3fc800208076b70070b8802a080009d080023301c12d005e69c5b800d408000430a4b0081bc080026b007e38802808024af0011e8805a08027c10016d48060080254308091c806e08008690197f8800a036c54001808014bd001cec80b04ea1ec00b2081efc10004e08024247008004e08002090a35b4805608000b30800191066831002a2f38ac00a8027b5c00100803029009da480567afda0001e0870d1700006482f215d44000a40787d8002e8b4fc4002c26e82c0082080055d327cc0802c0800db70c31788028022188001e080076173317c80080805399000d0c802aa80dd8002801c488001e0562bc00300a9074003c083da750004748020266b84004e08000df5ab33884260876a3500002c82869ff8a00006080089f9823ec8012080009d6f93308096046f7400140800bcf2db9d4804608002ef014a9080202324300046,
  0x80041b4a9b9c801208011c31f8de880280fc22800540809fe5000480809e0805cc300076c80de197798001c0801a930237308188080017f321140c076100001349848c802a08020ef07ef00802406e868001a93338c00123eca20002a080420502aa7c80361a4e2000605162e001daa8fcc4000a0800c8900691880c02b09f80030170b6802b208031c3000bac81ce08002ef03e41880c0080305b00a3388174080352d00291080a40a206310000088036080c371005b1c801e08002ab441620800c9a9808001c7b5eb000560801319001994801e080f5d1002a688088080085f00bef8801e03cad400da0550b8000a0807f1500c3cc80080800a21002a1c80960b5b58017a08673f10001e4825c082100d0002c480482663ac001808001c10d7ebc8056345740001e09a115500001c8060081cc0d00026c804808959ef00001c80c60800c9d4d49c8801ec0d74400300801d210696dc8066,
  0x80001d161838801a0747ac0016175fc8005c082e0750001c0808808006076fdbf08026c28a54003c08b819300004480400801d5d00b5bc800202f2a8000a7252bc00500a95ac002e14e6c8001e0800eed08d2ac808027d5340024087cf400640330fc0012029208001a08085cd000634802a033d60000a080014b00b2d4800e0803ba501451080720800ffb014af4801e08002a1080035f030e91000a08071210006e48122080ab01004e28811e04c9d4011c0808fb9004a5c800c086c2b1000154804650e56001400800f47011da0806475172800d408000e5024c10821a287904010217cfb800ec08001cd00dae0801e03797c00a0080220f002dcc80069f715800aa093f8c500001480340b93f400383b99b401d20cf4380014081dd9b0002e0802208009ad11f64c80723e1d3800380ce488007c01e27002540803ebf003aa88066,
  0x2c288c006c08063e900042480400805c87000624800e08023a700eed0807010b7b00014080d9d30011a8800c79b2f0004208006ad05023c80220802429000b588006080001d080064710c645003608004933f171080420befbc008c08019cf001a9c83ee2778180006080c7c1000dd4858408098f5000914802a0803fe90058d080300824dc3000110804c0285d8001e080189b14a71480020869c9d000028800408001f313c6b08006094df400480b2e3c00921464d000ba03e5dc001885ec8c002a4354b80004081c58b000090801e0800907036cb48044080112707f4448064880014002a0800d8d005c10800e103724002e08001cf0e5818808c08092c3007de0804e0a9184004c03a794001a01dd880022038afc020c08022bd001d3c801c08aa5510000b4805c02b07c0690082767f000374800a20f77801140800b6f017010805a08036610009e4800e7d71400034,
  0x4b452c00460801a2f002fa0803c080009d020c58801e08b2fdb0000848234081152500027c8108695c64001a080033d177100801608002f51b2664804a0800a39011d4080100583e004280819f210000d082e00800089d15290807a03fbe4003c080037303f79c80100807ed30005c480200801da7054164802a177b50001e67d0d4000a3164a0000c080321d0016c88030027f78005c0801a7d006e908006080062f09b30c80cc05c4c400120801d990144e880820803b4500066c801208008bd01158080200808023005cc080ee08001012513048026082d9d900008880700800955095da88002023894001604606800ae0e4d7401861aec2001d6080127d001024858601cc98004e0818181001af4803e0812d730024108060057070001808d1da7000020802e16c05c000e2b3cb800121a7fd4000a08001994cdd3080660801e170025ec8020081caff0013fc800a043a700026,
  0x8a03c00620803c65064ff0819e0800c31719fb48004080010101b3fc809c0804adb003c2480140270f4001c08004bd084a748038082f7ef00031480d2bc60000078114a100024242258001208097390032e4804208048970008e080700809c49002940803001aa60005008015411f1fc0804c0803857000978804a1df134005a08008e90a45a0808208025b1039984804a95c8480058838b7800300800067086bf881b008000c102aaf881d00693c800f61abd3c003c266e34002a080033705ce00801008a030d0000608038080159b0bc810803605d9c400404e9ffc03620802d4d000a40819659f49c01ca12dd00000a0801b651b177c804208020ff01ba98801408000d308002a50118410018022c10000c080083f5e7678800608019a301133c8046080105100fd20802a080067900399c8002799ec800220802c390367ec801e080071f00ab4880180c733800320801607001f348084,
  0x1cf2a4002208002ef00c5b8800c082b5c10000c0801e0805fbd0020ac804401c45c008e08004c10a086081b80f23b0012c081996300078880dc080151700216080300804e8b00240080920804bdf000afc8016079ef00018080109300498083c80894100154080013d0636d88026094124000c09851e300001c808e02161800320376c40006080d945000f2880280804919042a6880360f4314003092759400602037b4001a08212e70003b8802e081d1bb00029480020b9ea8008a0802bfd090a24802a08015c505b78081b00525e00060080013d20cba0812ad7c1cc00a494c2f400520801c2b0d7ca080120803ffd002034802a080017f034b1880080800115c64018801c080047f050fa0804e0802fb30008f4807a24c4d00030080122b0a45f08624080862f00174880760d6914002a50ec68000c08002a14a8d10808008069e30037f080640801ff305269880262d32740004,
  0x7b7d4c00189b253c005a01f908005c080281b0e70e08004137da800680c9b78003c16c85000ae0802e0d00844c802808014b107f734803808141d90001e4802a08004fd00a4608054ad9348005a08046cf00281c821a08005650038d0820a080771d01403480e40e1e1c00ba080051102d480800208000530cf38c803c0803c5300141480d60800065068fb880560802c93009614817a0a85c8017e0801073000f3c806e080051b0af46080043bd3180008035618003c0536f0006608061cd01211c8030beabe4001208000950b3b00805227f3fc002608023ad00343080120800e6b001bac8034080017f1be34c80a80800d4f04b60c80a208018490044708032195604007803bdbc00340800f950022bc802608068090002f881f86022a8004e25eb9c00a8969254010611f100007e0d36d400aa08295f10004708130080016f020130801408004d50034888006,
  0x8008e100236c813c080068300cd1480febf6708001c0812deb000120806e03cdc40042bba780000a08012bf2478b481222b740802b20bd0eb5000004835408016ed012944808a0ea4780136080a21300072c802c12bf14000a080229f0015f080504e8290001c08003015739d8800e1dd2cc0022b004d800380800f95041d08802208006c5004bfc801e080099b00664880480800f431ce738803e02bc6c005a054c88000c080591b01e970801008002e3029130802a1dc6f400a20800287009918803caf530000060800281111b4c8020070c64005801ded40012080115f479520800c08004091c9c3880a201c2e401b80b86c4005230e070001e0804a4500ce3480b005774c00182c517403fa080044f004e30820a030984003817a82c003608002b30055c0803a0854bbd00027c80080815fa10012ac801c96e01c001408000710422ec8010,
  0x80e2d9000b1080740803f3d010da88042080125f01115c802886426400081f7bac009a080a39f0055b0807a08abe1d00001c80220819cdb001278807408179450006508046acdcac01620e118002dc423df8000e08073210045dc800a080116f0a3b1880140800a9708b69080220a660f900000c801a2ffab8000608001af08002ef00c365009604754001de08003d10d2984827c08006f7002f04803644cd60002c081c1d1001208803403e460001a09347c003a3e7108002c08006bb0057a0802a08017f30c7fac80240845b71000064807801acfc000a08003ad5fd0c080261b41fc0066081b5e1000208804608002d710e92480e0085596100007c81960806b9f002fd0800202089c00b2080017f251b3880e408017d5001980806e08012470029448036080667300d078800c0310a000240802a5506407880042ec7d0003c2800003080006bb23db9404a090a54000a3ce9d00072080247f03e8d48020,
  0x80157d0d3284802a024918000608028db0624cc801a0804d2902ecb881f80801f010033e8803408008290021c0800e08018c102488c80240a1fa4007c0833a0d0001bc801e0d7dd8000608089f500191480ae0d6d400030080001308005db10f7a1006c08007b53af2788084080031d327f008186080010d00dfbc80022ba6900018c44e40008808009351acdf08276080401b0129b4823039c50c007e08012bf007198802a0447ac001c0800709d3c23c8044080247905f8b4803c08005950368ec80ca08005650061f8823c7b91f000ee08001c1080023900dd0500440bad50700000480042d57cc0060087d74000e4914f8001c7a283000020657a4000606de40006616808c00cc080dc9900196c8018080346d001d3c800a080013d00e9588018084af5900013880780806317000468808c0800fa30db46082680896f0d000030820a08b1cfd00003c805c15e4ac0046091b78001a080e423000374800a,
  0x366780003c97f428003208009eb0026d480ac0428dc008c0e7c1c008e1fc6f800420812f490044348008712774001035057400240800265053994806608003f507f950803001b5d0032a08001a50201848356058910009c080206314ac0880160830e9f00018c805a08004ff04105880d208004cfddae948042b9d1500038080cb290068c0807202b864002a0801115098eb8800a08029e901c7dc80201a3414004208141110000d08018080aac9000200802e0881007000024825e0803121013ba88012372fb400080800c2f0135c480823808b0003c12748800361642bc0062080090749eda8812031c79804a415bc8000160437c400a408000472883ec804c08007730039e4804a08007ed00e020805a07f03c004eda6ef0001208070cf00071c802208001d31e7d88801a314a5c0018095c92900001c800408041b700e28c80360800bdd11af908012,
  0x8002f905cb6c806a2bc23000140802bcd075ff880167b36fc006e169d20008e0801bd101a6f48044084fcaf000034805a07644802a088e448017a34fe7400a004f41c00060475c8000c0803b7b000690800208001eb08002bd015afd001c08300e500021c80aa08089b90037a0801c12da88001e0800af30063848096080062375b40080b0080741b000e2080dc0546480258450e5800240ea6f00008378c20002808000ef1599f0802c02f7c8012a28c47c004a086010700007080ee129a14001201c6b0001e0802d1d006b94808608069bb001ca8804c7b59d000a8080009501986081320805761000bac801a08015d7036538806c0412f000162ee654004a083c175000130802e04eda4009e0807b19004508806a080004705385c81280829b690002bc81bc080017b00d72c806c08088930001e4806043171c001801b1e4001247fd100028,
  0x117b340006080d60300031880180f25c800120802eb107c4ac803008011fb00849c80aa08011690018508004080097700ac3880660800d4f01d724807e55bae0003602085c00060a7058001e01c3a4001e08022f700b130800e0afb44000a0800b0309c480809c7f31b800300bcad8000c080826f000ff0804408007d300734880360801b730aa20c80760757b003a208011a1036eac81f408007570072ec80ac046fbc003c08021490006e4803c02a38400260defd0005e083047900009c80a4080c4cf000454817e094890001859df00005408005ad2bbe8880060804135001d7c80b02ba35400460556e000320800fd100143c800c59047c004e1c23e8001c02799000868b6b5c000609d0d8000608decc00120800337097f888016b19ad40074080006708002931b2bb50258104f3c0142178c80006008000e508005650171c100ce,
  0x1acf8001037e558005408001e708005990076b10062080080f135f4c81240f63cc002a0800ed501ad30804408035dd05e888804e16a4a4010e080006108f4d0814808021e504cb008038080017f01055081de0805071005d3c8030080678101548c805a23d84000080ab530008e080017f08001c9013345002040933c01845d2b2c004a08003350cbc48802e080bf0b001cd480080daf9c0028636fe400360412b001b611dc6c00c8026bc4002a045940019cdb2d78009e08045ad000364806c9132dc0004080dc31002d9c800e08010a50202f0809625780c00220815aa5000ba080500800ceb017e4080ee9dff44002a080fd0d0005708030080029301b990804408023f3006da880460a888a100000c8248087133f00016480a2080251900195880423789bc03729820a0004e08002b30800397005bcd0022080450500cf0080123129cc005c0800cf758e0f4807c08037610158ac8054,
  0x8036f70010808030080540d000ae080aa0800a2100165480840806ceb0087c480060802ff50123b880160803ca70003b480b60800a8b3e822080ae0c0ee9b000004807c08000e3080013301e00d001e080052908f1f0807a08016071c7dec814e024600008c02c97801ce0806f9d002cec80ac28b0fc000208016bd115bd080280800e6b0f34e0803c0801241003fd880c2080469d00f1e4800a0804db103c450823c42cb3801e43bfdf000d8080004f3661e08008085aabb0002f08036cb161c0046080366b000b58803237c654000a4384e00026418bec000c0802b6d011f8c801e1fac80000a0259d4001208010af0108d880800a6ad8006a0a5726700000c80620801253067ff080780800071080076103e241006c2aed38003a0802e9d0009b4831a08001eb024340802a06e72c0004021c840056086798005a56c5c40006080052700cd2880480a4b8e50000088028080363b002448801432ebd0003c,
  0x80006708003590afde9000203584c00100801a03204ffc85f60a96b800786e901800120806a3700032c80ac07c05c001e07ab5000680801da503e0c080100800f675e04a0802614fd94000a0d2840001a177df40022080050900dc98803c9e6310002a08024cb0400bc801a0cbe58003a95967c005402895c0012080349d00c46880680840bd1000328807602588400621466f80234081dff30013a0801c080012577f328802a1433640054340d3400c8096c73500002c805a99fd88000c0c0a3000288613c0001208001bb4d7fcc80189ab1ec008a08001d301204880c00800e1d30feb880e61d17b403220800f590f8bf8807e159a14000808025ab08cbc4807008038ff0003fc803e0a05e0001008006794e054081c837e3f001820800c730035d4802a0e8f180042553934002a08000c108004e1019f0100280801f010af2308018,
  0x810ff70002288036080b50f0040a4817c1afc54005808028f702f2ec80fc0800655004fd480961a700000440faac800480804be900b528804206e4a400240a159c002e0801ddb0021c08048080514702019080a23d9b8400180f4cec00540802ce30017c4802408018d9033f8480062f4840002c3afe38005219ac94000804064c0246234d5801680803835000e3881383a00d80174080051b00c700833008004ff9fef20802a04efdc001208002c50a0988800408053b900efa0800e30481c000a08000fb0c89d08024080055101423880b40800313011f40804e08001bb0088ec80421cc4a0001e08090e900018c801e0800d1317c1d880660801d7d09eb748012080026500e7a8804818df08001e04509c00080535f401602c022c00147bd78401c0080098f0056c480ec08920c00240d4c24001608001a500b148800c080040f138db08024,
  0xea79403a20807a93003718806608041e70019b4800408000b56d8d44800809fd9c0070080bc990082bc803896e8940040080010708002c501041d001a080006b2da78080d0080023300cd20807a131c6c001608002a106bc40803c0914e800560b5b7c00ac080004f0508d480267d301800220b4c84000205ca7000040800c3120f08880ae08040b7042f6c80c604ca4003b6080619d00a67c8028080493700227481ce080336700e508800c03d290003008018d700f5d0807a1d953c0022084034500019880920807589010e34809c08001eb01b094808201b918000e080307d07340c80062ae270001608007731a595c8002080026b04ea00800608004cd016274804e0800e350329a880220534cc001423308c00645577cc006202eae001200867e110000e082f408043eb04a7f8831c08000ad02fd0080200804451002fc0802e09b0c2500000c801403bb24000c08cc1070000648076,
  0x89240013808061550039108058081ea1f00042080b0045f40003408000df025878825a080348b004a0c8042424760067c08099fb000f48800e0800a4900cbbc801c03d464000208012bf013130812c081fb65000298805804cf680012080079f06a4f4800e4732d8000c254990004c08010e70325c8806808d4c5900005880126d3ed4000608065570004b880106dd3b8001208061f100840c8038080071f659e54802208015412f8260802a08232c700009c8008396ca4003008002cf280564805e0801391029ee0804a080bcf30028ac800a08001c901eb28801408046330004f0803c080575f00b1388132b9fad4004cb495c4000c08001a302c63480a80c6804012c08001f71725b48072978f48004e6964a400780800409043bcc80260678e000ae0814e8b00020c800a08019ed003a50807e08039bf00db9c80da080017f023c0081920804b59009a9c800a080004f5babf8805c1f7d700132,
  0x801337013878808c90625000d88cb72001cc09e86800f008000670800167174dc900200830ffb00009880280328f80156080103d0025ec8432a9348800a2080bfe100120c800e12bd68001013bf78000e0803c650004fc8012080035f00450880660816a77001ea48004124a0400020a037000040804e9b00d3c8800608138cd00012c800e080181300808080ae021c5c00480802b4f06ab9480362c78780022080062f00750c803216388000102c2aa0001a08002b301005484b014394401de08004eb013950801a080028108002f903c37d001008cd5c500003c804e0806fa300576080140800b47003928801829a0e800166aaf940044228acc001cd8f504003619581000902f8350001a6a168c0024083a87300033480220800eb10b0df0810207edbc00120800773193638802cc5d4f0002e0807255002ea48030081864000e3fe4c8003c,
  0x80028703a890805c2769c8000a5ba24400443aafd4001c0806ef300a2b4802c56812c00243ae0dc001801c8d4001017859c029408001f345f75c81100573dc00c07d9824024a0805b7900f0d8800c0802969075e40805401ccf8001a0817ff9001b1c80040322ec001408009eb32f34480e4080aa8d00cc64801c1768bc002604485800220cf5c400021301e00012369ecc002a08017630031288030055178002a051ca400401322f400140800fa306dbc484121c64e8019408000352e6000805801aa300050080452b000a108142080174102543481fa08001390f101880340801625002a9080780801ab9027d2080140802e1f00054880520800b4701bb6480560cc628001e080e95f00132480dea1ff50001017c0d000740802c59002e78800603b3e40012cab5d80034197c10003c11dac80018,
  0x80251900632c800a270960001a0804f4900569c8054ab550c00280807901000a5c804e080ca93000618808c080bb3d000280804603f1ec003e080060d0033588190d9966802900802d650053d880160800c8910b33c8050080dbaf00010480180771c4002e10ad60004402144800720cefec007807c294010c51e154003c08023c5001cd480500813ba3000104801e26aae80112209cf4017c080163300269c80603e506c00d003c234003c08151b500024c801e080011b4489988060082c3e30000a880ea081109300036c814408001390d64648174080f0a3001c14814005384c001c080458f028d1c80080245a40048088f00500001c80060802a2f02408082e611f3dc00200806dc3006ebc8012080269f00d430811808001395e97a0801408acccd000028800c080708d0158e08030080a6bb001b80804608001cf021c3c805c02d8bc00c4080299b092184827001c1940012,
  0x8022090024ac825e080012538bb7082dc14e7a8001208006c501d2cc805808001cf3d7934807e0808495009b888006043224003203afe8005202c3dc003c01d15400480802fdb005afc800608000b509fba080661da68400300800ed10956dc801208066410209d08048080023901824080a8080027703033080c20c4f9c00300800359038324808a0800f950024f8802e0288e4001e89442000060497dc001204d7f00048080028100672080480505b0007a0633dc00960373d001540800515005d78832008001eb0800209023b590010080013d0506b880440802ccf00db208018081f59b000cb0806616771c000a08000971017f080300803c6b02f13080c0080cdf70005d0822e081e15d000a2c80f001c65c000808005b3cb726c80cc931964004208016af0418e88028080276b000e88804a28942400283242c400360cec5800de08002d70390e48002585d78005a,
  0x68a940276088b68019c02bd70000604c20c007a0809665003bf080dc023da8012e080b4770003ec806a0803ea10063d880840800119088980800808c050008a02e18c00545c97140012080025702e9f080180800059d195a08022052824001a0802d07000b98802e4a4cb400d210000c78509f88068080107300353880049ff9f00038080006134da20804c08068d700f16880c808056150003e8812c0da2a0003c080e8bd0005c880cc397c30010e0800d4f003f2c825c0760a400e6090f78d00001080820d06d4001a8d4468004c080555b016da0804e08013f331cdf48066080696b000f78805c43ad80004608303f500026480aa4ed960017a080121f06f52c80ca555138000c08034f1016b00805608094690011bc801219ab30000466dd58001e0807efb001bfc803853f404000a664d58001e709a1c001e019e900272,
  0x8053f30017b8801a01abf400a60802e330047b8802a08016d900471c80480a9cf3b00000c81080800511006e1c82be2e8df802280807dfb001b1880e40f05a0004432dd580010080009d04aef8802c080706301246080dc0802db5000918800e0c5854003c0801609001fc480480c99cdb000004804208000e502cd80801e08726c0012446a200096d758140018110204001610906800740800bcf0039d0800401a5f8000e039b3c000c4f405c00ac11fed400260e461003909cf7f0005208037490063b4807e11fc1000fe68ac1c00420918f3900005080040869c230001f880360756e400145fb12c001001a40c001a08001e70975e080760bcc3400540a850400080800a7b01b2ec801c080043f015abc80f6080165503187880380800bb7033478802801dad8004a080215b01c2bc807208047dd0027208178080010d6767d0818e,
  0x8001bb0d95e4806208010250014c0800451571800668df2c4000e6d8550002802640000b6062aac0532025cb0001e1d04fc005c2c4ddc006c5b78f4001c080b52d0002048056080da1500158080125143b4001e154220002a084c98d00004c80b208026c9002d48801e894174005008315c0076080a7950001e081800800a97140d608144073a580038b676f8001005bab80002080f76900010c801275a76000a21868ec000a0219d8009c080b40b0024f0805c0805fc5000488804610c854005c080c613000284803c0577dc0078080bb4f00b0bc804602a5a00290080118d019540828e08027c1035f2480660801afb00b3c8807e208ce4003c093e540022080f8dd000c60803608020110625bc804809fd44002602f618006aabf7a4005a1333b0004a02c53c00e8080020900c9cc8102,
  0x8013d5001568804e04a88400ae0801d230173308114081561f000b08812640693c00161466100216080061700a74c82a82120a40016080096b3dc45880141ed700000c080005908000b53010490010a8d488003c3c05100048080dc6f0012c081ee3a6b4401bc0800355042fdc80060e24e0005e0804739020cac8018196b54003008049e103e01c800208206990000b080ca08001fd05c49c803c08005ab2a6fe4804a08f05000340800151115e18803e0801df9004a84804e080052f0108b081e00889f05000050825208454b70000d4819e0394d000220800337b1426c8042021e28009608098b900141c8018031374001e080d7270003f08006080127100243c803208df80004230919c004c08203d10000b4803c07029c00300802da100447c80b00802b3d006efc802812207c00069b59b0007a087e66b00002c8012082dee90000c8800408001f70ff5d082c008003371372308016,
  0x80ae590091a88078112618003c08022db005290802a34574c004e189fa0002e080037304fe3c805601b7d800280800a85001ba8800808009f706e0d880060b1b2c007e08db73300005080040936edf0000188014063e8000280803c0d0027308056a2c344004e44c1380034232f800044a1d008001e0de0c400360807aed0076908034080015d08001df018a9900548c2ec00068080034705e7b08034474e28009209b1a400783ad734009a080a80b0015c080fe080244d00ea2c80ac0802f27024d74828a08000d3080044501fb0902620802b99017ebc804e080098f002a1880f6080076d003ccc800e08000df015350802808029ed0038a0802c01d5b8001208062830058ac802274bce000420801da7001644808c08000a302713c801c05adbc0216074fa0001401d9380012592acc00300810ed90004348010a2c7d40008080bc1d0039ac8016080a0db000fd88038,
  0x5bde0001c03a8a8001a0801a7b0d8ea48036255de800340802d6505d72088120230b4003c0818c5b000514800a08001f301ce3080f22c0224001c0810763002a6c80183d023c000608001c908002ef01abf9000e063584001e08027af013400801208574ed0000d4804801c424004608015110e5d40804e08004ff0102e480060800dd3010128805adc0dc4005c1997cc004e08378bf0005b0802e0800515018c8480501793a4000a02cd000024288f480026ca195400820360a8001e023994001a08018ad0f03b880060800d690050b48004a62b1c00d28eeb4000e40a24f800420483fc0072028a70000808000a708001250de801007803abb000720802e7f0005748148080309502387480141e774406c4080022d01413c8042071c28001e080138705265c80083ce7340042080082713c558801c02a060001208050350070bc8062,
  0x8000bf080032b012f85001808000fb0800107112b85002608132f10025f0808808002ef635f40802c3ce918006c08018e501c070803631f67c048c0800b9900705481f6080024114ffa0807892ef5000080c8de000280a6530007208002c5012504802001a114001c08b1dcf00008480260805df101d0d8803a3a6884002a02ac6000200d97200052260394000e3ae5e0001021024000cc0c03d8001ec2b5e400660801aa71d06a080f80258d0002aae22fc002a08004bd06d418800c0802777030eb08058d752c001ac0806be10078c8803cd8955001ae08398570000b48090080001f13358480180801bc500336c802c01dddc022208001150800377063459018a088ecc002ab0c040006e08ef3c300001c81960b092800661c791c0006080019907386080ce08000e3080021d011a8d004623d25800621b198400060a9fef7000008801003ea180014,
  0x8055670127dc80284e663c001e08009f7001d888026081d63f001a1482fe08005170e7c60800603413400120f5130003c08004eb002fb88090083cde50001388174b15010006c1000061091128800c0e7240002c0f9868002e08007cf11a84c809225a648006c0805a110046308060080c4570001d0809c3b940802640804bdd006a3081183c2460000808000fb34ce708066033c14000a90f93000243889f8002a080a60d0005dc802a27c2400044080032901902880a203538c000a0800f4f02dea0805a13d42401aa0b2f0802700800137057d9880480800883004a28801a08026290efccc801e0bd038009a080092b1ba6a4808008019150bd7e48060080151103a93c807008002570a73dc800208008410057e080280bac900066080b11900027c806e080059f0143c8805e0807e2f00bf64801401db5402e802d904002e0803dbb0151c8800e8ab7940058,
  0x8017c9000d68807857298800aed7354400d80ba18c018217cd98006608a55bf00007c803a0801229002e68801409be10001608027ef0c2b5c80de09f648003208693fb00007c801861393400d80daac400c408002e3041c1c80f2cc122800be080c57700017480560405d0003c06f818001010c068008aa05d4400020885027000040802208006fb5f8bb48014087344b00005c8070129ef400da080676f00184081b408002690067388152080abf100b29c810648583800d80800347116fe880442a7930008e151314000e0804e670005d880d014bf08001a0807ef10008e480d6a3a5c8020008018c7000a88816802ea4800360836f8f000224800ac41fb8009808001a5b2b308800416d31000180815ed1003300803c1275d8001e035544001a080e94b0006f8807c080059f4ccfe080961ac5bc0014045c1c000c,
  0x61494030e0803af300084881600801b2f056148831e080030102b9bc802c0806ac9000e54804c08006ad6c069c802a08004e10099a880320804d830011d4801e08293c5000458801208009d90543bc81660806a070026b880200802573023ed880222e37ac00323a67c00042080195b1604a480300410740040a4d924003e047de000400800067063ea08048082930f00087080c857c740000a038964001e08025e100717080da4b090401503dabdc024008000d312b3e4806408041330005dc8018080c12b002cdc802c08017cb00556c802e0faa10008602e7140052080020903354080307864e002b20b538c01dc24e65c00be080026501294880380f4858002a023284001c080035fa1bfbc8036c7ffe00044026e8800160802c9f08d0e4802608030fd09b420801e0bfb04002414aa0c000424e904003e080065b028948802e0829e130000b48072,
  0x32da5400540811ae50000d4835e0802467001de881341ec400001e08015670016ac801616bc4800144784b0007608015bb00494480240867c63000024803cd836cc004808000b30e2c5c8008080010705e5048004080006504eeac808004702c004608004190a6770801e080d09f0001a480f008185ef00038480f8080fae70006bc80d6080167507c848829682f2d4000602cce0001208008bd00cebc800c080275300094c806c15e49400180b9f997000004804c08002ef0812c480360817b0f0000d880c00800b65031ae883020801999002f8c816808003e5036d248018080316d00077c801065ba4c00065b966800300270780092086d2cb000164801c15a77c005602b4c0000a08020c5001c2c8036080013729fac0800608019c700b8a4800c0237e400c27f509800240843cf70000508058080017b1aefe080b41076e8002408fa9000260621ac003c579854004c,
  0x8001155e1b70806a080074f017bec801ecbbec000902cf9a00024080127305c9b8800c6d6ec0009e0803b8100ba7c8004080042527a674801808fe0410000548072cb9da8000c080adc3000e7080422cbe9c00141662dc00180806b59005674805a2320400046080042700bebc80501c2afc002e080298f05a8e882f00801fe703f2688214084cf00018ada7800032080621d023ffc807e08001070183e081ea0e3f64008a0800265006408805cc84680006c08059f30032a88028080150504a208804e75a9a4002c08005fb0cca94800a7afb500012083fe0b0000548006080433300f360808c0800fa70048c88042089d129000094802e0801d350d1da8800c08001b7019650805a080cbb9006654805a085d8a7000228802a080e6530007ec802604fe3802040808c9f000200827c080720700140880880802c5900061880480802795001c38805a261c9c00262649b8000c080043f00ebd08042,
  0x5e3f80368085cd130001a8801e0917f4f000034801e080024b0dc8e08006080acf900014c802801b7bc00380800c25042ab480a613d148004808096fd000c48809808002e3134f78805408000c7024da0804608004b1069fe480f20577100298152b80000602808c004898cab4001a0543b0001e35c1ec0066086fbbd0000288030081244f000158802adcab040036081e5b10006c8800408044fb00048080061a3cc4007e080036d005c58805a080767300263480cc08013eb00c2648014109ef4001e553e380018077ff800340805e85025ad0805a081a23f001af4800863e8fc00060803347005ae0801c061ed8005c254ed001b6045644050a08011150178f08132080279b00258480de46b770004002853000062a3e4c000e080204d0b8e38801008024af006c488068080b22d000c8880460801615000c5480360802a1d000cc0800c080406100e088802c,
  0x167ec8018c08007738e7970806206219403ee1cc710007e2320440036b5348800068dd704003008aa44100006c803808161a100025c8004080812f000e1c801413918c0036031270000609d9b4003c0800a970020b480040802345019c5c803208079cd00ca60804608001f30465fc801e40c8180002c1ad6400100e8314003e080132d05d42880e8080c93d00592880ce080267b008da48034423504037805c5bc006e0800de57c45e880481ba138003402136000080810049000530807808043bd015b60803c074528001e0800dd31faffc801c0809f91000e4c800e087fea1000068801c7f73a00044658d0800702e4ec80210080332f0009d8813408024cb000770807e04923401000803e090637a4804406059c009c7691b4005e080178009c08000df08001af025e01001803a0b00060d4eb90000e08ca1ff00005c8106,
  0x8027c5019cd08094080aac9008d4880480835d8f000078805408004d5011c70800608017c9118bcc80480e331c0008062e1c001e0802a2502b4088036b170dc005e080016f00cf008006080049d004134804e082fc9f0001388056641e0c007208001611355a8803a08000ef37fd34801ea37d48001e080008908002230303cd00180824a8700027c818c3c8cdc053c089594001e0802a970ce0e0809a2cbac4003003162c00264ef20000ac0800fb5049d28800603a74c000c05742c006208671c30001c080d6b3cafc0008080944b00c92c80540807255019bd4809c08001850226b4805e080163d00349880060812dcd00030c807808001df08001e700864d0026d77ce0006046df6000180845f0001808000fb0197008016100005919ba1480440d2d94002a06ab68001008008db801d08800c080033b19ddc08038177f10002853c100005a01dea400680808dd900da3c848a,
  0x90b91c01760800fd1013fd0806008001330211f08342080d42700022c800c066b3c004e2cc6c8002808035170006788096023a2400b65a56f000604ee17002b022a07000240800409397098800618612c00260800b6f03a4f080340b93e8000e0803cd1044d34801c080085f74748c80d40801ee3001394801c080080f0243cc805a08232e7000120803008000430b3c40808c080629b016eb8810e257164004e0800137041c508004080753d0001f880124f6974000c032c7c001a27b128007e08da4c700001c80040806ddb007584803608077ad0141a88048d468c800a809d2cb7000018807a095523f00001c85b20809127000290807808fb41f000020805808078dd0013b080de091704001e0800337017418806608007db0028bc80a801a8d4001e08015f7048f608024080dc9d002e98800e39571c001209c478006408479950002d08018080068500f2a0803608003a16dc83c8002,
  0x8dec9b0000248048081f52300021c8084080275303e934801218b2f800540803f65001b90802c0220a80052080058f0184d4809eaeeca803a251d2d401c604e558001286165400300810e470018cc80020806439003020800a080016108003a1036895000e0806dc100871080100801d2100a23081d408164e70001c8827c0810d11000630807426c398005208016070051fc80028a63e00058b5b090003205284c001008016b501d2448002080295d00179880400d3c68008008007370957888084cc77e001366704ac0212080093502c950803a080065300cf9c8066080856d013e908018953a6000e008a8f1700002080a8080018504a0b080be1d5bb400e608004070bb7d8805a08485b90001548066579238006408001bb080029500a441001e080095f731c7c806c42f8c4002a9c8d48002a0e27dc0044081abeb00055c802a08040870051988004080854b0082e0805a0800cfb00e25c8078,
  0x800b93099db4801c5a0924000e1d099000302c4ad0002a0805179003904800a08309890006a88290169d380076041364004a084d5800701e3a6800180804d2f0029e880380800edb16af1880041d27a00054083b2610000d8805c08000a3515c008088080015b025530811a0800f430254c483e608006070082f080765b194c001a0800bdd02e730803a080006b0843248012044d1800080800a81181678804608007eb00228c8056083d52b0000d08004082d54d0003d8800c08003718e323080020b909c00ba26960801560801aa705378c818a0868ce30000a8804409f9baf00001080580807b3b001c20801e080067fbdff24804e08002f52d5ec880240800d0f01df4080a80850abb000390802a080050b027534804a080015100e488802408008e10cc8c081da37a7d4002e0800d1f0068d0801a03604c001e08000950233c0803c080029300cf08802a01ca44010e0800cfb03627880c607d62c001c,
  0x6ca20001408002cf9fb0788184080422f0008d080e003643000122b2c1c003aca8b58005a3af86c000c08019ab173a548194352c0c01020810e7100016082e608000e90ace3cc026032e280042170284002a080a0f100541080360803afd03572c812c084951d000194800408052270009fc80d808009230067ec8024064dac00500d5c64004608001c90753008012054c3c005c080143b013b8c80460800059080028304d509004a08028df000a84804c0bba1c00120803a1f0069a883660800581002c0480f00308dc001a08052130008d88036080043f2df52480040a851c008c15a19c00100b12f4004205ed2800561b2ca4007808e45e7000014809001dfb4006a0802a9d002f58821c5e7a900116080080f008a04806608001f701f92880f45b7490012808000a708003770b3ec100222daaac0014cf87dc00a08cac24008ccc862c006c,
  0x70d100000208017a500895480760800d3f1d2cb0804408007d3006ec8800a08000fb55e63c806845d04c001c16f734000601d82000246148c80006080045dd2cd8c800e080c1370001d08004080469d016068800c08010f10458d080aa083092f00008c8046caa490000e080044f0255f4814e0563e800d408002bd20909080d23b48540162ca047801aa080028372b53c80040805c3300039c801e0800a7f17f730807e08013f304e2dc808c0438dc005806f1d40038057fd40046080044303d830800608091ed001cd4800c8a252c002a080026b3917b880121000011b9403c802008006bb00bcbc80220800ed5650370802a11583c00489d938c0218080021d03a1b4817e0800fb30302a08096080035500990c832c080102b021314800c1cd954001808000710800239185a15006a5bf2000006d5078c00120801733004590801e1debcc007808035bd067a6480200ecb1c0082,
  0x803a1501188080240814b4b0004f88078083f4930000488008037ee8002a03b57c002e0809bc5000258807a027a0c001c0e112c003e0806863000e20803c085ec57000238802e086d25b0000fc8188193c3c003005c36c003c08113dd000124815402fa3c01220803a030454b8814207c1dc0324080bb97007074802608003df8fc920803009c040000ab33184000e082cff50000708036080a06100074c809a16bc30008c01bf980046080044f069e7c808c080137b0079e4804e0802a8902f648805285731c0006c08148005608007cf008bf4803a0800db7021ac8803e0cccbc00220800e5700496880020af8340054c3581c001c256a4c01220800e4b004b20809c2c3e4803ac0274b0000608405130000cc802408007790056f4803e0c2c8000a8169f9004fe0251ec0034080037301bc24800e080febd0022d08022080084101a37c8036,
  0x6efc880038152828002850d4680018080033b015438801208014b7000f3c8018a16f640006a4c74800020b3b34000607b7b8003c3efd80002461ac9800040806db1000bd0800ca4b1b800e60803383058b4c80520801cb7064e1880aa080f2230034248028080146f04434c809650c388013808b6303000018875c080052908005b3005df10002c55a6c0076080018508001990d26c1000e0801e01046cf480101a7c24003804a2dc00cc063fd400220801c09001ff8801206e244003e08006f1002c088060155d68000601ffe40012210b680010080ecad000be8802008002950be6b8800c08004b106ccd08012080363b00107c80760802c230b53e0803c08001510f28688006034c1400362dff90007a08002512411fc813ec4ef40003408c9b3b00007880ae021f9c02d8116fa4028c0fafd4007413f844015408000b304fe0c8012,
  0x8002e70dd154803e0800761009f3880dec3a27c00d01ea97401ee08005ad0081a08018025af00028b89da002dedb86e4040c0800e35002154800c0c6354000e473978000a2c9c040054046704002007efa4005a02bc2800040872563000060806c17233800665a7b6c001e01ecc0000619ab2c00080800821013f84805a07f13000600794b000608e6b1000d208020fb084ecc8012c6d4380024080019911db20810c03a338002a0832be700063c801e084f2f50000488012a3d58c00c05cd0cc012208001eb00d5d081320804273005a8c82e20811bc3002618804c05f2b0005a080062b074b14809607bf3001940e8d08006608001370161848034532e0c003c0508bc0002080095902cc0880240f31100028030840005019c3a0008a1254c4007008005fb012e94802a,
  0x8010f10393e4804a07b998004208023c909e5f4806a0a0ad0002c08002232e45e880160800a312b24ec8036081330f000e40801a08e8655000014802804185c002612e5f0002408081df014d58801e080cf7d00280c80120b3d2800340b92e00032080fc79000364800a080204700bd488038089e17f00002880340800f310014d0803208063d9026704804807cb4400420800a61162d58800c080124132ba80808208016250262a4802008016b5056474806a321d38015e5c725400122a60f800a603060c0050023234047408078bf00c32c81fc713d5402184c6484002e13db50000601e384002628acd80018080222514387880520d93a40014ced3340004080399b0005f4802487f144001208006bb00544880480884d6d000108801209beb8b00000c8024376b54007a0800641246c388030080918002a048a6c0040080004f080006d0c23ad0018,
  0xdfdbc000a080009d08002a10d8f01001a05629c0154080038b7beebc812c23b614000e34405000180804a5d000e80802a084f9c300004c800429b41c005a082211b000630801468df98000a08009f701f65c80ea08009d90476a08062024464001604cd70000608006cd003bf480aa08004c702fb10800608000f108ca1c8024083b0b70003ac801e0800d79088b80802208007c90213b48068412ed401f6080c031000780819a3b4a8403a0080940900084c802c02b4cc003c0806443017dec82a603e8f00046080e6110017ac80800812d25000304802a080287500659080480800053080032904dd8100062531e4005a0889245000040801008007610068a08006606c24000c080139f143e2c80382b4764000408066eb00039c800601dec8006608002930cbe448018080010f1084a4802614ce30002e128bd400500b276c009608019ed01dea88154080010118e0a0854ca9b1c80216,
  0x80016700d4508028080139d0033c0803c0800e6b4150f8801a44d734002a767e40044e080439300039c80426b12a000140c63b8000a557bd40098035a64004e08107b700138880181eb0d801800a2db8000a5c1ce400186ccdbc00300ca0bc00181d18c4009ca7b6740080080adc30015748132083fe4100005881c20b5654000616d758003c3fc550003a02c4cc0050080801d000cc480a6080147521d6b08054b07f180018080050b061f98808a42444c0246080f2690047e8811a293b7401346c511400340800dff1ad2dc80240800167019e24801e1111b000ae4500cc00ae08002bd1d84e8803e080187700d64c80300861ad700005c800c7d6edc0066081174f0004488024080025f006b508006080a5c10045f4801e08003f5004238801c08198cb0017108066070d94036c1fe03c034a6f1f180042,
  0x822a05000dec8012253fc8006e08001fd080028702308d003a0800f290010f8801a118364001008044a10078b48036ced43801fa08003b3826324823408012bf008b5481aa0800985002968809008205390001e88078031d68000a08018a700122480a40816ec100266c805e08000e3080016102c5810006b01dd40156080429d0029b8801808001f708003b30218e9006c8487c00024852c48003c0abf0000540801f490bed888012080006d04b30c800c5ddbcc0074081d81f0011a48024080214900ec5c800408019490917dc802a042bd0008602a1240222080079d2fbac082bc0cbc280012c77d6c00180800cbb003204809e0800f590b132880660a62ec0030080582700044c80125abaf800280802851013518809208021b5006ee48004082892d000d8c801e080065b0a0e908054026e98012009a308000c3a91d000aa08e07df00002c83ee13d700000c2fc9e8002a0515640002,
  0xa0b484003a080107b00505880080ff2080004080003d0678c0801a080ae050003d4800a07618800321df984003408040df00ef34822e081e287000e10817408bef3d00001885fa0805f5d001b0c803005715c002c08001cf00d1fc8006dd5e500022080082700f9548012087394b00004880240804b0b005e80801e081090d00552c8056080015b1931188006080edfb0001cc802a5579a8004e0802c870011bc8030041b3c00100803d910139bc801a0269a8006c080683b00059080060817e390015d48030085d8b10001ac8096083898f000268801c1a8ec0000e1e12940022080121f0019e0812e0800b030e6f3c8072080006b08004cd0295a1030066662004c609e317500000c8080080183b03b6e4804e4c4488005232304c000608003df986088800c085fbcf0000f080c00800ab58492d0803008000df08001eb05a2d10008080035f581e40803c080336700078880100800af1a42fc8801a0800869b9899480120b96500022,
  0x424d400420270600002081b4070001248016080552b00039080c8795f20005a2dc82c001c0806b05004e54804e080010f080013d09d7890068080688700143881f203e86c002a0286f0001c080a9c10052c8802011738800d20803c0d000d0481842f7c6c00c808000bf06ada48084080024b0187b4801235c650001608008bd237474801e08014a100271880060eb014001e0800035084e40806657ff84004e08023f9044a48808006f0e8002a2f16c40034080187d0a7304801203d51800360843cc014608000df0d5e8080580802225001fb0800c080c6b3000168807a0800107080011b013fb504f208001a303e6e08070439e00000c02e008000c08135e500273080560cf65c00280809c5f001eb480320800371038810805408069710003f8816c0800cf70045f08006080164f006b7c800802d3c40012023230001808c6d4300008080460c258c00121fe7b00002,
  0x80148d002894802205db5801040e8f10058c080025109e7a880180800829002868800808009ad001a6880160819bad0008f480023e4578001203c4e400309ce294000a082682b0000f080680814ecf000160810c080051108005c9006169029624c8d40042a4003800760804faf001b9c8066048c600096ca830c0002080015b046930801208026f502614c802a04e8080034080259d026790800e0ac5ac007e08005a794e5d8803c08007cf2f05c0805e08001bb00c7d4816e08248d10001c880180800a63002ad880aa168a4c00c40801fe7000ad480269c7c70006c16c85801540ff0f001d408080ab0002888036080006b080016732ca9d00e6034ab00024125008002a9d0c9c001e08006fb0066f880640800e9b0015908002ae5eb400300806d3100399480720570c8003c04445000dc080980b0105d8820c1613c000407b504001be0804a3900fc5c8010,
  0x8007cd0ae474801408005a7002d3480060801a6b004c00802a044a3400481ad26c00420802bcd003328807c278ca0005a0396cc007a04d25800722d979c0010080134302e254804e28315800143be5b00052481af4005a046a880374c66c50000c081966f0016a880640e853002d01bdb90002c2ee0b8000605d994000c02b77400420801c270049d080040665b80012469434005a0b6fd00054067998003067c5180074080057708005b3006a61003408002bd00ebc8802c0804541000ee0800608059b301a20c807cc8b62c014408083d7004fa48014050b4c00240801d5d036674802820634c001e08028d90008588044026d7000fa0800a6719b9e4803c08002091ed19481b80c1d2400d018270c00300801b3100f444802c068774001e080c3110027e08024081cc510002d8804c08046d30400808032,
  0x80a2950087cc806008078850001ec804a0800425047840802808003b30054f0801411f97800249d65800064c2cb6800660803f6500792c802008018fd0342a4800a0802d4d00f2e8805a0800bb91006d4808c080836500082480520801069000dc880f01791d80008462da8008208003555dc7ec809e0b2e0800d008560800c208005510dd7a4822e05c2d8007ccf5e800240080078d5217008030080008308002e30467a100720ad61c0030080082102dfb4803c03be5c002c0805ebb00201480060af2800066897ebc008a0800b3f2d622080480591d000d80800685004120801649974c01520802db3002d708016080030101368c802c5fd43400a0d7d234001e24e1f0007e0820f0900030c80b608047ed009e0881480800d2d003b888048d332780074072160005a0a069c00ac0802417027e34830008019ab1c4514810a0800bb900bf0081361e1b540030,
  0x8010f300190c800a080018d2866208024080006d08000fb037e190032291824002e080155f01369880f801dcd8002e08044d700087c801e08018ad02e650803e080020b01f70c802a01e2000100080238302a0008048080146b00393080082ebd6000422aa16c001c081e185000144802a080e585005670803c08001372874d88042a2213c00b68f816800240800c5b0a3760802a08017bf228a6c801c0806b2d0066b480140920cad00002c80463413a000ba0803347000b948120081af030001bc81d604810000e43546e802460c00aa7000004801607548000620802209006b3c80fcdc1d5c000a080009d08004930499510030137430004208003770189b4809808015430557bc80120803e2900c1a88024375130007c03aab8007e01bfb400d21f87c800300ffeb8021008000e51a443882d808a4a2b000058828208004cf0136b4806c0b2d6c005a2d6fc80004080032b16ae50801e,
  0x84c8d9000258804a0807baf002974801803d0dc000a08035a1000c00805a080908b00489c8072080cd31000dc8807e08010910f0fcc803e0800e270149b080184070c0001008002b304ea20804408345f700006880b432eed000224de2e4001408174d1000784815603a8f80196080017b00af14807a0af50800120804b3101186485da080135d0cdce08038080002907aff080b80800101356f40800c0217c800480836c35000048804414ef10002a0801ebb000ddc8030320474005a0b4b6800180800ceb0b51d88004086444d00003080360807e4300078c80300803853001e3c8008a33c94002a08048010008c0801e7cccac001609564e7000018805602fb24008e080e34d00069080480800137032d00806295900c000a4b9678000c0800125080049d00fb7100b60c195eb00000481a8081b34700098480200801a23001b4480400800871012024804e030168016a065d7c030a0f0d50024e,
  0x800e6b0e10f8804008294a90000d88014a20980002e336bf4000cc5f904001805e8540012057018000c080250106d860806c08004a301c788800c8f1f9000800801dc5073630801c0849f2b000078800208004d501b98c802a08566d70000e0802e080de9d006edc801e08030a3004f38804e08436cd000444801e08000d318315080360801b5907dbbc80980a3cfc0244080142f002ff486e6080006b0800265148841000c5c51c8000a47e82400300801c330009248008d86a0c00047ace2c0116080229d000730801608024f502424c805007753400c0091515100002c800a10000ad065490804e08024df00c36c80502751ec002e49b888002a03071400080c697400340800e87027f24804a05acb8004208035d500f4c4800403633c001a548cd8001608000b3080013d09777d038c556e8c028c0802a6d0006b4831e08000f1014dc0806e5e405c00400318540006,
  0x15a5e80036080269b000c64804e08004d501fbd0801cbd4ba8001e080205109fbc480020803a67012bd8803408d50af000030804e7ca1b40120080672700a854804a2d796000760c060c02dc9bb8e4003c082d7bd00023480260318f8002a872adc000c3a793c003a08191800c8080156b2d3c9881e6c2c164004808006d3055f3c82587d56cc016c080452b013f448072080010708001bb02cb81002c0813b6b000e48801001a268000650b6d400441cc6b4002a3eaca00024080003504c978800a08003970211ec80261502c80082080df5500174c801a73f340007e08005d500535c801608002bdcebab880a824c318005408001cf015a20804e08000fba4c6c480022d268001860800f6703a51480960bad2801aa08009eb00cd6480720809aeb0047f083a81000053684d4081a8cc25b0000608080cb002724806e5f9d58001608006df007014801a,
  0x805789005eec804a088750001c0801dd70c2d78801a17c4a4000c08cb369000014804eaab25000460800191039f24830868f2840112149f70019a0860fc01b405457c001a1bdbe0005a080139d000e74801c0806139001134801a041300002808028070027f080243800003c61d58806c086c0cb0001b0802a08003590800679006c85001e08021c701ef00804412d558000c080503500046080467ff65c00020800a9f001eb081d2080103f00441c803208000c70182f880181127c8001e08029230adc0c801c66e2d4002c141b8400101000083184f5c8018cef97c00367667d000a2057c9c037426ca2c0472080244d05b500801e8f1cb400322954e000420800f0d1410ac800c080015b175354805e080ddab0001988038805d68004e603cac006a080bce10003188080080551b001ca8801c5ff37000960808215000654801401f7840012,
  0x9372bd0000108010194190002a0800107024c0c800209fce80016080004f06cb64806c06c21c01b802e2c401923db68001c6080ae8b0003cc84629c0bd000180800061080055d0702010080ab230000ca080267b01365c802402a0e4002c08044a100934c80041cb9e4000208000b508000d306eb41003c5628b800520800607a17d748026520b98003413257000081848e000460801a510053ac804aa5c4c00042082301b00008c808ec2346000c00836fd900006080fe04c4840042080127d002320801e0802fdb0004cc80781b7aa400b4080618700059c8286080327b006180806e8e9e6400a0080096b0043bc80660800115137ad8835a0800c410a977c80301c8bc4004a055ab0004608d474000608074fb00127880140800943055f7080060cfcbc00220804451029fa080684981100042154fe401c60800821013e00801a081309f002b248034,
  0x1e6fc00206e675c01e40801997006f9c80120802e39000888801a080198102284c80a00818595000804811a0518100168080015d2c3d0084ce21b40c0048080010152f82480020803103064e7080ae08061ff008e7c80065447080060044f980012087e6c0084080023305adfc80340800bf500195c80060800de703dc08800c0a90b0000e273514004208012314556508004080325902305880925afdac003434c65c000626b05000980800829002080800408000ef08002390403990008087c9af000188808e028c2c01b20c509803105480880290080007f080014b0ca709002208010c90b273481461bf268005a08006bb005774801015350400540b42c4000e0800595049240807802a2f0002e087e479000084800e08010e71f6348803408016a9004410803c4944a800260801a030cbac48016087342f000180806e082ceab0005d480241debec003a593388002c,
  0x80099b006e24800a01b8400024083fd39000528801406d3300022084c0b100036c80e4063abc00e608036b9003a78804c080013708002c50934210024beaf5800540800c410198f0801406cdd800fa10a31c00c001f734011c27faac009c09577e3000014801c118f2c002c02cfd4008a6a5a40021c0a82780186081079500233c8226080012542d47080de08003f5033d14800c08520e700006c80180935ac00a273d4a80002b4e38c00160805c05007218800e1f41bc00720800455005648806a080268f011eec801a08034a50029f08018080091d01420080220ba0fc0012078f7800f2591a7c0384080384101355c82047a37dc000a0801ad701719080200800b1b008a70800a085885500012c8014043f94005a470c20001208006df002c8480f40800463005afc803c02e1ac0042080008b149bf8801401d870002a0800ce3008ad4801c,
  0x10558c00480831cf70000ac8030080ca07002f8480101106f4017c08001c112b02c800c5b77640016080016f009dc880260fff14007c53879400129d8750004808004c71374608260080448f00a8a0812c117a78004c0808acb001bf0800e0803dc900d3fc801c04a4fc009e044f6000040800fad1e0a38800c08000ef06a380803c080041b1f2d08801408138eb001160802808d0483000030800e3ec53c00643fc24c00920800409849cb882680255a800140802665052df0835208a2dc00123fbfe8009241d974000a08006b9005bb08068080094907ff40801008020ef0019208018661410000c0800acf3d7598804aa5455c000a024030002c08011f5008dc8814a01cc8400d2080141b00a9a080700800515012fc0806c080011b00e9b8802a0805bb10006cc805c08027ef000674805a214588025e562eec016001bef4001ea785f0000e,
  0x8007c911fad080040803139001ed880e6080107b0921c4805408004b101125480669a90e8005e1456bc003c08077c501478482c40800b7b038b1481224489b80184080011b732300800e080cae5000cc480c4081576d0008ac810e0506400048946170005c10d6a801200234e800100804d81004368800608ddd2500006c8038064ec4002a0800c830200988028825c780032080175d013d74816e7f2f980084083744b00055080160803cc7029c4c803008000f15a3bc4815e1703180162082f24020808024f700077480240801f850eaf9c802a081d945000108806e6fdbec001e0796a0009cd41748000c08056b100415080460815bd1000564800c080007f02811c8020193ce400120803aeb0003c880480f8ff8008808247f90000788036080003b08000650640ed00184e90fc004202218800ba02801400a285df10016803b64001e80800ae70699108066,
  0x80017f08001fd00a1e1000a179ae400683332ec00ea0800161057ce8806a08009ef00f7ec82ea0801b2507d8c080820c4fa402a20801a2d005308824c0810a7500016080100a8cc0005a080384b0061d480060f7380003808000ef03d81080340ec178001a6262340010050d3c005405dedc005c080baaf002684800c0237ac009422275c000208003cb005630802808014451ad4e080603edea0014a1b3aec002a296508001408c40ab000050800a1dfc04004a045a58001c0803d2d000c90819a0359d400100801afb00a32c8246080004f08000e5121bf103ae080c22100207c80f2086050001c06b3580026080001308000e961df15000418093c001a0354d0001e0818f250020bc800c31bb740034080127300609c800e0800b6f004208808208000592afe94804801d22c003e6a2428004208016e501501481680f4a140046080032b4496b8805c,
  0x800151045060800e029a94003008025cd00663480ee080285b0cc2b880503187880022080b39b000204801208000c50800305085141004815b5b000c60353ac003c0849840030080074500bf04800c2304b4001235f9d0003e0826d25000094807611c80800020807295000304801c080050904b56480020805d190003f8801230fb9c0018095be4009068fbe4002a1b12a000ca033b64000265d298058c0800ac1002190842808085630041e080180800971003fb080300805579014b908040029a300030677c1000120806db70007bc80020201b8005229fae400240e03940012080012522d1d88054080094901497080560804c670025fc802eafa50800080800bf5249328800601d9240024042c7c011808014e70043ec801a08002ab03fe808012080060d31133c8082d765f800180df668000808002592c9b88800a080030541445c8032,
  0x80098f106fe08002d3d0b4000404173c00323e3d50006608003ad3dd4ac80700801837058974802a0598b0001409f0417000008804c08001eb1527f08018080738d00d8c0800e620e840066028d48002808044fb0323e8800e08005b30166dc80041b974401440800fb315980480060812839001d70800c100001f3a67b88018080084100379880180800f31303b28801a080acf100016c809a08002e30052b080ba0801ad51307dc81aa08000c7080014b078d9904a00896461000068801e084b80300012480a0cacf140036080161300768080cc082f635000648806e354dcc0048088eacf00004c80100650f400c0080634301eb1c801e084d789000120803e08009770231d48042080aa5d000aa0801c036a08002008d1f9f000028801e080010d013934800c06de2c00300816aff00042480160ceb98003e08004250136e4808a081c9801d806f0a8013e080102b024fb480b00800607005bc484b608006f1d720408010,
  0x8009ef002404801c0803f59014afc81440800509b2ec5482183f3a64013c080060710dea480ccdc749c0086080031300f3588012021e44005808002dd45f21c803e03d658001208358210000ec8006bff8a8005408030a9004a90806008011050ee5b0801e0808b2100020c80be08035e704312880061401cc00860803991002b4081c609aa60b00000c813208002090a3530800602691c0026080037108004930041a9007c08000170a800081520822319000e9c813e08237730003e083545bf748003c0800115ac4cc0802202a474000e082277d0001a08022081f8cd0000e480080887f310000dc8028080094905ee0c801808028c100bd5480543d2e64006008003a10086ac808a08073850169b0804e087284d00003c800208b9a5b0000b0802805a2a00014080660701a8e8801e0804c0700058480fad19d780230084aea900006887681d0408000ca88180001808019811910f0800a081a2810000cc803cc94a940012,
  0x5f618000a080854b002724803c083fe4b00003c805009cacc001208019330016e8807006e0280078080063d0cf5588002080069d1ce0ac800c08000fb071c54801e01d8400024080002b070418805e080a97f009234800eb2fae000220a2d2df00000c80200808a5b00bf5c801e080224f00a760816e08075d9001c34822617f68801f8be7ef8012005b5d801e608194e300039c803c0800e3b0020c48032042f20003602fdc4001e08145630000b880c608008694ba5648028081b15b00030c80b4b07c3c012c080031d00909c800e08047b1039b008004080010f1935a8800e0853e1f0002548042082a18b0000e88096080009d687124807c08008bf0025d4802027eddc0018070784001e083d5530001788066080010f175f0c801e105b8000b2080015b050c7c82a087c4a4003608061ff0007b0815808003cb201640802e025104004a080038f080048b00bd710006080607900121480300818a9d000e0c8030,
  0x21948c002008023bf02a104807808023f90031dc80600856a5f000244805a0801ce1089260801808000ef925d50807c080028128900880480800bcf2c314880780800dd51eb838800808069c100026880040800bc3a9d4608030080002b08003d10e6a01000e091164f00002c80c408697bb00003c801237c9f8000281f614004602c268006c256590002a89a0e4003e0800e1d01be00800a03bdcc04d40224c4000c080015bce82cc80d208001e74dd25880020801813017e34802a5014100010294e10004a081f90900014c80a80812f970011cc805a08013ed0164d8802e08d4bc002a4297080014cef720002a080298f00a10c803a08002f503dba883e60560e4002808ac9c007a0248d8004e0800e71014404801632dc00001416d9d80016080856d008d6c80140802239003f74803cd832e40034080122909e04c814002018c023803d59c006689b0c80218,
  0x20f7e4001859d3cc002408000d304686c80845e2414000c50cb2c005c028fac00643bb46400540801ee316949480d208021950504f080140821b5d0001a8802a01d70400660800abd0ae5f88088028e7801b00801b31021a9880bc022de004c602d03c00a808011ab069594803c08008c3005fc4807a02a968000a0801525018e348032082bca90006e0803a05268c01be150bb0001808009a3010d80804c05ee1800080800cb3266438800c080335b04afc0801208004b1014f44805208002ab2b9638801e02f0c4005455dc0401401f8b44004c036abc000edbd0a00112a9524c00123c0ac8014c080006b235400802808047cb00aad080200800b15011e10800a74bfa40038080038b5e8ecc807c9a4c7c002c01dc44009c0800a97417f4c827a0f4a7002480800167011560816e0800e5700164c80c408014711676c4815c,
  0x81265900083480200ee78400760800853062bb080022515f4003a080038fb64d38803c087960000201f274006a0802b3106e4a8805023aa88005a0800e8f3268cc802a040f60000a1493940002080094300b408802a06875c00c408022e101361482c00800fb5002e848018041d2c008813fc1401bc0a1cbff00000c82841ea13c005208003f5027258801448c320000608000df07e89c80f00f422c00f408002f52a2814802c080b31d000af4803c088134d00002c803c0c38b4002e4b4158002424e460002a0aa9c4100000c80920807dad00564880880765a800140808b0900025080a0a96710004208002e3008b74801e080044f0339f080260800427003de480220800469102960801a080079d04b0f48064082d43900015c84b20801a3f0017c0807008021130025e0802a01eda400441f5814000638190800182098b8001e08007dba78664804c,
  0x8000170c0e04801208008ad006198801e08020ab0c7fd48036242f100084366a08006808006ad00cae8802808016e5145368806e0800493043304814e08000b5080035501bb1105240a8a9db00000882160819a1b0008b480169569d000060d2ce4001404dcec00520230b80024080cf9b000210802409304ab000018809c08012c10031b080080800eed002d80801018d920001a080521f000604801c083232700005480ae0801183013de8804e0ca4f4001408054b301115c803608055b70026f880103d71d80020080db1d000d788114025be0000c080089b0638f88016093a8c0078080007f08000bf0222b50012080092fabb148801e348a14001e0800407489270802a080099b04d16c806e08007e1bd14e081cc091c2ab00001880f602487c02940213fc033808211bd00014c80343a78bc003c0805213004e9c801a1e63b0006c080016709aaa8802e08001a30d8e7c802c0811e150008e4801661ec48001e,
  0x801f5102d0b4805a080013d080024b056389004408000fb0101b08004087889900004880de0b16e4002c08003d114f1bc809c082209f0001c4800a51fe88001a0e8634001c137dcc001a08005cf0038d8804c08005570f78f08048083dea7000060802402b8480066556cd4002a120588005002e408001c2a17a0006c06b7a800021d25a4001e0801ab9001b5880a831f8b80084080110b0081b0830c12923803461b717c00180800aa90022d4801e6e5560004e4639bc000e5a650800540800a49001840802ab0f73401f20c3778001008106bd0001088032083d1c0012080c6dd003560807020478000900801105006c608018080079f1a29b08014117598002e3a18d400480a9d1c000817782c00040800f5300fa44802008002b30da35c801c19d754000c0809ff500a5fc80120800443071790804808005fb1833c08042,
  0xa6140100000c808c0800827006974808a9f7378003a081a62f001284800c062964001a059fc800243237d00064915888002c13c1f0005408001f7033028802e08000c1080010d102235000c43d49c00a80811d110003e480e015361c009c43f7a40642080006d08001cd02a69902520802875001424800a0801b9d0421508008080163d0064608028d74a50000636b004005404ea740062080d393000cf8800a08019db1aa39c803008108950008c4803214e5400018b3e3300028080016114db40800c62ac18001e80d6cc00060864f5d0001e08018adcc10006c080224f0086b88098080349107077880229030fc00484cf734007208000e301c590801a0380a4001c08032b3012a2c80785216f400d2080006b0427b0800e03c9140016082b7e70000d88024080001108000652a4c21034a03b2c40480080041b010c64807e080e0f90072b0807808005272571a0800a,
  0x809a7f00028881ac08001911461d08012082d3010009bc8006080025f0957a080060884b4007c0803413025b54803c08003a9080075500449500120810729000cc081a008002dd02d100861e0bcdac000404e7ec002a0803199000528804a0803df3001ae4802804929c001808001513b3e44809874e2bc001629857800300871c95000078806e0cbb4c0040d5a13400148ec84c00066ac9a8006608017f305485c801603e6d0005a01b87c001806324c001e0800af3152790800635edc400060728580090162528004a08116db00069480160800da30153d8812ca4af6005d0080034702ca00800208005d102605c801209c4b45000008805208000c5374c7c8008046cac00520ba180002a08120170028bc8032080033d2dba388084c9e54000181418f0006a1340c4000e0291200042805d5c002408138c7002774804e03fa88006a,
  0x8013d907ae5c815e01e4780016080018d33c35480020268e8012a0874e9f00003c811003a054001cd3181400c6080bc45002b5082900800a99ce80d0802e080349d00fc6c804803881400441381ac0096097bd0002a0800371004f94802e2d03600056080109d110c6c801c0802a2f000aa4802a080943f004428800604ba14003c08010a5026a84807221c0c000802fa640009c317f78005a65ddac00cc652fb4015c39c484045a0513f0008c0b1bbfb000008801008003b3003e58809e0800a812f0fcc804008008e90136a4806008000c5016ac4807208000c702ce6880200802b3d0037b881da3c342400420804417014440802e08000ef2182d4802c0551b4002e1941f00012ba191400248541cc004e025d58005a0800fa300225c806c0802c93005a3c804a080d32b0045f8803a080033503cf0c802601a24800400290580030,
  0x802d89005c3c80160ccae0002c080033b1fd818810608003c700c15c810e42dce0014a24f23400183b59a4004e02bbc001c29af82402e407443400065aabf8001875e8b8003408014b7001890803604a96400f00800257a911b48042080f7e7000180805608002f50dd734802a080017b08002b30153810048080478900545080780eea00011408004bd07adc880de6236840034082ed2f0000fc80720801a2f000f90800c38dee80162080337f0037a4804e08000e508000f1066ac90002080078d02482c807e080614b0126388180ba5e88014a080b165000de483640aa7b4006275aaf80048169048001e389804000a11a4f8001208069e50078b4808a083d361000060807e1436ac0042080002f0b45a0804e0813a1700123c800608000711caf5880300b377800505f88e8000c76c6a0004c0f07f800a40808c17001c00809008004250a02a08136,
  0xd2985400540830ae700004c801678ade8000808162ef002ba88040aadfa8000c67ee7000080800067261c808046289fa4008aac6f2000080803a4b0187f080040803cbf01bd68802a7e98c40056085c9ab000028802808062530007f880b40aa3700036035b2c0008035f6c00420800b11691f70800c0801a69027da8805a0b70ac00a20802ba3007000800c0800a81012488803c0908d790000108018043c4001ce046dfc0022396720000603ab9c0084086b5c00e40800655bee45c813a080aa57000f108108080006503740083c0160e8000a0020c40000610d6ac004e021948006208090730044d480760800043129b28c05608045ad02336c8040080038b163314800e1ea8a0001635420400265d6b08002408134ff0035e0808e8aef9401f802f46c00060883ee700007880020808e1f005f748034029b5c0008,
  0x7536404145d5924002e4b01e0000e30a51c0004081108100054c800634d0d0004a08003a9033ba4802a08009ef040538802a05a91c00340801b250013a4802408011fb0058d480e008062d700093480ae1853c80078be0e58005eb6127c000201c4d80072081f8fd0000a480226ad670001e0803bf5000f848396080037107d5c882e408000b5024d6081da08127b7002c6c8040592bb40024080f5f9005a5480320800ec3034400803c0801337001b38804008aa963000018802c0e6c50001603ef4c001a2601b00036b3aaac002403837400480810a0f001ce4802e080035527ad10802a08001070800251058675000c0802519003e04809e0800acf007238804e0810159001274807808340ed00069480340800a210ec9dc80a20839cb3000270800202b9c402c4090540d0000448082080258100bc40802408001916a2e28802c16ba60007e081dd61000394840601c6c80146,
  0x9e720003c08129af0029c8802a2e6b44008a080048b02380080be0290340192034f20010801f17000200ef5100018431e6000300fc98000280804aed00423080bc18000112aa0a880660800b890023548010080215b012a14805c2a883404743ed3d400640e4ad400b60efb18002401bc70001e0801ca50107ec80040802f0900051c80020aac437000008800a0964ef100000c8036032e68001eb925cc00b608002ef0051408190080038f19866080080802c41007970802408005c918f1e880721caf5400de08003df0709b8808293e78400360800f0d054dc8806e1ca7f4002465854c000a08000c1025080805403a9680060080009d080012505d4f90012382ecc002a64b72000e00804903044ce080764a6f4c0042080f0770002708108022aa00026080469d00f58c80760800517005e6880fc01ee10010208002cf148a6481c4,
  0x7e9db000f0059a9001524319b403dc2db52c00aa08003d10132e0801604002c008c05a6ac000608067e5011dd080401ce81000060801bbf0263dc801e087ddfb0000a8800e0802fdb00055c801e040b10002808016f920ece0809e0960f5100001482ac081da4d000c04801001e4740030080191b00597c805c0813a590013c4803401dc1c0006100006113a3a0807ac9cfac000408002b30800355008b1501ac098b2b500001c80ca080029300a3f880323228bc034601a02800920800503009a84802447ab1400280220bc00620974980088bac2b800148d055000284c0d4000180803983001c50800808001f71d7680807008006b90485a080480800095030e708012117ec400080800b1103b18c801c1f49dc02182eb5540244adfa9c012008016550f5d6c80067ec5a000023396f40016080307d0071d0806c081c2c7000258805c,
  0x8003590554d4802808004b100438c800e08014cb03f478801607899c00723cbe08001403aab00076031b6c003008030fb000fb4800e0806e7700266883300804445000c088070490e7801b03935b8003856826800128552a4004012beec0062080f769004330801c2ddb7800420802ba9014ed4803625cab80006080010102007c802c0811fb30011548004080048b0414b4847c08002410135c48054bf56dc00580813d470016d481560834159000060806886e3f00046080b1dd0028a4800c080045d00d41c805c02ab9c02100240040034080aa1500192c80560801d7d000f8080460801b59039eac802446e42c00140801c191c49b4805a0801bd7097df08018080191520c4e0813804c8b000ee0800133140c0480ae2dd39800020807a27000344801c3ea8ac00020802e0d0037888112080044362f244801a0216e00024c19eb80036456d7c00be,
  0x805e1300ab48803e4196bc00180832aa3000094804004413c009608010af4cccb0808401ad7801a40f31e00086081500100089c83ae126b78019220e124006a1800011080001d8fb2c1000209766b300001480d2057c8800120be5075000004804c082dd330000cc80440262ac001c0f3084004a06c8a8001c0801bd901a010803c080538f0093d88048204678004402f9c001b008000c1080020901bbe10010bf0f4000960833c590001a4800e08011830270f8800a080a745001f1480240740f400260ca190005e08055670184a480f008005a705c49c80c808003e5010714835a084a24b000050815c1616c80070080070900fe88800e08031390029d480220809fc700139880420800241131274800e185f9800d60e53140066080006b080006d080221409246828c00280ba8c4001e081893d0000f080120fca7400386bcf5401b611afb000a0082b05d000510803e,
  0x753a3c00b2376e18002a0802c590428c48186717ca80384080004907cec0804e0266dc00b6080e59300020880ac1373a00164c8e1a8000c0b1080008e080040f08c73c8014081e2050008bc8006080a4ff002e3080060806d7f00043c800a462db00032080b8c7000b0c80580b3f7c0006a34eb0004ac294c4001008001510889bc803c6f585c007408005992334f480e40800241149b7c8192211a90000a09329a700000c800e09c740068a0804a7d000364806008016e100427480040fcc6c001e09f9d800300ac878003c080058f0982b0800e08f2d6100001c809c05263400280800089080022d079825009013eedc000608021d7101d0080a247d6e40006072630000601af4c001a0802e1f000af080041ec4c800c60805b7900f78c8026a1aef0000a080715f0071ac803e08005b3cbbf00807008002872f946080080b62d00064,
  0x442f000400253b000cc0eb9c8005c2e73e000d008028bb01050081a6070a44002208003f12a98708006080b8b7000474804a0804c210199f0801eb82df4017808005fb02c66480c6080040f4fa7d8800c189c00000cd63bd80024080052f00b3a080540abeb8001a35ec9400060801a170439e88012080049d0b499480c008083e70006d48072ae9d1000661c2d34000a080019108004cf0130b1001408034bb000988803a08169df000b948236c2cbb8040603dd7c01ee080034700fe20800a1c010400200800773003bec800a0808893001338803623654400180e7c24002c0804dd7004cc4803c0820c4b00043c807606cde0001402ac38000c9616a0002a1fe82c0078080097120ae0c80120236c80028080157f00e1a880440f7ee0002a69a724002a1980f80012080e5450007c4806008014332b6684800608011a5001808807e,
  0x800d1308d89080040800bfb0012a880484af1d8000808002510921b880a8080010f5993688040025c68017a08000e37f02e4802008016cf05fb4c81de175a2801c80814b0f001848804208032cf006c54805638bcd8001c0851895000030800217f1ec006c0801da7157484803c0838353000364804208031210008d88024084eb7d000050802808077e100816080320c619c044e4000003518c60c01205292c003e0823b93000100804e05c47c000a6247b0005a0826033000c6c8048080007f08000a70b8585009202bc18002a08010f30fcecc80280802b4f00378c802a080aa8d002190804ed4556c00e0082986100019c80a60800281013a88801e021f84000207f0d800820800de50b3b2c808c08002a500b7c480422f14780106091ae6500003c80f2ac3558008808013bb00fc7881101744b801b601d174020208002dd061d58806008081df0004988048024018000208155f5000a0c808a,
  0xa92a440006080002913c680800e031624003c0801bef17e43c804e0ae7f00016080008b080009d09c96d0012132300006e0f72040042080158f010b20855c08000df05e128802a08005ad05a69c80480fa524005a08004070f9030801a0959fc00520800649004cc8804403395000640814cf500241881080801e25009dc882403da388002a8cac0c004208004ff080050b0084c1001404c6b800180801b91004b88806408024290007e0803e08005bf076ce480060805e39000a78802a0802291002144804e08005091911f880120800b3f78ffd48016080249b0cf37880140203f000e4059518002207a03400f808000ad02231c80b22748f0007208234e300063c813221ebc80234127560001a080305b018314802e0801613000d50806208063ef01094c801e08006c529edf080067ff22c009c10c5140006081390d0006408030372be0001e5aa084004602a8880014,
  0xdf0c40012080003b0800053739b51004008027950023d0800e080036d52cd848024039a5400060800de703e8a08048080fa0d00011080469492cc001e836fe8000207cfe40004080074f1fc9148086035050002a080be2700013480580c618c00620800d010340a8800a0804faf000ec4801208016af0173d0801808000830231c0801a3cae94002408019c7000c04800408003d1006e1c80a4087a7d700019c82a47e6e4c019a07be18004808845ed0000c882d40808215009e408240080357105a3c08044321aa800164c773c005a0a8f480048092628001e0d491c0038080010704c4cc800a081e2570000d88048029388004a1a25bc001c0808c3900735c8032080645d004ca8808a0800a7500260c8012083390009a0800d3f03875480440802fd109f59c8052080017508005e701d911003815a9400024151ec8004e036adc03f00806e17009c04801e08016ed1e85c0809a,
  0x14547c00920221f8000a080081500cccc80240800c25020814806208007cd6173c8800a080008301b3fc803e08137e30000c8803c08004cd0075d080049a9218000e080732b00e1d4805a2447d8003608004bd0b7f2c801c08021dd000834801438066c0016080006508000b34926c1005a1ad12c000608017bf01c800804a1e3724020e1364700320081548d0002f0821608002ef20b29480d006a11c004808006a300525c803c937d4c005c06e6ec0072162c20003408001eb0f35e88032046294001e164018001692921400800802cad01fcfc800a0354a800725b4ea4003008005930fbcf4809201d450004c230da801d452ffb0000801f2200030080069d03a9c0800408005d101780880300a3f98005008001c90e10c8801658d8bc0228a781340522db52c8002a080acf90001a480140802135047824805a080c6650002f8802a,
  0x809a9d0004bc806003870c003601db20001a01ed0c001e08021c1071e30803c0800925002918801607a85c003208018d10026f880ee0b18640030049bfc000c08005990683948012080109d000e70801e042ccc000c72879c002ca94ac400540805c77000a8480d608333df00009086ec08015c1001f4880127f4ddc001e080189d000c3880300801ad7005a288036080284906067c809c1b31f40046080467b00dea8805c08085eb004850805808018eb2634008018553b9000240800119018d0881100974f800120d17a4000403f2f400180a1361f00000c80904b225c0020612724006a08003fda53d68803c08002f500672080180800d4f1508708012064d7c0008080d0bd00607c80f004f9fc002a6a313800300d18a8009a126cfc00300802bcd00465c8102080771d00735084460228c40396080038f08003d7013e3900ac01fbc00072,
  0x8951dd000034802e0802273062760800608003e500524480b6c0fba80012096b2a7000014800c3d5f7400600fef3c07ea43cdb80024061ad00008080300d031fc0805406d558000a081370f0025ec803c76a58c00480804b490005f4804e4c54200096085795b0002dc8006080877f0077b8802a08086b30026ac802a080135d020880810e09452400203e74940012684400002490ed280006080548f014fa4802e02b110004a170054004c080094d2fc484801403d324002acdfcb801004a70a8013a0811401003e0c827c03286c0366537e50010e0848c670002b4802a080a3e5001900806408002a505cb98803208c11cf00006480045399dc00120ec9e8008408000c71b1da08042047f0400720806fcb000be8801e080055d05de04803608000a308000e903fe1100980786e000b8080e18900135080140508780094080187703e160802a,
  0x4f108c000a080008b041a78801408001d3080035f02de61001c01a538005a0970bc00ec129b14010c1d9c7c0164080015106b8ac868a083061d00012880060803d1900e5348022a008780012080025f4275fc8012080694f000450804ab62a5400120800a971322488022043fa40078081f963000624803008003b3043f7480780832ca50001148026081ee17000118800c1636d0000c080092f01d6488010080009711f238c0200eb2c80046080c4bb0007d4800c0816ac30005948036113448000e08004b103185c809c120f2c020808006f1021dec804808004e18c9ed48714be802400120832d85000348800e0b7cc40054563674002e0259380050080017b135148801808001fd020cf8806408000a7050610805ac12cfc0018080003d080006b03df45006e931c10000c0800509016478801c13c6e000da0801ff308f584810c080020955502480386c184c0028083a5490002dc802c,
  0x40fe9c00120827b950001f8806c0808c3b001ef08110077cf0001c0800e1d008c288048093fd8700001882f60806217002a948436080007108002e307ea510014080215b0013a8802a0800d8b010d74800c2251f4002e0813045002220802010aea000543c021800be4f08540158231184002204fbd8001e117fe4003e080062307429080223bc0ac000e081087d000170801208001330bfcfcc0460ab900002c1fa668004e05501c0016080004fa46e208054021d08000c03c5a0005008005db11b480807c4c80a806e6044bc400ae0f0c20006a08008050fcc248014025f1c001208017090056c08022080f6530058a480380ad104004651840000a41dcf78002803f2b8002a080f74f00273c801e0800821053da8801e0801bd7156e94800e08000830f30808018043430004808095e9002b4080f40807969016f98800c04ac400032,
  0x5c2a2c003608006170128c080460800737006f84802c33a6f4001c08000b3104604804a0800371181b50804202902c010608bf8000020ad38400360802af1000ad0802e080017b08001bb043ee500b0082d7c700008c80ca08069f7002ac080ba42546c01d008b89b500002c809408001b703762c80e0080de59000854831c080109d03d4dc8098087ec6500002c805808003a908d504806c01f1dc003208007e12fc4d08004080018d00b5c88020080026906abe880460819f7500141c806e26fbc0000a08036bb05583c80062ade6000260498c40046080175d00199880fc04899000c80800c2500244080960808495000604818a08008e1018900812811b930002236ba2400320800e5d001d48801c08000bf0207308398bee3e000122ee60400845a9af4001608008db874e1880600800f4f030138802c55553000dc08001af196c08801e03a4f40044080111500e284800c08059b30041748028,
  0x806521000ca880124155cc0098082924b0003d480fa07d4600266080070900fd2480e4080122300bf1480ee080122b102cf080122113a400020fc6e8001c582b7000320240bc008e08008f9009c9080900260d000080800c915694a0804208003df09ac848006080099b00b5f0807e026e6c001293349000ac0802597001158800801a9d80022aff914001e08016bd021528824c2d5eb0037206e9dc001a0769d80016070a1c003e083f03500029080341d626800261ec014011a08021c70007d8808a03aa9c0012080f5c90007d080a8050200029e08001b10294fc801808013ff02b16480060801145008f28801408bc15300002080460784bc00020800517da0a70807254a2d4001c0808acb000d14800808006a1005f1480460802ae307b8b880540b25900024080112d00778880320bdf7400160800773005da8802a098e6b100000c808c,
  0x2a40c002208017ff2a59d0803c08477f10002288024084516f00021080ec1f5bf80342081c4270000d4804c08007730048e480080802923000cec801027fe4c003608010c1008fa0803208009f5023b84804c0801d23005c04804a0804bd9028d30802e01a67c01201ec5dc01a40802831033774818c082270b0005ac805c0804bcb0302b4802208020ff01a0e8816e0800f433f053480807b6a84000a080018500ab78802408009430026a0801408006c56dc9b880240455b000f008024dd005870804e08326530000d4807e173df800181102b8009c082989d000170800a02b404001a0800fa10015b880a208000b5080020906cdb500b208124790001e080d42a36c8015a0223a4000e080029508004d501557900120800047080060d04d60d001c080293f01139480600c198c02120803631001148809008390050000f881360a24bc01641517b400360801697028be88034a3cc8000141ce328001654f0540102,
  0x4dc8c0010080487904215c80481aad7404aa0804d27000b108024d7b6f8000c1bbfd000560821adb00029c802aa5d750002a6c0c7c000602bc30007e080032b1f52a48012080215f047e3083480800301005da0811e080134f18d7f4801808014330b29d4804208057e5000330801e0805c89028aac801a080040f02c90080d251754c003c08fa2c00100802813057594801808000e50548dc80263bfe880042b9379400660804d1b00363880ac08001d308006c500afe100bc0802ee7008d6881bc3c08b0019e2b3e04000a47e560002a08007c9004ac4806c0803c8901d3f4801a054e000064179838002460879000c0b16a5002ae080d69d000124828e0802ab9024e18809c08224770002c0800a080021d0186cc800e0805441000850801208000d329354c801e16c3300094080416b000738805406d6e0001206e76c001e05cd00008408001fd080033700e3e90002,
  0x66e9280002080862f004d74801034c824005c03ec74001c08ed3770000248048082641f000ec4803c0372e4000c0800d870066cc800c08046f902451c80ba0800d79003f48812e080103f3f4eac81ce4951f0002e08085ff0012fc80029507b0003a0723e4005a1774380068027748004c080017b40d3a0806608096fb002664814c05cd2c00a011291400a48d97cc00460ab7f8003c0810751000f9080660801e07044034804a0b31b0016808039dd00160080cc08024c5117158802808008e1011c58803e0800581372b8481d8080023b00708c80200800bcf038884801c029d84001a0803c430004c0800a0808477003f24803c87078c002c08041210055cc81180801d7d000cfc82640844ae900039c810e08003c7030a088018080046937b4f8802c087fead000040803c0800a8100731880060800281012e2480d208005e70097d88040085668100004880d2101a5400380329e40018,
  0x22800006e01d30c009a081509b000810807a01c444001e084ef37000140800a32312400c22927d800042488e0000e0816a1500223c80a0081479100018c806c09bdfc002a0aaf8800120800313076ee480320804a23000f50800a08027d101b42c811c08003fb3ccc6480ea0801105006c5080dc04777800380a31480036027b7400100804e8501a97c8006080008305541080f2080da7b00253c80d0b3174402d8084898f0000c48168496604002e8c3a30003c97af2800366f4a4c001e9f0930005440b138003e081d340094080d4930001bc805c0ca43c0078080a301009764817a5c472802b21c5de4001208000df030ac0801c080008b0ce988800c7a319000120bf7e4004a0800c6101b75880287f22880042080d40f00510c80ea0800313746190804e0807835000924801808002a508004a3018c0d001808264a90000848066,
  0x800251008a0c805428cd4c005406f11400b488c4f4000208000a7031d80805a0802225000f64803c0b2f0c007c0826b6d00024c8006080061f0885908036080045d3bd7a48006080010108001fd02afa90084147810007805c5200422080037702425c81ec0804dcf0114ac802e080014b08001c1041c8900500d00d80034080004f080007f032fa1000808022a3031250802201b39c0042093e28000ca97e50003c08018a70693488044038b9000a00801565154710807808002f90093c0806e0800f67042a34803c62923c009a2429b8002a080413f00101480720800a31010980801e0f4824001a0801d99001670804e081ad230000bc80060b11a80034080004746e60080123bae04008663233002b2080023903457c8442080009501e138805c604790002e080a597000e4c803099b91c005c080036d011e7c80040802e85075bc480124f4190000808021410705808028080011b01ce308018,
  0x165d3800f8080391d0162688372080c289001db4805e06f9d8004a080229f00371c802e749bc800140800c5f0022a08084080157d3128d8802208000a30307bc801243dd900140080008b08000e501ff1100a208012d14442b48012817fd800160806bdb018c9c8042080083f03adb8803626748c008c5f788401aa080002f09efc080dc080020b0144d8801408001c90114e0801c08001a5017358800608000b507b9548054c6d68c012c11ed1c031a038b28002a068e94000408021b300737480420802531001c3880e408021c1006fc0808a0815eb30000b480a268e698002a0800265174d4480860800185035f1880965affac00220800d13606fd880b60800a6102147c80a62ae220005c1d000800120901d95000014815c0ecc6c033a0800209014f58805017d7a8002e0800aed08cc948002892d3800520803367000984805005683c0012283a5001fe04442c001c,
  0x6f76c00221597680014082457d00010080122f685400300800971002564805a04ba88001e12fff400180800125080014b015b15000c0ba14c005e01fed8000e08815530000ac8078029a740046080024b1991d0808c0800683017b58809c0207e0002807ddf0000e081c5910013dc801008bcbc00240801b7f0358148042052b48001474a4a000e4080e8e100144880ae1bbe3401b6080277701379082f8080017f2a8fa0816a82c34c0084056f9c000408001af01413c806008091f100033c800e080188f00a6608016080087100837c8030080201b00513c806801bff40028092c1c00020f64300028088ab57000120801808035d500de90826c6a983800e220f9340132035250000870c460003408008590029b88008081e701000968800608a49e100007480600c475c003a221418007a12b54c0034080a44d00188480a2,
  0x2b201c006408d733f00005480142c2594002a08017cb14230080160840d4b000054803e5c9cf8002408000a709bb9080300802c090017b0808410a3380040080d5fb000a9880240822921000d20802a111c24000608000355b75808020082e41b0006408058865cb004ac080061702bfd88414091010003608021a1000c2c801608366890002e88006300c3c0066414ae0000808006650313308012099f47500001c80280803e2f00e79c800608054fd0074108044080bef3000aa88046b276ac00960209d000080800301020e40807c08031ed002628806221e2f4000a080080fac6cb0800203dccc006c07ec7c004c09e51400022936c8008208091db008994814c08021c70062ec82621479780474196710014662b58c00ac08030ef0056f48018080d9390013d4800803fcd400dc020d54000602b8a8003c0653d0001e1365e40014,
  0x801d890070d48042080778101a478800c08068390064808026080535d03091c803a08000e304d7c080180cfb1000560800cb505749c802e08028bb01c4e882e4080038f050fc080422af65c006408004194a3b5c85ee080013701090880680801b9d00099880101f4ad8001e0806d250123fc804a087c1a7000068803047ee88000c04cfa0001208000e5165b0c80480292cc004208036cd017398802402f7e0000a080094d3dd3f4808a0800665112848801208003c70080ac803208214e100041080ae061c1c002406dd6c001e887cf0000a14abf4001e0803167003c008020080193307c1c080103b8ce00038083da0f000430802808b762500006081268824d4000ed740b800dc080eb6100504087d608016ed002f3c80040808f1d0004d4800609f9000038080db2300455080220c779400064d24400018333d50003e07a5e400360ad6c80064080d2e3001aa0800e,
  0x8018c70085ac80280809cc10004ec805008011ef00ac94800408011f500bea4801a6466d000460ad03400ae080013704186880680800d3f0a784882680802fb305c658802408002950e8800803e9f38a4000a92361000060df95c005a036bd000380844365000340804e080580f0010dc804808b262700001c801215b1b00028080127d007020802a0800dd54d1e348038080101f007b5c800431f224000608022b7134b3880b408178bb0001e081e251be6c022e0d8040003aab879c0002033f6800720bdd340046066e28001408294dd0001108004080150b30b7a880f2329b64005408001857c024c82d02de624001c080ad050002ac806604234800240803419000c308020069cb00012277d240028113424008a080017b0e176880061422b400060bfc70000e41d554000612fcc800d20800de7021dcc8034080134905e65c80c0,
  0x127768001e3e4f1c003a5a19c80210089498d0000a880922700640252034e500048080363b011c60801e08002950a1aa4802808001d3080049301881d00620808893011410800c0824c050009388016090c5fd000024802a08024f700af98806e08003590214dc81c8080014b0800151015d4d00043c036c00360277f8000685ae8c003008008210203f480d8080007f080015b03c09d0086080e8a9000ad082ec955d58001e08089db0005dc80261e71b000040838d95000048803201d7bc00280b7aec0030080206502a33c811a08630170000c0803c05a2e8023008038c50217a8804208006550457b4802e0800029080006d06f37900060800b6f00a79480187181ac002c083174700040c802208000d30131708038080032b146140803c17825800100675d8002408030df0050a0804402f4080010083e1290000488024080010d080051100fff1005a0800dff75579c82840804d8100c7f480ea080080f0d62a08100080058100e8e08272,
  0x81dc5f00136880f00800cfb138ac8801409802000301800011716780800c080534b008828801808003fd00e8e88016080015b08001f30a9a4d03c2080007f057398803c0801c8d00b710802a08042970054348006094430001e08ad77f00008c8066080ff8f0001a88048c90a2800900805a1300aa3880460800be9007b5480b00802c2f0b2dec800621610000704dd420000696543c00720f0930003e080bb2d002734816208000893f51d080909e2270002a031d2c003a080008b141ac88014b8c160001c08060230283988072c313a4017008003fb22f0e481b008001d3080037103e17d003c080368b00bac4800a08052b1013b488032113a94004e05cc98006a0a836c000c042dec00300801c270107dc801831b2f400f00805ddd002e44820a08af2b3000048819e08006ad08007d300273d01a6c5d500000a05481c00843947040032b02b80000a148b54001a080ae4f0015e88018,
  0x800061100c00809c080006d054118800a0801a510033b48062020f9001b40dc1e8013208057ef00312c8080456a8400120f2300006c05891800160803ba50006cc80b6080305900fc108058080006108001a531b1e1004e02fa9c00060274c8003c08018070039c0807208d7a400c0080ad5300c60c816a080153702859882a40ab9c0005008008c302e6a08016afccec000e0356680006080032b046dd48012023ab800b4036140009a080e58500081c806018d104000e08b2500024080033baf0b58808e08103c30016448032080004308001cd05679901600827037000948822457e72000fa08048f7001af4804408035170009f4800a080015b2de7f0802008068d100023080964b7b5c00ea0a00a130000108046080085f5ff03480300804f49000954800208007730160a0801c0800b29010db880b44ab98000300800ffd0295e0808c1c4cd8009a080d117007c2c8216492c780060,
  0x8013f303338c800608000e537ade88052080afab0018fc805608036e30024c880520cbfac008c02847400162c7f60001209a254002026b61c003c080077306b4ac803008002c5009074800a08008ad0559b0803c34429800540800b1b72c51080e0093758500001082dcb1ba98024c0812fd70014e0801608000e5027aec806c42c9540066080000d3158d080800821f710003508106404214002c1cd8040006cd41a0005a08212a100062c802808001cf099f8480ae0807eb900da40802c080644f000568800a0864e4000e6e4a48002a08130eb0001dc801c08037c900cc6c80062bda600014774608017208034f101ac1c81e6c76128000e1a64dc01500a65340208080bcd10002ac80380830443000154828e26e93000cc035108000c0802653001cc0807004a46000420517a4000c080020b06ef648020080a22900299c80288d03fc001a,
  0x2f6200004653aa800189e9178004a1b8f74002a1ae480004208001f303bca483debcb9c002ee09bd34000a0818d9d0004b08018075ea00050080529702fd8080c6080016f08b6fc803a05988000b40800c5b0156a88036080116f0041c4803c0800623005a24800e6a130800540819a89000f708030080138b3155b0800c0eda2800100807c6901225880540899d000060220d4003e083c39b0002f8808e080350906ad9480480ff23400260800c3126641081000800397015930817c080129703c8a88016082aeed0006cc806609744000020800de5022274800a1eef2800360801c8b01932c80380814bb7002e4c8022080642b00418885d6466974013229f808000e50a7fc00240804f090081048042080021d0129108054478288005a0802303014f4480160800d3f0016f8800e0804e8b001bac80103c78b4001e080051b3b0b50802c08079f3000a58814a,
  0x20880001a080050344ee04800cdd779c002e06541800500805abb002e78800cc9f5e000d21b8dac0090093bd1300001c8004730a7c023a0bb86003d4b4aee800340800a9f1ab35080140aef38000c0800d138a6d108010990ab0008c085e319000088818c2f39c001fc0800125041688805627fcac0070080069d01bd14805a08001997359d8800e080062b3fbef4801802642c001813cb7c000a4169e800200470f800182a9e180004591300003008000ad020b20805c1cebc800127086a400ee0f07980546080092b001ee4803c356dcc00020800f6b032320807c080097104393881e60890e5900003c8078080277f0f3bc480fe081be53001cf080365496d4002e0800925434148801453e3c000541000013080003d532e6940663679dc00120804ac5022ec880160feb8c0030080082903d65c800e08160c90002008030,
  0x8003350058508006c497f400080d8634002a0ffd60000a0349d4001a08130b7000578800c0800445015c808030080230b0532a0807c4e3be80078a6d9b800aa0d0db4009408032ed03b814825e082494f000600801e39ea84000208000b5080010754bb41005408133330004288006080078b17e2748066081b529000ac0807608001fd097f2c806c0800f670076bc8020029c8400a80801ca301a494800a23851800060815ed1000234802c08d3a9300005c80060801c8b06dfa8804c4542f000800800047080008903a3f100460801541002f3480503ff67c00d25800002c46876c01e4cd0bc000a082b8d9000150801408044510008c882b634cb2400bc24a8c4002808141af002544821c0800d4f001cd484260d5b700032198f7c002a7309e800460801f9d025fa480a408005fb02b58c802a080013301f4f0801c08095bd0001f880060803e1100b36480680804327009134802405a7fc000a,
  0x80f12100066c80660801877000a508008080413b003da08018065410000a0a236c002608579f700005080a80818c71001300803c084ec8000a4b8394003608002d7006b28805a080179b0174cc80a20e043000385e34e0005408055ed0005688018090ce9b0000388090297c6801f008000b3080065301eb2900f208013c3003a8481604e795c01d60803b7b006f28804608002937daa2c805c08030790010e4821a08003770a740080d8080958900033080a40800e71002fd8801608001c102811c80420826689000e8880020af54c004eb54ed8000408001e70ad730800e0800269623a8c800a0800a9304a580801404bf88004c3e1cc0001e0800d8d0a92848104919834005a0800a9f001c7880040800b2900684083201d8e80001e0800c8923d1fc80420800a8b8cb4c0807c080b5990001f880660801c190010a4805408194950000e480a41e8e64007c05a864008c01a35c01ea089ef15000018836c,
  0x8000fb080059f01a23d00400800ae702f784801e411120003eda52dc00160800d87002988803808e79bf000068816c08094b5000270828208007cd8503bc80e0be57240016057300000e0d71bc001008000c5080010d2e2cb5002c08002513ed9bc82ce18243002a6094854002a080314b035550800212277400108bc98c000208013f30ceaf88042b780e400520203a000860807741000d6480040207e4002c080640301d14c803c08001b73c962c804622da90013e0a826403c82b007c000a08168cb0006f080020809023000d848070064a94000208004550bf488804c08000df09c27080120f0b64009208092030043e8801e087c0ff0000f480060800aa934db4080042d3f7800300830c2900037880080801bd9014708805408092000120644540030080f21d000334809a08045f501d4a880140800fa700df4081e40801ddb001818821608003b92473d481c43182cc0004,
  0x80dde90004f080de081fc1500008c80660ecd9800e808004d50036488068062798000c080249b0082f0801212853400820611b800247cc320005431d448001455907001180800b2304d8e080b008002bd1495c0816e0806c9b000d84802a0802659008ef085aa080003d08004a905925d009e022d80007612a4dc002a08043250003c08002ae6a2400063ccaf000ae318854001c0802c230005dc805a080078b0f10688020056398002a08169d300038c8004080230b003954805a139a88001a0999d5700001c80220800053080011505eda100240800c0b802d2880380d6948002209219c00440c003b100000480843be18c00b80804c2d00f1ec80fe0801337010aa882dc08026f50011b0852e0800b23002d648046080018d366f788048080131900f798800c0214e000269b6d7c004c089bce30000cc8024c15c54004e149898001a01c25c000a081ffff000750801a,
  0x9411db00000c800208000c1183cb08012080276b0016c4802a080035f65a478805e08011810d16048008290f9c0078032c5401320800a570017c8807e20a62c00220800251894a0880788f7558003e0800821003944800c099224002864c4dc00300805d190033548030080064d02ae4c8020cd8afc002a55c97000100c8df001b8080931100aba0809a06afec003025c70404da4359d800020800265026c4480ae0815ae7001828804630defc001aa327280022094e240050099d34013002c34c001a0800d2b00674080660813a81000adc801c0200640018080276d0b4dbc804216957800b008058c100aa48804e080094d004c6c802408061790151cc80062e5968007208003a100b8848054081b7bd00036480060803577001fa0804c08023dd000fd8806e3e48440006080006508000e50307a1001808000fb037ed0802e049c14002c26e66c0036,
  0x80018d00bb98810408004b1017da08040080048b23196080483c429000200807895003f1080820803d7504599c805008d57bb000074803006bd14009403137400201995c4010208008db01c72080960824d870001fc801e08028bb00e428802208004c702c55c8008080127102d49c80f004496c003a042ff000600291f000361c457400060800ed504c7b8867a452f740070080694f00dac480363b266800183e13480008080d4b10007a8801808007f7109fb88012080bd1900013480a80800b9b06d22c808e024648001e53399400481be76c00f608000b31b396080440802717000aa88024080044f165a90800a0800e1d0080c480260b4ad0004e0800acf00538480180a0f6c010e8fece80046080036d6d439482d8080ece700076482ce080438d0004b080840801aad00dff8803c080078d0fd290807e02d9b400f29e4c10004808000650a3b80804c0309d8005a,
  0x80035f57e958823608001c902f2fc801804a264000a080031d00c948803c0804b6d00b67080501900900030080284905b270801c08138a7000198805401e8d000083f7280003409c78e5000018805c0800cf70062e0803c0800cbb00222885fe16c0d4000e028c70001008000d39e9250801e0a0c16700000c801a080036d012ec0803c0807a9b000aa88006080d24700413c8016088bf3f00003080a2080019902ee9c800e0800611adf51080282af5a00066080260f035a0c80020802d1f033e90800c08891800901981b802e00800d2b038208802402c790000e88d4dc003c08030ef00725c801c08069bb00129c804e0800f0b0085988098595dc8003408007bb004110805408003370095588002087f75f00008c801c083f4330000548018080004308002bd10803d00620800b5101d128803c080002b0eb28081300e12a000ea080035919176c83ec080b0fb0002ec807e08027a70026788052080008b080028705dd2d002a0807aa1000a80800c,
  0x4c83a801e008005cb3c8c28821008aee9f000048802a08011ef000fb4800c0d335c006e02f110003008018a7000eb0800c04a828001c080152b082140800e0802b3f022a8480360442e8000c08009431229608012560a640064080006b080022322131d0342080007f5f2110801408033790022b880241238c0000620075c001808000adc1cfac809c09850c007e08017f51b8230801c080645d001548807253f49c01040818eab000574803a08001fd014b6880ea0801b55007aac80860801aff0155a8814408050450006b081380805a950041e08096050dec005e08009c700cca88048082287f00007880620809f610002fc8078080b46700433c80466ab7f80056080006108000f10453a5003c52d18c00300807eb90012a4813c0808ad70004a48254081007300088c8082150300001201c1f4008a505938000c147ab0017a03c47400901ca8bc003c0805abb0002ac800ed36ef800b8,
  0x65e32c009e08014750770d8801c080015b00e7308060180000d546f90806208c3f6b00001c80dc1182fc00f0080615b000714821c28194c001a061ce8000c080e6ef0009b0801c085597b000048802c08035bd0068c0802403e018001e0800e2100c2cc809c06fcec001e080065b0313e8809a10fadc002c1024c4003008001c93b71948058080011b080094300caed003c0802417027384801808006a30074ac802a01c3b00024100001dc654a880200802b2700600880b4059d40004c08033eb056e3881be6a68a4023a080c6850009c880900802681002f48800449b3900042b006f40002080c2b300809880460801faf000dd4804408002f9005b9c807e080020b09d9a88018042e9800280805d130040c8805a1938e4002c2aeb540198080312d0008d481488bb0cc0156121b000008622150000cd5ac2800046ad49000064d03dc00300abd20300000c8066,
  0x1a8a38001e0800133080044501cbed003c054b14027004410400e40807c490131cc8028501444002089816c00305303fc00660800a5703c7c0805a0802e1902bd1481e0097de400f65060e0001c02cd180036080290300471c800208ae9800220801087002e5c80b66c8d380084080005908001eb103a0100c6948a04006408000df0ee764801822773c00440a2a24002e08001e7073458800c08002937ea680804808003010193508024081280b0013f880560800f1700bf84801c080011505c0f4801e2e7ad801741eb82002ea0800fe9001cfc802808fbb0700003c802a08009ad0ac068801a05b564000a0800c0b006060803608004eb00333c80060848cef00004880560800c5b1923a4803cb83f24005e08059030048788132353cdc042e2152e8001e08033b9000f748006158d80000a082ac1900074480300813bdf0001448014184db4001eb5c9b80022,
  0xbf808004808035090008e88032047aa4005a08005d105a6e0811275780c03740805bf300211c802a08016071ab580802a0834223000404801602bb00003664bb4c01a6080040f2d4df881f6080329900051c804413aa4c00fa072060003e08016af03c9bc800a2bc950000203f79c00b20318180026120e440048049c24005878ffb4004e08b012f0000c0800608034e10469a4802c080451100052c80100803e0902091c8008083d057000134803a080018d028578807a0806ff50002a48562080015b18600080f007f62001b008002390dc440808408008ad412db8805622b53c001e0c66100066082c52d0000bc80160806faf0005b8806008125db000ac8805433d11000d20801c7300c47480542e1934001408003e500ce3c802a08039bb0570f8801e0315c400167f53c0001220d4740020080b131006ddc80660800869006610803c0212080060,
  0x804555025098809c562c50004e8bb6b400900800dc70c64a4803c03ffcc00020800a3925df68801c0835a8b000360800808001850145f0801e0348dc000a0326400012153084000c11a4a400440a2fec001e08015d70032c08018cd9db0004e834d0c000a0800b3f002760800e08015370064f4809ca79b1c00e402192c004c0aabb6100000c8008081a1c0012107db8000a24552c00982bc5c401203550fc02dc0431e400941a852400f2080e83d000d9080060800265080028d013c3d0022080121d0136e0802a083b79d000114801e08079a3000930800e01fe740004091a34003019d0ac007a02a4d80148080057700d18880320800fd10c09f480a808cf4f700004c81fe08019ab00900880365ecb640016178200003808000e908002870a681100a80232c000520800b57745734803c0800ce5004164802a0800cf70023108024,
  0x80022300c590800c0801feb001688807614973c00b40825efb00068481a69817d80024080047f29135080f0375190004e080f4a30004f48040080817f00036c8048080029578d79480062ef51800121b92c400500803b2102447c8066080438b040fd88072080127d002f54809408649e5000234830e084266d000040828eba35cc00c01ac23c000a08028bb001770800c080729b001488803008017270697f880440800b998b6f3080280806c7300084081320a5f32100000c803c080d2a70002f48018080094900cd448014428764004202a3680004318f00005c598e6800340d02600006095a8400201da07400900800d8107e7cc80be08007cd3d393884320c6c24003e0802cb701eb6883d20806f4d00bd8c80842689b4001c2e9e54003801c13c0024081d1e300008c80480800335080038b004a55001208d84c70000288004573e40002c0c6358000c080065b018f108004,
  0x1245f00014080581501b478807c0800577008eb080300a45b000200d85b0004c08003011bcac8805a234b4c0032080a331001520802208190c10001bc836c0802ae3001a3483f608015250176288002080345701b07c80544af5dc002e165390000808000f108002ab04d901000c08266050002788004c75c6000205398a000e401ebf800c00e33c8000a080d867000654803e07fd38004e03f14c002218748800780800c4101c6f8801a3e6e1c002a0df3f000940800089080010f0a2be9000803c62800060e9d74002e0802831001590802002c03000945ba83800fe0810ab900164c80a63472e000983b3090039a081a16d001c148122d08128007c025c8001d00801655000b20802408fcbb7000038801e0806e450159ac800a453588001a04c0e4004c080013d018c54800c080038f4cb74480663f7338001804e618002c,
  0x80033d699218800408001b71195b080503b3590006439e2c8006c81bf10022808081af00dc20822e0801ec10c34bc816a02a8b0024408001cd7e35b8800e2183fc00223e4c7800481044a8008007ceb80058a83888005a081e3350002948032089d5000400c3db0004e11c91c0020079db40012071ff0001c29ab5800140804e0b0023f0803c081aba9001f18801e29e744010204f0a804080802209001928834808038ff00b8d8805adb9c8c00400803bb904c254800608001f719b6a8800c0800f250e96a080960800dff03b7e480140801aff16a75c8006080a40004c08016eb004ea88018095fe8000e032944006004904c000408007cd01de74804e08000950e2ba8805ccf1c40001e081273f000cec8082059a00003c080017f05f9b8820a055044002408002e3009f9c8002080715d0017d88042080147503b5fc800a,
  0xa01578000c02eed0001e08131c5000c34803659c048003408000e53b82608120cc1c20003e08002a50195148046080143b000ca880080862fbd000098800a56a45c00020801e4d0032f08018081f38100038080041f1a18001a08006cd01c8d4802e086ad27000078804e9f321c0054021dbc0030080032948132c859a743a90004e08002e3013014837a080b791000380800c080041b006b7880040808f150008a0801e0804e170066fc800208000bf49f6608004080439300436880680808d230015c880180800347080035b010c5900280224b800960d8c6c0042099ca8001a1c6bbc007e08002e3586268807060442800420802c5900159c802cc74ca4001c0805dfd028f8c8020088c69900004480465c79180012071f34000e0241780024080170f0038e0801808070ed007b108018114ec000061a76a4001c0225e4000c080296909c03c8012080014b0f90c08044,
  0x35e790009a080042d3b7534803808018e500479c803608391f10000e080460a935c002c52bc4c0042080a6490087f880be080052f643a04802ab5f42801ca18a3ac009a08003a927e460803808000c52423f0807c08000ad08004250612a9010a815734004c24bf4c000601ba800084709bd80026111d0400481104ac002404dd7c000a228240005c4358c8003a080080f1000d482f0080478900878c804e0bf738003614cf5c0016089100003008002bd008820802a08013bb00ce348042080035b0044e880de080509f000bdc841a080006516b79881f203ab24000c08005ad004554800c08655c006204c100000c043b0800120800da300434c802402659c005461063c00160964ca5000018801a50d4940036065b780018ccc36801d20a73f5b00000c808602967801c2147de400520800fe9001e00805c,
  0x574524002c080919d003e3c811e080acf9001170800e03cc140022080074b5f8bf08116388f24017a080d2170001d08004080003d0800059046ea9003c3c9c300032084804300031c80580becbc00360819283000150801e0837540044080008b080092f02117d00e20801ea110c4e8817401a5e0004e08568eb0000e481765f2d08001e9b3f3c001e080201d0014e0802820493000f604689c027056c394002608002d70b1aa88034040a70005606bf84002e05800800240f5dc002ee080220f01bd14805c0808861000c34800646d7e00046080015b10956c805c5b2034003008002653ffe74801808009ef1fdd14806004f16c001008fb2c005003911c00227b08e800a40800eed002b4080de0560bc019657b8680054a26e10036e0825ad100014c802e084798d000318800608044a50411b4801817dfe4008c0800a679d3a2480ba,
  0x8005bf0208ac80fc0c94bb500000482d4080bf3900018c800e080017f02ba188006080d187000ebc80100800d21002664801207ada8008c0828849000080801608042c504deec8036544038003c03c7500002340a4400120800335024c08803c0807f390003b0806407291800144f742001240e530800aa0816df300035c80e8080fd9f000144831804bc5400e4080121f01c4348012037938000206478400600814ecf001ef48036084ce8005808019fd00421883420a818c006801daf4001e3d7068002a0800aab253eec8022080004308000890383710038081b557000aa0802a77944c007608001eb8bf1a080aa081181b004cf4803408b21b70000548002063320001206c13c013c37c46400ce08035410019e88058104928006005afd8012c287fa000fe16f874007e080110b061d188066080008302303c80e8492a44013408046e500076c8040,
  0xa1b6000305ba24000120b9c6c001e0801cb507c0608012d7f7d400364ab8d001546008e8007a080b7d30006ac82f2098d9000c8b0f8c0000c08031ff001b588030081e99b00021880340800067080008959c221000208003cb00596c8010080222b0194dc8024088c4df0000fc803c0800679007f5c806cc41f6400560800a99abdb9880182a0ba800940800e0902256080e6096ab402be080013d0800529018839019c080142101dd608018080008b02667080240925d2500001880ae080413f0022a480500800bdd00908c81ba080128f059718805008001913c32c8804008d2719000018804e0803d19001884803008009052f0db48050080189d00bfa48034080110b00179480b618a478005e0804b1f00045c800208004270446d8801807e028005408000a301ded080d6080035f0092ac816a0800a63006d90802e24831c000e471f8801124047fc00f2080317302a850831608045f5007f4480140800a610bfd4c800c,
  0x8011ef1b690080248cf688004ad064e400100802da10196bc80145321bc000403099c01c478b8dc001c0801bd705886c80120800c0702d690800295ed7400e401d18c00820854d2d0001e08054080026506a8a8801a082197d000d0c800c08015650043fc808a080010108007ed0174f90058080276b00ae4881d60800d2d04d3a480d2080c1370095f880162537940012232d8800a4080059f111680800a0800a570461648008081fc330000dc803c11060c003cb4599c0030b9e48c0066c72a4000fa0a8da400360802b69000ae083262351540070080442900149480600800b9b0d3674802c08008e9048284803a6edc780008048b18000c0800107080023b06f40100040b5878006e08028d9004d8c801e03fe2001545647c8032408113cf000270801a080041b0048ec801c08006bb005664802022ae4c0010084d3510000b4800c080312700ce64808461c56c0032,
  0xd8b50005e056de4003c08000c1014ae480201fb77c00761e9870000808015b50019a085ac0b01ceb000008800a022884005aab6540002a080036d012e0480308d77040084aae8fc0012080358d0404a0801250526c003e0800b5d00314080de0812509000134829808fd3f100002480069064c80006301efc0014148f8400160804d6b005928806e08036ad004214801e08008c32cd0508024234278002208055c9000f24800c0c4a1c0024080153d03adf48086070d68006a0805efd02ae0480660801e1300091880420800e1700180c806e1ecbc8002211b8b400200803b450006ec8012576490001e03678400283d215c00c008010f14c8ffc82fc0801bf70037e481f6082a4eb0003c0844402ac1800c8057688004e080fcfb00123480469562800018080006708000e3080911004a02fc2c001808de0e5000044803c080204d00089c800a,
  0x124f000010080146f0755a0807e08008a500516c800601e168001e02e5cc000e02df8000283ad610004408063c100ed88800a02919c00205581e4024c04736c00109e502c0110208b04020210369801e00803f7905cef880320801ca50e8f548042100001f080003d214851003c57bbd8001e083b9350003ac8028080257304106480cc01fd7c006e04cc88007608043c700108c800c0802fdb000d74804a0800b51005d40807e5684a400220800445025980819e2a8a9c01140800d8b014724801a080222b001e5880120800abd00412c80b204db20011a089015b00005483c81c9f1c00127e24e80004080326f00141080560800f4700e44c802a15ed7000a001f3b000680800fad0011e0806a177a14001808005930c36b480262122700076080109d002184806e080005302c5d8806c3522b0022c0496f8009208069df00b7ac8012,
  0x806caf000690802608042d3023be4801e08003a90b0c08802e075b640054080cf9d0005f4800c4ecb7c002a02ac7800601aa0a8005608a4d2900001c803a091603500004880b408003551ca79081ce0269dc00e01fadd4061e028bc8005406aed0000406b8f800800ba7e80016087114003201abe8001c03048000180804c0f0005108026080089b0d921c8060080026b03ed9480644becc400060800ffb0ddf70802408010a50245b8801406ef00002a083034d00004c8028080293f00072c801a0a9fb800960b4a540088070cd4005a08075fb000a98802408003fb2aaad081800403500132044d5400f80800aab002c2c801608005fb0048308044106e98001077ffb800920804e790109dc80360800a93002c4880880800dd50031388296084214008a138f0800360445dc00e204d9b8000ebdce74004e,
  0x803ba500797480120782d000260800b1b0195ec802e13e528009e0800df354142c801637224000360f306c024e08008f95ac088806607554401ea080008b04f21880e00805e0d000388826a0802cb30035bc80d808002d7049f94809a080017f14fe2080064207bc0036080205f0ea528801208015c504095c804423c2b4004008008ad004f5c80c601ce30005c0800fa730ca88803c3c214000160803e63005034800608befab00007880124debb4003c04a58c001491c5d4003408018e50a071c804a0547580118083b7fd0002288092543a9402bc08007e1d03af4822a080042d0800853004eb901c08589d800120f24cc00620800649009bc0801ea919fc00520800083a86ba0809808047b10016f0808a093404000a080005302f508805a07db2c00a8285bdc003c08023ef000e6480200805f7b0017d48012054668005408158000160302340042,
  0x800d6987d070801c080582701ae988032041054005e01b318003c08037f102a96080aa080078d04f0f4803009d2ec019e1de030003018dff000660800db71b14b484e60819769002248827c0f4a8000041ef3a800546c2a9000240222a8000c23e650000858f820002a08005fb0f247c8028080016f080024106cd2d004e08018eb0d0ce080ba0814323001224801e0801c2b194eb0803605d8c400420800c9529e98080080800151080015d154151003405f23800c615498c0006252e10000e3edf1c004e0800a310136788034080103d00a17080bc0800cf780243882460801ac911ca448168064db40210080927d00418c800c080993d0098a4801c0800b2901a874801e33bc10004e08000f1027d8c800c71d5040030080228500861c805c09123eb000014822e0e3728001e02866c002e4002300012080312100096c800608003130e2620800c08004ff012318802a,
  0x19f70000608005cb0eb91c808a022d500024b2f1c8002259a69c0032080eaeb0003e0800a27f17400060984c0007202a78c00387d557c00481691e4001c0801ab9000b64808c085c06500005c802e080103f0bd7b080c23fc2a40096045c80000a0802cff00b19c80ea155bc800d801a2c8001a09575c006c22db3c01681ef09403180804e2b02ec6c800a0839f610003a8802401d88004aa046c8c001a19b928001e080652f0005b480220800e09080238803208050a1003f44804203f070002823064000080252700046dd0c040006dbc52800320818e830014cc8006080319f001798801e08000f1023a64801c080089b6923c48014080085366ffa4800c09fb14012c4ef034001c16cd7c0014083c3c0048080326f02a5e4814a0801ce103f868803a0800f2900116480420904e00038,
  0x80004708001151d5c71001c02947800727a58fc006208055fd017770800a08165ef0000fc80620805f57001fb88012087392100005c800a080461300a560801a08013af00185c80c40c0e7c00360800fb52786588072081a273000504802008039dd00067c81843c770405dc08000b301de14801415d79c0016080000b28320080200808a490019408060bdef00001608003cb01458c800e2507c80064080b963000210801e04479c003843a06c002a080006b080027704d231002e037e3c001a080107901e2e080402d7ce0002c151e280006472acc006413649400060806b5f00196880f6547a7c003c0800dff00a7948356080044504b268801c080038b1d93a0865a0802a8901b2ac80203cd46c000c0800b29001474801e0800883003ff8800a1cfefc001420b66c000611a9b0004208025bd013fdc8046504cc00012080078b2c1054802a2624b80014075b600018,
  0x8019b100e8ec805666e3d800480822589000158804c080038f0081c0802408546fd0001988032029c9c021a08092570073e0800c080559700a78882a6081950700042c840e145320001e080005916c524803e3574b80030082249b0001b8801608019a3052dac80320336b8004c856e60003208007b500388c80480802f7d033dc4804e04211000065bd6cc007c0800ed12581ec801a0804fff005d08804e01f7240012083f57b0005c880540803a67042490803a1cac340156257190001802a2a00014067c580016226bcc0062320e28002a080bf33004aec801e08235450012e880960804a0f000884800c5a406401422604f0017608e5dc052c64e3b4001a08002d70cad68808408002cf03665080480b25e0002e08002f50f9c0c8056058378002808cda3500001880304f6f98002608016d3001e6480220805c510009788036080a1110001bc800e,
  0x81693f001e94803c080009d01d44c80b208186a300025880140802aeb00cdf080460804db100128481380843b3500006c81220802bf90007f0803a08069b3009bdc801e0807825006540815c0819aef0008888066080283d01e03c80a80c627c003208016f70fd9488016080048107902c82522befd80068217aa8000c061df00096048f44004e0cb1b800522d9ccc00ea080001d080007f0aa8b101a00662b00048094cc0003c08547610002988096080159b15ef9c80780803c43006dcc800a0658c8004203a7ac000c08006d90526d480260800e3b0203b0804008003d7080059f0042f1008440bc7801220ffacc03e20801445000de080c2066574004c0a4cc400322fec60001e0801cf900ea7c801e0ac30a70000088054080361105dc808028025a1000e408034370008e8803e08003c70684ec8030080017f02bbc4801e905330000c0874c83000098800a080cc8b000444801a08149590008f0802e,
  0x1962ac003603643000120a954400663ead60036c082600900093880a208022ed05969c802e0803f5f0004f8801a0e5ae4005a81f440006a08014a11000a4802aa02b28009604ea4400f2080018d00ec0880640800d851f77c080a48cafe800a00807dfb0180a880d40aa4b000160802267033d2c81142289e4002c602f2400120800053080006511fe410052c8c874001e082cc0300006080446bbf48002808002bd049cc880a208002cf160ca4808a08006790bf13080c23ed99401a82ec5e400a421d87c001208070cf0063b0803603a92402d611e928003c028fa0001c08097c30003788060080295d01db98801816699800721e0cb4000c31d52c004a082c8430007e88052080c54700021c800e3995a800244a1820003408002f500f3a8803e080b069000ea480100800ce3008ebc80360807a2d009750819821240000e6,
  0x80130d00aaac805603cad0004808003fd0267a0806408001eb080021d024799002c5320c000060653ec00b88e81ec003c1ee9dc00922c9db801f2080b1b300088c80480800ae5a2664c803c08ed2a500001480820800935023e38808008019c700e6d8806a034734001e0815adf0021d880247801e0003608045af0068648032080c1bd001e70804c0256980032c4ac840078ca3dd400b208020a101b0c0854001e6c00066042dbc00360800fef0086b8801808027a708bd288050080013d23ae98801e54faf4003c31389400124d4d6000223c771c00240800a13071fac803e08046b1000c98802a5fc41c00fa083fe7d00021080cc08000a708002cf060169013203abe4006c080a309000e04804e0808ad100492080500800683010b8080c6c693440010063ffc0018080158300ec34805c08003f52f5fe48012080d7d1000508803c094d2ed000010801e08023e3001184800c,
  0x91152700002080cc0c281801ea1ffadc01386a391400f6080022308003fb00a2a90002020c5400120800283012a70805e080002508001d30b4a45013e5c8548036c082b0bd000060802423a558002c080015b11a8c0801829f2f0001e01d8f4004e08010af0298d8805804cf9800380819c810000f880720552c4014e0800ceb001f3881140807e430007b080a20294b40054080175d226fa48068081d85500029c801e080015101503880644273b00002022984001e0802e0702d5f080302c38900024080a6cd00b368807608009590bb4dc80080818cb900058c801c080055d01662c814a08000c54a1d8084282bae10005a6b8cb4000c9fb074001c080183b00267c80560800d015f828080c0080fe7b0014008034080068307a92880121823c4005005a974003a080fd850002a0803e0862040226049db800bc11e1e0006001c460005e0800151014cac8144,
  0x8001c90175bc806e055c28002e05b254004ed6ce3001564a670c007e080085100214880501a88080048047228003a04b7bc001e0800551218928807808039eb0062e8803208000bf08000df0237bd000ab8272000800802923001a208042081fdf900086c801008001fd670a348044156d7c012474679c001e0800241080044301df1100720800cc702c2d4802608089b3005d40801c0801525000ac88002080184d01e1948042037a800412056b44008008145630002a4817808000c70782c4801211c14800660800869004be4802c08acdab000094807208253450001c080281c7c70000c709a880042080004905876480200802717025a2c804e060928008a01bcf4002a043d50007207038402b8d6c0cc007c080075500f9e480742a9d24000a04990800480800a9942292880129e1e340008cdb0c400720805d1700a3a080468de7b4001a,
  0x920943000030804226a174000c09afe0d00000c805c0801c45007f048028182ba4005408086d7010b8480660803541037ed880bc37e8c0007804aa7000d208016190d715c809a50560800240802a1301c770804a50d3bc002a092558012c08032d101807085c202ca54000e080003506c95080280cbd00003003c960006e071d04001e04e1d800480802a6b0c5fc8802808003e5004db880060a8e62500000c8006310a700024080106920e8d8804a040714002814c0c4009c080005908f0ac815c2b2f2400320802c35060a3081420562d4000c08339ad000114800c08024fb00fb64801a08115450001188012080162506f9ac801007017c001a0800be90163f0800c11274800fc0803f7d04b9a0847e080069d01c4c4827208004c10094c0802a07bd1c002808069e30032c480020800517002c68806c07dd4000101622a0001411f078000a,
  0x80465d000604822008007db0036548030515e4400140802ab9007acc80066fad080064080009501b180801e380000395ebdc803c0807f6d001ee4800e0800713042d70805a02f08c00a6026cd001a6080bdbb000154804e01be3800220800053080009505a7750024087538500002480a4086aaed00013c80ba0836125000080809a078ffc00120800a6739064880540801e1300c780800e0801b3b0f8c4481cc080051b00fc24810a0913d801360802a01002e44804208006cd1b4c988018065328001808052c9022f08800c08002a5112650807a5e114400a008002810098f48074080a3e700065c807e03866801320800557178e1480fc0ad7ac0094040f74003208017b30cc9708046099f0c005c053794008e080198100a3b083f80802d7101d60080f008003cb6a52208028100003509b910804e1fbc84007e9f5ce8001e030fb4001a05d3b800340a09e0000608279f500027c8042,
  0x80621d00fe7880b407ce8001680913b610000108244080179500346880f00800713051fa8800e08005fb0e759c804208003710206388084061c600022080230b002964806808028970027048048082e28500024480280c8244002c08b174500004c802e0d2438003c037c8000028d0314008208051df00337880260800481077f24806403690c005a3d6ad000f008113570002d0817c04e68800ca68997c013e08001910f3b8881e80801271002b1880180802531000c68812a0819e310004ec806e0807e010016a88052262dc400080885ab90000dc803620d158015c081682b0001c0815c05eee80030588f98000a0d4124001aaf1da0002e08002d70092f480480844d40050052bc4010c0800e09001a7c804a1437b80022080023b080036d019e0d000e0541e800100800fd900d2a880e60212a401ba080004f0a516881da0824dc0032080e1610062b0829a,
  0x8003df026f1c8002084a7350000b080126de3340006080142f001de0800470a47800800802d070011a8830a0942a0b00002483060801f390613988032080681701c8c4801608075d10031c8835008000650320f8807602f184000e08017e900458080460803dc10004bc801a4cb9400004080487901d95880240801e2f006270807a03a984002439fc8c00249a0f940090080007f08001d32f437d005208005c9490bd8800220890c000a0e39100030080585b01ac70801e080181d0c786c80501ea0dc002a0bdf8001f60803c6b015b7c8050083ab5f00004c80ba01b58000ac080139d0107b8817c0800c77224bf080126f7ebc00ac0800da3168b64803c08421e50000e480480e8a4c027e0853f000580800013080035929e5010080063400006608018a7003764813e0796e8008878532800180800283122cb8802a02fd3c001414b05400340800c9d013b54804208856af0000908014,
  0x8007c9009eb482023bd2a0007205726400440800f0d04126c80401c761c005a030780004a0800f95010dd480280456cc003208023ef04cf78800a081101d000e04800208009ef0626608106,
]

theorem S0 : RSFrame.seg 52999679000000 52999679997590 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400011141100014455510450004550410145551140451054415510411410550555555555555111450515414415451505145555451555514450404555551554455555555550555455455555555515555451555555515555555555545554455554551515555555555555555515555555554554555555555555555555555555515555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555515455555555555555555555555555555555555555554555555515555555555555555551555555555555555555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999678991808 0x0 D0 7558 = true := by decide +kernel

theorem F : RSFrame.finOK 52999679000000 52999680000000 52999679997590 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400011141100014455510450004550410145551140451054415510411410550555555555555111450515414415451505145555451555514450404555551554455555555550555455455555555515555451555555515555555555545554455554551515555555555555555515555555554554555555555555555555555555515555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555515455555555555555555555555555555555555555554555555515555555555555555551555555555555555555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999679 * 1000000 ≤ n → n < 52999680 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999679000000 52999678991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999679 <= b) (hhi : b < 52999680) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999679 52999680 RSData.cov b hb hlo hhi
