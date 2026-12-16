-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999954
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:32:08.445823+00:00
-- url     : https://prove2.me/submissions/ec94880a-fe2c-4482-888e-4538be863300

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999954. Every even n in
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
  0x801543003a148056080146f00c980800c08195df00057880580800139057258801e02b134002a0804f2d0061f8805008001cd062cc880b408006492ec66080300800335053b4080067a063c003a0aa4c0000c080d3970003d8806e080468b0056fc804608001f70123c08008667bb00052083d73b00015c876a0816b1f0014f88184080919d001770803c080000d115a58804ad4ce7c0022082216b000360801405fa680022100004348138c80480800d5500141c80303ceb5c00240800985160d4c807808000c1080011b040d35000e08001b100a790800c3c668800900802513001238807808000fb16b02880040800b990015008062080230b00094c80484303c4000a052158001208089c30016bc800c08395d7000054805a08002e700724880421b6954002a151cb000020801c550704fc802401e944002e5adde800321e144400240800139056c0c800a0800dc9008688805a08002590e72ac802a0800b570437a09634,
  0x800f4d1c10bc8012080161b029db880be4d5734005604c820000c1847780066081d2ff000c8c804203e3d8005408011a521c7108418080811d0005a0806c1f6c0800600802f4100286880600803d2d0146b8801808004fd0035b8801a0801a2d09ccac8096045f380018085c6630001a8800408003d7019380802a08001df39284480180802fcf00afa4802602ad100024b73f08000602041c00280801a7d000b4c808608002332e1b0081f60827b6f0000b48270080023301305c8012c22c5000960bac6c007802b314004e278058009e080061f0e52448042085536f000058803c0800b03042320803c478e3800540800175abc80080a6082830900006c8008080e3c500408480062f6248000c080006105e880801c080170f0016c8801e3b88fc00fe0818749001850827c08002e7010e58808208001c9c66bc484468f6ca800de22228c000a043218004e0800b15034bcc8078,
  0x4e1ec003608008f9060fc0813409d7480184435990002c200308001c1000007080002fdcc8c1001e080024101a574802a081dd61000390802408008e9099f48805a080044300e5748050080e19700035c803a085620003608007570081cc801ad7f900007e019ffc00d60801acf000c788218173c680018080015b01a58880fa024bc4003e080019101899880a008012c10520f8802c08472030001d080460989d9100002480301855a400d4080c763000df482a408003f1069dd480e408007cd008634810e934650001a067eec000a1dfaa80062188174003a08006fb014190800208001b11926ec80be0806fcb014b508056914af4001010367400382edefc00220800511003f3080445954f80006080036d008e34802a2b7e8801ce08278d70001c480ac398a84008a154bc0015615d764011448bebc006ec280d000302d11b00042,
  0x81a2af000f6880043cf4e006140807c07000c6880a0080095503b7d88044080356f0718d0800c0806607010cd8800608ea58100001480280805f570007448018080003d0640ec8018a4823c005a190d5800180215b8003c02004000f00814add0003608024080a82b00c1c8800285889c002207ce90003c288a08004202a7ec003008049190015e4802a08015f70178e0800c0805d1700490880080801afb18d328822801b128004cd36d70007808227d5000ae0800608016cf07c0a48042080024199705080300801feb019e3080560b699c0060b555a400341ff08c00420806641002c2880d82e04b80176081075100039484444e6c040054b435e400100800a7b160d648084058a040014082af41000614802a62e208002408027c1016ee08016081a7970002f4802a08004bd0653a0801aaba39c003603e6800058605730000cb614980006,
  0x8002512edfb0801c0369d8003e02f044001627d89000144dfab800780800053141cc880c608002f90b94c482d0080250705e5c480ae030710001c080476f007cc8806020710802660800f530056bc80ee08016ed227a90808a0801855013ecc802a0805b3d0257888020080b6390001d8800a0800a13001c2c80023d92b000600d16f00220080316d07b69080c87fdf8000c408008230216d8805a07b69c007a0549b0000a1b0bdc007849425c006e0829daf0000d081960800a85748df480e63387f8009c0838cc300004081cc041b08013e073ecc00120800043080036d0cd8490008080b8c7008e188016081d3510003fc80140802c81001964800a0800eed0e88f0802c0f1d6800544f12f00060080089f003e9080f4080193300a9088018080e0e3004fc8802408003cb710010801e032afc0002d97150001808003b97c2a0080240801b2f0f5ac8815c4e3d00018c,
  0xbef290010e28c26c03f60801c09000948801e0801e8f00d104808008023c90011e48036080023300d82080060800d3f06bd1480a20847411000070803a01f2fc000c03eb14006c01a6940026080bafd0004a08016a73244000220a4100024042118002a0801d9f090fec80a2093cb2900001080244b4d48002a0803f37001ff4807c394efc009c60884400e40620dc00666cb5b000320800d3d0013248090c11f3c01a20800071080047f027649001a08103a3002eb4800c093634004e080085f041e0085e608090c1011f7c801a5a9a0000180b51f0004c0818e330004688018080178d00ece8801e08001df0dcfec800c08002bd102b4c8030084c1fb0000848018692c7c006c0800b6f001734806e050ff0002a02485c003c080dd2300040c80960800617011f68803a08d3a2100003c817402b68c00b0080006d08003e5058f4d00100800e0917cd3c8026040a300030,
  0x817ae500018480c6080830b0061e882f408619990000808006056c3c0058025ac4003c0800067080006d1180bd005a08025d90029e8815602c0f4009c6fdca4007853cd84000c039ce40012080023b016c3880aa0800265d1caa480280808465000b7c8018080e0b700072c8014081b253000874801c0a47b7d00000c801205889000da0803a5100755c802e43caa0001408039e5017158800aa7813400681d044404980800ce307d69c8030080022d05f2ac807007f07400060809b2700052880180803b1b001a88801a1b1ad400400c1cd400060828849000168800e1e3c7c000603ea8000640800a7f0018d880200880923000148801c08001c1028140803208e88c001e1a4820004606d2cc000c1bc0cc003c0808a6d00024c803c6fe82c00383d2bb40048080006d02be948016080008320646080fc0800f5b604ab8800608064c701854c8174080092f01578c8312,
  0x1d284c001808000e9011fcc8078056b24011e9b1ae0032c0341f801ce0b2fdc000498ae9400b461251c000608004c1063b7080507680b0000a08010510d734c80060801a6b000c3080540805315002da880361a05ec00720266280012147c240032080ab9d000af08066795d3c00a083d5dc0014080582d00070c806a080086903c10881a00800ad901e548801c1f0ad0005c0800175d492a88036036ddc032244aa98020a080a6e700240c8024b8a2140014080031d004cfc80a20801de10008c0802a08066cd00200c800a141408009c08281990001208036049a04016e08009ad001b78800210001fd0261c4800c0800445085aec8082080611300ab78800c0803e77021f60805008168ef000580800ac96804006e1af8d00060101e90015c08001911b60888264476e90003a68ff7c001e08296dd0002a08038046150001e,
  0x8108c7000294802077b534004c080074b002b8c801a516d90040c08008bd0551b88012080006103af148032058d3001720800a7f04fa3480ec08002ef02f2fc80d008008158b06bc80ec2c173400821e8a78003608225770000fc80445686b4001604e858000c080043f0098a0804408005fb08fa38806608000c501e9d4800a51d398003608007c3022b84814c783214003008007cd00310c8018117bcc001e2febb8002802335800c80801f9702e8f8800a08006a1003e348020089644004e095e88016050212802f4921f30000208007cf002e0c80de01a870003009c287d00001081562380940004c534fc002a080004f0800233040999003c08021c1009e70802a0802203001b0c804408005d1344aa4800a080006b2cfa6080447d7958004008003a10095288062ba726401025a0fb000f01b2ed0004859d7600076080489b001104805c,
  0x800329028ca481a030bb54002e08b8ed10000a88050080ba170001e88018081c9010000e880182406c800ac032a60003c13624800621cefec000a2f2e3000244e4938001408002f9080082100572100040803c850024d880320803e290012148142025650018e080051700c70480ca08000fb4384808146081450300134c80460825987000168819287ac74020008020470047d4802e0801549001068802a10fb5400020813267002ab08024b73838001227d78c005a0b0ad00022088e2400a851e7e4005a0801a1700f34880500800ce336b348800c080144d18005080a8080556f002c60809a08017330ecdb481c20802209006078819414344000b8080580f0178b0806e01ad4400b40802417002c0c80120800dbd031b28800408210190003608026080033501a8b4807608001f702d8e88104044a2000d2080004f218504806403bed4000e080894500eed8801008069f7011238801e,
  0x1780d802e806b1c80034080343706fa508030a6e1b000427ba40400ce08085a30007f0801e0e7d3c01d26fb2b0000c0bf3e8002a09ef7c002408007cf15a824802c3967e400122667a00046a2c8c400260800239516b4881b6080063d0ee394820a08008dd6641f88138020228002a08296b90002cc800a08000537c953080120804969002394801e0800a1f0125d0807e0867c2b0000cc802402f16c003c9dc8fc009e0809665006f58800c4369c0004624051c006271815001b60800095035624800c0800bb701368480100801d9f0a98b480361b14a0001e027ec400660800287080046300ef5900060800fb3402cfc8078d9d58c0096080002b080022d154f51027803964003be08002a508005cf00b9dd00720801a7b04b2a0800e02750c001e0803b59000508800485320000060ac80c003831c0dc003062c554001208085a90005008016,
  0x7bdfc000a057150004238598c0054a9373400300804a5700ee148006026c58001a20d0a400580629340012080094905f55080620800b3f0019fc800608006550053608010063600005408014bd004de880240f6f90000e9c635c001e080302906e048804c2a04e000080505d0004608002dd6135fc800e5e9618003a23490c001208000ef03b1908068080102b00860083a008002814f86c083420929f400120804193001c388096080230b030c54807a9d295800d2080038b007144805a0a202000b8269c7000d8201a80009208006f107b3f4803c08055d9000e74801e080047f0c5fa8800a0809eb3000b7c800e08003fd00987880185796980016280000537c1648068bdb96c00780806fcb0192a4803a080059f7a0dd8805008019ab002f48803a0802aeb023ba480024b7ab0004e08001250103c4806c0492bc00180825a750000bc8042,
  0x80026508c3a8801613e2c400440c4cc4001c080169f0035ac802c07533400240805815000e9c8058080015b20c9dc80020813dbf000668803aafe24c001a02542000e40800e091450a880e808457070000d88080080065b831928801008007c96a7d488042076f8c002c668864006433cfcc00180a5084002008c32c00360807685000448812403c1e0023006928003d806eb7000764e045c0026080082708a638800a08004cd0ec4b480020800e8738188080a80819eb300023080eec05a0c00060800301223428804e46d48400443ae36400480801a1100760480340800f25017e1480560816a2300028080de0c2774000a080170f0029d080320803c89001d6c801c080824300362480180ac60ad00000c809cadd144000c05d36c00b63c0f98044a1a0834040e936908001c1da54000960b86d4002092318c0018,
  0x5bf0800a20d3be4009608050450242e881c408002510638f080c608000a31609cc80160800c5b002208802a0805461010614814a02ff70001808020890103e0800289420c0004080c15b000234801808054b300237c808601bab800101a611800323cdd8c000a0800bdd008100801a0805e9f00151c802e172d700086088dccd0000a481180800581045f6c80d820916c0116088cce300006882f80801f8500916880601f0f08002c0800517003770800c0304a800220210cc00540800713022f4480500802cdb0085f4800c2d99ac00340762fc017c10a5840012025c100016080035b52fb248038080363101dddc800c082abd500044c80520805fb300562880200c7ec80090083b45b0000f880400296e8019811d43800fe099b8c04607ab34400362af180001a272d04004608007bb013a408068254330004614739c000e,
  0x3477c023008002b3396d9480d208005b304ff00823202c61c02d6080085d16d190801e0803d19005ba480440803f65010d148028085c785000084806e0800281b1290080420802c350030a480040832a770000548054080310900f1d480300800f67009f9c80261a8ee000404671600042586aac00320801567001e6880660ebc1c005a08016f70165f8809008ce4f1000038800a1b0d2c00d2bcbfe0000608004a307d58c80261690e8027c4ae670014403915800787d41e800540f32b0003a0802c5900164480980800443080050b0065d50426080011927800080c601cde4001c02f79c002a096678000c05bc5000069819e4001e080040709b1188036725d0c0008080517900038c808e08006d3d00170802c576ce800160a54ec0072057ac8004e0803457057a2c80620b36c8014e698cf4005a080033728bd988014080201b0029508004,
  0x13acc40014081295b0004648016080018d232ae8800605247c003235a3b800824b3ffc001e081f9d3000bb880d408047a5001570802a181ad40060025d140022029688019e0ad40c03180809bb700198c833208025cf0086c88006080024b0072ac801c0f99e4001408005d501fd3c80820804561043b78802a053d0c0012080028d626760805a080bf4d0001ec8002080279d0abd58801c08003a90ae1b08008080023b00bfe0804ed26fac001008008050383dc800e0806b930008a8804626ba640018080050902979c808c285cd401c8081331f00217481740802333014adc80480818c230005e48246023de0009c080023301e938802a0801ce103dfdc80460801e3d013fc8800208006df090e6c801c324954001e080425b002970811408bda93000018800cd46d90000e07859c006408008bd074d6c800608006fd4ed0e0803608a1dfd000024808c043474001008001fd00cabc80fc,
  0xdd52c019e159cd800f8080060704b368857008012df069c28802408010a3089f808030080ed070032e0802808000b50410d08066080028308006f1007fbd0054080433303279c801e085338d00006080b0080109100a640800a3b25cc00ae080a6930002108032083a1c0010d4b494000e0924100024437858002208001bb08568c800608007f70f4d5880e00477580018080682d007ce88010080144501e91880081bac18003a033b1c00a208152210000c080980a27297000010804e081bdf1000164801c080425300092480480801aad0194948566085b200474644fa8001204c03c000a080085f0471c08066cb2254004a01e86000220800b6f1f7c1c803808062ad00061480420804955000ef88010cd86d800360801655001614802c08018ad02180c800a08004070038d0802a08007c3752c7c801e59b6e00032080417b02310480360faf10000608007cd0e239c80223e3e800012,
  0x80088316625880180809cc100e5b8801e0802ecd000e8c8010059364001a07d708003a08808690000248072048570001a02953c005ed72a4000120f44ac003208010f300764880dc080004908001e7097e01003e0800a8500e1ec80120804a570024e0800c091c54900003880ba08001eb6417c481ae080082700a21880840800edb05e290842602211c02102a0c240002080b179000b008012763aa40018083fe41000454803c9ee7b4000408011a50b5a4c800605baa000240d97880002aa402c0006080947b0063c8806a08184310011f4801401e1ac004e08f75cd00001080480836a690000e0803c183938005a0754e400aeb12f78002a192a1c000c0553cc0058972e1c004e01f1a000483f093000260800a7f1f4d0480060808465001288801810c058012c081b9dd0006b08024763138000408088f3005b20800e0814aef00022c8058,
  0x801a87011064801e080036d00810080425619cc003e778600003c04bcb8012008019b502933884367fda9c003e4ab820001e131f3c0016026418007a08014a1002ce48010045eac0030081bee7000324804a19c430000a042204003c080545f00044480e40803ebf0383c4802c08126f7001afc802e0800295006018814a080280d04ade48168029f040026080c433000628808208826c007408152ef000dc48018080188f0e422c8006080024b08006230073d1002408049e704706880fa08009d93b694c8066040db8001ec4d43c00060803a630183c0800e0d68a40070080110b032c4c8024035cdc032008011f501520c809427ae6c0014a99364002808160c90001bc8086080b6e30001f08030135b5000780800d8b0a92408016080e48f0013a4802a081610300024080189842d0001a08005810800923003075016c08012b33bba4c838a8567d0000809af663000020800c,
  0x41e558003c0814c750019908028080867d000480806c12d8d8003c0800251013a10800c10a26800b606da4400100e0b14000e3df730004001e09000681d0c60001c1acef8004408004cd2f9a20809a049e3c005605d28000340804133002f58818608024f70297fc846e08006c500bc10808c08005bf08006bb002f19000608e5d8900006480460800133a26480808c0b2e080018a19dc8010c08001910ad6a080b40804bdf00166881ce0802e0d03501c8038080098902a044801e4b2b70005e1248fc0014028fcc00240c434c00120250600018bc1d900016080f067002f7c8018080028301bbf480200829cab000c1c8096080013904355880660dc024004c02a5f40020080003b37d14cc00408002a143ae8c807208019450047e8801a086c56f00003480360881fb30000f8838e08002d70224c4801a8c98e80126080025703cc748006080ba55005330800a,
  0x8169fd00076c805259cc2800080800599010018804608d8c4007821710400200800841004ef480120800f670039f88082080201d13f4ac802a080015d07f0e080481e61b001942b24a800a608006df00e1e486bc080017505e36480520800029910500800801a5f0000a040974000601a730003808030950083e0800c0805e2b000338804608001396eacb480c60800ed5002490801e080024b4f5bdc803044e2b4001a08087a9002560807c0805dc1026bf88020081435d001a688004080122b0388208018080215f04b33080240811b13000dc880268a8b4c00161785f000380810523000640801e8c254401061d02380008146068005e03510c0008080040700e134804208001d30138e8801808008270318c8820e08004ff01b9fc8372437bc8041004a038003a0807d3b015c9c80324d3950000c0984ff10000288016c3b3940008080006103efe4801858f6ac0012,
  0x80428303e3c880ee04c32c00240803c8900696c802c080f4a300155c8694080010108005cb01c17d0146080064d0024f880360800aab001c7c8010080207d000f6c80061ab8900018080011505c4c080b603bd44000c0800dab0dceac80a887c6d40004080ac57006f9c8042080005908000b52ab5210026081db2500010c801809a0ac003008004451fd4d48076254208000e0cef6c00160800a13049b908006080159104c02c808408003772e545c800619833000864a4d1c000a08070ed000ab0803c08016550014b88038cef1b800180a321ad000008801c08004c100dd4080a80800a7fc5f19080ba0805c4d004aac80aa08007e103717880102abef80030080b633008f28808c08008e90ea07081000837435000750841008006f78e9c1082ac83ec880010081fd870000a8809e0800977002d4c80480803413008dbc80280800bf50027fc804238aa68004807ace8002408001f304b900803e080037700599c801611e3980026,
  0x3a08c004229c3a00002080041901304c800c6ee6cc004608000d308001df0484f900660b4fe400080800137080020900ce3d000605849000100800409004ef0800e080009d1d80cc804034d454001a08006bb04ac60800408005cf094ff880ba08014e71e7614805a12cd50003637c89c01026e4600000e38fce400104215e40194080ca250002b4816e08039950134c08360080035506dd00809a1ed26c00500a16d4006a080011b0285a8800e0800e570030bc807c15bd9c001a08010e754c7f080040805c2f000828802408003cb070a4080900245a0006c080e7f1000168804808002a501de68802a1fdcdc00720800b2d00db0080c00800053043080803c080810d000bb8806c082202d000450803e15f9dc001e080118340c928803408030bf0294908002083ab5f00004c804208022b7005668802808003f50270d8803c08001c90864c0801206e2740006080050b01c47080684010c00084,
  0x87b738001e08a3c9300009480cc080089b033bcc80060800239021ad8800608008c3093c4c80124ea9780006087cac00060802bbd0b73e0804023c8e00038451870000c0800b51026e18801608000ad080011b07a28d003c0800a61003414817608db0a700005880821d88e400de01d538001224b0ac0132080c655000c008312080266500137482780808d71000374802a080ba53002038802e1b3bf4001407a47c002807d9c4001832160c001e03fac80006332a8400081202e400fc0807e410035d4804813b7c4000a08002ef14f9a08014114f08000c080c91f004520801c3a4a78000c08036ad02a390802408001390a3bd88014080098f00c760802a1d39bc001c0800773073cbc80320c71f0012c080074f00390881a403b0b0001c0802b31008ad884c40806fb5000cb0800a0822b6d0007d480060800347211b30801e311a6c00368788380072,
  0x776f10001a08006f1673594800608012cd03d9f080040717d8005408070790015008038055ab000d83e666000360bdc78f000004801c087184300006c863e8067400004736c680006082e25b00012c800c0800581009c848042b6e2f0005c080063d020fa8800a0800653002f94800e05a7e8000408029e9000de0800209437c0016d40130005a0a2c41d00000c8060080fc010001d48002088063f0000288022081053d0001448054a2bcc402044e0aa40042100000d08000ad624301002601ac2c00280838e7b000444801e026d480002257d940064080986f00c0e4803608005bf004350801e080031311c73c801a55208000342d310800501c0c18002a01ca7400120800095202f00804608800a5000054805a029dc0033001d460034e34e114002c0800acf0108d4801e080011908001c10195d10052376e3c000208001990fd948804c08049630483308074,
  0x5f18d80018d25608000a093204000828dd5c00249f72dc00960220a000100249c0055e080064906d3ec800e6478d80006116eac000c06296c001c080215b000f0c800e099ed690000108078080006d080008902f48100281633b000480804c61000de081ac81c8c8003008004c16581c88030a86e38002408028c100b74080046d93080018080f8590012a88024080059302a840815e0838c0b00004c8018081caa5000a1c801008207af00045c806e22d8e80004bab5b0000606141c00cc08050b70075fc80d829ced400240800617008de4834e07b22801da08013df06765c8030057f3c00560201f8005204149c00080bb7c7700000480640802195001bcc800608006bb0054308044101de8000c081e265000310807e02a7c4006670047800060830d970003c480ac08005ab78e31c80260805b4900090881f80f21f8022c,
  0x80010d08003f104d949000a08dbe0f000024801a0800949009ec0801e08004690181dc803c01acfc00d6665d60002608001195f5f3483640811eab002094813e53ac30020c5e2b3800fc0837c4b000040806a081a561000744800c02067c001e02cef8002a40e6fc003201a4e000640a6308009e091292d00002c806c0550b4001808005c903fd1c8006082f35d0002f88030080214104b158805e08000c73f9dbc806005ca0c000280568800181e7b380082080199700678c80180fd53c001e02deb8000e08091d900064c800a2dac68004215bba4001808160f70001448288080043f8eb44482fa0719a0016a0814e2d00016c807c0c2bec001e8538a80006552da4000e3075d00052080004303f00c809683d06001ce1549d400620e150000a80e2c3000480801505078aa0801c08001f3691938800e8fd9f40012,
  0x8021fb02bf98800c080002f35280080385bd7b0006408026c9009d98800c0803cc7000690800c08024bb002208801eca932c006e08002830e7e80808e08005030b097c80420800b5d1e10e0801e13fca4004408008e1092bc480183e251c027c18e7bc000401ed1400fc080012502be3c8044753724000a05911802aebb8de4004808001191e04c480460802669030de080480800aa94665f0801210a70c00a4080d891001da4806046d5ac008a0a10715000010800a7cfaf40024080003521192c8006220a88008c0806415001130807608000831111d480360800125014ce8814a299a240246152b68001408002a50800359017bd10024080788b00039881a86b11f8001e96f26400080ee964001e0735d0001c0801e0b0d6b78802c08274a500034080100808edb0001e0800c080005903d398802008046e501f8c8801c4bfd50001471ea9800fa0299f400b6,
  0x19bf3401440606040016080042502c808804825be8800481de578005408007ed00a9e08042080017b33c744807e080112700f960803008001910324c08050080055760aca0800a0836b650001748036085dd93000060820609523ad00001480900800dfd016a24803085eb74001608005cf151848803008011f51c4a488084dcec00001e02d42c000e1800007954e6880a6080595701f44c807e080002920ec20800c073d8800623c1f54003a0800d2b0026d080680dff4001a2080319f0007bc82c0ade31c003c04931c0010085f78900003c800c2a0cb4000844f3a40034562254004805613c001a080002f0800095080ed1000a080807700326480323d14b800cc080affd00098083ac080031301bd988060080aac9003c7880540824e710000c080080805125003970804c08b0980002080049d16b91c813808365c300007481980e87740174080085d046f34801008012b52900ac802a,
  0x29e4800162a348c00083d4734001e0802b4b006f208058064230000e080326b013274809a0800b0307f1a0802c08156a7000aa8822e02e2ac00780800dd3001d9c803a613ae8003802a8f8002808c8759000018802408001d300e88080d208004c7049f5c800e080015b08001cd00c2c1004c080006b065dd8805a0800e1d06a914801829d06c00680800359054f5c80600807ea700beac80dc0c82d404b808ba3c01066b02800018b9e7d000140800151080018d060c39003c380e100046594564001455d92401b00800515598cc4807208598c30002c880040a6290001a858b3c0058080855100a14c800c0817bc00184da024002408375c100006c811408008210113dc802a0807c1b0066c080600801645033300805606b0d4000a08002ef101ac0805408029ab001f38801e190be4001413706c002a0800cf102152081da14c35c021c61ec94012c,
  0x1f11c0026040540008e18a524001e08007b5019a2880020804f810008e4800c9e644400a60800eb917ef808062080059f003334806401dacc00560800779001eb8804075340801040803d1b003440807008000a3063060808608040bd0026a481ea080002f063f00835009caa002e6080191b005784800601c09800080ad46800780800161954d88802208053b90020c4802401a64c00144acf9c00160836cad000348800c080ea7d00603080080800595033b80807cb0a4680026047bac000c34cb04001e0803f65000658804208216c10006a480222e24e0001a90fcf4003a0213d8003670158c02900800a7b0236fc8048b05b44001c0339e4008c1453f400fa03235801320a7c24500000c83ba06b7c0009808020ab002350803004d1b000160800107070b8480320800067064960804e0800a392a01c48016080049d0c7a888020,
  0x8a95e4000a08092c3003408800e669754001202f3a8002408006ad3925c0800a080013701b90c801830bd0c00ba04105800681851f800060805b1f00162480100824f890002ac8024b1b4e400a80801afb081cb48150080009505d15c81b8080708d00029c81f20814b8700038081c201d8f4004620271000d4064e580006080307900053c800a59ebd80032089fe9b00008c802a803a10003c0808f9f007ee882a00815f8500029880420279d4000402a264000608006d9053160800e063004000a09a3b0000608002f901278c801e171c18001208878d500002480860820cb700095880a0082d6fb00019880a2080007102748c80e001c04c004802998c012a1054b0004808005150030c0810808083d500975084a4080155f00622880420dfc5c002c090644b00001c8096080011501be208066107b9400420801337006310805a08002cf0053fc8028,
  0x800955085cbc806c75fef4003292cea80018080de61000bc8805408a78d50000b0800a0ecba4004a08089db013b68804608045bb02bdc481320801433000c78803808001c9080036d02a6590010080e68100025880c83803d80028271fc8001e08484df00047480a40bf4bc00780802da9002adc803a0800233009cc084980809d61000330810407d09800700a0758004a2386fc0058394d7c00c8083fa2700007c806a038580001a0811e91003e9c80543080d4004802957c000c080316d000614804285b2a80016244794002c080024b006164801e0e958800240802c5906fc708028133620000202fefc0016080044500837080420800ae7007fbc80ea08002b39e3028812c0e3f4004b6080007108000f10de7ed000e061e8800a008011d71a3c5880900813b89001c08832a0957b4000e0800347016fb8801e0802e330014248024020d5c00400801a87000b348044,
  0x750bfc002a0802b270008688064734eb000080df340007005aa2000120826b5700021c807808001c123481c8002082badd00041885740242a00020b76e20005a0287e40016ba38400014083bb6d0003088070070a28002c0801549015ee0800ab97aec001808015cd1d13b480260800373020e9080120c4aee3000004802429c65c00120800071080052707c1c100240800e870025288006080eacb003a6480541f841c008e1902a80012295e5400d4080222107b73c80120249e8001808cb58007611414400080800f47029d1c8040034b3c00080804d5101410480825ca288006e0805bc9014f8c811208022b702f2c88032726bec004c08072d7000f3c804a237ea801c6080022302190c80e6273730017862b62000c6416cf40002021fd0024c08004b11a8a988268080059f002bf88006080b6e3002cdc805a0f8bf80012,
  0x1a3c3c00420811389001c48804e1c8a4c0016080002b08001bb0a54b1001e08000b30ee50c8018082aacf0005f4800808022db007c7c80fc0801f4902897c803c080550d000b8c804c386f9400440800f070028cc81f81445bc009649a018003c08039e5007d90800c31e84800060803661005a14809a08000f1080033b069a6900081a1278001201a98c0036080a8fd009958800613b0dc0052080698301c3c880a856d768004e080193300105c807e08007b591536080060801cb5198174802608000490cc148802e02d9e400420802a4f005898804a08080db00afac801e08032b300cce88474080a387002770806442b988012c080dfc30002708012080222500081c800808017e103b59c8018046054001208016a90012f880160801e0b01589480b4080162500d134800611a468000c0ada9000480800cb31bc300801a326be400ee080001325ca7082b802fb8000a45271b8003c080aee30002c0802a,
  0x802ae3002e548084081a0230000f4801602ebf000cc080ea89001ed880741b403000d208013bb00d61c8024080a1fb000244801608008ad1f4bf880ecc6e0e0007008173750003c08014080004f32eb28800408004eb6345f0801e0681840012080009d080093501c591013e0804ecd005c1c806c03488400320805261013b98802235148c000c0cb184004e275a00001ec4017c01b0080434f01ef0c80b01097bc00d208001d368cc2080d64815b400861dd908005e86f94c002008003d708e9b480460809e5100d26080da86ef7c007e08000a708001390347f10022086b255000024802408064150003cc806e20756800dc08b627300003081c2617a3c00ea080a4e1001b18802002b1480006036d1c00040832f210006248090080ecc9001404800c0806e3b0006cc80a202d9a8002606b42c003a08020ab001f0880504e35f802a40800295199680820401bfa8000e,
  0x800edb4771908012080bf3300013c80b4d214e400c40801ef700cf0c80720569b8031208012df0059f4802408001eb027ef4804a08002ab00c178800c0c7e200048092191300001080ac06dcf8002413c3b0007a0510ec000a080024b1157b880500801e0b00bd98802a0823e40072081d9e100071080060804a0300214c801c080266903a25480081b3e2400180800313421a2c807608066d10011a082d00807a6901530082a8081792d00035080063b2a6c001607fe1800b4022fb000860ba39400a6b6d528012203742400b202ff10009c080413b05bdb8802c08002e713798080040800295024678805c0815d13000d40810848aa9000280800503262ce080680802d430280908012080e4c7000974801203444800660531c400ee1711e002fc0f9d7800f058872800300738e80004080163d0222608042080a1ab00e4848054414c6c0038,
  0x282a1001080800e5901246082261fa844005c01b83c001e0824a73000aa0801e08137c9000334809a080032b0073b081a408222730003d881a4b930a0015808030d702ec30808e080026b09a1dc806c05a33c0072282c48008a0308f4003008042890100bc807208008f94a4900807a24fd9400128fb7d800300c03c8001e0823575000244802a0a98e3b0000088012080273500247c80c0b75a94025e2bafd8001e030ff400520803517000708808c9d3be0052238be3400420d2c58000a586fec003608038a70355088050080986b000428801c04cc8000620813f250010f4803a081edf9000138803801ac68003a0800b898ae91c80022543e000582782500024080048b0144488024084914100036080540808b9301435880720ce0ac0020076b5c00a0111294030208035b7002870806406db48003808004d50066f88054,
  0xd3b84002408012410084e4800c080058f046074804403208c0012080193100e0e0808e049fd4006e32c96800183e09a8001c2d2100003c08349970000a8803808009ef05a158803c1a80a0001ecb56e4002408000496f00d4c0360962223000010807808029a7000740800c01af18002a039b1400c0082258b000914804609e5c80014c577a0004208054710045ec800a0808ba30026e8806808024cb01b8a882d008008c351ea5881d208001f3010eb4801e08036d1004e48800c08011ef16f020806e5bb1dc00460806191006dc8823604374400405fa984005c542ad4005a08000f16b7020813c08001cf166278804e06e25c003e025850004008019790235b0801821ea6000f2088ad3300008c805a08003b95caff8800a080048102bd7c803c05f3ac002a232ab8001a034c1c009623e658008e080001f2209d4800808020e7001bc480f6,
  0x800469044a18815c08000ad090480826a08008f9203514802c06be0c00360a9ba0f00000880283dd7480020080013d05ca08800c09318ff000040806408010f3134b98801a06f9ac00480830deb00008c801c080214100381c80200800b65b6560c800a021048004a06f844054a080021d098400806ec47614004808009e36511348048034654001008002b308002dd00fd2d00187ff50c0056080036d018db8802408f20c50000408058080009708003970b70310044785de8000c1cf690004e0801cf90009ec800a122640000e0377240082080014b0f13e08006080404300279c802c61468c0072085ffdd00003880040800a99001a10805008f330003008001e70c2fb0804001fbf00026503c24001203e9e0003ab07f5400507343540004041394004808008efdb915c809208052c3017890810c0801391022c98800c067f2002649bd73803f0040e480126,
  0x80077949dc948048080bbb100222c8014401c2c006008266f50006f4809abc49c0001208002dd1ee37c800608ee30005008002510a1ff080e808004d501b8a082de76573400f01b1ccc001e21cad8003044456802c429cb60028208005aba6a5948034080048b08004a90047dd001818a74c002a080007f080008b043e91003c08149e1001d8880180895f9500010880720804be90286d4800e2ec438004c0805ba3001d70801e08001a3047364800e4f8e780034020cd00008085ba6f00016080be080179f0055ec80bc080004308000ad09059d00e80a2a14001e14a8a00008080011508001250617b1006c080016700a0a8806a0800ce5002f3481f21a9f4000142c19b800160801d4b00108c801a064e38000404f7d000801f14b0003406aff8012604c0ec004a0802b6d002368800a0800ffb0024b480ec080eb07000f4480100829ef30005c48014a714c400180800ef91dac3480a6,
  0x5731e0003c0347880002c67f2400101f6b54000208003cb05bf40802a0c77140060080016103b234802e05a0300050080001f08000e322f271004c03856804c808128dd0003a8804a08055b700281c8024080500302de0c801c08009850031bc807408040250240bc80d20b7e68025008008a508cc58802c8e7990005e033e4c006008ab403000054802c04313c001836b4ac001c0800595020d3c801e08067cd00034880540832a61000150801e3ac5e4003808043af004a2480180ab9f40058d2996c000208004c7071bc080dc9050e8009208133010000dc80764d0b08010a0449fc027008018fd086734809003a094000a07b2d00038081015900272083423ee64c00ac02b614005a08030ef0029d080300800125d1f370802408002ab98611880201580d800ee080944b0002f4802a080020b0eb398800c0800515124fe080320809e81007a8c8028,
  0x66fae00050080004f080055d05920100166e72c4000e0803afd000b4880960800dd301bc2c810802309c000408051a1002d6c827e17045800180809c4d006d78800ad83d5c00186c5f640056080605f003058800606e654003022516c001005e85401b204f648004c0897c3d0000308012758a54005a08001fd026e98803248fa0c02aa0800c9d373ec0811608002335bbac480c44ba0ec008c04a1ac018a90bb200012d4862c00120807ba9001ae880fc08000c1080055701482101cace299c0190080269f00069c801a82c1380028080010f20f5688056aa3d2c002810001078f7564803001da3c00140a415c00060800acf056ca8801c3d61a0000212b9b4004e67828000340929c3700001881a4080002f27555081c208008addaa0548014087ea670000bc806008010510117c480160806e17002b388038085568d00005880060800a13027514802e,
  0x8d9ba4003424b70c000c0800119dbeff4806c03aecc00120800b2d005be0805a08c372500003c800c080015124e79c8006684a08003c080ea6d003870803608005cf08005d1003fe5003e4d984801aa0802501000dfc819810000e9040dd480e808000a305fb2c802608074b701bed8802a01e0dc001608019450c0b58804e08003550800425004e85001e080011908001990c34b103360800a3d2fd75c81b60804bf100502880265d9e6c000a0803023008bf8801405ddd0002a080152b270574804003804c00307460dc002603a1b00004bc1288001a02155c00360800283044eb8801ed93814010c08350fb00017480ec0800779126ecc807809c4cc00540802d9d0385e482a4128e4400de080068309bbe0805438f778002c08002ab006f20804608001fd155844801a02c620001e088f3f500001c8018080321d00647c80461cfa28000264fa8c00d6080134903ffa8801e0807121001344828e,
  0x833ebf000900801e9482dc008408fe00300002480420809073008958808ace2a9400200800dc7116c3c804008009430021b480240806421003534809e0800b6f0017e0821664d59c01cc081f069000d8c804e09678002e437cb98000408000c10197108060036c90005008182c900299080c0080c019002750801c569028008c0800bdd001b80800a04581c007851aa7c0014cea43c005490f6c4000a0800527247b48801e0805539015774804208000e563dc38808c08000472b7140803008005cf05dc20803408007c30384788002b15f2c007802b99c00280366240008021f340016085781d000048809e080dfd50018c480a2134468063c0800053080042507568100040806c050069a880060801ae30074dc80362cee00000808036cd00433080160807e29000624800c080031d006bc480560809b8d0005008036080026b08004090177d500060803ebf00ed088012088194f00001c804208c207d0000208042,
  0x828015000120803e35c9ec001e080005305778880520806f1f001a64808008000c7957fa481cc08001370be5b4802ab29ea8009c5459a001460804b7700066485fe080293f03b23880500824c05000068800c08001cf0442a08034080a039001c38800c0800cf11174e0801e0fcad4008c4f5d64000408029f30016148038220e44000a265ec0000e0281b40004080121d0010d480320804c0f002ae88006083456500023c8084367acc00120c8980005e0520a4005a08004d50f0e7081921b8784003c5cb7f4004e08021af02e698800808004cd1fa428807008006790337c8806ca07fd0002a08003df9f471c80140800191010d84806c0800bfba669f481682dd5ac060693842000b2afff8c00da080acd9000c88801e5003b4006622a7400016035bbc009c080dd9b0006fc8050080dd6f0038e4800a0800a1f001b18802008009fd002a58800a0803a8700963c802a,
  0x56af44004608000bf0ccf18800802d57800300801faf00095880403a7388015e0e559401560953b5100001080d604230c04460812235000e08803004b028009a083283d00069c803208062d50004c080280dec900086087fc4000604b9680082055cec00060800abd001ba880323a154c00461014180078080a7bf0010688012177bc40054080d7b100162c801a080350900716880360807ca30005cc80120849f9f0000c88160080028d2bacb8804e106cec01fe08028d900ca8083721e4d4c00129211980002b3d19c010e0594b8002a092ffc003a080040900b79080de08016f70009fc80320800a9900f3d0803a01b5c40080186064001885cd54004c08001b1034e5480e4080028104263c800e08791bf0000d0802a0809f73000a1c8036080011b0238108006b0bc34001808003972fbbd480be0802db3071e6880385903680004,
  0x36a90032a6ef2fc001631f830003c1b811800182a9d98004a1ff06400966a782800460a42ec000608050c9001cb0801e0800c730f690c80c2080188500f250806608028f700242c801c1112ac0086080070900d220804e08005fb01048c8022080092b0bc4008012080307100d44c801e081ec7f00036080aa080275300671c804c096f88300000c8018080132d0e3424809208033d30032e0801e080170f0ce96c805403cb24008808bb1f900002481b2080715f000538802e08109630058ec806608003a900d3e0842e2eb184009008001a545991480ba03a93000780e420001fe08038ff00067c80340801ec10010bc802608001198a4670800408275b10000a88012dbbc040038088a22100007c801003747c0030583404002455668c006e7730b000160803925001914801e0801b4f1208b8802008028db000c6880c408000490f4aa0805408d3c67000018801a92d9040018,
  0x2d9da800180803c85031d188036045e9c00246839840012095f9cb00002080160801e17002d84802c08051710099a4802e080180700180080ce05dee401980805a0100a0ac815605f93800120800bcf3db80c864c080146f0fa53c800c422ab4003008048f703195c806c080154100eba4804a1867d8001008015110015d88006081a4970001d4802c08013ff0021f4802e03e358003c08002dd0f2d9080300803eb9005bb08020080e84f004430801e0802a550908fc80224b621000c008018131e00f0803e080f2ff0003bc811a0800065afd3c0809008022e1007ea0805e082fad1000594803e08003b30086c8802e0800551b1231c801e0800259080035b00a051000e1ebcbc000408002390da34c80180803cf1005acc801a0b418800780bc2880006092f92300002c80b8080026b0a19ac8036080016f08a7b08012080580d0004ec80723f74e80096040e9c00b00800dab009fc480a208007b5068d2881d87adc48011c,
  0x237b801aa200134001c1314840056080325d00263080400390f00038179240000608014210371a4809602285800520805d31003f3c807854f0fc000c063cb4004404d1f40028147a7400060809eb3004968801808005938ab748801ab80654001003d8e4001e19b9480050080a9fd0002d8805e080109d499a34800208013c30063388040080002f0800551072409000608001f700be8c80840815b1d000504800601f5d8003c080002b080013d28ca410068080024b0e6650802e080f653000eac80aa08b34001cc253218021c601ef002eebaf8f401e003372c005c0db844002a08028bb0008a8802a26057c0024080cd63002abc808e08110e10006f0804e089ea40012084d687000030800270006c0028083146500092480720c6e88000e6364340024081f4ed00036480ea080762d007ba080168087ac008608138110008788060,
  0x204fd0000608002e70308cc81d8080083f0098dc8024080016126c64c804a08017d502040880061220d40046090840001a03432400ea132358000a080844700e9648018060e4c000c080045500c4448006023730001212399c00140bad641000004805e08003b306ff488032080175d27e45c8034067c4400540ba53401760f035802263d0ac401c8b957dc0284313d5c01b0081f76f00010c80405995740006989fe800121409ac00420803bad012c30800e080139106a2c4805a08059d10008e080300801b37013c40800408010fd00217880180510780042080040f3bf1fc806c0800dbd0020348044081d08f0002bc80707cc014004208019b1083640803e080049d005744800c090b07300001c806008092c50007cc800c77a0ec000a0800409073140805c08001a502675880120706fc004008001cf080037701a01d00aa0800c7707fff080360803ffd034784861e,
  0x8037df000408821008007c30075d88002080668b000c5c803008516190001e48052697980004208001372e647c803c0804223005ba480080808baf00aad48060145ff400420821d51000550811808002a5d0b60084880770b001863b441c001208968bf00004080ba08059b100fc3480100806467000474803c0801eef00443480120806d6100051080142970c8001e61dedc0004c38ea400087750240070124104009c0819f15000a2c80024d03c800580800a75023418806e080050905999c81683dcc1c00220804df900157880b0084661b00042880100832ecd0003a88008058268000a052fa4000c08009eb00320480780af38c00ae0800443004d1080240806b59003498800e08c93c0016a968c000c00801051001140811623a5b40028156c2400660815ce5001c6881dc08020330029c081bc08117df0012c8804c02055000fc196ba8002a020064007a,
  0x8b51d0000a08290830000fc80bc080809500481c8036347f78001805e05800040801567031da08030080006b08000a704c2c100020801b9d0177bc80763ca5f000022c73940006051140002208018c123d7bc800c058d64002608016ed00c938802e080010f03c9e48018082eebf0000cc808008015d72c5cf48012518458033408025b1050700801a36f8b4001003d5cc002c022c9c00180800e6b0fc374804c3a33bc004e038550002a4955dc003261e7880006034bac00460803afd00a32081c40801867011f38814208961e10000fc80620829baf000070833c11258800120271ac000608002e303e2788006080052900312480b2080004f04e6188140080035b22bea880721d3fb4006c0800ceb029f2c8016080012500d050805a7d4384001e0800067072d2080080802cff002170801c8e1bf8009008b3e79000048817a08003fb1ef38480300844815000084807e,
  0xbb010002a0800119080015d05b16d000c02e63c00120800d3f001d608016636f6c00120dde50002a0800c2f0a3434805a0487c800200802c5906a0e88012080329f01cc2480060800167037268800601db4c003608012d10123a080f608114c500083c805a08004ff109b8080120804f09003cec8042083470300014880420813c6900029c81ea0800fe9014e8080320805beb00cd84806c567a1c003402823c002408015112c15dc81a6080017b04290883c008286b7000d88814808000110800565235939006608466cd0000cc804212157800b0080052f0327e880766ee6d400746ac9dc001601fc98003e1856840006027400009a3b87040002080008908000e90a3bf9001001e348002665ea54001008115eb0036cc80d234e468001a0514dc0022103020008c01a1b8011e0cf9cc00aa080006b080011b0d2a79404678b3c402d80b30d403d608041210006908020,
  0x96b97000247ed428004408000e5606ec0807804b3b0004222493c003c08228a90007cc8016080008b08002bd0382990032080ed1100053c804e0801ae301a048813808014e7001bf8807c080137b002040804208020b901901480a80801ebb02eac4803c0359c400a4080db310006bc817e1e86d0007808003a99497408024d8fe2804c818592800b005e538001688560c00060800017080004f67f4710032a2c67c000c82d3a4000a0486c0003e08089cf00049480c44cc0ec0020030d040012c7515800223f90240014080348b00982c80060800c610153a0804c754368008c4f4510001802398000286136b001d60834cff000044804008009f50046a480029f5c000006096fb8f0000148034080d0330062dc803c097358500000c803e03c0e8016c084b5f3000240842013068001da4c9854003c0fa4f4000e08000350d2d188024,
  0x1f07dc001e0818901000bd08030089396500003080140800e6b00546880521de9ec0026022148006c0b7f2001d8080bd590012f082940802f4b0a1b98813404d6200096d0a14c00720815bdb00013080a6080033b013ac4800808001c10b6a1480520809d0002a0800cb300186c804808001fd42530480060802a650032a080200800e1d003e20808e080149f2c9acc803608006c501c428802c08007cf05cf0080a8080118101e05080460801d89177bf481d60468e801b63adeac000608000e9047800804c33565800142c0240005208005f3141c6c80740838da70001848252097478700001081cc08098b9000ee882b4080041b292eb080180801b55004d60802801e2100048694b00002c0800b8d009aa880220fddc400240801db300231c80904f0c44007208003fd056c28800c08090b9011400809658595400060824fe3000168808a080035504b8dc807e08040430004688008cdcd38004c,
  0x80010f0800841012e2d002e7c85b8000e080009d04e02c8046281610002408000b5175038801e080051521a704800e1f8490000c0801091014578803408024850057f080481ff140010a0df624003662b0c0004c08012d10289388156080169f000cb48008082071d0001f48004080cfef00131480540cd5240024062c340014085904d000124806a08001f7020f588264215490027c08710ff0001c880680830f830004a8800c1bb690003c958d68007e07b37c000a0805e21002d78825a07d444000a080009d06330080120800d81007ecc806cb3976c003e080003d080015b0a15b900460800f2504e2dc80800800af114cee48100384984009c0800a31ce9424806c08211c000208007730060b88046080a11b000384805008008590c6e44806c080389900640c806a080095902d39080500866b450000708058083febf0000c0806208bea7500001480280800035080016147fbbd023c507f04011408013930d8b5c8010,
  0x5bff003c003e0b00288034b200018082386900007080880a73a0002a86a6cc0014c2542c000a0837199000330801a084771300014c800408001751ac6348030080c8cf0066e4801408000e55c470c802202d468004e357dec00120814347000f7880e008000a708000d30740a900460809c3500bbd480500686740072094465900003880ac080017b09bfa08032061774007608005d5036bd0805a0800c95004794801802091c00120aca580008309ed800160a0f8c00a2082ad21000798800618482402000801bef001bbc80de080008308000c1029f010016080b1050008c4801e080260b041178806c0806df70060c0802608390c50000dc857c06e074006a080003d08000d3056ec9000c0804ad500ccf080380823fc5000b20807221f4f4001016dcac001808000c1033b7c8042082d7bb000b88803c080189b0127b0800c080565d0144d8803c080576100096080269b0b6c0138083c31d0001f48198,
  0x803701015c48807a08002bd034f4c827608002230800757006cf901ec163880011e7726bc00180d527c00061a4bb800d20800233008f3480fe08011ef031dc8815408009ad0036c0800e08002770a555c804075eb8c002402610c000e044140001c0b9a7800080c08a800345d255000660971f4007e08000bf08001d3240cd900140802a1d002d20802a0803bb90012d480be02cb50008c080007108001150b466900d2022e5c04c6080a24700022880442fc380001e0843627000064800a08000a30220b08026080388f00fa6c800408001f3014db4800608c181900003080500683f0017e0a7ea4000c080267b0084848078080a7c900048c801a0f40180150080377f0025b8818a10686c002a249a500030d7f2500048298b0000440805c47004568802202a1bc005608018d1001fd88004080035b50fb8080260841ac500006480360800737002128802e0805a2f011f1c803e,
  0x80044f137f60800608006490d849c806c1d1124004c12c54c003c080026b013b0c801e0801733203010800e0265c40042080007f08000ef238c7100520800d790034bc800808021f502432c802208014990ba8b880620a4e8400cc0669bc002408002e308006a3004e3500a05f643c00b408260c90000b480da01d8880024080431f007c7080cc727088002278cf9c0038023a3400280809acf00afbc802c08068870003bc80dc08036e301b83481a4063e64000c080084101317c816809fa44030c080136703e66480320800119080025f036669001208003a100b60c804c0809301010bfc815e2689c000c00be640002808002a101fd10800c0801ef700a33880328458f400240809feb00db2c809a03523801be08f1a400181314f4002a0804c210045f88006097b495000014803008033b90065bc80ca08005ad0bf1a8806c080100f002fa0801e0beb3c00540800167080045503596500060217b000fc,
  0x8039010036b88006080922f00049c80a8044cec0100081cc0300024c81b2d8552805040580000012080045d014e24800a12a548004e076314000c080026502ec5c803c080832d0022ec805a08137cf0026e8802ac1d51400b40800a210052d4807a0a63113000008804c08074dd0005a0802a036e4c000c03ee74002405a92400b6088bebf000080800a075a740006081546d002e20804a6857b4003c08006d9002c14800c50555c004c08068630021fc800832fb3c00ac0841c4100003c801e01ef000048080013901d370806e0ab05c002a0800fad01a440800a10236c009c0885f4f00012c80181616ac008c92f8340022752e38003208001cd03c3048024487d0c004c18cd740068051634011e5fc148039208019c7002ac4800a6d1e2000180800e1d01c17080200801a4d007df08034035658006c08002ef011fd083c8,
  0x80055ddde4708024196428000cbb1cd000123c920400123c2ce8001a080153d002efc801008002513a73ac800e062d9802bca21c2001500800c896677408008167c3000660804553001d9c80302f9564001e0823153001258801e080025911a8248004080089f002934809c097e0c0086100002b307cc0800a080d96f0044f4800608003a9b228a0800239c68c00405e76f4004a0800b110176a8805208005810256d480c20801591037420833413ae38006c0894f8b000060807408055fd02ff78803648e1ec01cc080085d11189481f2080128f003cf080086543400046080010d971bbc80540801d2103b724801a6e1188001e2ea3540028091e6c00740802c0f022d1480126fb740001204453400f008008831f33e4803c07583c001608008c300685880f80800db700ad988004080056505e0208036080016708001f300f7ed01080996cc00507d7c5c00de,
  0x800a1fc153708004183b88002008001a5045e48801e0a4bdc00042c8a7c001e02f808002c08000bf08000d369e4d1001e5ad33c000c021df4001e080260500a960801808002650093b08010080006b080023916afd1003e481ff4001c02e89c002608068c500cb30801e080748d0005fc8036614318003ca747100166080001d0cbf34802a08010b1006cf083aa080187700517c81ec9eb1cc020408049190025848192a0ceb8000ac80ba4001208009350da280805a080266f000abc80320ba1e800101afaa800560801279058d548004051bf4001a080357703bba080040805e7500076880360a27d40024100002b81ebd4801a08425ab000050807208000e308000f1084195002808003050ada24804e1b05a000560805903000b6c800cd551740022326c28003008000c50a7658808a08001a5223a9480144e8e64020a0800581024b3883405c67180012080804700daf4802a,
  0x85aa8b0000f88012080b38100040c8010080092305997c801808002cf009ad4803802d89c00706031140014080043f09976480700804ed1002e148002080746b004aa880061bbda4001e0841b070002308058276cc0000e0800f070744a4805203f9000446083bb8b00064c82460800097ad04f8801608014b700c2dc80380276a4002e03f990003001d670006c0802ea500160880120801855008b44803608001392f23c8803c219810006c050988002c082e57f00008080c60fdaec0046080146f0177488026024acc005405b8340042080078b003a70800a04cbe40030156ad4000e181520000c08048310045b8808808002411897c88014087a52d00005080a00800107014910833c0800a630116b8843208002b3a360a4804e0806811007788800e0800d0301fc9c804c05de94008626f2b8001e081fc09000d248022087e58014a86c544000208001c100e3808018,
  0x80d355000138803c08000533090008050029ce00010080018d022bc080540800e5d042738802c08001af1460c080280800757002550802005693000c404d6e801bc1fc17000120800fbb003024802a080026500d218800812dcd80006080994100073481a804e89401100309a401aa0ceba803c01000061040ee8801602625c00380639c4004608107cb0010b080840803c53011238804e4409c4005a08244f10006d8800e7ae97c001608cd4750000308044080bf71000238801e09b114001608032f30017a080422dd584001e08003f105d6608080048ca0004208018e5008e7c80242545cc014e306f180078080a6cf0003d8804208000130ce3c4804a01bef0002e17f304001e2cd378001e10000291f845c80300833cad0000e4801e080008903ee80807e0802ec300554482c00805a85005e6c820e099f1ab00001881d612a36c004c08010a30161ac800e,
  0x80059f05d93480fa0800e356aedb0802c18d138000a3c81cc000617773800740802717000b9080a877eba006d808010af0031108012333bfc00523c61f8003006b5380006080028d080038b0106ed002c0801541007b448048080332b000bcc800482b4a40014080024b00b23c80d60800ceb00cbb8801808f568005a080d1b100195c802608000b5014d98803a08297a300096c805004d53c011a26ffc000720ad8640036093770016008069bb0002d0804e080166d05739c80067a6448002408006c5014dc080481b8a30000608021c1009bf4807a8c2990001c08168ef0000a880fe080229d0114dc8204081551100269c807c01e6b4001e31134000b408006ad205ae8801e033f2400660c36f00044082011d000088821c08005d51365d0801e080075500bcec80125ff5f0003c080033d043cd880b29422ac001e080259f09dcf88278bdfda80058,
  0x1f9f800200807a23005578812636eaec004e08268330000b0826e0998dc003008028bd01bf24802009148b100001c81965db53802240824cf1000ac08046070df40032080099b0056b080840b35d8008251aaf4004a053bf0006cb36a98019602222400ae27a1d0002a0803afd0003e481dc2b81e4001609646800327229fc001005c31c001a080002f356d20804608019b50b23bc800e08bab6f000038807207a73400160b1d38006204657c00ee1ab3c802f00800233008468825608010bb0068c480540860b2f00009c802c080028100707c800c22471400700800c313dec84802a13c350009c080146b21bbc88050080044f561c8880ca14d09c00a20800095080017b08490100e4090654d000018808c08000c7022fa0809601f96c001e6a82a8001c15c480000e0e9be400a60800af362a7c880180800b5d0291d88032,
  0x80ba61002238803008002a100f6788096080006508000ad029fad004208001394c43588104a1d5e000641ca658019e08018d107e1a4837e08010a5001560805c08056830025e880360802fd1000d9c805a2151f8001e09ee2400724ffdd8000a3fc75c00084b544c000a08000c126e350801208001bb00aaac803e080563902189080300800af3010330801608038e1001734800e04eb7800ea625a6c03ee86b1e8001a4389ec005e1a2c680056100000d6c8c5c800a3abb28004e27212400322f2aa8000c43387000944041a80048082b375000078805001c4a8045408027730005d08054082fd97000108801a0315640036080d84d000508800a080f82700020480da08001b13f30e0800a4c0a040012088ea8001435698000161e3bc4006e178bf8001c08001b7010740801a0e1a24001e0272500028080022d1f4b808054,
  0x8000bf01abec80080c352c028808030a900067c812404d3c400260800a3d01c390808a0835bed000184811e080080f015480800e02258c004201b7a0001c080642100037880120817ae900012c8048ab564c004803e31c02de117de800fa08008db045684814608001c121d418800608008bd002e048070080015d0127ec8006080815f000510800203d25c001c080025f0197dc801a0a70c000464113b4003c08005ad002f34810804adfc00980844d9b0000dc82dc08072b300c85c80c62574980034069150001e0811ae5000ef4802a0c8ac0008001cdc0006480e038003c037b00006c080214f0082c8813a08105e9001a84807e080bb9d001a6880400803a5b003eb880080800fd9090cc8803004e818001c5b8b10003e1dd3140030080314b0032e4805403f10c00840cad9c021c165a3c0010081685300012c804e07acd0000c,
  0x8dc30001e0de12c006e0804ded025ca880a80801c990f1c488030082b2250001d88034045f60000e1d5acc001c6096e4008008014d50905748048323a8c000a0800a39024c188066081152d003a2c805408400b100015c812234d6b002464ad1ac02461bec180006081e991000bbc800a080058f069588803608003ad0388a4800236aca8006a080075500594c801208004815712308002080022303500c803a08ceeab00001880240883a470000308054082608001acf439400ee08001071ba7b8807e1aca5401880800295053a5c818004037c006a4bbdd80018081619f001128800e676dcc002e08000ef025a108012299754002a0800dcd0069a8815c8e1b20014a0800e3500a20c81b0a5eeec00060b90a0013e08005990a356c802408041b700101480140811d3100031c804e080416b002c68801203bccc00181e14540006092c98009a,
  0x800649003d44806823a184005a0801f1b007dd8801c0b3d30002a8d1e84000208c7cb10000588006080025701507c81020805a95003e388004ca7e80007e08021e9000c2480540800089175e0c800c08013810d97dc802408007bb001dc48032080654b0021e8800a0805777010d4c857208008510106a080180800d2b012d70802222edd40038080107b022ba4802e08b8199000060801e25dd6c002c080032900f74c804c4f8dec005454639c007a120fe8000c080011b172900800a080309101e1d480780804a450005c4800c096ae7300000c803c0800e27026784801a8de6180016080472f000a5c8098388dfc004c08050530010a48050be7e0401de0f709800020deb0c000406d3a4004a08049e1021ab880040ef3400074080033500ee8880ae14444c019c0800e1d1a6e7483d20815ccd002ca080420800e7d002c04806841119c001e080feb300029080100801da504d9108090,
  0x8019450281e0801608003e500e3c48002020230001c01fc380038c833f80004c8dcc0001e0884ac001208000df032fa0809e08c0a400660800337004f8882aa5c6904003e08031d5076a38805a2511a4003008000530c568c80100c708c00320801da70d89b0800a080015b07ccec803808059d1000a7c803c0801999003e14845608115190037b8813e0400cc005808078850005dc80180b6e5c000609e8e0001e080021d09b244802002a1040034062b4400360801ddb00123080848b0d58004403490000f035a5e000220802f7500507c8026083db00028080007f034bc081860803fe9000a14806e080099b0cb5e880ac080085d16ef00800c01d4d80024043da00008080125f2067b0800a27f0b400185951f4003209e3780204080524b008920809a080143b00b3ac80b008025bd00448c82fa0802329006dd8804808099c700d8e8820e,
  0x80017b1075b0801206bc7c018c084f3c024801fcc4006a0806a8d0213f081740800e2f0414d8800c8e6d1000084f92a0004602d7bc000209d13000960803275002804801208004ff50b7c0801808051e3004990800a080041900dbfc802c080014b499c5481fe0a2fe9100000881aa0802d61016b2c80e208005ad25323080020800f310027a4802a0a918ed000008801008001190800151021319006e08a77bb0000dc8016080acd90006308078080fa13000660803e0800bb700196c800408062dd013e9c801a0b6e569000008802401b260028c0873a80056080d6af00316c80180800e1d00184481184acd84007441f69c00c008002c503846480480800e7d0089ec80820800529020e80803e0802e6f02929c8010080e53f00030c80867ea318004c0804c7f000b4080121e645c000208077b30030e88040a08828008a0800305008ab481b603658803b408002f903ae90804a159194001c0802ab90049d48122,
  0x33f2c00541f180c003679c8e800540a95e0000c0808d790087b880240800d87161840800c0800f47071338808408002ab122620804008003fb08006b90067e1000280a0ac003008136b10013ac80e80805ebb000fb4805008003cb2151c4801608002cf7d832080a256547c0006080007f0357f080ae01e594005461f5b4007e09218890000308024080025f0f7a58805c08013912c30f0806c303298000a083b7bf00003c80680c2fd4003c0f0694004e0800de705828080468fa2ac0062847d3001629c65fc03000322dc015c08006650031c48048080080f00d3b480160823cf50000d8803c0817dfd000a80804208009551b0bac801e0855c0001e08000c502880c815e0800071080092f02334902800800b2305b9c8802a081437d0001bc8006045cd80042c8b26c000e02bdc800660863845000154800c087fc7b00001c801e080014b037d3880280803d97004f68802005c8e80064,
  0x75bfc006408000f1080013715c69d00da5ffdc8000408008dbcfd380802008004eb3df840801c0800139080082300c229005a081dd0500123c804808009eb00c21c80680803577000cc4800a0848a870002a0800e0946dc016e08002d74c2b18828602078400e601fcf0001008019b100807080300803865000ab0805c0800b570a1b58800c080123100f7c08502081c71b0016ec800608001a3009c90802a080529702adbc80da019f28001e0800be900835480160800373005940800c430b780032556624004008079af01023c8092080421f00286080280468f0008c08001bb08a9b8800609a04c010208018c109fea8800c08028610029908072155cbc006a08282190000788072d2f8c40024125bec01701a39e400220b13d8000cc9e4f00006080010d08001af025225006619e01801020800151022ac4805c0800ffd00103c8154080275501bdec82ba0802e1909ed40823808020b1005670806688ff2c0014,
  0x80088307fb6c80082e0a8400660801a7d0094d880960804a5d003ecc8088ce04b4017a0802c390007988090081ab55000678841008004c1004888802408092470023308016080024b079af480681d88ec001e51e978003008000a716a8d8803c328a60004e0800647d602a48136098d78011a65fd3c001212e9400008080052f02e87080100f0ed000ec0805fe300f3988078080269b015ba8800a08f5bcf00003c8080078b0c008418649c010e64e830000408009070068e88014075ca00012515adc005a0801511015548802a08086e90029ec801808011ab00376c8004080abf500590480141b6fc4001e43110800ac080606b000840800e0800d4f0088b4803608085a300441880640801655031b30816a3e593c03ca080333500436880ba08000b31dfa9c802c63bb6400220302b800140923ebd000010802a08018d90013c4802a08ab68001008001df1a1b588002,
  0x27d0080018903168000e08006fb04b41c8042155df8000608004250731cc80781b68a40054080a28900122c80720809ba100094080280808119007890804a080e9b9005a74801c080003d080007f09494500020800a93014a20800a01dc34004852dcf40026019f900010a420b000200801727003d90801208002cf007394803602a5c0004808008e1005e9080422c08e400701522ec004208006d310a538802411748001b2080011b08001f70479a504d81871ac030e139570001e08002330e923c80180a9f1c00120801499001340809c0a1a7d1000008803405f460002a646ddc001208027b90d2ca880181a278800120800b8d0118bc800c06347400067ce9300020033730000601e4640060080f08f0001348054082a211000a9c8108080035900614c800c08125d100014c80221d01900150581fd00026080c90500775c804808009fd1c2c148028,
  0x1fc34001e0801ce10008c08022195e7c009056af0c002a08002c502929880200800b1b00a7c880060d9a5c000608000a708002a5017511002e08032770210fc802c03fd340022080038f08003fd00c67900b0080013d08004090339e900220807b5f0007d48032054910000a0801b6b0075cc812807a65402341ccad4059a08d85000c608001c10385cc8022080008b636f60800679c4940012237c30000208007db278e5480be08001cd08001cf00de31000208039ef0239bc8088084795d00048c80320ca6d800360804e85000fbc801203f95800520800d550013d4802407b75c001e08010c12f1600803e0804c2100076c8066104d08000a038ea400080841f5700008c80040983895000024802c0801a2d01e03480407b16d400420800f5300f7b0807207433400120f16f800900811333000288806c8e197000aa0c226c04ae0800de51c908080120800b1b03b5148090080010f0800133017bd503d2,
  0x7e258001e080230b00251480129768a8002608070f900aa1480520804681011b38803822d7680010840978019a042e9c041a1c220001bc08001e7032228815689083c000a42295800125e5924001808811270000cc806c080055d01197c80020847da90000388028080025706dea88044028dc000a008000c1019c80807206aac400aa080539500227880406f5d7801800365b800080a11f8000a080006d1139c4804a08007e1003a3080300800e27001df0805a0f01ac0052080545502fbc881760802911004684815a05a588046808018e506ade8802408024fb002fa0800e0800b6510fdd480240805e69014f0c803c03452c0016224ef8005c080016f133a20801e080acf90001fc80307c426400462794080008074df8002a080f60b0001f4801604aef80014039a0000300bb3a0002804fa10002ca30a68007e,
  0x1a6d0003c01beb80018ad18e8004a0800617002c5c80c0080419300661c80b2c2f250001e25c82400ba01d8e00056080090513f0c481cc080421f002db481ce0801aab00f90080d406ef48006008009430908f8800a626484003e078ff800340800e3b0094e0801a0219940090080b6d7007144800a08003fb08004a900439900620800199037b4c80120813e0d0014f0800a080015b08001cd031bb5002c4231e4014e080934300130882c005ae480024080139300e180801e080097100bf14804c08010390041c4800608008050cada0808608003b307c3dc8004043c2c002c0801147002e64805a51ff8000300802fdd018ce0805e03c75c004e081e4db000c78801208012d102a864801e081736b0028c880320800a930d7fb483360800347b46358817208000a74225ec802608008bd4524c8810e03cba4012a01e948001a080729b01540480400800c610604a480320817a8f002aa0802a0806a4b01048c8022,
  0x340134036e081e36d00018880a025e8e8000c0ea240003e47987c003a08003970a659080cc08000e9080028d018349003c416dc0001e080146b002424801a3a88b00030021c700004081767d000108805c89ef10001c08002e300b328806e08216410003ec800c7ae744003c080010fd7acd4800413e1d4000655f6c8005a89ec2c00ba02247000c879054000220808af50001d48044647bcc000a0835d9d0004e08150080008b08005e7028ec1001402de0800ac0800ab5041dc0805c0800e0901cf18810034e3a8002c08063b30045d08318081cc1300038083004dca80007e081da0d000d6c8040081a0990002c48012126ba0003c60a158003e0802e79001a3c804c0892d3500009c80140800cbb072b7480240828f8100028c80b808000e908001070999fd00540803191007dac800c077ba4008c04a8c4014e080fa6d000300815e103a14005e5e6998006c,
  0x809f5300ed608078255150000ed3d78c001e141d28000a03879c002c080022301847c802e0801bef0051f0807a0846ceb000064805208179e1001a28806c08003d12ede2080260805da90029b480042f064c0062080102b0953f8807619812c002008018a7001cac807c17bc8c01be847498021c123a900138128200038a080ada1003c5c8028084114001e0617a0002ad7d5340044080151f0050fc8016044598004408022bd007b50801e032dbc00044062240008068984001608001eb2370908114084b0010000a88042080031d012024804a0800989a55cf0805e08c2ec0006094f95f000018800e080aa5700022c801c0800e8701b06c80660800a7bae2e98802a162b3400541d8fd4014c91d9bc015c0801cf9016acc808e0800dfd013ec08054080062f003be880260800cfb01b8d48028082c97d00015c80840823a470002dc8056a9a8a801ea,
  0x2dc2b4000c01efa40018080069d003c4480ba088a9a700006880240800a7b0073008012080206306e62480106018fc0096036b70002c3d2aa800b8081ab4300154880620802581002bac801c0abf24004209541800060803607000c6c8084047dfc05a20388900132080191b00c184801608004810257a0800c0802cad000918802468d300001808426610005108032080189b000bec800a095659b000018800808032b700236880a802c12800e80801cb70029e8800c0642f000061da36c002a7883d0004e029ff4003208005e707a210808a20888c002e5e194000120a17e4001e0800d7903a6208012083212f0006cc80e408008330c80c4814601b0b8003a08006d900395480120801d7501ac70808c06894800540803bb7005db0824006bd5001cc0556680200543e98017223232c0066231ac800500800e2f05fa888064,
  0x83c58f000360806020952002a8080a759008cb080d60804a030180e480c6080002506a428802ac5aad40002061780004208034f1054efc800a58b3a800480378d800c6086a24001802ddec00e601cc9000600800c119b3c508018080754d00f2e080100808a5b0030c08020080771d002980801e0805e0d0086fc80c6080386501c4f88262080823f00819c800c08d3ef1000084818e08168ad00064081ea0800ce500288c80360800f7f002e80816e020d3c022e08003fb05e33880240b7f000024080018508002a501bdc9004404be30002e0835fa50002dc80500803b810047e4801e0800359064688801806fcb800600823a0d0002388004080290300060080020672dc0048098d74004622eba0001ad7bb340024081052300083c803a080002f07cc508114080349d06df98844608005ad00dedc800c01dd0400420812659000320805e0800b9300adc480e09cf6dc0016040d58007a,
  0x8047390006c0805c01a438003a22b72c02e4081a82b0006ac82f4053104000c03738400401a748c00180808e7f003474801a08014b7004be880360870c13000044802a7138d8004008029e902b4e88018080368b0006a8802a08000c14a112c800c1f62cc003c024a4400080808df700420480700800a2100762c8066080072760ade88038087449d0000288012080065b96a59483de07ddf800601eb378001c080178d0992708026080611b00058c800a0800a393750f0800c9c0a080030081dcb10005288048080033d083e08803c0802a73015870807e1e678c001e0800e951a3aa8805c0312400052a3461c00080822cc10004248094080264b00b9ac8048080011908004c102259d003c0804e37001a0480fe0806bbd00026081e005ff2000780801a2100a6d081a2049bcc00b08a9bbc004885861c005a0807fcd001f188022188e740042080328d004380816a080090500a0248046,
  0x1e45dc00360861d7100006880400a7ec8002408075b9003690803601c92c0032082a3350004c0801e0806e170167bc807011c42400140d4d5c004616bc900038a97900000c0fbe180034080003d080004926ad810162060174000608000d3013770800e0800b1b1b63d480461fa4d8000e6dd93c003c0805aa90023fc81f0055344001a08060e9001de080360802a890005ec801026dda400ce0803f3d00471881683a54a8013e02425403240426f4005a095dbc5000010809424c408000c0814a970008108012b41dc400365fcfa00012080163914ccac801205f6b80084041fd00008080187d0017c0802ab90c54006c1741fc00723398b00010080a55b00195080120871f5900018c80ae0a91d0011a5037fc004e02cac000ec08022870b9e7880a00800f6700832881e60832d590000cc8014080187f00f77c803a,
  0x800709007f38802a3b781c00625c7b20006a0880063000024800210646800220867a8100006c801e084072f0000a8806ebcd5ec013c080d8cd000fb482e41a86dc00281c526400320819c2d0000c8801208914c002a0800095080040f053201000a0800c830029f4826402a5dc02fa0862f7d000030804a0843b0d00020c800c529144000a080032b005190806c047b38006ed6efc40024095f44001e0801d1b0031a880066b851400ac09534c0038080860f0021c4801602acd8000808007c308008410026c9002a08000e9043bac802ac36f80001008000530800611041761006608025130014dc80260811213000268803c0801db70559f0801e04d8cc002a1b0440003c0800053107ae880f45c2aa001580a9670014208221bd000924805a0800b111d72e885e42f01100070081052f0008708008080031d106b40800a0800dd5107f1c801a0805d7900d70880424115540018,
  0x820509000870800c0800f4f0020288020019ec8001009fee8012c0809af7000b40803c08000b53a2e8880320800d8d01b5e480400807bb30046a4801429a9f4004608520f90000308072092352d00002485c0081ef1300008c80ae08018a7004ed0801801dfc0001807b5f0000c094ad8000a05cfdc006e338228000a08046c7001c8c803c080017500ab0c80f00297b4000608003551277d0802010cff0004603756c001208002bd08004cd0100e1003c0c5aa800960800821349734800e08021fb00d960803c29ff7801e408000670b7d20800e080357103922c8046080095900e5c8803e06477400880800e59010be4808413ce6c00380801e170015dc83240f96bc026408018b91395a4803605b0d80004080d8ad00027080ba06150c00500c6b2d7000004800a08013df0011e8800606654c001a08211a90000c88016302ebc001e9b53e0007808001b1080028700ebb1003c,
  0x80015d9f7c2080180802c5900063080240800095018858804808433c1000048801203cdd4000817e2f4005e0285480042ba6c840182080155f2392608240080002f08000f1122321000cadfb480208c2aa0801aac18d5c01a6080015ba6c958801608010e72d7adc80124bb478006e080c18d0026848004080006708f1848060080028d006b1c804802e8fc00120800dff222630809e1d2114004246cc7000100827cb50000f08014044228003a0803a6302f34c80200259f400720800af382e07080360800493021c2c804008071c90002dc8134080220900355c81de72384001bed1ec04017a05461000f6080bb9700041c815004afb4019ec5dba80004080021d08005b3011e810014519aa8000a204444008cc737e4004e0b90500022102b7c003608000ef0bc0a080240d4a7800600812e05002f588054091add50000308146995174000a,
  0x1e238c01a2a9e438006601bc9c00ea0941c7d000018812008d1bf1000018809608006857bf93c84d0080045d0046fc80180dff1c004208002a10800305015869001211c104001c080b04100038480140474dc00289a0bb4005a0773d00054020658008c08102ad0001d082260805e9f00702c800608017b3001608809008003b300e3e88032080051b017194801e0a00197000008802e08461a500012c805a081dae300007880020800d13001a5c8058080018d0209f48036334788003808006cd23f398801c27e100001a08005116364048042042068033c093c5003e4729fc800460812ccb00024c801a6d9a480058889db800540687f0001208002cf4e0264806c0dafdc0042080332f014f7080066bc0c4001e08015bb0156a88050c0d52800480d24a8001e0c5744001c083196d00021c803208100f1001ea0805823223000429e52fc0006,
  0x80e0450021c8805e0806485000f6c80420a69f80014080d5370010d0800c08001fd08008270088b9000408013bb19c7d080180800097b0bc8080060228b4005a0f84c000600800c9d04bf008014080048b072da88028047298002a92772c009808029ed00458c801c0800935d70cc4802082958c001c33855c0024d066bc003208003b3023e7880060805b7901033c801008007c35c781c80de1008c0014a02f6dc00420800f294941a88018136ea8001e3f9edc002406e01c01a405f93401fe08003f1019b3080b602d58c01ea08020e3016710800247f0e40048d7a2a4001ccf210c00382da0ac007008118130005dc80020800e6b08e870810c080033b005d4880b661cae4007e08003d1a6b370805a2d574c00b80800cc702447480b60801369000c4080720807ea7004c6c801e08004d50351e0805208015b500ae248020080071f03b92c800a080d8e90001988026,
  0x8023f9006ed8802e67407c000608283790002d080180802b8d0009c080320717d4001c09cf3c000808c6bdb00008c800c024bd4005a409aa800164453ec003208110690043d880b4080159700269080060dfa84001c0800d032d96cc80aa08010f1010df8800608224a1000784808a08f6a801f6082c8ab000ad4800e083c50000c08024af088f188036138b1400b8080018500ba2482e40802eeb0007ac82b69a89a8009c2711d0003808011c50013c080461c3c8c0018080062f002a3c8104651e6c002e08000a701eae0801e0801ec100423c808c04f34c00040edaec000c243894002c07ae94004c56f4b4002c0801b25000b0c801e02c4c800a6080062b06606c819abeea880094128e80000608010c0008028c240012080148d008d408162105b5c0114b0500401ec0800dc701633481c8080163d01eaac805a,
  0x2c03c001e080048b006a60807c08548ed0001c8800e04d554000a08044bd03f16880060800e75042ccc800e4367b00006080496900601c800ab7cdb000b6142184005e0838f6f0002288042041dfc02d808028bd0024948342080022d00bbf081d439f8c8002a080d56500049480d21326b0005a08003133432a4804e0eb0a000280d2a5000120815b57000c248020735244001e365dd0009608014b1005a6480160cf3d8003c037f200048025590003c080006d030258800608001cf08006170113650054080028705d8ac805401dd9c00480800137080035b0111fd0048080223100071480320801e1300083880760801c7300ee5c809009cbc40116086c4c700004082860800d8d24144c83360800971cad8988216050c6400620800e9b044168806001a9f8001e0811bdf0000f4804c0700ec001e080090500f738804aae0a1c00d612c2e80014080138b0063a08024,
  0x800259c03e9c804e0568a8029862b4b8003e3116d400461d769000240800bb7004218805a08004a9462d8c8068084682300005c805e0803b530059288032080217d06ccec8034542acc0014080024b1dd224806402a4a4002a0807703003a08823a02841c034a0817bcf000250804e02b114004c10c7040002033068003016a7e800407a935801dc08000590cbbc080520800191080060d0095c5000e0b48000046080100f003ccc80b01439e40018080374500290c806024a7fc008e08bcee700004880263ae56c005e0802b69006f00803c0804897022b48801e08000fb08007cf011cdd0018080307d00059480200803c2901039c801ccd1d3c0024604a94004408003b33045ec85200fcb9400bc070ff400520821491000588801e03693c018c03762c01b00803bad00212480300fbc340032080010fb63f00803608061910008cc8012d0b8f0002a,
  0x8aa46100002c80460800a93076f3880262022bc006a01c87800b6080a70f0043e48012322d38004c08001f776f56080ec0201e8009408010250a1be080a208199d5000474815837ada400604b431c039a273f78017408004c7089250804485b6f8002423ffc00010511fe0007e0caa94004a131c50001e080016f01208c801808159130009f48004080cbb90037d4801a0a7f7800642beea0008c035c18014e0805fc500036c825423635400ba0800d0f001f1080040619c8001e6e29d400240800eef1f4f1c80189440040002b7f07001de0806e030115ec806807620400780806751012c0480120801d3f0025d0803408003f507e9d88050081d82700123880be080062fb7ab3c809208838d9000128824608098830039bc81260a0e1570000108010080021d0118508012084384005408013870053dc801208192b5000d2080360801a5100726c8038,
  0x5ecb8004e08142750028848010051e34003014327400243a6cec00020802b2700bb30805808067df0008a0800c091398007a2b6bac00c008048cd00a804821a06372000c00251a000900858000060080008304884080ba5a3ffc00962e176001f808001850800377026cd1040214dbc40050613474002a08009c716526880120801c5500490c802805d714000e01f2b8001e08f92c0060cbea6c006608162b30001a0801202cccc0090241cb4002e0a17c000446aeb08000a04067400200855bf700006480120801349001fc0806604b3d400180ef79400122d2aa0004e0982d610000148018097c7f500001c809c08000bf2f9194807008eba0b000024803256639800060805cd100695c8066080215f002f80805a0810b950009ec801e2f0e90002208034bb00978c801a0804679023848802a08067310004648048,
  0x800aed57dec080060800f070f936c80ea0800355cc0ae080262ab56c00e40813b7900143c810c0aaea400661e0348004a080012505599481f208012cd013f7081365e1d9c026c214a5c002e08742210001508014032698006a08000530e32a4800e486448002e167874029a080544101786880806d31d800060b8bc0f0000048018085e03700005c8024080138b0014bc802e08004e10044e88054080010d4486e0802c08000bf336c58803408001b775012080720800167019fbc807e080004f120c0080300800097125fa0800c081f35d00025880300a3e48008601db94005a1cea78021c041bd002a00827b002ee739cac006008007db01627480040808be100900c800608046130003c0802a01ce8400660317a000380805921001630803c62b718002a080020912fd648012b83940000c082d9f700008880b4080769f000c4080a60aabaf500000c8006bcf1780038,
  0x8005e77936ac8010080032b025224801e08000e50800209046b91004e0800ed100a2fc800e3e8138004801f138003c0412f0001c19a838001408023e30a56b0801c1061e800320800c07075d3c80306d7fb4001808008bd0044ec802408000e508001010f0275001e081216d000160801e0c166400426d8ca000a808009f52e7d5080120809c670001f480b47b7dd4002a0335f00052080510b02a4ec80444aafa4003c031c1c00c03ac874017a08ca6803e408014b1004210837e084e6c5000034803a12b6a0000ca26078004ed918a400120819f970010c88006080055701efe4801e139140003806ea50007208079d90002b48024080068500759480b80808b09012e7c8090220284003608cf8470000488026082d93700008c8018174a840088082d65b00092480120535680020061af800043a38900038080016f1084c0800a08045410029048036,
  0x801fa5000808811e0802b6d0081fc804eb3acc000602c0e80001a1e4b74001e080026b0446908036731ccc009008137400482cad64003c08001b7008a4c812a0804969004a28818c4860f001320805123033bf48018dac27400680b32fc00160802f29001380806092e8c00020080071f05f9808132080463300118c82bc08000e508001cf08ed1d015e01fb98002a0800fb30414ec8004348b64001a082204b00011880540c7a3000280c7c2000ba080337f0143ac8020216554002e08000b503b37080180760e0004e3b7dec00140809017005794805a080122900fe38801ebb6e4400180800ae5001c3c800608005d5006e5080ee05cb2c02160808861000978830063eb38000e0808fef0030f4808211d918004411a98000240800259013c7881540bc1f0023a08195a300009c806e08046d5001c408010080092505b020804a0801c0902773c8060,
  0x8017d506bee0803289f954016c04be94000808003591e00ec805a037a60010e08fb78f00001c800a080a05b009cf08006080854b001e0c8050080e9ef0007dc8142080017b05c580825a01f3e4000c084047d000074802e08002399e4828815e13edcc0034080024b00a0a4801208000295e91108014080803f0015b880360800683282004802808004bd0545dc813e0847def0002708084048d3801863b5a94006009fa740068080b7cb002f3c803c828fbc001e425d2800c608031b1008324800a2c32c8007e08039fb00042c803245e3a800a208009a300305c805a044b60007601fa3400d408010e7007e2c819e318ef002980806fe9000de08020067ca0004e0ccbdbd000004801608002cf06001880de0681fc008a324858008c080166d0122f080e408004fd04c55880160813c75000294805408007b501473c8044680c740082080009537abc881d408005b33526e08044,
  0x4ed4800120d71f4005e08027530008288074435df0002808000bf092d60802c4c253800401db2d800cc0dc0b002460407ac0006028fc80026080529700112c800cbf827c0030080380b025564808e057a0800540803acd04a8b08038080010701cca0801611370c001a02ec4000ba0801529056e34803601dea000700800115113a0080183e4210001205c8d40014080008b01dc9c8006025f28000c08009ef059ba08082028b5400fe08179fb00146080c408b98a5000078823001b6e800040d4cd0055a143e5400a8080883d000b74800a08078850011b8801412f170001c54a30800500808d0d0001b8808208107a100272480300800a6362b314801a087c4000100b32e0006e083fbed0000dc80040802eb10079bc80440805c3900b00c801e18a028002e0fec640042414f48005a046df40042,
  0x8000e305ebb4802a0800b11073bc080062ac24c003e6f9668002a08047b10023d480520814e8700054080ae08004bd23ac3c800e0a18881000008804e0800ae700166c80f40800aab954b3480a8b789940222080096b0803d084802d22b000960800371006cfc800c08195850000e4802408002ab080037300defd0014080018d20683c800608006b9004bd0802408005990037288030083857b0000b88016085f06b00021c80981bfb3c001e080444b000df08042346b1c0006080008b08000c71273a100240800277028f2880040dfd10001a08446230000648036089819500007080540856c3300003882020800d815ea73c8042080050905c100801413a4280084108650003a08008cb0fbb7481620843097000048879a08000ef080021d01c155009c08f1ecb00005c80245f8f3400041aa084002608066eb01a830806c357758000401b8d00030021db00008080e005002e40800a3fe90400029ff148001c094c50005c,
  0x80010d042c9c8036080013d080055d023c11000e0861f55000044801001f56c009039c9cc0012028b900008255e60007c055e780020021b18009c080030508ae30800a25d154005a0800209010c9880300800b2d28b8b8800e4e3a2400300800d7900463c801c03459c000c08050b70003fc800c08007ed53d06c80420d5060004a0800757048e0c80fa0800617002628801e470eec000c080df5b00089480080411d4010608007c94a33e88086080160717756c86b4080067f04482481320807a5f000410801603f57c001408003f51ac2f4803c0802b55008e9c802e0801f0100e9b8803e0923740004893e8c00b016777c00040814f470000cc801808000bf08f694802a8e5648002a080003d080004f0afbb500a80800ffd06abe4803c026afc000221a20800340800a7f001bf0804e080103d007e9c80200807219013f7c8076079218001208003b9005514806c08ade6f000024800c,
  0xa71198007e080151100495c815c03759c00840800d8554dc74805a233a4800125c47bc002c1010ec001e08252530009e0802408001c103cb08801e4bfed4002a1f362800ea0ba43e900000482200237cc0032084e28d00025083c0080025f080042501235101aa08012af0041a4800a080013d080022d010879003c0800151080015d06d171007e0800a61d0b02480321bb89000482a71c000700802e190007e0803808002950059b080ea080fe4b0001fc800a0800f2522510880180800047161a7880c80acbdb700000880220802e93001adc8012080009708001cf059a61001e023c1c001e8e7358000c08009c7355d70801408003ad0299f880d808003fd00e878819e08023d501186c803406c414004203d7700048109bc0000c0840243000468806c0b9b5002d80800a750ab22082d008002e706f40080220800d4f1e5a2480186bf214000c08000676d2e64800e0804bad009e788088080290302e2488002086a3a30001ac8034,
  0x80443f032f78801e080207d10f4148058080c1450009b480b6080015b0800175052ee1009408004a300400883242bc6b002a601b7ec0018184d64008069e134001201d470000a0801fb502bc8c80801256d400ea0261c80006148b8c002a081567f0022d88034272e20003856aaf0001e107d7400160800e59184db880120db7ec001e080220f0213488074081f2a100008080e4080065b005c78801204694c01da02ac20004e02223400460802ee701a1d8803e0801633003344806009d8dc00228c98980060080327b02ef68803c080021d010e00806c08003cb104fb8814c457db00250328170002004d570004c081177d00412880cc08000c703ee8081be080772100d8f4803a1e7770005414d918002a080e1590054b480260b195800280800aa935f1a8809298776c00280803b0300324c8002080010d011080805a08112210027748022,
  0x8024d711d7308076080078b01dd8481745e223402460800c7702b650801a7d1dfc011ac847b8007c6da85000fe39ea8c00040e38d400080249dc008e08000c704b4e08030194c4000440832f3900030880f40800cc7008310805c082e48f00045880060805a2900503c801208005095d3ea8800c080071f63d5d0803a3527ac00200801b9d00193c8022080571f0004c88032080cc2b00011c800608021dd00084880040239a0006808062fb025430801608003e502f79c8044080067f00f274813809f4f33000014806c080018d0184c480c41b02dc03b00800517077b1c805e23f9d0005a0801faf0ae7448042080011b01e228802c08001df0695208088080280d001650803e4ec62c02a019caec0028080033b013eb4803004d2ec00080804efb00a1d480180a79fc0010081022300222c805c08009eb01a824801c09bb14004a080657d002680808e0227dc001a09f470003c,
  0x81b385000500805e03e07c001808028130125648002066ad0001e0e3594000c0544b4002803153c0048080074f4bf1bc80540800be9006954801e0808cb1003c488020080428900039880400801cc9065448817008010c1046cb881d408018c703ee9080040805c1d00dd288128080109d53a36880640800a210c981080da7a7dfc00fc4c723c003a0801b2506a8f08048080042d00f1e0800e9874c400040802d710019bc804a0b0b3b900000880640805437000ba0800c080180706bc28804a080a5a30014e480220800ec300fcf0803e2db33c00c40800b5701476c819411044401f002db04010808005653151ec80ae4f77a8001803a518004e045114001415960400120428200084030908003602b16c0030080b417000f948042080016f016138800c080606b00c350807008003139c2e5080560d265c0132081e7eb0000808046080006702492481ca41c0e000a8,
  0x80431f004aec80542754f4001840f27400c47e957c00061e6180006203ee0c00340800a8100288c802c07396c002e5c0ee0047c5684780034025bc000a80800089080042701e6f10074080010d01b128801e08032c9023d8c801c0a0fbc00da0808cad00d660801c5e4ec800420ff684002408012cd00fd5c8054051c54007e0801273001158800e064b4c00be16cf20003c07ba0800080283280016080b5010005ac801e08021a100b73080140800a6f0d2c2880240800053060f4080a2081292f0023fc8066c8db90031c083121100007880c83b963800400e8ed80018080ad3f0077b88038080042d037b98802e0ab57c001408003d756758480ca05da50006e094d35500003481720977d0009815a64001a208001fd8b830c8002023968002e080010d1dc43c8050133db400840809d5500603480a810d45c00d2,
  0x8002ab006f90802a08000ad0cdf5c801e05ebc000380a64b000180cfb6000100800869114f008060080022d008940801e06e25c001a046190001c08043bd0006a8820a0800883003da482f0033b9c00fa080975b0012308096394f14004208031ed00420080a4080222b003dd8803a17b164008a034650000e080109104378c80a204db100006084d1a30001f4803008064ab000ca4800a08004c10704d080ec08051470005d880404090680006087ae3f00017480140836c5f00004c805a09bdd0003008260c90007f0804e0800061028424817408a7aa900003480c6080092382406080b2041cac000c08008059dc9d480301367f4005a875d9000140802345011b28814e0801e4f03ec1c801e0800dd300d410804e08020510033cc801e0801d350009d8802c58c3a000cc080254f00063882aa103fec0014080359b033b44803608006a10eaca0803c0801de100161880043e98e0007a,
  0x800b03001c0c80221733a0000e08006850079e4801008008270122f4801e080003b08000490414190014080050303260080220800fbb0118bc80fe0311c0002a08005cf007b448076147480002a8432ac008a223cf8004808027d10a8708856407bb4002e8b3fd90004808000351559a0800e08028310e1994800a0805cc90003f0805645ef5c0028774c3c005a080026502058080080807c7300aa30800c1e50780036081005d004a2c802408035e700251c806c04ed34000a036c78000208007f7c185a4805209284d300003080a87f6d40000e08011ab002ec4804213c9a0000c08001bb0108f8800c035290001c08003ad006348806e08010b106d264811408004eb03249483f4080001f12dfa4801806bde400382f411c004e0801a35067a5082a008005ad0b743080de0bc95c00a808005937b29248018081f5e300043480a809dc6c0016080085f00c8588012505b3c0012,
  0xb4030006c09142800146cb4d0000608060f5004954805411e51c001e05afe000240b72a57000008816203b32403ae0711b8029e0289a4008ab56188005a0800d13004c5c802a01d1600074080091d1e9538804e0830ae70005cc8042080098f86a5c8807208092d70120bc800c545434007020f0040042db81d8003c0d0f8000200800337231a40803a08009c711e6d4801e103a70001a0861e07000254809c09d3dc003624bb28001e10c4140010080047f006edc8032393898002203f4a4004e080150b000f18802a0800cb301fa4c801a08016250057d0841e01d904004e08035d5005a48813e08001c966d26c82e408002dd02e75c8102080181300653080a00805f33010a10803c14446800180800337012768801e081f0c000c04764c00860e6f08006608000df080015b01e85d001c94188c001a04a6b00006,
  0xa2a8190000088082081773500078c80020802e2d0307008040080001d1309808042081cc9d001824801208017d5099978802a9fd92c008c1bb2dc001608002090234c08008080774100aeb08004080319f004158800808007cf046e6880580644880096080e8db0069b4808c0800d2b28355c802208008dd0029a08012233a24007e08003f5003cc0803608010a30342e48008080303b0058348082a880400002080149f0602e4800a080254300367880380d50c800d2081fb5f00032c800605a4a8001c2b6050009808d760009c148228000a088f69500012c802a08000ef080017b293d01001e0800185013c748756080557901d718810e09cedc00d4057fdc001208075e50052d08028080001d1cc32080500f7e40001c08063c500f198803208014cb00cfd4800c080098940b064804608001f31a7c00801808021dd008a30806e0a1fb400a00807bef00444c802608195070022b880101c3de8008c86aef00010,
  0x1a8338003815632800120800c7756fca48010080119b0554f4814402157c001a0f79e8000408000f1be8c908006080504700a0a4801e080017f0129488006835b6c00360d383000aa0967dc004e0800bdd09e1a080ca081a95d00042c808a10b588003203461c00160800e8709e0b88074080195109ec0080300802665002d20803c78f878000a121a04000e199c880024d3b310016005631002e8080dd170031e082e2098722b00000c827208009f5002608800448cb70003808003290895008018052ab00058080011bb7516080020807f1300b0bc80127af468005204758c0006087af8003297f66400823831600002080009725b304808a08221db001088806a08087f70028bc803c0203f400260800f5b00283080280825e530006608014786b48001206d4d4005418f56c0030080051500433487aaa38b380018,
  0x8006c501dda880020801cf30013ac80de2ee008004e08003fd00fcac8066090f23d000020801204cd84001208000591dc108800408018e50d62f0800610feb4006201ac80002233bb14006e080078b00dfa08016080160927963c802603237800ba01b5fc010808202370010dc83280800977003da48098080007135faec8066080e98f00050881fc0803edb000ba0803008e4400062086010f000034807e0844f0f00020080f408001af080031d026119006608019db1a35ec802a64cd580020080028d00b25880b20801c990062dc805a081b1ff001320803e0917cc0036080097106b6788010083e4010003788014080665b000290802e175c14008c7c6dd400040e1dec008603b888006a08018770022a48014b4dccc007c0847d40032045df002ac092d6806f40801aad037ef08038c64d60001608e22400020800259086030800a080178d02391c800623e8900024,
  0x1b51c0020082156f000df480160800aab1671d88014080091d04d3b0805e01a04c001405578c005401c934002a08000d308001c1052cd1005808253c700042081a441599800483850980014093805f000020800a0800d8b048444806e08035a10008b080a80829c9b00056080340d5fa8033008075f5000d9882701aa918000608041bf02a42c808010181c00360800a6313e8c0805a03a7e4001c08013070ae3e480801b16f4000c098e099000014806608002d700571080348f2bd80008046858001e0800eb9249e848006080001f08005a7116d71001e01d5fc00060e97b8002e0b53ec00fe043e70001e0800751050074800608190bb0004d880760430d401b00a4a9c000802e1b4001e08001cd008e7080c4037e18008c0803761001370802e037a640012080327700165084621fdc0401700800a8508822c803c163f84000408007270534848012,
  0x80043f01065c808c081a2a3001a84804e0f8c8001f60a2f84005408136fd000174800603e9a000e408017232671f884b8080b8af0002a880ee0800511004d4c800608040610126c08038098530003608006832fb7fc80760801c4f0028988008080017548fa58804606e6f400200ac664002808000e9023ebc807e35ad500048080060d044340803e080314b0059b4801e2f3408001c080089b002850800c08000590dc0988026080010d0594348082080085d003b888020080051b2694588066215fec00244001b4002808a216300003c800208523df0000408012081fd8f00024480720545f8009c080001335110081a80800761065fd082fc0801a03224fd8828cbf6b20000201cd3c001e08406bd0001a080100800313a758c08054088555900004880960dc074002a92b098001205f84400380800f0d0b05dc800a08001370178b08092151a3c00180806d2b000c64809c0800565009ea48010,
  0x803fcd00c2e88014080009d08000fb1bb6c1000a0801fe702bfa4800802fb6c0048616eac001203b488003402e200004e3e2974001a1ca4b0001007ec900030080277f005d9080240800a8b07402880386f7b28007808006bb0132e88022d1ae1c00060fb688001202f91c003c08009a3006e34800c0802fcf000c548006080042d00985880680846a7500006880e208014bd00d94480c2085f9c3000220801e02fdd400400800a9700d08c80f008000615198c4808c11cc3c0006034ca000c49a04e8002a44144401380810edd001bfc81820805bf1000eb0811209bce3300000c80ba0815d6900070880260802a0100217c82f808000a322d9dc806e082c9710009a0802a03839c003408080e10002dc80308a6eac002c0b8bc9f000004804e0800f4d04e970805a022544001c08000a725f92c80325a71c000fa01be04000e0800e2f09455080100800cb900519080ae,
  0x806f850038c4801808020fb027cfc80723d069800bc08001df0237d0816808000bf0de940801808002cf009e90804e1cf4ec006a057d20001e0217d4000608003fb003fd8800687164400780800fd158839c8032080871d007b988046120714000e08001d30980f08060080052700901080285b02c0009008018130dcfe08012180e6400c0080011903aeb4809e08007610038c0822c08000b35c41c884e879a7c8005e04a064010e080003b08000f105a54100180f3210000808008dd0b8d808034080366100fc48803e07126c000a0801aff008a18803c08067ab00033080080800f671e7f00803480fe98000e080020b375fd48042c1fa18004608043af0007748026097526b000020812c0800c9d58a3f88070085a805000048801408002d733ae408040080017b08001cd010ec10018080038f06efd080c8054080000c084c567000218809c053b1003fc080be2100575882ee0800cbb03730c824617a0100034,
  0x877def000078803c0816121000e108050080397d000cd0802808009590dfb60808c031808000a3bbc44002c0800b6f03fd0c80b80800233027e7c823c77e714028eb468f800240816c7b000550803c080070916848880402645b80030056688001e62b7940012201318001e08008e10051548048080748900081c800c0802d3b006d5c806008000e906b79c800e0d925800fa08008bf26ac84801a08008c3110710800408822f500004880600805e1b000348801e08000538fdb948018051a74001a0800c73002558805801b9a80056080426104a80c80ea0800bdd060e08809c0801ab90358a0813e021ea401540e08a400c0080035f00615c8068080088300770c802824ec4c001ac601780022080e2c1003a748014a938f4004208253f3000158805a5f6d7c060c08726bb00004c806c08148a300224c800a08004b1d48500803e9dd51c000a080001d08002512f0cd1000c0945291000018801e,
  0x91539c00140806f61000544806a2800005855ca8c0800551d8029e01b00c0018040b9c01380800551018054800e08002693e2ed0802a0900ea70000148078080c09b000d0c80360809829003be080120313cc0006061e7000f6080095938f9bc80221daf00000606f744001897218c000c08e134001409d9f0f000014801e08001fd9c18c8803c080038b00d070821c069d4800be09eb740200428f0c003083633c0124c77eec032c0759ec001c027fcc0006c5c9b80024080fb1b000ab0800e10597c00220a731000080802239001720803a03b64c003c01b1140050080a0ab0002d4801668ab28003c20e5900008080fe75001060806a08156f100153c802cd675fc007008004632c7edc80b66725f803480852123000038800a1478ac00246ce2d400a20bf838005a027f24001e,
  0x6fc2c002e02ea580042063cfc0030080008934f26c80080dffac0036080148d00134883100800821005148801405eea00010080038b05fe80800608027190006cc806608008e18b2be88008dd16e800180822a05000f988012080138113a7c4804608038e3019368802427195000480800443018060821e07f31c04840275dc003c0804ce7000984806e411178002a080684d0009ec807208227990005b08004024a98000c08000350478b0808c05d0e8001608063b30002ac802a0452e8009604f47c0024b0ecbc00a808083d70006e480ae118a88003e080f5cf0003ec8012080ad5d0039b88058076638003e052ff4003a2c5c680002080084100bc54800c080111500254c803608021fb000e308072080c38500679480d0079cd4001e14feb0000c08008f5009bb880740800dcd045fd08042080101f04888480c401f0a40186080006108000df404b3902ca,
  0x228bdc0176594230026ea0fc4400c0080243d004b5483fc029fac00aa4d5cb800964bb7a4002e23d6c0002a2000005db123c806218e248002408006ad692560803a0801ddb0107dc803207c8c8004603aefc0060b43144003e0b3240003c3aee1800363d85d4003cb0d49c0054730b44000401a85c004408001cf007bd4802a021cb80048085c3d1000178806a510cfc00f00800ef900459c802003a724000abf37c0003817ef70001e03d274000a0ae900007a6f249401a816c6740218080019100e07482b602a0600314080024b02274880120802fab0020bc8012232a50000a08002ab006894805407c94400060800419007488800e0800e5d4d521c804c0802a6b014754800e1cff88003ab6126400140ba70c005a08043c700c2d8816c08048310038d08026,
  0x80c64100176c83121130e0004e1bd6e4005205d720009608008e12e170c804a1f5ce0000a080068374be9c803603f360003035e4400096080002908000b512a14d00c80801231020ddc80280805e7300030c8044dbb5c4003c080064122e5e480280800977005214800e080016f0800397037e29008808079b1004188808608071c3000314801c0800fd90055148030922f14002a250bc00098080007f2843b0819c08f9b8003cac3b6001bc080174104342883300801f49162078817a1e56ac000c0c359400c21bc4d800ba2735d400362a2a980022080112d00336c8008020abc000c3c2a2c003c080c065000f1c8028157cd40002080120d009d6080d62a6fb40084080010d08005090123554008080288109f2e48066080013902599080ae1a40ac008a08005e7005360800c1b4858001c04dbb000800802417002b70804e3d44ac002e08012b506ad28801e,
  0x6c5eb4011a080015b0d03a8809a080007f12eb8c806e080040f003d28800c082c71f000460800c26acf80012030b74003a0800a3965ded080020938dab00001481120805035012d388042085c22b00003c817c0809b35002314815c080146f032f6c8022024510003204209400580803c4300a5b4802c0811fed00095c8040080026b00edb4802c08022e103232c801e055d5000340990211000018836026986801bc0256b000440812e9f0001188028435288000202e22c007e085942b00003880040830b1d00057080aa07666c00be0802ba3094f80805608047ed0004f4833a054360008c0e9678003c08009850507b0802e0800b5d0157d4805c080e749000bbc8028b914d400500800cb93b73ac800608089d1001e40801e63eecc0016080a793005898803c07f62000020c7c4c002a09407800060811d53001cac802a1b6e6800240801faf0012e0804644ea0400c8,
  0x80370100fdd4802a3a1d60001e080007108000bf24536500020e87e00046080026502e4f480aa02900000fa629a8401769db9e000ae0438940642b6e6c00012086f7330001dc800a080280d0006a8801208136bd00396c8090d1be54001a08c3245000050800401d5f8006cb00f700024345f7800181a23f80006545bd400024e8c9800580359e8000602a7a40014081c20b0012bc80280e5b54000e0807255001e68804608028df07b99c80540b5c2c00bc05e7a40078083e0290003d4800a053d18001808003c70051788024080003513ddf080de08030230021e482be359448001e86661c00560800d13002170801808000170adda08004082698000c09aec000a408000ad1aecd88022080300d01725c812609274ef000048802a0ba5dc034e497118000e27713c001e08c3a3900002080047ddf18000e,
  0x52d7f4008e1afec801229613c400b20819489000c0080020806fd301769c80121a1a1800180801ebb0060e8803c0770f000343ed55800ba08070ab00099c801e0829b4b00061885e4083468b0000d0801808011c50018e080a0080039700a920800648aca4000e0443d80034452b50002408016c30037c880b6088c7a900001c80488b36e4000408004c108006a3005ff5000e081d3db000088802408006cd6c09e0809a0806265010cbc800ca9749c001a3000200034084108005c08029e300b60080641effd8007408004b1007f308180080019108001f3019e710024080fd19004ee8809408005db0bade082b408002593ba308838e0800d1f1443e480c80808af500213480181a9a7c004c0800bdd002454805c08002f9021cc48052080012508001d30103990092080c827001f548022080049d058bc080080cdc100016080143300264c801807d91c005a080010f036c60800c26e3c8006e0ed31400dc,
  0x8026ef009a2c8008082358500125c8070052494001a080098919e6808060299540009c0dad68034c0800c5f11abd081be08032cb00193c8016082522f000fa8800608001751aa114801a0801d9f017218802e31c98c000c1a25b40038080cf5500298480f402211c026c0804ed1005a04809607b4b8004c082bde900066080740800fd1004cd8801c853380002605862400480802a8900aaa4802802508c00c02add04002c0800c3170262c802808a1b43000024802a91d59802422122340024080051b04da8c801828a06c00220f2f8800d41a59d0035808007e141f64080081573700046064d4c00060364f8004e080008318804c806607395000500804e1701c49080460801db3004aac82300f29e40082a7b92000a808015c5035910803e0e28bc00060a7a58001e2a9d9c00046cc804003616f1b800aa,
  0xe8710000c080202d001788805c0894d6900002080c613264c02e2080028128b95081ea080943f0094d481e057aa1c003008010c901cc4480681cafe4005201a53800140505c00004080017b057768802082acf8003c0b0180001c0800ec300e508800e0d5314001e080143b02f69080280802c230007e080c008132f7000420803c01f9f800420678cc024808004a3004bbc805a6f87a0006a4afd6c035c07c18c00e4d28dd4026821b28c001e08003fbb35f808068080438d041ef0800a0cf87c001a87f2380024080009d035b608040081199b002160800608001b108005e700a3d5001208eb3000780801d95001980802c130378001008004a306973880d40818c2b000aa08058086d481000030809809da8000780858d8d00005080940811545001c688078026ec8005a093148500000c801a68f050001e0800e8f31a5fc80363ac9480022,
  0x820dc10007bc811608885f700002080460803bc302a30c801411284c00ea08003f1110c18822e080a4d500c18480484a087c00bed20e70027208289ff0002a4807008025930015cc803008029e300ba3c803808008f9a05ca48040aadb7c000e08016d3001780802a0800c8900cd34801201b77800300eb11800120b42fc005e080c551006fd880060829927000e04801e080044f0049808156080030100e6dc803cda76540086cd6f300060094430016c0843d9f00037883120a50b4002a2139c00056c4ebe400160800337cb6cb8808c156350003c08002391751388030080543b000f08805a0803dc101cff4804208001bb20c44080360801115247acc801e050c68004603c9fc004a080152517bf28810e0804969002794806a080025f00d7e8805008025f90008d8804002b008007a08766401fc080a37b003d8c80020821d49000aa8805408045490250f08016080043f01d6dc805a,
  0x4861d400060807b7700163880380a386800900fe97802e80802a6509bb7882f43f5bd00060081387d000370805e4afd24001a08000832bbc40807808064f700889080780809f37005aa081c60b5a9400060612d8000e080213500806c802e8711d0002a3bd3e4000c080018d01c17c801208028c10009c080a8080178d008430808a0801b91000d7480380800b510077fc804cc7cfa4003e08011fb00ce9880485bf76800220800c2f002f048018092fbf900000c80986e63540006493c48000403ddd0005608351d7000154816c65c94c037e08006fd00a8f080ea0804d05000bdc80ba07a208003808005953f4cb880060800b99001b1c803a08b1f730000188014029f30009c03408800f608000b303288480040f9dd400e6080ddbf001ad880360800d1f0436c4802e62199000b01755700028080184d024cc08030137460000c08062e9019a2881fe,
  0xce622000d2080dea7000d4480420802fa501def880200249c800ee0a647c0024028aac001e0805c090041b8803c0800d21044220804203d5cc00120800a6106d548802008029750030e880761ef0fc001e08005f311eb9080141abac8003411094000cc08000df38afa880440800065112760800c2dc6c800240800eb10170c0804e3e6ecc002a113f5001f86238a0042a080177b001be481b8080067f0026fc80460728d0009604374c00080803b110047d4804608012b30115688018233dd800920802ecd008bb4804609ad10700001880325f818c002201f440005c080085151d6d8804003fdc80050489d58002a0580ac000a160080004e0810e4d00270c805a0802b6d0007b08006098344b000024802c08000ef15190c803c080970d00118c806408cb7bb0000848104413c5c00700800a6324e514800cacd28c00140802a250018dc8010,
  0x800745002278805a08003974f11948010080164f0040bc80aa0237700012080023901cbac803408001b15aed84801409619c00120801ae300666880ac08003a10f0d80802c0804c210009c880700802e850026e8816a080974040c0308ac0204181aac00aa080142111db00800606fbe4003c0802f4506604480405b3bcc00ae08003cb03366080380802e33001c10802e080005308002a102b945000c08000e581ab9c81020801e950abe288002080524300ed34805a04eb0000ba03374c002808058c1008d6c8038089f55300001c80102d8b74004a080166d001408806a0542f40014081ecb30000dc810208064090021c880a60416ac024e08001c90752308198541c00003a08001b10c9b94837a08032b70577d880e837ccf80008036998000430fe70002c1e46e8006408003fb073530806e08171b90008cc80064bf6e8003c0801633000cb0801c0800a49270f4880d806a7880054,
  0x8001df0488d080029bd6c400fa466ba8006c0881a0006808006794b9190805808018d1003de0804809f03000240800e172374c8802a03f8f400900805471001494802408001150f1dc4816208006d9011598808a0800883007af480080211c402500801ad7004a64810e08001333eee4884b6095d8401400815c41000214800c0801997060cac803608001b101049880100800c5f08ae5880329e3414000c080368b00e83c800c0225bc00d20800757107f60800408009a300cf7880d214e7340054080614b0144e4806c08014590085d480029e50f000100803ba5033ab0800c02aeb8002c08005d1004660802e08630e300003c8080693844002248a2c0001409c557b00000881002ab71800b608007bb002a1c829e2465d002fa0808c1d00861c825808066f50147b4818c05fcdc00140803775004da4801002b89c00260853a00016091ce0100002480065606580008,
  0x81307f00046c8042081526500028080163a430400381e21f400fc251444046808003a117761c8006bfc5f0007c5b648800540800e2f316c508078193c800012078c6c009066ad04003206e128003c08006b9005c20804c1449480014081500d000320800a0800251c42084803e6a4650000a0800d81042eac801e0836ac30000c08008598fd0002a384074000a08003775d81d880c06f4ea800380c5eb8003408000ad142d10801228ef24001e190410006c0801025004cc8800c0802eb1008520811a06c23400c00b703c008002c1ec008e394350001801f62005600800f43058a6083060450d4001808000ef08002c500f94500060815d73002128800608016d90133dc8004080031300e28c80021605800046080aa3b00adac803208003774e81d0801e08108430002bc803a0f012000420806a7b006f9c803208005170030288004,
  0x2e0314004e4628a0001808003cb9bceb0803c080016708001b70471d90038082ad490002a880ee07035c005c4e07b40004a36df403000475740596080585b000800803408003d1078a08800608001c103933c8008035f14000a080975d0002b88002080385f02ea2c800c0bab14007608006bb0410a0801e7a46e4000e0800449061d0880960222c40006080c99d000190801808cda0015401ec1800060800f430130ec80c808112e5000bcc80162d1050000802de60002808002f935b290806c0803e2300775881c8080353301a6288024080da290027608002080021d00d904804e080b647003980805808002653b06d0803e0800e2100bc84805809ffe40020083250100008c806cddb99c011827f96c0086080022d08006a300bb11031e043544001c06a7dc000c154cbc000208006ad04e140800c0440c8001008001f300b658804e03a08c00360805beb00e580803e,
  0x38c5c005808000c108002810163450018080cb0900897c808a030390004808023b10022208012080602f0005dc801e3456c001b00e4720004202e1f400060800a9f001830800e319f5400180800cf7004a2c800a0800e7d2bb9f080320802ce10038448058085d93100003c803e0363a003b80805f5d011c7080445fd508000c0800e7500a7f0801202d47c00940800dbd41ba0480085ddbc4001643a058003008081df001398842e08001b108001e70474f500d80803509003ca480e2080277f0006188014080b0cf0032f080580812e6b000540805a08002930511a4800608049b500630080067e00cc0068080035903581c8046080059f014298803c0ae660009c0800c410aefd8801e0800481003e1c8048080034724d88480061be970001e080166f01428c801a0527200054080be75006038800408007f781c39080800800b650149b0801e08025ab01f25c805a080055100a000800c01d36801000d8d980036,
  0x806ff1006dec8014080025f00d8a48022080920300b598805a02a0b4008a0805441004bc0803208887c002e08000830280808014080080f0121b8804008015b50576788026080134900346c801e5c21f0001c0806d7b001a88803e2d206c000a080006d088608803c08000e918dcb0800c0800125159f1880660b0db4000603ba60003c080080505d138804408000595c49e0800608002b3124dec821c505a4404de0805b0f0041a0807a02351c00120ed23800902e7d9800420805f6500132480ac08000590d12148098080006711630c801008046c9002364804e080a10f0034e0802408001150d4898801a0802ba900f44c80fa0863d000780800a750f99c08012082a3fd0002f4801807260c0008081686d000514805213d868006e073f54000a0a5e28010a1b502c00d22461900150081d8a90000d08102080468b016dec800a08031c300484880920280cc01ec03929c021c,
  0x4c4a800700278880176287cfc005a080036d009e3880060803841003b1480222b02a8002a22257c001e1cfcc8002a080079f00255c805601c678002e08149cf00066c80301349ac008a8177e8000c080022d02406080b4132df803b40800593256110821051cab000b6034ef400a2080035500824080480813c7b0003b0801e01fc7c00e204b69000081680e000240800257007c18800621172c002208119e7000768801a08000350800059836d65000493d584004e1c34700030080071302fc10804e08010c100b33480204afb3c009a082d38500024080740802531006248800c0804a0f0010c0801608011ab009cfc80140800d2d21187c804c0805d0b013efc82fc08894790000ec83d22ed938006c0800a8100bae08016080163d00105c800603fca80072080109d3137ac803c0478a4001e0803871000f9080240ab528001eb46d44000c,
  0x800139012f8480980ad26c0058080ec6f0012848012080a5dd000198802a08000fb09f4d48068080e4cd000824802408231af000e24800408000a702dda4809e1beeb8001e0802e6f000c7c800a080470f0167b8801e0800dd5002eec802a08009d90cc22880361000013aa3f7c80320d71c80262d1709c003865974c01140807ce50003ac834208193df000b0882e2d7d5bc006419275c002aa6375800120b0064001203b4c0003c0804e170272b8803c0801e49000870800e0805dd300146c8028037b6c004a8706b000249e77d8005e29ab4c00aa080024b020258801e080539500778c8022218178000608026b3012f248024464e14003008001d305c064803c02c73c00120804ee90143e88012081e5950002c4809008004bd0036ccc19a08386770002f080fc0805f09003cb88378021158021c080229f0033708030080062b0c5710803014e210001608002e381a344c03e,
  0x8023630a79408012080545f003bf4805007ea6c00160801697002df080ae08013eb12668480120801ea1011d3080240b31a80002080022d4534cc8018034ab400ea080481300338080460800a13013c5c804a0269e0001c14a348007a0800a97801cac8148080046356976c837208000b3385d4081882ae0500036081e96700011c80dc1f3c5c00542c697c00b0373ce4005a0289d0002a0e4cdc0016080258100a4d080d23b54f40026047360006608c890f00002c8016080005903697880ce081b41500010480540b2ba40030080249b0072ac802e08192d300268880065519f40044080708d008af4800a0800851006fc080c02717400054080025f0716e880020707ec00220e57700032080007103492480360f1780006acf76ec0018369c840054071334076a0800ed5278300809608160f70009748018081595b0002a480ae0800f29006ae8808e,
  0x801147013c6080160802da10044f4809e03a11800e208005fb2cc73c83ec1607b4001c0ff03c002601c43800480895903000028807808003c70089f880180802e3f00605880a810d8b8000c080478700f880801c0800463340bd8807e1a829c000c268464009808072ef000b24802e192d08002c08072a3001f708028046e000002080143301198c80880800bfb00f4ec807201e64802880806b0f00a248823c623d8000120ace6400060803623001390801001fbf0008a203754016408010210044bc80060804d1b0008388058080159100b5c880140801d41001a5080a8080001f0a4420c16608001eba1889c80020800fa301ad108208958bc0003008003c7b26020802c05784800060803853022ab4804065b014002a35c83800140ada80006408014b1014dd880260d63dc004208000c502d3c880f612aa3c041a0802e190106888076080061101cd4c804e,
  0x8015b512339c807833b6340020aa247400100804799001c2c80060801675005688801a04c3c4001c1d450400a20800f470054d8800e0800cf706c79480064aa560001c080024b0b5ae8807e080046302202c802c0801b23006a1c80601e8f74000a613d400006080004966de2480e408138b3001e0c801a080c1ff0010d88046069a2c001a0802b6900863880120404ec00160810f1b001e7880200820761000b9880b402b000004e080d53700017c801608001a508e5d880e636af84032a08004e17d9158838e4c6104001a13485800041503c0000c0ace4800443d5aa000120ce02c005401da64006a0800649009d808198080016108001af05a9f1000219e4fc00961af36000a00801dc50956a080360800e75002a0c8038127f3c0016252ac800bc08019cf026b608016042f2401c276b1b0007a081ca6900059c801e07d0800030,
  0x80034709758080d8080020901b49082080800427007440804aca71a4003008034910088948042496e0800ac080043f04a1f0819408440ad0002d8800613e4e4013e83a1c001b47371d8004e25467c0006038250000c08950800502581b801d47fea30000623e684003a0804e2b0005d08006406dc40024080006d080007f2b739500060802921001b30803009e4f0005608027950974ec802208c16ed000060808408051a70017e8804a0995d5500001c82a66982e802c4080003508000bf3ac371007008003dfbaef1080385950a0002aba52fc0018080028309ac4c800a0802bbd026808803c1c5f9000320820bf1000bbc8024080247f0c169c8046080013d03bf88802c0807a4b004b4080646b536800360801a9300b574808403834c007a0800d3f001eb0801003117000360843ab9000174810e08024df0093d88032045cd4025e08043cf00123885687336680012,
  0x348d2400240800e5907ab84808408086d1006bd48286080f859002fa08212080041b7fd9e483ca76e408006e080411500037480dc910af4010a08118b5004d0080040805f65014928800608072fd000aa48012080295d0b6a4880120a8d2c002608414d7000038804808011e7004c18804602978400261b9ad00016080059914553c805424bba400140807eeb004ef4801e227c1800540801d530bfc3080180800b3f125d2080300805123004d808106622fa404ca08004cf5e7020809608024b50265e4801e8d18e8005208670f100003c80320207100016082684b0005ac800608009eb0585a880660211ec0068653a5c040607e1500038080013d0ffaa080046965e800260801537007d7480523283c8002c022a500004024708000c5f7750000802e06000c6080adff0087648072625d300076080756b00060c802408003ad2eea5c802a0803edb0010688194,
  0x8730f100012c8062739778003c0800ab50027d0803c094988000a3e955c00380800fd101000c805408234e3000b448046080017b1ee2808020080017f08001a502594100163bb1dc002408083ff000804808c0d45dc005a0804445000800801008000df08000ef01092101700804d95001100800a084626d00005480122d22380110080dfb70007d8812a0800161db73ec81c260b490004a1b203c058c1bb3ac0056035cc8000a36dbfc00320800017370000801c080153d10ad188014cdd4200042080094901ff4c8024080001f4949a480300805fcf000f4c8004080017501a8bc80a808007bb90bb2c802c05de8c000401c4340024081b9b900093c809055c1dc009208ebe530000108018080010108002e301de01003c09aef8002e01e1ec0014080016726428c8046019e48007208051e3000ef480180b7ef4006c080328d01d2a4800205cdb800280802881000828803207f834000c,
  0x94947d000024805008ef24002808015bb0b385c809817b954003a0803b030642f080240760380014080050b08005b300458100040ece38008008004a305e1c880786e4f3804a40b224000b81d44b0004408002e32ae108804008000e9031608806c080116900e8508048063360002c082a0bf0002c8804627b2a4003e080006b0b5400801808033cb000790808ab822cc00520808ebd006408801e08057b502291480aa0814363000178808a08179950012f4806c08000b3178c34803408011ef0066cc800601a2f800540823a8b0004808032080467900034480ee08003a1134ac08020024500003c0801777000cb880b208039230149c4801e0805449002238801e0801ad700a9ec8036087cc930000c0875c080215b021078802008032590007a88048083ee5b0005188064080059906c0308014080135d0083d880160208ec001e5c4060000eb538140052109e60002c09ba68001202d6d4001c,
  0x377b400100f04d400020e73380036080295d001154800608a9573000050802a0c8b8010000048034082a3070003b480920803e870039d08048080015d8372c0800c0801949002458807eb7d2ac00160800dab004680807808010a50114f086241277e800a4080009d1e9200800a08ea640002080038f010f1880040808e25002160801e0d0ddc00442b65ac013e08006ad00afa082260853cdd00003c807a0afa20001008000e32ef140801a080283d00185c8058080a0d90004bc80384a9cbc00280806e290005948002080545f0015688034057510008401c5180008cc61d800166d6e6c0032080134501f05880100800025480198802c088edbd0000b080be0805afd0012e480b408005cf08006f1002d55000808109330044a481f008002f9256e24824008082490002dc80e60803ba702de30803601d0a401b049f4440208080f9e9000924801e8b08a800080801343149ae88006051ed4001c,
  0x414210030c089868033c08203e70001e080c61cd574007201cef0004408c2987000028801808003c79d0a188004026df0000e080160f01076c80063078380022080051728803c800208015671c3dc0806a01bef4002ccd7e6c001e01c2f8001808048cd00092880d80bcd58018a023bd400b0080025900bce480822f0280003653a024007a6ef3200064027fd8002c0801d7501c6008112038184005a0800527105be880320391c400220801e4d001c808008020530005a0507440028080044501ac34800e536ad0000608000493038ec80a0080010708001e70e4d2d018604549803ec08072001fe0809887007a3c819026eb6c0050698e0c00041fcddc006008021b500084c80060802e19021b108032080010f085534806c3e0bc4001836115c00640804b0b000534801e0801c551b43e0804203342c0068,
  0x58e9080072cabaf401c60843ecb000108803e03d7b4005e789660001a0809e17000a84804c08005cf0ee7dc81920805a3b008a308546396e640014080017f00e2ac804c0c75e400020e16e000340800427004248800608013493f93cc807a0801c81000898801c1fff800002081370b002ecc801c080110b39bc1c807ad104700046080103904d6ac8026049568003c08000df04130080480a9c9001680801b47000e6080fa932e5c005c08008bf917014801008018350032c4800e0803a310044a881d8089b5f3000048829c9858b0002a3532540060080005308e97c80460800da32a50d08048080094d0d78e080060dd79c0036080100300a0088024069ae0004a3d95a400602100dc00cc82530400c00ad7f4001044f19c013e0801bef01cab880d8080163300220880502d860800a6080fc43005064803e080007f05aec0802408006499c68a88004,
  0x806b05005f5c84a2080204d002f8880e010530800a00c1308001e080179b000ad4801413c4cc008a0800283007df0800a118a640020028e34003a01d808000c08006f7024750804208aaa9d0000548020080f21d00067c8120021b3c0048080016f033d9c8058083de3500015c805608001cd10d1208132080074b0a5c9480fa080911300124880200800f590fde3880060800c9d00168480460800653011e50800c1ffba8006c0800e6b01f44080420b9f04015c01cc5c03980802f4b03375480ba080052f15b360805e5a21b400e401f11c0014c62c6c00940800071079974805603d4200010080002b08002dd0e4841000802b190004808003770087a0814e08c38f3000024801e139518004208002bd03a494800ecd0dd8006408022ed024de0800608002a5223f4480140f556400405e050c009608000430f0300806008000d313ac4080020bc21c0084419c740096,
  0x41c3b4003408020ef035334802a080d98b0007c8800812f388002e0895947000054800e0800af3002c30801228d2640022080008b2cb338800e0802afb002e648006181f60004601e3e4008c0805071007414804001f2540042094de80006080003d08000b5050eed00302c14bc003603cf6000245c0ad80066b6fcc4011c0a4fe400280faa9400e00801ae3059c74823e216378039e02fc5c01f0080011b1934048008b80534003497d94c0056978628000aaaf5140086809258003089031800e2cc8b2c004a08014210bdf70803a022614005c0807ea7001c5480129b5fa0003a047fdc003e0c64300070081085f000270802016e6b000043fe3e8000c024f9000480800c95290760802008021e500f0e0802e0801cf317d57c8014080315d01fb1c80162f43f0003e080cd490001b480e4,
  0x80044f048098801e080f3730043c48010d6998c003208002bd080045500aaa900d00971841000018806c080749b004fb080260ce1ec01da8073d000c0080d06f000a308004025db8000c080048b0816f0804e845a3c000e0800d2b0072f8804e080090758c8ac80840803cb50102148016080030501b1c880540800059611d6080e608004c7080050b00322d05e608020b100d128807a08001af0182a480180cab7c001c0638c400060d1ee0000c189f48001823ecc8007e273fe400501163cc000a08360850002588162080145906c594804408314db000304800608107e70002f080700805fe3001d10805c08051df003d588034080025f02ddb08060080062344ead0809e21dd3c00beacc9680020080068500ed5880280b6aa800541862a0010464383803a20800f4300392c802808025b10008c480060800047080006b0421f90036876b64036208006f7008818810c0800043080011505c731002c0803533000bc88012,
  0x8003d7009a14802a36dcb0001808000673d2f60801a88af54005a0802e3305f0c8800a080014bceda74806228072000040800e2100274880b4080e39f00231080ce087cc400d20c58d006300800595006430801c989748002c0314800040080004f080008b03780100480804739022bf0802a2054dc0012080065302f1488002080015b025ebc801c08b2add00003c801e0cbe8000540801bf70009188164080028739f530808e080009703be7480bc33b42c000a4b36d8000e167c6c001c439a1c002008018df003a5480222f1630001a08001df01c504805e9005a000b0080df090001c080b8080230907e75080a204da6c0080080556f000784800c12b81c0022080026b104250812208114dd0003ec832e080017508001c10481b101cecb889c00260800a99001e588054034400004c0c0ee800421aa18c009e074378001e080ad45004c248016029c40002c,
  0x80033b00b27080340899c0d00004880240808d9b003f00801a0833dd500028c836c0800bc3005104802a08005290d65e0801c33ea780030056448001a08020fb00079c8030080992900f4848034080036d01155c83c6030480001e12bed400124fdca000022551ac000a10e258000e021f04008a0afc780114080591b0029b08154b90cb8000e2b81540058485bd40008615784001e08009ad0019d0807e0812c13000f348072080611b0013d0809a080010108004270139bd0080080b0cb00240481ae08000890800097144d81000202a394001c08cfd6100003c80480930bc700000c800608016d30391c884aa080020b08002d7045aa50012074a90000e2023fc005a08038530135e0809a212afc005008001c900c88480ba4bc5c800e21fda24000208038e1003410819808001330307a0816c08008f905a82880081fcb2800340805e13004c5080080857a810001c080066888340028,
  0x800ffd0254dc800608010c90020708038030b6001a211a1ec02282d89940210b99d540212043958000c08005930081b0801c17bdb80018084965700004880483a9fc800060800779358af4800e3c733000300801d99013d50800c24c9980012080268106286c807e0804f49002798804c01eea000301061400044080002b15b3c8805a04b244001e08022ed013fd8800c023d10002e065394006e030bf801444d81b00016c3c2dc00420800bfb1458c0803c080024b023e38802015c998005a080649f000b8482d002a64c02f80219b4000808048e500071c809611e3d800400a9368001e080010f01b7a480320801a3f18b1388046080669b000ccc8054080003d05d2ac8066080083301b9188054083e3ef00024081580854af90001f0804008094130002108042080006508001cf1d238d0054c47f64009e87e8a80004c6fd200038,
  0x8e2eb300001480dc5a59c4000c0800f59060a748066080d94f00729080322a1e5c00400804fdb00077480a2c58758019408000bf08003df0696a102ce0802c4100aaac80561e1ee80018080289700daf88048055468000a084ca1b0002ac809e089b2801600804dcf00ea7881400806c7d002ca8803c08018130036d08078080055d033e60801008001fd01ab8080a8021210001866fc000198080614b00069080120727d4000c080238300c15c80085822fc004802bcb400367c7698000601d9fc001c080cd970010ec80360800c2f2bcd5880260805fc5000424803a08001cd024d08801a0317bc0004,
]

theorem S0 : RSFrame.seg 52999954000000 52999954997834 0x410400000110500114000114100000414410014410104104000000151045050015155051515415411415551441441445451550414550511155451555555450455550515414555555451055551455515514555411555455551454551451454455555551455551551455455550554551155551554555455551411455551451555551511554455455555415555551455555555555555155551455455451551551555551555555514455555551511451550515451555551455455554555551455455455515555555451455555551455555555551555555154555455555451555455555555555515451555555555555555555455555555455555555555555555554551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555554555555555515555555555555555555555555555555555555555555555555555555555555555555555551555555555455515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999953991808 0x0 D0 7629 = true := by decide +kernel

theorem F : RSFrame.finOK 52999954000000 52999955000000 52999954997834 0x410400000110500114000114100000414410014410104104000000151045050015155051515415411415551441441445451550414550511155451555555450455550515414555555451055551455515514555411555455551454551451454455555551455551551455455550554551155551554555455551411455551451555551511554455455555415555551455555555555555155551455455451551551555551555555514455555551511451550515451555551455455554555551455455455515555555451455555551455555555551555555154555455555451555455555555555515451555555555555555555455555555455555555555555555554551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555554555555555515555555555555555555555555555555555555555555555555555555555555555555555551555555555455515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999954 * 1000000 ≤ n → n < 52999955 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999954000000 52999953991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999954 <= b) (hhi : b < 52999955) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999954 52999955 RSData.cov b hb hlo hhi
