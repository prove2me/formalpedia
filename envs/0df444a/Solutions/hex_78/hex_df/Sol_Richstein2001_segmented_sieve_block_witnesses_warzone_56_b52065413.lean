-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065413
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:41.343255+00:00
-- url     : https://prove2.me/submissions/176809f9-10ab-468b-8b88-625243feee23

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065413. Every even n in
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
  0x8002c517739c80140804f1900064c80160800b4700760880060257c4001e0c09900018080045d0058e0801a065e3c005e08000e501089080c81aaf2000c408010f3002aa8815c0490e000d80820239000090803608016d30113c4806e080337901e098800a080eec10006fc801466bc44001608024fb012480849e57366c02220800167020a00803c2d27480018279af8000808096d3000208801e02470c000c0b40bc001608013ed001b188062218f8c00300874c400180806983000374801808016eb0013348054086b27300002c80100933dbf000024801a28bc68005439f5e00048a42090015c025978001805b948007008017f5001bd880442d14c000100870b8b000060800213b2bc0004080751f00d11c804e42e3280038081e99b0010a8803c08025730b5250802a06070c000c08524c007608007cd031308805008013070022889550,
  0x8022630037b0801e08002ab41115c8024088007b000084800e080187f003d10808e17577c00060800f47008fe8806e080013901705c8052258d3800aa0859f810001b480fa08004d50159c081a60d1194001c080065b4d4174807a08051d3006cb8805a1dbbac01540800d79031a04842c080911300251480020801c73163930801208024b50011a4805a675ad8004c0800b2306f06080060424a4001808001c9080029300c5f5004a0ec83000060800c5f00a534805e142f9800148505e000100800151084b40803204c36c002208302dd0006788008019c58005e08015f7002fc48114053cdc0054080215b0036e480923807980276019b0400cc080033704f44482d00800fa302537c81440800ae5001a5c8052080078b003a98803c01f1d0000c080017f080033b01dfb90014384b5000062096140064cb20ec002090a13c002208003fd143b68800e492d94009a5bdce8001e,
  0x96314002209ec10006c080060d0089588090080033d012528800803452800060ad51c003c09db440004080009708001910517a500020732e8002408005b3a2157080123e63ec015607c060015602d6dc03d6514a58017a042384001a080b4dd0032e0803c0f9e7800a208006bb1050f4802a081cb230000b0803a0800cb92849ac80320a917800360515d4001c0947abb000024803008d792300003c805a08000973d3ec0804a080103d51b08480460589e00032b19c2c0004023afc007e08d948001a08008593b1e248028080075712870c802008067df01297c803408017d5007d04801a054bc800f401af7000b00803c110009b081380225e000e8aafc1000680801945018f8080a60800ed12c316c82de08010b1110678814a081f3b100016c81260d97a8001201d4340022080051100dd70801801a100000c08021e9000bb8800c,
  0x52b2b400580800d030029c48020c1d75c0046cc1fc8003cb5ef00000813615000600801a2d0436d080be432d8c000e043bf8013605bee400b008950870000448076080006d07812080b605668c00b808001610151a4817c0803a2b00d5ec80ea4e4ec802ec080bdd10001e080184c9cb0003c08003cb01e558804410db3000dc080268f002658800808053ff02a0f88034181b0000200d30c00022080024104df4c801e08001bb02e4408038c4c01000820800e21699fb480140800a3104958c800a080d9d30017108054019f98005008000c1080020b01724900100802ba900301880060725c40008089c44500002c80601b5ec402760eb8e004fc08000bf08473880181225980026033c7400300800a570cf454800a080501b0048a8801e080007108000a7441115003008006f7011b148024080017b668e4480122cd4b0005c3afaf8004c080075519f6e08026,
  0x44fe180138081b42b000178807c043f20006008002094a1060815c01a59803a465d9a000061e8a34001e1a7c280064080037100b8b080a4080092b738238801005c7d8006c1adf3000320b6144007037599c000c080085d00a5cc802008000c72eabfc806c019d24021c25a11c015090ffac00181e9584002854f264002608001851366b8801e08000dfc05e7c8012191cf8001608030ef000ec48036072c000044049f18000a26358c004e0800061080051102c1790026081410d00025c80a2080052902528881c6b297dc031a7087e800e811a648003c2753d0000c24fdf800420800517080059500669d003e08003e5007be88072080e0530005548298224364000c08000b314a6cc80084658cc00220800a670131e8805a027cb400200f8f3c00180820b6f000074808208000c1080080501c4710038831b000006,
  0x80055d003720801802b530000208006bb01544c8004202d4c003c08163f9002bbc8042098bbc1000018803608001cd0800265021dbd003e08031610260c0805406a2c800044ec990003c01c5780056023a4c024a080008933b1488156080f65b0004d481700b9924001c08091990014c48024080fe8f002574805a0dc7e8007404ac90002a0800115b019dc800a0809cf1003d98802609933eb0000148066031b70008804f320010431130802941348f00028080686b01db20800c0802cef009498801208001f7080034700bcf50072083b62700030080382e4cb00040419910000c0800d8101633880085f46f8000a08006a16b3d3c800c080044f08913c80620800bcf0016488066471f74004e04a9500094080078d0021488116a7aaf4004808138430000dc801c08069df0002c480a29460b00012080c54700255c802c080074f02534c801016f164002a503340005c,
  0x82146f000eb8802a059c7c0080042f4c00600800b990014848022053ee0000c08000b308000e50358690036080006108000d345213d001a034cd80004080098900eee080500800107071680807203950c001e08002ef00eb608048080023b1be27080700800905036db0800808022b7008a20803008000c5051380800cceb2880064080049d00c120806c01ee58033808160970010a88322080163d00342c8062373730003cd22048003008293270004d88018a9b3c8004208010b10572248016027708003008508e5000078802c01e4a0006a08004811f7994803c46602c00a40839ac700020c80400813af3000d2c8018080c76300192c803c6d6ecc00268a87e80034185c100048a3a9a000ea080591701bd2c802c08002411322a4801e0859ca5000268802e08009f50907bc801a0800db70a96d8804008037f3029148803eae63ac000a026ef800204277d802f4080038f2187108028,
  0x800295a9081480a021b7e4003012d104002608048a10020f88046120e94008a080022d548cb8816e0803e0500426c806243ed2800063b3be400460801ff30020108032528d4c000408001370491dc80560800c83003c0880480800c89383f3880228af68400f63589c8007a082e9bd00092c800a4d7c3003860d3eac00120e0780003408005cf0041e881701701b8017e030d8c01325143980008080003d080006d0b5df90048080478900543880360ff7cc0022084d591000108805428d5e0000608034e1004b0c801408011810122fc8072081e8330001488070080564d00046880440800f070d3e2080fa24eafc0038903574003c087eb9b00002c800608009eb003c88801808027350008d88112284bec041c08020690068d48064082e7b7000324824c72fb3400d8080151101113c800e080444502d5c0807e3da95c002407816c0010c3b61c0012,
  0x8ddb6100001c800a0de180009c0800dcd02881880080800a993648988006089b9c004808001b70a4d9480040814ea50019a4801402ee2c000a08000a33ee4b8805a04599c00740801b6b0008d4805208003c70583988110850cb8015c08106610011c085ac0801f0f007348806c3afa3000061345e4000a0807685019110804808000d308000df051361001e08007b594488c80802f692c009608077810092c8801001e018001808000e502fe98801e08000a33530dc800208043690003e88052080122302c70c805a1606b000260801c2b020ddc800a9cab30012e08000ad676a6c80766aeac8005a08d134100003c8176020948002807f1880014080003566c730800a08026ef02f64c8074096e9c7000014812002609c00160800f4d0522d8805c07f73001d86c348000cc08000b3080020903bb09044608851270000ec80120808411002be8803c03a840001c0d4d48000c072150000e,
  0x59cb4013c5f6b74000e08004fd03251081420802849032514805c10d1f400063846f801f8045f9801b6023a140246025420012c080269f00a558803408278590004e08012b81574000c084a8c7000054805a0869463000030803808000a301f400801c0803c6500163880180801085013698807e053a3c005c080067f30cdfc80a0080326303788480480800089366edc80c6080019108a22880a4080011915574080dc080508004a02b9fc003c805cc40004026d0c00200818b4d00016c8010083b9290000b4801e08006c50c83e8803e080f56b0003c48010080de1900018c801e080045502610080200cc740005e083a3a300005480507896ec004008062dd0006fc85e2080020b080028d0092a1033018000059bbd408048024b100026082e6e500008c80180358dc000a08007d37417e0800608001a572a7f480128b66b0000e36061c000c0803f8b00556c801e0f29000036,
  0xfb43000300826b630009f080120800a6315b2748122039b4800183bb0d8006a038ff400300800d8d4d97cc803c174744003245aca8004608405b9000054800c08005ad075abc80020800551006f20803c9281d8002a080018d0c7334807c0804f7b00c78c80180800137080019101d28d00380325ac000403f5040060082df8f0000fc80180801c45000e0480300268a4003c305c6400909c114c00da10000f10fa8c881a20800565080094900300d041007aa9400b40802b690012ac801805344c006c08009f70e803c802e5026f800186ca4b800aa98ca1c003a08001eba26570804a08074dd00126480060800fb302f210804603a854004e08008e90fa038805a070ca400180802513000b4c805008040a30387648058080010d080058f0218f5002a081381d00036080061c62b400360b11f80006087ab3f000174808c08038d500b21c80be23bd58002c08119a70001308006,
  0x80206309303c800608004090046688038082ea510001b8803c12a5200022b2fb5400a45d46540024475c4c0006d1a7400016080f763000c0c84d008021590abba480ba08003b904948080b408178610000c88022080c253001074801e08094c300211880060814b190000b4802c0451040054076f0400101b54840026080003b0776608006080092b004b1c806a0800ad9008f40819e0802ea30087cc81da527670006c0800259292818801212561c00427d5bf000144a41a8000a08314510002ac8056080d469001888804e08fc5c00360801159014260803c090cb61000038802a045a34009a1d5620001a0808fb9000764816e10000490a28f080220800067a8ae248116080d37b000260810c080002b0797e8818803eb88043e1276dc000a081328f000288807a0800f0700b0cc801c0800779011a24800c08001010dde1480a20348600014075ec8002408ab300010,
  0x3c1bb00022080dd230071048174080022d040bb4806e072a88003006a048001e1d7fbc00420bf0980004680340003e94db1c003a08002591b7e908014ad1e0800ae810c1402bc08008e90018fc800808032cb002134801808007cdc8911c801e08128dd000298801c0a2ae0012808024df0dbd90802a19909c005e080092b0024c0800608001330e202c8030632a24006808092710003a48030032f8c008238a720001408d825300002880300800abd09e258807209deac003a0804c8d0003c0803608029e30021cc800e08002511067c8801e2e60dc000408001a501b204803c06501c00200e215c0042b55e78000a03906c006e08e6f530000288040080314b0036a881200801d89022f0880247dc64000023c29cc000a080a3790017e8800237b04400c00640c4002e0800209080031d010339002050c5d800d01eef88026a,
  0x61d91c003205df40007008000610532e0808a080015d08003f5011c05006608121af0001808042080e18900102c808608037030271d0804c08005e791aa78800204ef6401d408025010022c4800408001d3055674801808000fb02424c802007bf5c00120800469004f30802e0a4acbd00000c8036032958003205c494002a0802615009a10805e0808dcb0011dc810ebae058035001d27800300802ec3074e28800a08002c508009050054250044cf38cc00102d1bfc0006080025f010ef080140802a4f00cf0880305bffe8002e795a8c00381484bc010c68a7ec00fc0800abd025fbc81ec209d5401a00e1cc4006409e136900000c802c9b4404004808004439181cc8030053b94000c08630c50000ac80120801ff30077a880fc102dd000b21ebe440042080157f001ea8802a080176312b9ac82520800a390144f0816e0ee9bc004409b6440010053d0c006e,
  0x8ad3d50000548012138c60059008000e308001eb023a81006c08016e109a928802e0800c5b001ddc802007d35c010808006fb3c6ed48046523ad0004e080077913799480487bfaec001a26b6f000300392900028245ee000600ebf2000360ccf0c014460854400440803f0d006a7c804e01d728004c0802c930641708024080059f002b98800813a7c8003c0800b7b34f220809a2c4924019a82059802bc08003fb0126c0805c080de83000ff8818a080a0db0018548018080e2af0003b480380917b400a208032c9002ad0800c5d12380052083ce4d00036c8044080158f001a5c803c08344f300005c807608bd90500007880140341c0006c3d653800fc08181970007d0801e61939c004608000170af578803008001c1409ba8800c0217500018082b4c3000a80811c0824b39000c388016080480700c06c805a6955c8002c0800e1d002d70839608004fd05c35c80a0,
  0x181120005a19cad4003c879fa4001c08002570ac4dc80260801ec7000b9080462628fc00b4021a5c00aa0219f800162889fc001208042190004388002084f64500014c801208003fb0cad50801c022de8000e02fc8c00de35aa60005a08086cf00aef4808a080036d006d488060082c8070004b88114b898b0014e0cca8c01b8b82ebc0330080891100202c8012aae76000340802a9702d6a880540c3930001408035c3002188800418afe0000c08007270211988044485ec000c41a8e7800020800bf502236c801e08030fb002738801c080549d0060c0801808c649f00003080a20800c9169ebd480245bc0d40066080062f0056588048086b7a300004880240800089056220801e0d578c00360762a80018080492b028e7880020805b1f0007948016b5171800660812ec5000bac804e090b700008080010d08001af01bda1000c08028bd0370d88082,
  0xcb8ed8005a0df95c005c0800883007594805e08032cb00b9d0806c085154b00037881f46b92f0014a75a0c404020800f5b013ac8800608002b3609c64801810ebec0004084f8950000848030080142f00a6a4809e035d9800400805d650013c8800217c2c4001c080264b0f22a480660805b67000810803622f44c000c1585ec003c061cec001808007c910cefc803c67290c000e0800cb9001e10803408001b108004a9015b59000c080d9a90005d0800622878c001e27cfd8001408047ed001580800a49181400b6080006b080022307df0100fa080b735000294807201da1801d4165180002a0d575c0014081675d001934808808014b705af3c806e0a82c8000c080026b080060d00f20100583d30b0001e080031d4c2d2c80080eeeec005e04273801e60c39b4001808133bb00041481c232e72801980801f010041288002080341b01b84480b46fb41c0066,
  0x1a5240126081fa110003c8807010f7e80008081982b00158880cc07d42000d00803b7b0012c0803c080fb470003488080080214f02d53884007e3078000808098c9001a18807009289800020c9454001e8eabb80028080050bb11cf8801e08003c700caec80800802c57019c84807008011f5000c54804e080059f00b97080300800259111ed08036080597500051c8062086200016008006df041c4080b0080c839000aa080724604b400422bb8a8001608001a3008b8c811a0454f8001408002cf1765f080900801d8900331080be47e854045c7cf44c005014b334002e0800577013920803e1106a40030ba18dc007c08005d501dfdc80263d9d80002a03d82c00100800fb3000ec480120803d790037f8800210223c000a0298b000029b65e4002a080813b000218804237998400ae08021dd00ea68801cc590a0001a05423c000a,
  0x212008009446a190001e100003b1acebcc0020811f51000170801e9af75c001601dfe80036077d0c000e4cc82000820804ec1000d7480c62c2950004e08001eb08fb5c802495b7c40008080251900210480120800607006568805e01e8dc00366b5b900014088f4a7000098805e0d4e1400140816ecd00218c803402ef1400540cacd400e0080abf10050d4801004e7a40032080074b056e30801808003133e4ac0802e9248c40002087a4c50000a080221b83f403620800b890025a8847202e65c007e08004cf00ba78801a080005908002f50653ed001c0802e7f02d2ac8068707d7c0024047954000607d58800180802ba9002578802e0800f5300fd8c800608003b90211b0801e08091db000bf4805a082b50d0005a0803008002e750b200801a0800b2d0039dc80100806c5900021c819e08009ef6aef3080140229d800640800ac100198080260fb02400c0,
  0x80588d0009a0800604ae9c0082044eb000240800139025a588014170660005e032f3400140801591002984825e08014bd0062c0804061a04000e608020770e3fcc803a080321d012a808008b8cbd00030cc1c10007807b7600060040fa0000608065ff0005b4808208003290800469009ab100c0080094d0bad50808a080045d0aa51480de1ab20000aa9fa334001c0800191077754838608ca6800ca0801bc5000e3480360805b01004de8816406dee000900800083080016702428100ae0a1df4000608043c7001718800ada23ec001e04cf08001e095bb3100000c800c0801f51001eb4800e04e028000a29b8840068d58d44006a08115f100042080ba080003d08000e51eaadd40120ccdc80036081052300537c80380d7a1c002a082bcfd0004888030080028d0194a88114080025903f290868a08003fb00b344c09c080577d000c7c8010b119bc00480dc194006e,
  0x8007ed01a730801e0803c0100e0dc815c0a0fcff00000c800208041ef0009f8801003a098008a08003a90070ec801a0800c610014b080100802f27000c30803c08085fd00d81880a8029e38001a08042d30006748042130ab0000a1b6a5c0032080669500bf68810608053fb0271a48008080050918c07c80a80802b3f00079c800603a460056a08000b329f84c80340800f170229ec808a794af00084080540d0157688020201338000408053410192c080060b247c001286205000c6080080f018c5480268963f800be63e9dc006e080422f0009e08070ad9d00012c07c038004808045bb015fd8807e089138b0000248002278878001808483a3000058801002aeb800021241ec000c08006df0141bc806a08000e508000ef05368900b6a90b2c004e0800ae52d361083fa082719f000d1480f008004e1180ec48068081e3530000a4800a080d169003678803c0206a000ec0b1313300000880b4,
  0x80058100576c80303213cc00361eb3d0002608d50d100001480226d76a0004a080ad5d003f64805e0800b030023108014080040f00a688806c0800a9301531085dc376c4800541d4fb000400801ac9025dd0803808005510068c0801e03f15400d226cc60001225202c0012037f2800227fba2c000690832800304396680018080b4bf00064880061eccb4003608000c10153c08020080010d01a080808208006c506759c805039d43c00d208008e10e54a8809a080ac45000e1c8020083d0fd00026c803408007c306ddc480560926877000010806a4a2cbc001808008410481bc8050421064000a08005f30d1ce8800cbfe3200078080017f080098500a23101a408001b7b62e4883e0043ac8006c0800029d1cef0801608001d313a90480060800c4101a958808447dc90008c08000df038978802827c6a8009e02673400060313a00012080325d0716848016,
  0x80348b0028d4802c0800e2f4120cc800a0803145001d28801808009770082688024bf0d0000c80da950000a080b6db004c74801e08001f7007aa080361e324c00020b4a7000100800301045c90808a0800281615f3c800c080021d29c3f480aecde31800500838cc30000e8804012a998000208000533918048028080028701a16c8014086103100017c804608031a901c02080440800869008378805408000f106e39081e63e332c018c6e0af40010227874006e080388f04cf9083720809c9d00016c8106088785300006080b008001a5033b80801c150858000215f16c000a08101870004b0801808001611f740080120801db70092dc800204a34800105bd538000e080908b0007cc800408036b9009e648024080149900e3c480180802803003234800e1bb30000a0068dc0003e083b3f500004c806408000fbb0d1d480fe080983b0005808016080043f02916c82e8080030111aec4801e0de5880006,
  0x907804000a0866bbf0000c080360bb53c00200802b6d0009148058081c58b0001d4800c080543500ea0c804a0602c800040253b000081a87e0002a080487900e48c8030c5d1cc00581743cc00060800c6d4257f0806827a820005a03b6e4026203fbb8018c0804a870263d08050080017f02d53080360800971026c2c81300800b93001b9c812e08105800120440540034148adc004403a114003c28f1d400160802e97001890804a08001cf011a4c80220803a5b000a9880080800137080035f00c3c9007c08020c303c39080087d54e0005a647efc001c1687bc001e200000508000a349eaf90036af2264006003726c0096080013301b8a0805008009d90247c08028080d4950013b08504080c8db0001c88008089158000a03efac0056ac25c8001004bf48002c0804ded0122e080a208001bb018fc4801c080060d7ccddc803808025130048f48028,
  0x806e8900ae0c815e025138041493d49001ce08002e3007e2c80180810811000524800a01daf000060805171001284803c052d64000c08007c90442a4800608020e303aa88802a080c77f007224803c0876a870001a480120ae6a800aa04819c002e3645180072611cac000208002093447208066a1a8e4001608033cb002a78800606dca4004808037a9000a74804408053230067fc805208add0b000060802041eca0000403406800140811b63000c7080040803b230496c88024023ee0000c05da9800540fac2000120802a010bb79480120801fe10e82d880680802a9d002a28806408004693162008092030124024c02606c004c4011b404f20800fa70e73d8801808001fd09c3a880726f8eec0032081997b000250801e932cb400040802479011b8c80d20801231031698808063dbe8001c08788f3000030802a080064d00a104800208052ab0023d88042,
  0x2315d00066bfca5400500803cd100043481d2080023b080025f00690100900671a00056080e1e500247c805a0805b0f000280803a080277f06c0e48050458e34000a5229180140088c5800161ba29c001202c208005c0887b5100005081800801867004d9080b4080134905537880a81142f800342e191000681cad2000be1900ec006608003fd09517881e208442610000d482ee0827af90006c88034cef3d0001208008f9002514803005d5ac00362b0860001808002cf017370801a080057701054480280800713174c84803c080029308002dd01c47d01280e5574000a080037300f870803208002a57d614480280801e4904932c805a081d27900052880120661bc00b60800e5900638880ac0802e0701e9c0801a080034708ea5c801005d60c00060802185001c20800e366a84003a080042d02a4b0802a0801f9d0037ec801a36c478005e51f51c00141d8b940028,
  0x80014b00ae60800e0800137080026b011d1d00b8045954019a0800ef9001460815a0802eb100969c801808005b33569c4800208399970001b88016366aa4001403493c008a08019490613f080ca0870b950000cc80ba08000670800071049249011008044090059d88190158628000808000b5015038800a215694003808057a90033d480b215bd30003008001d3a1559080c2246f5c000608106510028a0804e01cc7c005e1ba5d802180800e21394058809c0265a001720802f8300ac2c800ed324600048029950015c08001d307b48880462d4f44000608001df01a280800633d2cc007208001b10483308006237bac00020804357006e8080ee01e21c00e6082019700020880ae05f0e4000a08004eb0b9628801a0bf7ac003aaebc40004208013bb31cc4480c2300e48005e052be400e4080038b0b42948018098b77d00000c80ba1b4d10001e57006c00a2,
  0x805f3b015ca4801c0802bcd016ecc80cc2b883400c208066f5000b08814e080247d000ad482580aee6400d8080116300b31c801a59e108001201c81c00be08002f500dd2880c608012bf014ab480320801b23001658806c094bed300002080220800fd949effc823008090310002a480120800095080050904a12900042b305000ce0826b19000adc801e5d1ee80022049b0c0006087dc65000078802039f908000c13751000423b304400b42c0efc038e0800025074568805c08162490018d0804e214594002208026650290108026b63344002e0814009001668805a08031910032ac802c08000bf06c65c803a08001a30160f880b4080002f99f660803c0ffe880332174ab4000607c70800040800ed5015cf0807e23082c000805225c00760801ab90013388036080325902586c80720ca9c8000e080a5dd00cdcc80161f242000068460840012083de7f0001b08048,
  0x7a03b4000403bd3c00180803c8500159c8024080245f00078c801a08002c502537880281f402800021f711400f0084c7ff00016c817e18c58804a00871d5500009880060800551132154814808008c302c45480aa082fe97000058809408002ab0649b08014124e68002806f888002056bfb80006081015900545c802806bdcc003e080d3b100082080c60fb44400286f162c0018080136912d53c802a0814bff0000c0800808002b31d9210804c2191f8000e959af40016080dc51003db08056080842501408c8028080083f059ed480120816d8d001c50800e0265dc004c05363400e6080457d005e90804008469000b00802753000b5083b8080002b6198608050338240025c4b3ac8008c8a847000040206b8005408007cd12f54080080a6630006442b148001801ae6800060804fd902ce5c805c08013910b4a348012b3641000a2,
  0x28be9800221766f40006080018d191a4880120801e6d04f2e4801a08003e53c5e9080103c22500014080f4a90001a881480ccd3800b652477400d83f145c001c764e5c0068080692f01d46480340807b0100f1bc835a0dd0580458080183700689880880800397003f4880200805281012f28801008051d3025e48800e9d31ec001c080016f013d1c805008001cd080043f00bedd002808186950014dc80660802ec3000fa8804408025970038e080045ed3e800142546f0004608081af001794804e0855a800da0800a5705f26c802a03530000303d86a00030111a4000dc08275750002e88444080017f0f5a00803008025b1006f60806e087a52d00002c80065839d8006a73db7402dc57be74000c032664005a346260000e0bec03f000004800c085606f000064804e0802a5f05ec30805a188084000a109968003e029af4001e36a01000d2,
  0x80018d043bc080080800bcb04f1b0810601f4dc002016cd3c00101a4324004207e9c000060803ed7055a64806c0800f2500342c802c082f03b000074803c048f8c0034080284900159c80129c70800006086efd100006c80541daa44003e02e51000420804207000fdc801208002692553688052080902500a71c801208004071bf7e0803c0800313040938801815ee98004e0800e8f01395c80de0800a6701f9e0804e0801d7b001464803c0cc72c000e0802a250416308046bfcb5c00127524000014080149f006c68800a08007516bd54c801a03169000520808db5000c6c800c2b0a04003e0fdee8005808005d50896b882760805c050131ac81d626353004240805c51000a98803008002ef005118800c08057a1007a108026080015108002230d726d001811aa9c003c8a06a4004e8bc4c000242b43a800520aa0dc001e08004c7007f08806e080119b00f1048072,
  0x80850d000214807e63bc80003c0907e4300002880dc0800935042090805408001c9008148802c1208b0001059fd90001a080824f0039bc801805ac7c001e08054d1003bf08036136f54006a08c4f0001405d6f80102055b34008a08001cd078190804610b0e4009008012d10a5e04815008006ad03d11c80984fbe4401900e9ea401fa972b80001804d510001216dd340046080002b108f6080a80826e69000bd0827609921c007e08154d90035288014080296905e340804e08018df04e74c800a3bceb000082eec8000460801367002e2c803018510c005043091c0078033e0c00340801d6900aadc8008080074f061c6c800c08019cf02281c800429d44400180cf444000c080337906462c80508cb75c00180581d400ba9674e00066080017b5035f4837808003a90047cc8432ad63c0009c08082930097188064,
  0xbf5a20002a08be7ff00002c801eaf547000a6411a2c0318080064131b08480d2080125f02c850801208000d3080018d0139d500260802291021580802808003df0939f08002080b903000bcc8096080003d5a8c008070082d2750008a082d208004270057ec80760800abd07be1080080829c2d000280806c27c868001838a548007e0a70a40034080026b0800295014425015c0f1d34005608008bf065510802e0805cf900387c801e0800463008fe8803e0357d400061db630000c0801025001928802a080548f00127c806c0800bcf035f5c8040048bc4001e08054df015f30804473c98800fa08001c90185648066080010108104880960809e1700234c84fe403560002608000d3047e64801e08003d7328e0880280dc8480044414340000c031da8000430f8a0005008056ff011900803c993508007e25fbac0028080001d0a14b4808408013af064a4c801a02200000180cd1b0002a,
  0x730344000ed53940006a3ef31c00021102d8000c0627d0000ab95e3c002a0804c7f02b038800808000bf08000c506b3a9001e34b0f400948f4f6c002a080100303a860826c01b93801240800815078900812608003cb01b27c81ec955434000e6f28c0004cb7478800ae086179f0000e4802c08049e500055c805408001670475c4809caf3cc4002401baf4005aa49b780004080055d7f0b90807813e1e00014082c0d5000998800c08000b5086060801e0805e39001d74800c900cec00a20803c35007c28803c6de190001208002e701ffdc800c03d7cc00180239bc00342527a400cc1452240176080181d0b61f88010104778000808004fd01bab880160800fb300b484801e0804cfd025320803803ef3000cc0458c80010080008908000df3cafc90002080166f006974808a7db360001eb5cb4c006408057470016bc803e,
  0x287ab401aa13df8801f801a6b8006608002330207248086400e10001008012b5111570800e01bf3400060801cc90654c8800a0b949c004808042730080c4801a0d1890009a08017f300270c80140cee4c058e7f42a80006042e1400180e3ccc002812b25c00ba043698006e08021f5005f3c801c1a8e24004204c620008c7e50c8005a02aebc0036082737d000448800a1668e40006157998005608000ef01d18c8046081dbfd0000f08030080003d080013312e251001e080d0810002f480660801ae306e2f880680810765001448802e02711400442236cc00460b0628000608008f900b6648030020fdc00b603e050017208025f90186fc826608001c902bb20855001cb00001e0803be30179f48018080b5010008dc8002080b5af003050801008006834b393080140985113000028802a22ae7c0042aa7b50000a,
  0x51056c000c0803e650011b4805e082d97700049880fc08000b508001d30e8f8100c808018e5032410802a7bd42c0006080021d07609080041baed8009c0a1370000e081d7850000ec8060080b6470004b480d604ce4800aab0b40c0046080051100643880082c4d180028079ab8004415970002e00802e3300b64081b80803cbf000a90803c08000350d43a8807eb30e8401d4322cf4003c08016b50024ac8010090b151000024800604d670007a080fad9001b04802e06ec4000360ca37400240800d2100f60c8066025bc0000c0c1f08000808002ef005938800cac1500001608025730025ec806e0808b1300086880040909f000060800d1300192c803808003130247fc801601d7d8006c0825e23000c308014020dc80070080018505fce88024596e2000240dab68001e0802a6d00e5bc804e177600005008020a1012be0803008008f907d500812a,
  0x85d6f50000b0810c08019a3001338833808255f1000698804608005290116dc80740673f400040803899002fdc8042682ba8004e03990c00360802351022680800c063fa8000e088ebc001e080049d00ea508064628ed80036119fc40012081a6c90007f88062cae28c00520acad000120aa6c3100000c8054d21b84005008026810052cc8042080413300266080240800425040048805e08029f30389f4806e080046901b28080b4028928000402d330007a0b8e72f00000480649061bc00c60801391013518806e1ac77c000c40b41c005e08093950079388024084a5490003f080120811cff00045c812808201b30000748040082156f0000fc80de080c149009660851c9ea708002608009d908627c8022264ee800441bab50005a5fd7cc0046207f300050154db000120760840016061fe00056032f74003c56c2940018,
  0x8010031bd344815008050e30082ec81aa0800191492c3080e40821ca700046881260800dab00276c81220816541002528801203a444001608013d50108188050069ea8005a0dfab40042081ea57000470801808009ad0059e08016080110516f3a4808603f6c8000a082523b000d8c80502b9934005e22489800d40800e1772085080363c803c002e0bed58015001d35801ee073db40072085512300024880b40800f25039ec08084081f10f000898807c0e6040013e51b8a400380801607172b8c80d20809c2b000650806408013af002e3880e63dbd5400fc2dca6c002808056f302d74480120819afb000270801808055d902e800800c0834d510000a8805a8cff4c008a080060d0255608050b3a9800030ca1de000460803aa904d79c803c028c44003022b48c00422bc0f8001acf39c4000a0806d310082508014024658005808006ad007d888284,
  0x233ac000c79896c00480800b9b01454480540ccedc0092080f94100515880960267040114c41f44013602cf88017a1fc4ac002409a244500000c8008081451f000754802a0b12c80006080a65d000d0c802814f58c0018080003d0e889c802c13033c000cb0395c000ab97a0800b6080ec4d003ecc801208001bb03f3b88012080a693000824807c080033d00ffcc806208016cf1adad880e8aacce8034e0800b472823fc81821bb018001e4f28d4004e04dd8000de080005908000bf06ad8d000a08002f5670bf080060800be9002db4804e0801d7b016ed8803c0800a6f00a770807a53ac8c00d203b678000a029784001e08002e30084a88008080137b0c2dc8800c080092303188081203721400022054c84002a0a7fb8004e730b3c0056093b6000a038d4e0009245181400a608000c1080022d0834f1006603de9c0150,
  0x818f49000d7c80060803263000ad8807c6f4680000603f9b4001208002c5076ef080264de52c00360809bcf0004588022080ea6d000d14811001c2dc028208004a91a74f080600902e4b00001080284feae000380816ab1001c90804c32539800545784300108080c1190007e0800e083d47b0000c480e2b52780000224a43c00287feb94000c2363dc0012080363b035250801827b9400068100025f00c8b0809a08017cb02ea94808a23584800ae09a8e4100000c80240800a2100f6548080082c69900011c802a08008ef008cf0801c08013ff00556880a40367300058059880007a08008bf00be7c80280811a91000f6c80420800425004f98812608004cf0056dc858e080017b0800251012a51000608003c7011ae4800262fbc000060bbe225000004805a080008b080010d062c810022393d4400cea287e0000408010912257f880c8080019908bd78802ac08f5400060502a80046,
  0x817e310001bc805608001c117f4708022080eae50015e4801401991c00520340800018080224b0a9ef080501542b000463df8b40038080d59700026c8046080915100d368803608008cb00843c80560800c7718191080480823e57000e80816608083a7008afc819e080062f007728844a0287c4001a081c3910000d0805427b0d800341cd3a000b40800ffb0011e8801408042c5005e90807208455770000ac801608006f702fd0080142fe0b8003a0801c3d000a2c80de0800095033d38802c0c30b0001803ab20003c0962180006049fb400540802441013c9c80cc307c34002e08005cb00b1008002497dd4000ad9276800020804fa5000ae4809c08bd140052080067f0215e8800e080247d002fa48256080015d05ed4082b2080155f0073bc804e040ec0000e080013912d80482521689800016035fac017c32d2b4002250b03800363c9c9c0014,
  0x8026dd00061c800a080048186f580803005406000144e81f8000a080e2430001a4803008007cd03953480b00806a9300d09483ee0233e8001e08040b7002904804a080045d08006fb006509002430dc70001c09802b10000188014080085f17db5080420802291000674805e805bf0000608005158e0fa4801208004ff00f3608042ad940c0018b01e4c010e080397d012e7082ee14280c007e0801fe7098a48801408090230002b0800c14fd98001e080018503c35c801801cd4400b88798ac001401bd0400161002480018080148d001758806808003a9005698807008806f900016880d261d6f400200695bc004e080006d0d0d6880120bdc6cd000004804c0800595011c3480b00f332c03820803e650565f8805c08001af02369081f84631e001d46676b80082080057729b14c80060800bcb3d3488803c62a630001a186524000a0543480018176b68001e,
  0x814243000ae08014246c5800dc08000590800107202801008c0800b471246d8802e910a340198021e0402c6080002f170330801e140e0c002a02adc0007c080268f0008288020080269b002698805a3d7e1c001e0800d3d00bd38804616c5240134080653f000d3c81620808b0d0004a081720b89a400fc9cd6a40014080060d0d95f480040818b59001df480060501480014093358900002080303d4240005805c49000d2080089b00f47481e20800c5f4b57c8806c04a510004ea4e6f4002e080635f0262f880361ddc6c003c08115ff0009cc80420800397013350800e253274002e22add8002c08002dd1b83608220026220006e04cd0c0042c98000004608020ed0c85d481fa08005cf002c80801002ec20001e08025cd07a1848008080281f02bbbc805e1c59d800660803d3f0004a4813408008e100223482d021fc2c00600809ce300127c8018,
  0xa94558003c40d47001e617da6c01aec7fed8002a0c09cc0086072fb800580512b8001208036e30006cc8050d46ffc000a01f86000020803209002aec8028080006508000890d05550042080e1010010c8801a116eac00243bdc4c002858569c0002938828006a088252900014480f60831067000738802c08000c10518e0813c02a3a802240801ebb0626e0808e412a340056149308000a0561e4002a0801229001ad0802408278b9000a38801a51de2c0076062e68007a0552dc00a80812e2300043c82a6080024b07f738801c054f00006e02a35c000a0851e63000030804209d4a3d00000c8074080107b0d807c809a08002dd0bbbf081be22bf8c000a0804a570041a0809601efb4004a08003a9084d60803a0805125001254801e08006175d0450803208028db01975c80ac080d6d90030b48096080d933000108802c08008511de8b08028,
  0x80092309dd5c80105ebf0c000e32a790000ab40d2c000c0867c2b00003c8018479f7c00240801b3700468c8080080096b286db4801001a934000e315d9000549f969800d20801b0500749c803a080017b00b6d080140806a37001e2881440800751038d20800408002390a2138802a0800119027ccc8008080029502300c8064a2ec4c0060037b24001e300e1000a808000c1b147a080300800e3b18ab00802a0801b7f00ba9c804e0b33d0011c3c19a80126080013d0106c4820e081ac9500045081b20800233035fb4811a0801c2b19a16880d008012b90029e8801a41c3ec000a08016bd01ac1080600816b17000c30800808012470695608004120708001e26c12400028df93800063274f400220801843017ec880061de1c4001449be5c00465acaf800e4080011505340080601224c000560800dbd1381fc82620dc41001ee0809bbd00584c80c6,
  0x88330300015c803c08029210019a4801a080069d0362b080643b21880008139928008208ac6cd00005480980fd0dc0216082a6530002d8803c080015b0325c081b46a75f8008c080280701c9c0825e08020ab0111d4801c61e4ec003c08005510ac68c804806a8240018082d1b100015c803c0965ded000024800803a334000a081be7b00109880260cc9d40040086760f0001bc80ae7428300032080524b005f7480221a74380042088414f000084805a0800a6100219081880800e352a8d2080fc08001bb61b4d880280803347010fc8807e080258100066c803c08007512fcd0c803c082b883000cb48038059714003c175ba4002e070878002c08003cb4323708078080001fa6efe0806c284008001008006070dc5488002080134500373c805208005d5003a80805acde57c0006081397b000840802008243a3001180806625f9ac004e08001af013628870808ad180016080022364d5ec8038,
  0x8005271d443080340803307000c48803808021b3000cb880fc08172e5000500803a15153c0024d101540044089680b000034801e08023c5044380813208006cd0050fc801608010693295b080f02fa7b00188023e00003048dbe001725a657c00c805583400b82c41bc00d208141110025c882a20800b9b76660c805408007b5d5c8e481c808005cf01f0e4800a11a438000e0c18c4002e080013345ff90801808067df0067e08038077c30000a08009ad0030cc8036da79f00002055ae40022081e9110004c8803c080279b03fa50800e0817113000314804e0805fbd0109288084c8b3f0036c03eba80106419754004a13c208002218ffb40090080792b00744c80ec0865e4009a0829e61000a38806c08004d501b7b0800c2d45a800024343e4001008004090fefc4802c0aca84000608003b30228d0800408018df0014588018179e38001e,
  0x8172330008c08474080101f035048801c08017c90010208018045ff0001a0223340004080835d00066c801e08063eb000378805c0800fe9024dc080f4080009708003a1026dd90188080025f022088800408007bb0bb2c0802421f6d8000808000a301aca880360805c1d009f1c806a3fca68001aa06d6c00b4020edc00040f932400141e68a400060e4770004027ae3000180397e0005a09d5a1b00000c801e08001cd3f6270808408043cf0020b88014430a0000ba080690b003df4801c85fca4004a455b4000ca080c2930007d484100800d7906ca1c801808033eb0522ac80040f581400b4080002b08000592000f5001408029a101033480d02bbf2402600806c1900fe44800a782970000e083a38d0000ac80420ba010002a637054001c2e83cc0024081ad1900020480080344b400dc1c422c001a08075bb000e20800408020fb03fbe880080800dfd002be8803c,
  0x80013308001f70182110024080096b005dd88084080063d2ce020803608029690204fc800801eb8c000c32bb2c009c08000d3386e048036316a380018581188000a080480b0089c4803c0809a57000f84803e08009890e7d10805a08010b108b18c801ea17980004008005f30459008038080006d0552d0800c08711850001d882da1594a4008a0802ea5044430805408013810012d880740800013391160806c08007c32974d883420802795010844802e08008330c5d48803e08006df00413c800408000b55ad59c80380818a910012d4805e0715680038067d1800460803edb000474800c080115900f90c809e0806c670003e880a808004fd004b388022034d4c001e080541100097880060803b5306b064801a7a3698006a080055dd161cc802a086191f000030804808007e12c6220800e0800805122d7480040387e4001e0800d850cdec0809887fa700004080ac1b0023b8805c08034ff002990804608003f500ac4481fe08001af8052788104,
  0x1b41400060821d5500121880060819c4500029480b40800b1b04b0b4802608016130078588052080030115d86c80260807489012478807009d4b8002602140c00405907b4000c0800065036c3c801a08006f1230230800a080013903da7c800210ae48000cc24ec0004608005990324fc80185d5604005a02dcf00054077fb8003cdb5af000482a59a003aa0c4b5ad000004800a08019450359b8802625c75400726824f800d2254d7c002808001a559f60480bc08009ef02fd5c8358080077900c4bc802a08033c100331880020d966400121f6210002209738c004e16b2d0005a0830e6900042c80741abbbc005a0801b41000d408022663954004209c4f80020038338008e08019db1ac85c800608008bd7055708002080001f08e5bc800c071aa400120a0cd000d2896df4007084c084002608005e7106d0080e8,
  0x800c2f00e80082380e5710016a080059511ab748028080204d0011348026081cec70015a0803c08342130000b8801605583c00183837e4000c05a30c01160806f610015e8802a08000e9080017507fe7d005808000df08cd3c802a3fa6b000362eebdc001e08002dd0215888194afb5600334080008b01b0d88098080263f085688805a08002dd1b5f4480341ea7640042168318005402460000320812ac70011848012080000d1218088096080871f00f80c803404ee7c005c080047f13543c800a04a77800060e58e4000c074dfc010a08069df01b2e0802a080044300f58c800422f17c002c03649400242e38f4004208004eb117ce080340800b0300394880a20e300401fa0801e71114f4081a20804eb5001a9482e40d9edc0082080371b0033f0807a20c9d4007c06117c0038090d6c000a080001d1ca3408020871300000a080348b00261c8024,
  0x8032770801b4800c0800abd0026f48078080a55b00027c802c08764ff00004c802807d0340042080069d00be68802605ec340106082899d000060800e043a1403161629d8007a4a64ec00c00801b31020b9c807008038530234e4803008300350000cc8020080026b5da89480240800da306ca8480040805a1100741c80780804f7b0163bc806030ef1c005450100c000e080047f08006530050e100460800b5d01779c800e08137350000e8803c100001708000a321b0014076080015b4f8954808416bedc002a0590580012081642f0011c48038078bd406300198ec00a819f29400340839f61000054800c0848f41000324801202cbb0005c08001fd00de988022080035977dedc800c0800745027aec801e08001f700bb808032100aa4008e312c00001e46e6e4006c1b077400540807e71002a24803208036d10004a080180800713006dd0802e08030710011f480300812337000e34802a05d1200050,
  0xba9bb80026104c14022c0749ac003624cd0800360806f7900026480260a3160005808022730026d080020806253000244802a08044530026c880520800737003474806e086d30f0000388096080189d00980c800408046b1002ba4803e08074b10002a880040eb4a0008c080006d112658802e0801237035a0c8026080005308003d109ee61002a080015b00c3648084080c14900022480e80bf55c0180081106b00027c805605709800a60800133053d5480440800827002974807c03372c001a0800b3f014738802a09bf8c005a0815a5500014080120800be90098b4819e080049300f5e0805a080013708003cb041ecd024a093de9d00001880060c159c003c08003fb003b648038084277900008c807208be2d300004080ee03b94c00481c029c00244b371400a2a76e38037805ec68000e080020b081ae480820800dd516cae8802c21cfe000062f1a6c003a08000e30433e0800808005db0048d08052,
  0x253488009608000d308004cf01e6cd001e1b3960000c08003cb057e2880240803299004bc080e054d880004e11e1e4002a08000d308001370449b100b2080082707dd84818808000fb0e0a8c801c995afc0026080ae4f000538807008066cd008ef8808408005a71c503080aa0800f0b03f7fc8160034974000892c044002e04bb70007a080d9f100193c808e09b3a0007e07b21c00a2080bb4b0001e080da08004c10112dc8042221e4800460f8e14000e080114503ef00820a0805cbf000dac805228c27800380800af3002128804c03b94000080cb7b0000c20bcd801b607f39400a01c650c0024081c0030002f480181c170c0002a382900028ae816001e00f7e600168084005700033080180802dd30094e0800e0804133038bac816805e2940066080317300e548806cca3b50002e080078b35ecd480140802d890010c480485fc95401ea,
  0x80015d01a6c0802a083568900006480168052c0003c3de948003275dc04001208000ad1ce1c0804808002bd006710806408118210019f8818802cab800780800067023e48c0220808f53000d8c80020802af100e1a0801c021e28006e080078d00558480541867b40006083c91900009880040e5c500062c772fc022e0939fd300001081ba08000e90b0bbc80a80c525c00f2080085f008db8803408001851063e0806c0800233020d78804e09dc84f00000c80680bc9b400342302d400bc18206c012417366401ee081e00b0003f8801608001a3062f348002248068001608008f50022bc802408017e10357b4802c0805789001d4480780801505005374802e0803a6d003ed08008080448304688080360c86ec00c40f5d24018208005c91dab4882ca080184d1e2fd48088080ffef000594800e0800a21001688807008000c5480be8802630d244004c08001f3015e4c80120802735000c60806c,
  0x9f75e0000c427fb8001c0803341001d108078077a60003209a04b300001483a208043af0337e880280560b8002a0803ec901155c80120805c1d00069080260801237001e04807e080023b009de8853a08002cfcf3f94804208004cdd670308054082f87b0006c8802a0800e17182c5480040281dc001e08011ef0012308042051a8c00122b1778001408001df141aa0801004cc800014088f3710000e88004080063d017af0801e08038dd00575480140806ebf005054801603054000140801d39006988804602ca0c00180833115000054802a08000df08000f1011d79003ed66d9c00165b3fe0001801e2100024080460304894880240800acf08a2a08162029a9c01da0377e8034e08001c101c734804e0521d0005040fbb0000608795c0018af780c0028a03ca400020368c0000407de9800d4019eb0001c080059f038e988018080062b0926288074,
  0x8181990009b8801e0bebec02440861f7f00006c83c608013d9094cf880f0084abed000048802a0805d79010a048012080158f062190800e0806f65013904808a3a2c80006408c55b5000078800804505800160808e7f00eb8c800805714c0036080007f0760008048022490005a04a8fc002408005d100625c802802628c001e080013708001b70fe089007808013c3003f48805a0efe5c004402659c00e80803b7102d99c800e09ebf000309ca010001208001c929b274803a081ab13000198828227c75c002c080448f00c604804208001750120e88028a89dc8002c06f2b000902c0ef0000486d4f800fcb7cb7004dc0ae6e8005a0f2af4001611695800087371b8003c080274d003c70802808000b5c972c08006083af5100009c80084258f400120806dc10020808072080512302b15480120801aff0b4ea8801008008e90079f8803c080043f0070208020,
  0x8081df0007e8805a080013d028d6c801c083435700006c80da08008f908b6788082253cbc00a4ce1f5c009412198c002a03de90001a08055b10212b4816c080f13d0034148414080052900483c80ec0377740030080062b0d4d1c805804ef0c002004a56c00660800425010aa8800608206fb000f8c80460804a2300465080120800f7f01e0cc80142e2eec009a080d7150012f0801e0657b400080800293b8f13c80703b40cc01a608030cb0689a880fa0800f53097c14801408072c001c13b96c0030080022d007cec802c134044027c080150b00224c82320833e99000570804e080229f00f12c80260802b6d003008804006b718001a09d21c001004fa7c00785c2a04007438f0cc00460a18b0004406b4f800de02795c00541f9e5c003030a114001037abd400cc2125a400420524e8002a089e8d300003c803e,
  0x84dcf90000a88020800ac800240cc010002252f674001e953d3000743736d800a0079608080a51042c002a0800293006ea0802039e620006608004b1027334804008078dd00a404802a270600000e076f4c00060c6188000a0d2b04000e080083fa1d508804008000470b014880548b1580002a08014e30d335c800e080030530dbb0804808000e302968080542d795800120804135001594805202ba10001a0802c8100067c80043debdc0008080055106986c801c080729b00bcac8026cf9940006a08003710a05e4800eceaf1000a6080254f03321c845c08004a902c0c48048080463902375480025c28c8007e080f0bf00080c80360802c410005b0809c043eb8000a080094901e30c80da080daf50018508016db252c0054833db400c67302f0006e100006b56e6c4801e080242900db5880a808002ab00c6e880040800551012a808014,
  0x997aac004408220df00019c800c0877cc0064080831b000d44803003f954008a08000499f2a18801801b588005a080026b005bbc80620841a0b000200801e080041905eb5c80285c316c006e08064c1001198801c08020ab057120802c064828006c08061c700103080960802f5100a98480b2311be000900800a130271808038097450001864e4a00036080464500089c8042080035f163630800609d5940082391f20001201f3bc000214a398005208008db24111c80aa0331c0000a02b61407560800821434400801408001fd8763388030080c979002c088028080261506ba7880240851173000060806e080055703722c807c0802e970029ac800c9c67ec0030060cb400020800377006d10800427232800620b91909000004808208000ef08001f7010bc10006080560f0009cc800e0801eef009148800c080051b35768080d8056270003a3acdc400480803bf5019884802a,
  0x2629c8000e0817195000454806041cb6c0064080031d0050f48078080010d0227dc80200800925005c6c803c080023b08002b300dbc5003611d52000dc08037030005b88080084561f00018880b43800002c0f90ac08408034370017188006080080549b754803c0800101017c1480220801f39128730800e01cd6c006a0800281097440821808000d302f3f08102093ca4005408006790714148016087bcc7000108806c080003b0421e0818e01fd9c00be080026b2ccbf88026080485500073c80165f5050004e01a97c007408d9789000074800a0879765000198803608007c90049148006080048120d840802408001190ad0e880140d615000580804955001320805414ad38008c08019a900a5e0806c08165470008988234182e60000408002091656188570bbb6d8003208f69c002208087b300075080080806ac900238080240802d4d001f28802202f7e400740805e1b00032c80520a7d780014092540005e,
  0x806cf501317c80b60800dbd00f0a0800a08200f9000924802a0274380024080001708001510efa310060193d10008a080040f009dd4807a06c628005a2aa48401c008013d9007374808c5b1eb400de0800b7b270260802e08008a50059c480b4080033d01584c80084b013c00841ed804000a080006136489080a808165f70011a0805c783d18005a08b08df000014801c08004c10128948048080006b06534c80d2080595d00ade8826c0813ddb0014508022029994006c0550440032125a50003a08001d39ed93c804887744c0150080a03f001e0c8014085304500014c80060fbc38001206b2fc006a5012a0000e080aa5d0001dc807ea44f380034080006d0299a0834808001f70357f0801e568d94000c0a3df2b00000c810a97bb6800420800dff026fbc800608017ff003bd880580802975000a388036ac368c00421735f8007e08006f10b8a648216a825b0003c,
  0x2d192000061075ec00a41f30f4002808004a90ceb1481560802bf3000e10805c08009f51f11c8803a8dbf1c00200802a25000b8c8016080058f2473f881ac0802309007ea080060a00e400be080314b010398801e080dea1000c54807402c864001e23739800240800139033950800408001d302c11880500801367093f98806a1be25c00660801c8d0033788278080004903638882620800ab5089dfc804201b030007209b66400082bf2bc000c08038e1001744802808002830076bc8008172afc00d80800b03003e5c80e80800607129684804e03cdf800560353bc00e4422314016e1bbc98002a02617400120800371014b60800a4de85400240af0ec001a05fc30000c08009ad2076e8802e0800fa300552c805401c4ac00500bf294024a080006d32148082de081f38100058480600804e8b0057a4804019da24000c0800dcd0012548090,
  0x135678001208075e500d374804808002e30247d4800c080efad0001148042b24e980024080094fcbd7b08080080058f020410806008005db05a0b0802a5e94e4002a081ca470002d8806c0803e0f0052d080160869bbf00009c800c0800cb527c90c802422d5bc00725536800072080084100d2fc8006080a061002eb080180e3460002008317fb00082080400800409080047f008b21010228443c004e080044fd2d200803e028ea4026e01f1e80128080249b00408880120905835000044801608006653214c88020037018000a09bd1f300000c8080080fe4d0002bc80341235340062849568000a080061787396c822a28cea000b2080597500393c801e2d648000140801475000cc8804e3c3c8c006608060230152b080600dc0900004080e3e1001ff880502ac668000a08018e5007dc480bc38fe3c001c4053fc02ae2d224800640bc5e0015801f5700028,
  0x802ce10186c88106080135700195c804203a60800140801da7001b40808e0f4074005c080384b00740c80a6ce7ae0003609b6f1700000c8038831cd4010e67083800041ce1e000fc01c4e8001803da5800144e6c10002408008db0092c880c60806c35002a74801608000e504b27085423d9e74003629eee0011e30d9140078086c0400662f6aa8000242563c0058d692240066080632f0175c8801408021b302be4080580b4ab000060804e4f00e5bc800608028c107372880628a146c00063afe9800060812b4000408027b3006d8c80de080064700250880181121b8009e32833c001608001df03b1c08072082a9e90000fc801a0831fa30000888024083ad3900032080520800047101004806208019cf008318801e08000830477d482fa099f08003a086e9a50001a482a208001eb15c5b08120042fd000ca0c000c00ba,
  0x4fc790005802bd40000e0962140054026c5c0010080075716e5ac804208001f7052a58808008000c7035dc8807c08010514c182081223e788c01d208002d7017e98803c0800af11a2c80801a0800b2907bd3c80820800ffd37b858810478a9400010080286700f1e0803c08008410073c880180644b800622f9ecc022c0962059000024825a01ab5800c60b6e1c00040821f0d000b9480260801c2d1d4e08801208004c1004a1480180800125017434803a080007108000953318010050024c2000400800ce50406e080da0820cdb000bb48154080bdef000abc81020800f43002580812c0800d3d0019c880180800d21012588803808006410033b88036d84c9c001210613800c01d531800222618f4002a08256bd0001e0803c0800d3f0047b8809808017d50042e880c6027cf4007808003f101c8a4810e87d16000c0080065516cd208102080006b05990c800a080ac570008e8803c160170008c,
  0x80970f00864484ea0f4d28000c08001f7045000801e08001b13b22b48012452ca0000215460c0054081201d0024c48016080008308001cd0709690068080023b080041901b399011e32193c0152080a4590045c8805a142b74002e0800cbb5fd768805408000c50886208024081fa6b0014e8802408003a905bb3080200360d0000a787dac001408026c9006d1c804208006b9074f30801e601a7400040aa7e9100000c805c02c62c0022083e77d0005708084081e461000168804a08018eb000a34801e050a0800248f615000047133b803b60800a810aa38c81840801e4f009c0c806c04ca7c0020d19164002408004eb054d7c808e0b632800260c25fc022c0807207000d14810e07e16800360bc13c000c08051c101f20c80140802c0f01e67c807c42afd4002408172c003276d4c8001e080424300a6f480d24e1fd8031e080067f006f1c803c02909c0072,
  0x800167080042501f5210024080056500b60880040768f000c8035440003c01cd7800a85793280030080244103de288072080f11b003ed4804e053f08001608004272302148080394cc4001c08000a702709c80728c3670001818a3e0000c08001bb4ce9d8804a5d01dc00780faeac014408028c101f79c83d608000c55fbef080120ffc5400780801a3f00087c801e0808fad001500806002cac00006020094001e08006790205f8802a9b85e40026090768f000028800a08092b90081248048030bf40156096bc11000018823608018e5007f948036080637d0015d08024080178d0115a88036d45624003c04304c003c080036d059ad480420347d8000a080357b003354800c08008ef2163fc80c608007f741ebf0800c1c3218006e1467c4001603add000060800e8700daac801401defc0034062fdc001408196d3000724802408057070167bc809c,
  0x8011a5010a80800a5c073c003c080acaf0004d480180843fe700006c812e0800aab01d8288012128bf4004c0803a6d0078cc8002080018d01137880460801a2f0c6da4800c0809a13001524808a0800f530647d08026080403f000764810648c1c800c8034198005807b2b802dc0802ba30866a083200808aa3001220800c0e385800240800a8500950080780808d0002215072c001e080003b544d7080380801a87076ba0800a1f10ac00720280f8000c0807ea7013d708018080028705f22080860802f4100b68c80820800c5b0016b08098527f200004080094f004ae880187586e80074292780002405acb8012c08033cb0024208058080002f08004cd0c1a110066090c95b000054800e281b78004608011690c0a1480021219e800ea080364f00061c80d6080024b00f73885484bd408003c080089b0631f0807008000350529b0800608009a9007884803605b5a8004e048e04000e,
  0xa75900004085878d000048805c08000832dbdb080040daaa8001a0803c85036d94802808004a9410ab4810295ef8000140d3a98006408042070003f0803805f8a000181908d0008e057fe4000208000251cb910808e09deb400560ca28801de148b6c00060803f790180c0811c080071f038cf88040082650d000b588002799c84002e049bd8000e080349100054480123bcd58001c02da50001207af4c001e08005cb005df0806e0c06f4002a081fb7f0006e0803a08000b308001c9014cad0032080e4cd0040e880a008ce951000018803208007d3007cdc822014289c00b4082581700009c806e508460047408007cf02d478808a0a1d4fb000014802208004692c74e0800608001cd48597c802c2138bc007e81038000ee080004f0800679031b55001a047a10002e08005dba2597c8054080020b03b3ac80ec0bdf74003408006ad00771c800208007570148b88054,
  0x8002e35b575c80c6080fbb700027080148e0b8800227d2b24002a086b0a70000308068080083f1c7c6080240893451000058801008017e9024e2880de31b18c0066312ed002e89abba0003637b00c002608035770005c88012080009541fd4c801e080831b0076d880044381800038080091d0091d08042080470502aab480600855bf700008c80760802443000ae080de08006850837848002080bbc90016a0835408009236c5c48801e02da5400420bfd8800780e0df80166b1bb5c000608012bf0341d08006084f46300003c80020963dff000020801e30a3e400280d9f8c001492da84006c45b53c00a208019fd000d9080704181d00012080dd170004a48006040e000066080011b080017501ac35006c08013430033e4835611ed5001180800095128280800808003558da450801c0800377222a0880503cb7b8005e080017b00cdec824e5b12c000a00800c730420008098,
  0x80634f00047481040818365000c1c83ac5bfdc400120800a61004608809c08117f70004508030080188f001ad0832653734400060801fd3162518804cd55160000c0255d800140817aa30003a080660be4ff1000004803c0cf14c00222075280024080673f00261080a80805c6f00738080260808b93007abc801c047c4c0002d6fb28000c3d1960000608010bb08e2448010282fcc0008080037103fd1c801c0a1d24003606210001583011b000a6080023b2251a4810434291c00cc080363b06360483e8080150b00192c802c08045ad001abc800c0802fed00091c8018059b8400220891a8f000030801e080007f3a3e54801456bd9c00848960ec004c09fccc0002080037703cf888016080015b07b99c801206fbe800b408006b9021810800c2b741800062d1734004a04f708000a0808ce9001bcc8326051b08001e9546ec0190,
  0x8023bf018a448060085fcf500003c8032080b3a5008b8880fc22c150003c67b598001c0800185020760800802c3b00018053c60001255b914001c08000b50800527028b0d00201b879400a01089fc00203abae4002e10c878004a0817a7d0000ac80a0080456100b7e4800601e2e8001e08013d5056454800e50f470003404c3f8005018f8c800300e1788000a0807115017634800c097fc7500000c8086080138b002a50800608159cb00095c84e60809c7f0026f881900802f41006138815608000c5090a7480a405f73400c6080395b03fde880100c031800140800cc73ddb308018d0f7200006080545300034c80100817ae9002664804a080da3f0066e0803408009fd01e258803003c64800320b815c00a6343d5800440a31e0002e03576c001808597400da08011154cd560800a080009d1103dc80140e13d400520800b6f002700808a,
  0x10171000286e65e0001e0800af106faa4801201dac0004201e7ec0014696dcc0046080093500c3d880900802b97001b78807408005ad04bb00801008071950005a0800c08011fb03046880060809fdf0025d480f60803367000930806208f38401d8080056501d0dc822408077ad0008748010089d5400140614740040037f74003008001cd02349c803e08005170030b08082080412100051c80620800293006dd8840e0801c8b0177a48022974ad8003c0800683177c9080061a7dbc005a6b77b000c2027d84001208567d1000118801c08309a900015080b6080181300373c80181c44d4001e0812dcf0004b88010080230b0b998880980802e030061b8800c080131901f030804c488118000c0decc0006c067098006c08031a900699080c0b7f570005408492cb0003a88114083bc6b0003c08008080024104aa5080280d9320005605e7bc00f60800287d24fd8850e,
  0x8019ab0e338c805e0803e090015f0804e08006df00510c80fc0801843004734806812fe74000c0801549009c2c819208cb0e1000070849832110001f8c5a01000840802c3900134880360800eb905ac1480363cba50000a01d25c003c08011ab00282c80600cc12c004808009f70f8f34800208053b9000650801c08006fb009498805a0342240048080016f012c6c806008863e700006c80020806c19001630803c39c12800040804f190154b0806007bed0000c719a48006e08002ef08006cd00919500a008077d5000234807e080004708000e50f7c21000608017090021e4804e96c858008a08002dd08007370060550048080c0130003cc801412eaac00c4028284000c033234022a24bb7801f8117368037e0e6af400780c993f30000048048080502900083c8010080c8db0001a4801e08057770011d0802650d6440028080b6e300017480180800b9b01422c802a159930003201b59c007e,
  0xd8e34007806c66c01580800acfaa3eac864c08001b7799f8c802608fc7bb000020805ebd317400023ad1e00096233d8c00180803229006de480060800db70078988006080079d0039bc8070080194912702c80444996ac007c08004c1028aac800608016130fc30080680bc4b000220800fd9041d6c801e080128f00c1b08006080122900b9c48012091f8000321d62f4003a084b527000438802c066e5000221904f40096019920002a08007eb001fa48018080037104df048032080040f013be8803608f044001e08018d100d030808808001012559c0804a1949b401ba5fdc78048c540a20029a09f45c00083267dc00402e3b54001a027428007208031d500d784801e061cb80028080079f01afe8800c08008c36290a0802c12440800040801ae31beac0803208161a1001bf4803008ba637000014800c082a2270001dc8030080362302aae4803c,
  0x8cb2c0066022aa000f83c203003100262b000262bf8ac001001e69c00183644640032118250002816f20000480c04b0001408003c7014e28803a424be400d408158ad00021480c408005ab026dcc806e4277c8035a08004ff01ae048052080001f0c61b0800e0801127007c948058052e0c006c080051b0077c4800208001cd05b7d8804608000e508000e96de295001e043b0000021f67bc00404f998c002a080db23000348823002e6a800ea6ac22c001010818c002c08062ff00086c8046d211100026080f1e7005864803c02c824001c080348b000b7c803c0b1abc008c0a89940018097eb3500001c801c08001f7007284803c1602b40002092f8000184aaf700060201fb0001c0800e271219c8804257b6dc001e05542800365cb2840006080002f080006b07656100240802beb09fc48805a,
  0x8002cf00c61c80d822dddc0216080052900bdb8825c43266000b408001f701c6088006859554003c08ea9fd0000548006601f080008111ce800040809c97000b108030080013d077b508014080095f0516088016080148d0670ec80260800cf10032f0801c3ae348000c08041f30003c0805a74fe8c000208086750003f880be082973d00036c800c02bc74000e2d396803fc0a8be0002401eb78004c08002f90800373014281000c61cde8003e699214002806461400260801e9501a390801e07b80c01f20801d890d6f10835a08042f100047c805e0828eef0009c0800201ef2c007606645000060307ec00420817959000240802408017f30009d88068488c780030c921e800a82d42b80028080410b00d728804808001e70eadc880020801b3701c0c480040b53bc005c1f2214001608002658f0e38802a080098501121480d8080035500be8c803c,
  0x34c54001e262478059a08818d1000074812408033d3049c1480080808b91010dcc801e0846abd0004c0800a8e464c002c6b918c002410000ef12e8f4806608005170a0dc08070080004908001f70ed5a1005604d374005e020b0800302c26080050080eee1001ce88066023fec006c080e197003994801615e0b800a2180c84010a082ee790009b0806404b168006e080013301778c809401cadc001ed1c2f800c20850f5300004483b2140d60004a0803ba50021bc806a081b167000a68808c08079ff0007608046bde274001e1ae7b8000e09607c00283095c4000608010f32b6f208006080060d01cb6c80420800115737df0800e08070bb0002d4800640c10800461ca304006e08021fb003980820a0800943001bd480d20804513000bd8805804b618000e0f2d94002e072060003e0242bc0028084f7ff0001bc80a209bc10006e,
  0x4e0ae400100800a9900552c80c0049b9c00362b1d4800300665b8000c027e100012046c8c0038434a94001608003dfbc07f0803c08029a7044958806c08021b5043c2080b608008dd0f4e5c80c6075ef8000c2e987000040833ecb000228806c08008bf01cf50801e0800acf19cfd48012077010013ea7e1c4001a51e7a0004608000c5080a5480e00802159001b04803c8d8f5c00d89ce91404d817826c00e601c7900022083b8b10006248038027a8400400800755004d7c803e08212d500050080580800ceb0236d0808c080004f187e58805208017f5001914804e0801231001098800208002dd5b63dc800a026ca0000208028bb0c3194803c02138c001e082baab000058806a31fdf4006044709c0120080025f007644803008a804004a08001a508007c9009e61001208050fb008d4c80161e3db0000814f80000061620f400d8,
  0x9fa33b00001880060806e89000c6c801e082f6d70000f080443a6cd800725b93640034080683900270c80920804e9b00b88880220805b7900048c805a080065b03834080600800d8119f5008008100001fd429f081e408650bf00004884c408b9f1700002080120800737020ecc800a08020fb07348880263cd9b4005e426060000808006fb00d0708022080193305273480600cd6a400d403fe2c000c63073400103b400c00322e0a180028c769380036050c640074080728f000334803402a36c009e61ea40006c08077710019b880160800c41004b3c802c080064d01c094804c07f3140018080507700266480060800c316d82108032080008908002e7025f95005e0938433000030803c080121f007ab8801a56cc8c0012334f60000a08062e90145a4803c38b7ac002c080118d003044809c04f25c056a6d645001020800ed10ea6d48016080042d24cd808006378cb40020,
  0x8091610086008034033978001208a15c002001e1cc004608000ef1c28e8802c0800727010010802e080006d0b4a14805c08137a100016c8058080139f0021fc80aa0803085002a08812a02c874002a080052742b2b0803e08062db0053bc81360441a8024e4bcab402c408001fd3045bc805a06eff000665f0c84002a08013430066508004069b28000c0891e230000f0800c0854efb0001c8802a0b39c400120800097038700800202f30c00e40803e77000ae48096080d537000338801c086f4a90000f0800c08002773a9fc8806008326a5000408807e0802fdb00401480d8578f64002c046c540060a168b400ae057fe8036402c9d0003c0800ab503e0e8815c080016100b2208230080013908001c911468100ca08025cf09f00c801a08041bf001238803c080011911d1c080240a63580054023e7000461cc56c00061b9d0800c8081d66f0004188030080089b00243880e8,
  0x2af610000a257bec00680804db1016e64805a0800e5900222880346bb71000189e2a40007a08622bb0001cc800407767c0120086ec4d00009c80023a960001b4080001f0f92b880540805345008f10826008001c92dca10827c0361e8019c08050c9000f008156153d14000808005810097cc800c7f51940046a3a0a000084b34d00018080238f074120804008006f70046e08050080446f000d408048080026b0e6690800408039290030d880360813dc90017f4805004a6cc00060800f670d3070803c0801b2313fcd88006c7991c0004080337f00cb6480180807fb5001e2480200800359020b34801c77124c000c080161b03edb4809e0803367006de887680205e8019e4e4ec400227ea7280006085f83f00006c802a01f6f8000c08005a7002f408030081746b0001e080362540dc0014845fa40030080d3b1000704803c080368f002284801608034c903ee0880a4,
  0x37f2d0002801d6a0003037c740005c65a6f80034275520007e080245f06d6bc804a32167005020439bc0056080078b0091a0805410cf18012008cd08100003880b408f7c210000108024036ce8019c080003505a2d08048080008908000c50ad401001a082313d000dc4802e0804d51006b70804e6ad28c00122a7a10002c02eee800180a42369000008808e080083341e344802c0812413003b1480040cf8c4003846ab240028080993d000f9c803208242ab000aa880040800c2f002880803c08004491c53d8803c0800821a76790809608005bf02d1d4806e080ab190035c880cc159a10037808000b50424008016073d04001e0801c4f07f30880ba08a65bf000024801a0800abd0c6730839c0d3c28002a081ce470000dc800a08000ad08003fb02823100901bf2d0004202682c00020819f800280af7880006080169700531c8018080409101842c80260800a130f74908030,
  0x808a6d000608805a0803ad500a53481a80807f7900933c808c080be9300401c823a21344800100800a8b045708801208016c31b9744802445eb14001a21a6e8001004f998001e080011508003b305c63500260f9b2000c4a18608004a044b1c00820800335080048b007ec1033808024bb020e1080dc739ea800b008002d719f978800c08078790024e080360c8354000a3bf0a0003608003590081fc80068ad54800740810639000640802202cd24000623541000180800d131a84408080080fa6d000340808e05636400920802a0106e00082ec887dd80174080004308000bf0b5a4100080c7c10001008004fd00e91080620d28cc001c0801df9074874800808000c7d902bc800c201dcc00b8bb14cc0060080bbb1001644836608017e1002df0805a080f971000294802095032c00420801c99004a68803c08019a308a1008018092990000c324e18000a383a84001a,
  0x3f6774002c0800d3d001ba48084080006504630c802208046e50003a881ac0210e000ee080048b00eb8c81b0aafde4000203436000580818daf000990801a042b2c00060800f291eeb70802208003a90093b480204d1fac00ea08108430049288028080286703a6c8832603d414018a080092338d4f880440801b3100db20801008000e308001670180c1003c0807ed300772880787c0848003608004fd18ea9c804e08019cf0239108018080028100606080920801a21019154803c0a22247000014804801aac4002a08184df000220807201f78c01c605abd0006e1c0b5c002e085bb5b0000a8802008007bb680a8880180800167012b78808a08078070011cc808e1352280018323418004808026650007f8802c0803e41007c40803018b86000120800d030025e4802a0802fdb010a7880940801c33013740803e02b2040102080006d08004ff03fd4100be0800823006f548110081cb490001ac8010080099b50adec8056,
  0x14e89801728a4374007e080045d513e288014729080002208002f9076a94801a081a77100009880160812adb000dd4805c313a0c005a0859807000170804e20dbcc0046084fa8006c082bdc90003f0800e4d30740006080015100a77880840800d010733c08418093ab000f208060bf000fdc80b8080016f0099cc80e0080467902bb7c8004080003d0893048096080051103259881fa080cfc00884e6084000e0325a800180cad18004608ced61000024801e080023b61653080200800ae500f790801e080267b0839bc8006084863b0000c8801e0857b4000c080064d04069c80468cce08001208092c3003cb480140ab374003c08055f3005c44816001da6c008408016e1001adc822e080eb8100012081ec043ae80024080010f08124080f0080010d08001c1030661000e6bd07400900801529003134800a08003cb013ef08002182464000c080050b2b9d548012a4e570009a,
  0x80129700ff6880d0083aafb00007882c4080173300192082180800b232e9a30807e083e5bb0002bc80520801ec1000990806e49214c000608824d70000b8803c0a2525f000010809a080b23f0019d4800c080050b01ddfc801408016f9000d1c80100818e030015cc8048738d740002042e18006c41593000d8420c4000c4080249b0064f88026080b05300484c802a08023bf02e7f880760803fad02f07c800c122f7c00a819fa9400bc08011e7006a548324080edf70021ec80a6080008b080023302104900ea080179f0033fc800e01f6280046080015b029f3480381275a400101f89fc00441187a4001808015370028ac8082481a10003001b3f0007a080013900e93c80580801d090069b482ca0866af70001c8809ea296a4000c0801c451b35a48030081933f0002b4802e02fdd8001a0814321000f7c800408002ef007854804a023308000601fdfc001e080025f00af70801e2f12cc0036,
  0xd48740002c6dd38003a080092f625ca480721c31a0005c0810d2d0007188532080a9eb005694801e0800c9d3715c880080594f800161a853c002c0a8ba4006acf2fa0000e080170f0281bc806602d75800302c5478002e68c5d400a403be6400400800fb5005ae4800c08002811f95e48146ab095000340803c89017f8880122965bc0002080006d08002ab0aad4100648b8ca8005a0d8a8c001e08008bd0026b8812c080384101c7d0820008002837baf30803a080011b95bfa480380202cc0028080c42d001b3c801e08024790006c080180e1450002089ecf0007208263b9000164804808227a7000ba480520801f9900f3d88024843bd000720849e7700044480200a78fc001007e14400620800d2b00b81880f41a0d00001e0800e17013aac80bc08010a300107c81481f899c0002080586f0012988018c0cc880004229380011c,
  0x2225b0008a086c6f700007c824608058b50098f0802e08004cf00558c801420b62400160801de1047e208048059250003c0806e95008358801a080009d0dfb4c8046645f78004804ae380062026f84003c1570ac012c08003d10697e4814e080d7ad002088813a72eabc016e080145901c8c8800a412cd4003063183c002a080ca4b005d00801a09debd900001480480801aff14ae54800c08027c500185c807237c3c0005e0800e350037a4808a080017b1488908068cffa6000420800fa157ff1c80820d4058002a4a6d6c00da56f63000b8071ee0008c049b9802b008000ef00fd38802a08003e500848480a8080032900f0e482f4080abb9000dec8006086209f000030802c375c88001e0801f3900502c802e675ae0006202ee04005a08025430015e8804605421c007a04b0080024080e4d30015e080120adc440006163ed0009a,
  0x8054190005ac8060160e54005a0800d1302686881700800191009cc8805a0555bc00240808a0b00115480a0080368f002d6c82e43daa1c02b208000c50151c0800a80ee84000e03bed0002e08006550875f480121d46f0000c080163d000e5880860800de705552c801808038e10004f4800a080032b15c3a88060bbc068001e3cff54009c26199c007e505c08003002be78001408006c501519081c2079174009a1804380026773774008e08005173c00908002116ce40040698094011049efbc0046080015b035ca08072080c8ef00240c808c0800f5b06282484ae08007c3033258800606e07c0036084bbcf0001b080420803eff000d748038080a2f7000754800608006d3022c90803602f1140028080013701d0948024080010f01584c804a080004708006b903348900180817a01000b78803c080c8e3004e50804602eb24002a0800067242bb080620802ac50116cc807e,
  0xdd334003c0801159002a8480381b519400040800f4f0c12cc802a080041b03d83080c20803bff006cf481420800de70441d8806e094698300001480d001dacc00e604bbc0005e13ff44004202430000660805761005c1c804e27dcf80018097ca71000018805008000f108000fb040f7900483d4ba800fac4fdac002408000a308002570c437500260804283001b5080223a9dac000201cb9800100800115080032900fbb900020801acf048884801e0800d4f0624b8801c03efd000682a4a00001c080f17500046880240e74800098080079f44ca50823a1053c400ca080808f013638807409b428500002081ae08022210df314809004f794022208010730043e080180335d000920800e09010aec80cc5b3744003c08146c500136c803a0800301015018803c0800641038a90800c08143630005e8800c080f937001b60801a08287fb0006f4800a08016eb002f58805c08032a7000b60800c211c780046,
  0x802395019c608004080245f10a8f880ec0871503000040802a0805171000b2c84f80806d73000584804e080008308002930c5c61019e119dbc0064020d540014a756f4000a0220e000240800493006b58801e080010d11ed4c802c08005950087bc8004070854001a1f581800360b65cc00040b1a1401a408004273ced848026080069d05320080ee0801b9d0008dc80060219480030080087100eec880380800727012c8880160800af30b7174802a0800a6100b508804e080457d00189c806e0801d7b009830801608003a10778d480143763cc0082354a6800ce07fdbc02dc0816c3900017c835408019a903625c800c080457f03ca248010080008b01e3fc80c60800c8302fa4880420800f0700785480b008003cb004d44809627ef98002802fc88000c08a9b310000c0801408040a3002c088114c767f0004c08000f10851588008082c8450002d88006080277f01544c8082080550d00e4a88042080115f002fc48030,
  0x4fd6c0090086014024c0803d730012ec82fa1030d000220805cd10002648020080121d050e248004b9f4cc00ae02d6d800140800d3f06c40080343f61c8001408002e303511080dc0802e37059e98804808b1971000048801a0df0dc000408055b70212f480620802077002dc8803c08007f75c08f0800a0806bdb00021c800c08069bb00042c806005976c004806615c007208055f302b53080060800b93005b2c803c080085d011f9480b60800d85434920820e3a518c02ae03327800dc131610003008248b9000570802a0c75e400cc080008b03ab848014d4044400ac08041ef002634801223e440007a4ab0dc00280812f9b002904800e0800bb937f660804208006f141ca4480400814da3000e94812691b2d00050080009d9f02508022a5069c003806274c006a697ab8001e087019f0001d48038080d5350059748028080057703cce4802008000e90e2d6c8006,
  0x8021fb0018c88012088e8c03ca080094d156030806624cc0c000808001e701951480d244a61000a00804b310008708020127c700070bfc0d000a888c1a0027c080110b0c79c880ea7f1f640008daf9e40040080055704dd548008080db23000374801e092ebc9000038800601cfc40018584bcc000a0fa7880060080588d000858802a667ca4002603ab5800a6080035f006abc8068030d3c03e20800fd101660881340800679024b808154357ca800e4080134301ddf0805c080047f00755880300828a090006288006082378900020c803a08002a100dba880020800137027b5c8010083059f0000b4800c080100304ce24803e0800de718ae40804e02872c007e0806aa30024f88118431d48000c1573e000d2085254700003c8012800f280024059070002606e2b400420801fe1027700802808096a100d350800c08002c502afa8802a08006233851348044,
  0x800443005c64801408012310b03a4800408000651d604c801a0801f510017f880461ece34008a080045d5866f88014cc26600024dada2800547fae70003a080a0db002d3c801212e20800de0800a991a4b7c802a23272800140800a9701c1e0800a4fabbc001e0800c2f00b9708030330270002c774c6800300807f790033e8805a09488c00100800bdd7ba7ac801e0bbba8000c28dd90003608006df0c627c80183aaab400ea022b6002ba08007cd0082b4836008003fb091414809005f0a4026403c9ec001ec98218001c080009d02c19080141a9fa800640800061563b2080060844740006176538001808000c101b8588044327230001008a8d0000c21c258004808019b1094d8880064b82bc0036080258d10e1b08006c3f06c004208179e100048080260803055005fd4801c08003770bc8a4800208070e5019b288078,
  0x8002d70b4ca8800e6f00ac002e9de4500026ca2df400b808000e90800517015ad5000c098d57900000c809001b744006008003a9005454807e080016705a3c0806808129dd001390804e0889f4d00001c8010121af4001a0800a93659180804201e94c005e08001b788614080d208003fd3c359480060240900090081a6a1000090804a06be8400f408020471368e4811608163d90011a8806c080175d000dd0802e0800dd3004a04805408054df00537c839e0803e290108d080300800593005a108088080149f04dc40811c762da8004e37cb340058083aa810001d4801a060278001e01b64c00640868ec00500802897000c5c8010023a3c0026080f21b0019b880ac080008308000a7042361001208001c901a6ac80322892e8001053cda8008a4a56ec000c081013b0059f480ec08a6c0d0000dc81fe0800dbd00435880a8080329900074884ec080332500fe90805e0354840066081ed150017b8801e,
  0x1cfdf000100807441000c3080540801d6900b05880e00ad7f8010608020ff000ec4800cdbb73c001a0650b0000a0f0da400184bf9fc0060080032b48ac5c802a080000d57bc288050095df8006612337c00b21c423800320f4c54030a0800a63006330813a0e2f0c007008022630097148044360d3c002a08000ef04990082ca082df6500007c800a0803c0d00fe28802a2f88fc000e0800851002608812c09f8a75000010801c0e8548001402be5000240801e8f0161f8800a06d49400180801db70019bc803c09b2ec001208009070019c8808a71a9fc006e6eb348000c421300001c08001f3060dc880860223ac001c088363300012c810804749c00b45566d400a4152ce4002208003ad080052700558100780bd0f00218080544100ec2081920801c3300170c80f087125c00521effd80066081f5550009cc8042,
  0xc0158000a16c9bc000203e3e00028b32bf000060800373a953e480260c72e8001810f2680012086cd5d0000648004080087101113c80506de8e400180ba50f1000004805a08c318000608058a90112b4800a080164f005718804409580b900001080160803f3b0031d4807223f5e00060080134f014160803c080174113a14881340803c710023c0816808017e9001210822861d0e00186080083303e2f4804608006c50079c88044080864d000380804608ec1310000548012080058156103080a8082e25b000480801802b3b000842d30d8013a0802e0704e614802406b50c001c0810327002244802402c70c0020080386503262c802a0801ac9000c98800606da5c000a08ca3d30000188054080013700fe7080ec1933480352069f6c024008022db005de481580801945000bfc800623c79800ea0754b4004c082cba300090c80500800397004d8c800608006490486208018,
  0x8001cf08008e1007ec500580da7fc001e5690100030a53ed000202eae30001c11677800264e17bc001008013870036cc800e1c7cb0002e04aacc000808012bf017d4480521542000006080219700f834808a03e2e00066081bd7b001af4806e3ade28009a0aeb7c02e80809c490019a484f207029000620bb2b6500000480060492800048080279b01b710804e025c7c00042b5a8c003c08008bd00f6b48044080232700097480a805d104001808001c14251f4801cdb2bbc003cc1d8ec0008019a84001e4fd950001e04d6cc000408042f10090e4801409bf84003008001f715447480180800af100e7c480124b64300024088481b0000888016087f6190000b480860800df30abf7080c4570af80048204ee801c808079b700208886a8080986b00019880380817c5d0000e880340203a000200801ddb00106080b4,
  0x800425978760801c081d8f9000348801eb061fc00120803991004608800c0298b0006c08003fb018e5880420802b3f0022d4808ca7809c00d8080069d01f8ec80520801aff010b18803008017ff00d09880a409cc800414081c7330000e8805ec7215c00200817fdd00010c802e080007103b100802640b67400960800cbb0015588016080061f00506480300b7e640024442aac00260804b130077f8803a09111fd00003c801e0bfbf800540801b4f046a10804a08057d3020f0c807c0acbb40074c75d7c0004033ffc003c29d5040012080037104b528801e080013707ac4c800cb15574001e0814f530000d8803269bc3c008a0802f45035a708076080531d002cdc835604806804f208099910006c4800a0833d91000060803e08016c300125c801608429df0003a8803006f4c8000c08053990123c08062080019101ccdc800aa84a5800148a82c0001c0800b9b0df6688056,
  0x2862c400f003656c00521ef2a000805d266000e2080c1970067a4801808002b311aa2c807437ad9400700835ee500021c80265de04800040212d000780800cc7023a6080022895f40172095b1a9000018828a0800b2301249c83d808f8c4002e0802e6f001368806c08000131245c08006031d64001a08007f7151a00804c177348003001f7880048082af790008e880320a08e23000014804e08005f307adf88024031d900042080142f12857c808e09675af000030806661fd1c0018255d5c002c08005d526752c804605af9000840257e800900804e0b0003a8800208121cd0001f480128a2fe00024163e2801201cbce802940307d0015c08002a12ae2e8800a083d3f70001a480300823783000b348020080074f0541648198ba7ea4004c311db401205d0f240002228a1800a808002cf055538815a080068302d48c804a,
  0x1a034001e0803ba50009f080480844fdd000060805a08077c50125f480120800755079e18801a0802bf302474cc00a3bd900000622d70c004e08ba5a7000048806c663780012e080035b00dd44849008002a527f09c802a0800b23008af0800808004d51365a0800a0f4bb4008c5a1f7c000408050c90006e4801e080b3a50097b0802402bf98003c0804b770013b0802018b510001608065110002ac806e93fb1800b2084ec1d00006c80b444481c0002080055d0071c8804039a9080020046d98006c080068500bb40800a08004550062dc812208021af008d58802e100005930060c802cb4286c0006080050b0384588042358fcc000c082a3c1000314804c0806fb500f75c80ce037c48055e1cbd64002e08000bf0264c0801a08011f500b11c803a080049d8eced88020082078000a49d69400260801525001808800a08004431b4f74800e0800167016e088064080295d01ed80806e,
  0xa2454003c080410b00e72c803a0800251100710808424c40800720b1b64000e037048003c072710006a080a80b00cfcc801e080091d949b008302ae06ac01620800a3104d9c882ca080163d03aea48042080030530c9e0800c08005b3005ca8801c0c87f0002408458a10004c880180736080054189ff00014125248001211f314005808009a39aef6c802a08000fb1bf120804a0800de500146c80c661ba400058068d30001808004451d2560800e080050300ab5c803408381d700012c80328851a8004608302b10000b480180631ec0038080028d00bb1c808403f2240396083042d0000c882340801537002ff0801e08009a90212d480100a5654009e0805abb0019d8806ad5738c00120478e00026417cc4007608008ad08dfa88042080882100024c8030080238f0049bc80840811ce300152480140801a2d000c4c822e0801f7b01f1d880163af9140030,
  0x8152f300021480300804b6d005aa4807608000a3701bb080c86f0d60003a763d1c00e60801a21000fe080040802e3302ea28811611a094009a080023305167881460eb06402580801231003b9c805201be58005a08177c7000774802a03f2700032080061700d01c803c1e874400180c355c004c080aaef0009fc806e04537001980800427089ce080520802f090064a4804e08006b9017a6080260ad0fc00820801fe100195080960429b4012e0800e87005d68801c10bd50001208004b100ab0c805c4a18d4008a04112000400806d0f00b760803e08001eb0283dc8196080f4bd00070882dc3cfd8001a408023830667f8807e32ad140002080189b0232a8803408004fd0041d08044459868001c08012710016b080b00801a890076f080240800b5700bba8803a01a10c000e45dd3800ba0858bc006a08031d505ecb0801a01a91400dc080170f000a8c8014,
  0x81e6a100088480121a4a300028083f0130002a0800c0801a23004d588072027b9400542f6a540018095877f00000c801208008db00dbd8808c0417d000040e965800560352dc0036080038b0216d08022080121d01a214800608008bfa0722080c2080387d001084800601cff0000a08004a3006684803c0807057000e64803c08009ef0292bc8038080094300277480462ab61000f011805000de25680c041a0800aed635dc080926cd00c00420802a010018588004080359b001530803c082761d0004c8821e0800175033af480460800443008f70800c75f408001e080157f2d22d480d408023c901e2cc803a0800463055f20803808001af019610802a0803bcb000adc802808009c701020c800c611b5c002402b8e40038143a2c001e080d4830002c0807620b34400060397c8003e08009a3002c9c800c13184c00460aa4180002dc0cdc003a08db703000030807a,
  0xb7f2400501e4abc004e0800cbb025df08046080002b08002e30d2ec5003e0803d0d006e48802837072804a6080138b003014820803089400b00800c9d00186480700806d5d0056f4800e080112d00620080900285e00028192f9000b4737b68000640287c00260b0ad00058b9cee0003629678400320dcd50002e0807f13003e94800803202c00a28aa520004008044090269a0801e05cebc006001e1a4002a08001af0570f0801a24c4fc00060a0654f0000108010863df0005c0752a800060803aeb03c3bc80de1e2030001c0800c6100f2e880429c5d0c00f6080041b0064c880da0800f0b001ef480f00b8c5fd00000484ce47eaa8006608045410003ac803408009713f791480300802c4100b3c4806e0803401001838802a081b515000b8c802401c57c004805f8840004080021d08003a901788d000608c2eaf000078805a02e11c0050,
  0x80b893000948809605154c0036263760001a08032b3003b8c80100800ac105391c8036080b98d005e20800639e7fc0048080135d30d71c800c2c46b400060d4b20005406df0800d80801871000bb8804405b0000022080118100d0bc851e080046905eb808034080020b0113e8803c100000d080002b2fe0210012d2393c00421b3b580018160f98001e080083f0146ac805c080008b0698b48022083b135000510801a08026cb0db3a48046812b50003c182a78006c0872a55000180803c08023a7017418801202eb6c00149c19540022086be970000488018a050a8002408005c9086d0080681857b0009a080055100465c800804a0ec0018080179f001bc4801c08007ed1049ac804e09b898001e082e3450007bc800889ca2c003418207c004e08000ef08001f30ae4c90020080f35b00011880480f5b78002403e1800006dac2fc007e09387a30000288016,
  0x87d7590000b880240874eb10000a0801e08020c300076c80b40800989669f0480460800101029e50808011ca700060081ad89000950806403d638007407f300010605b23c03440804e170011a4801608000a308000e5576841002001b200000a999ffc0006a206600024185f5800140801af31d40d0804e08032ed089c848058080006103672c811c080a74d0007f484000800b032ac15c803c98deac004808004ff017c64804413e2bc0006608990002e081c06d00074480260800af307d948800c08122e700023080220800335089fdc801ab2cca8001c4b1f200018080069d271a708026b2a6ec01740803ec90025048166080006504a79080bc939ff80174080529300dbb08022080206501cfbc80a808000f11e17f48032080d265001358802a180002f27578c80a6082d2ed00043880680276b8016e8fe0e4002aac61980120080038b0fcb48801e83b9f4000c08005c9095bc48016,
  0x802d3b033d0c80180801d1b016d6c800c080543b0003ac80480808f8d00032c80b40800d010b414c831c080d5fb005e148038080028129b3ac80b232839801e20801e2f00076481d41ab51400280277d40024136164000208003a955ac8080280800acf002c10801eb122a400440802405002344801008025ab0233f480742b816c0066abf6e800a80800d3d01f1f88076adb6bc00600ce9f400d86f7c8c009664a640002c0318880004080187f009ea0805a0edbc4002cb9ec2400460548e8001403d8e000840361d8020e08098fb0007bc802c04347400040802a01015abc803c08016a90016a480361026a8005a0885b6100006c808a0813b2f0000f0802c080203300c06881a209d693b00000c816e0800071035178807a0801777023dac808a08145070000d0801608010690067d480360211c80030080015b019278809c0800f4d003b40803e6a3bdc00ae,
  0x8004e100ae10803c048e18010203ea1404b62522a8002e0800515008dcc80081d3ce40064186a74001808210b900018c801e54ed48004e70821c004e0800bdd01443080720800241256c7480084fe5fc00487c6a24001204cdd80004080143301548080440196e8006a0800dd30017c4800631c6380068ade5e80010080ad65000828810e0649bc001a9729f80054080100f0c9c50821a22055402c403a58404260800e2f02fb6880020abfc40022025860000e0800427012704802e0800595028f38800e0800337015f7480300d8734000c3c686c0028624a7400b010354400040803145000894804808080d700057c80080800dff001fac803408002e307c4f4802c081960f0002a48088075fb400ae0847939000090807a81dfe4004e08008a5058dc0803c477808003c849e900046249d2c0038,
  0x83101b0000a480fc20ad240270080077913633c8088080089b02ee848116083cb33000040801e080f925005c2c80280806b390006b4801a2a9b0000480800dd30b4b9080460803c6b00a9ec81f40800035071a5c81ce0802fe701f8e0803a0802ccf003b4c80080805b2b0127f4801602cd3000146fe578001619b6b400780800ce3002b74803808013f33c6094801008000970800805021295010e080360501bb4080140853d0b0000688022080079f1e2d848036080029328ebb880662198ac00080abae4003c0805d6d0019c4829246b810009802194001c02817c000140800773011828801803dfa8005816b9d8003c081f2f5000240804285107c001a165f3800240454c0001c09da28009c0806227000e7080360dae5c00060800f0731d7188008080e16d006b48801008009d905d258800c0bbad000e4080020901a8c880ce631dec010e0801fe7047690804001c5900110,
  0x800d55028e3c83b015e27c040274fc3000ba0574c4001c7b2f7c0024080295d097bb4800e080023b1505c0801637b0840042082a4cf000a50803c080357102dd98803c0302a0003008000b5080033d01f441000208104390003ac80a209eda2d000008800c4f8ca000240800bdd005bb88036230464006429f04c000e41db680052a0b41400c008001a34a445c804e080042700a9388012056b140048080605f000294803208020e700361080dc40b348028e08d55b9000084810a03a04803400933d8009c07a550014c08117370020f880642b20f0003609e394000e21a9d8000408b62e1000060801208029ed0024cc800e08043b50034a080220803c0100327c8048885aa4004408c69c007c02600400023a6558001e0bba0410000048010083c16700003c800e080246b001990800608006cd13eaac808a080042d01e1d0804c08010a30147488062,
  0x2bf1bc003a560b5000b00801337003710805a47cf54004c0800ce50018cc8026ca0e88000c080058f06cc80803a24f9fc000c03ce1c004208001c904f29080a40b1492300000880188dfea8000c3afde0003a08001fd067cec8006105f600024214d28010808043330326e880a805725800380800f4301fd48802830c0d8002a0800e95001194803c0801fe700111c806c03d164002c87d86400c608004253a68d082a60b9ec5d00000484660be638008007ca48006601d7d4002e080028105d1b0802a08018771f473c802608004070902908012021b8c006008011470023a4809a6fcf78003e0801ad50062d4802868f6640002ca16c800300806ffd001e288004718d4000302aee20001a08050a101b7fc80460a1e2000ae0802c5904a6ac8026571fe800fa08215f5000a8c802a13df10000c02ac480072,
  0x80183709ba80802a5e7dc40018225d040076080028d031ad0807a080075742ccac8036071ad0001003f6900060422bb00002347104000608006530a8a40800408008db01a028805c080033503f400805a0807879008d14801208016330f8c98805a08892a500002c80961f3c58004e04568c004e0827f2b000130802a6657ec018a5fa798004a1b9ae402e608000470421f882b40800527004d2080c072e4a0002e34ad3c001e084828001e08054610302648050080531d00170c8192c00278003c3d50700024020bb80016056c340030083816b000174801e080f2ff000240803c8bd6b8006039232800189d402800480822e65000708802c08298f300007080a057573000120933c3700000c803e0844d00058080016108001a5064ce100263a1164000c08000f106420480287dd93c005cc2203c005a08001b1021bc0879e,
  0x800fa701a450813602cd6c01f874469c001808f18400aa0802a6b00ac70800a080028700e16c802008012af0017d4816c08031c3002c9482d002a2940012080010d035a60802a05e7ac008c0fdc54004c066954000e12e78000303bfaa0001e02dee40048080f521000e84806009301c002808157e50000b480080dc14400060800fd1002518807835e8f8005a0935b9300002c8012823be0007815ac3000760802da90047f4800c0849cc10000548080032f8c00e4080988300172c80420800443a68020815a0806db701253480900bea4c005035f1bc005452c6240040435c0c0026080112d009ad8805e081c46300141c80a80807091000d8c84d4081c4a10001d4810e58c1e800060870b79000174803c08082c700d95c800801a00c004203067000060800c41001624803a053970008c0898d80030a18c18006c,
  0x971aa900001c80dc07f02c01f40800ceb001544823e08175e1000a98821c04d9a00042083acf30005ac8066080018d08002410813310012080707900153c809202b3d8004e50993c00062105e000100645c000083847f000420233ec002e08054b30007b0812208005b3051a2480a611544000c201c76c0094067f8c0044080073700283c800c080075100296c806008001a5100b5c800c0805b67002c9c801c1c482c00240800f6b00150c800ed87880002808000fb080044502a871007a086219500008c81c2080003b08001e7110289004e0cc1f59000004847e5d52e0000e0834cc700013c80240808483000a54805408005d51216fc806a0800017341c40801a4075640022779718001858df88000608048970063fc807e0488700008169280001c08000bf080021d031d59002002a9880016100944005a0823be70003188008080152b1b7cd8803a08000ad08000e9035035002008011a1001f24817a,
  0x8048a10005908012bdd774001e08168430013108022366d8c0032080a3e100341880fa23a3cc001a0800853005780805e080152b001cec801e33d2d80072020964003c081be1700008480248a4df4008052fe3400a83a279400de0800949002858804815d9a8001e02480c0004080037700816c8042bafa80000e081f0e70007cc80a601cab8005a2370b400420800f47028aa080440856831000038804201de240006080260b002198809404d0a0055e08087c7000774828808011f505cdb4805c01f36c001632a030000808700ff00002080300800337031d80801c080010d08001672907d9007e02dbac003608e860001a08b91c00040a39d5f00000c801a08001df067f1080600800aa9008e30803626002c001e793888007e479654014e047610003008007ed9457b080020d01fc000608002f9c8c800803633a72c0090,
  0x800107080022d02803d001cd7022c002a086718002015cf68002e71a7d4005609d240003c01f5380054addda0005a080028d277fb48052080001108001b10f688900a80808e150093d8809609525c900000c800c0800067028c4480020916029000010802808a4e790000608026082012300008c80c00801999001274803c0bfd64001208001fd5a6298806c022820000a02a7d4001405630c00de0800071157c78849c08000df020490827ed00bdc004008002e709cf84801a019f4000400800f250020408056881d7400a001b264006608114a70008e8805a0800265b994fc8032082d11f00019080820bc5d40044cfcfd4001e0a6208002a087c4d100008c801e0801279006c98801608012c10131f4805c02c03c00940319a4003807336c0022080028300f1388038242158003601ea3401180969f2d00000c817a0800d1f06d03883ea08d722d00002480aa,
  0xb388801d82150b8006c22b480011002eba0001802e910000a08002a500f02480020b5568007cc1f2600014137438005813180800500800b3f033fc8809c0265f0007e39321401960800469047ce8811608edbc002408001bb0bac2c803c60658400187fa0fc002e080062b16dc7080c60800a7500213c802ad98c9002ba08032f9015214803417ebe40012080167500e31080fc0a41a800060802d1d00c864806c6b1e4c007208011633137d080800453d0005408007db0800f8800a0807d8d000c0c81580800a61012e0c801608000c5080017501c369004408016930107f08034080028100f7f88138080016f08001df00e14900080812e230000c8802a082e6630005a4806a08000b3a78b00802408cf397000018800e02d38c002a0d1998001210e97c00360ab598019602172c05520819927000168805008270e90001188052167cc40008,
  0x802cff00dfa4801e04140000a804c590005c08058a9000ae8808408003df036eb0853a0800fa103ccf4800c5a5ca40042080d2b3001ea0800a0803d03001a04803c13590c007a62ae60002e080153d010f5c80c008014b703125480120831e410002a0800603570c00a80337a400060800fa30a65a88048083dd8006c08006ad0043508002108b3c005808011d700ed9c806601a310002a08187af00054c806016779c005aad3208002008018f500b248805a02a79c0022031b90002c08016691e18288034080ee090004b080080860f9b00004082203792000044089127700011880580800dcd018cd880720299f4015c08000ef017ebc80c63d45200014080023b014498800c08007090047e0805a08008510031248066085ce1f00022080a0080003b08003cb0706e100e4084b3a1000078816209a1caf00000c800e0b5da4b000008800c080050b44d4a0800a097dc4000e080006708002a5025ed101d4,
  0x800c7700159881cc08022ed023580805005e220016e08005d501e2e4801c0347ac00601b4f8c00140a502c00c60804f070012388012057ea4012668b1a80040390318007e12179400300806427024a44803c0d779c000634867800141000017915ca0c07810b790003608082df0042ec8064080024123721c80320800c73003ad880a60800115366ef480d20e6868050c0801ca500c850801608001cf010ecc80b6080064101d248800a0800b2d1bc7ec806c08002771fbf0c80120804813007c38806ca0377000ba02c78400380d8554001819a5c4003c0803b5f004fcc8088080d6c3002f1c80c8081ee57000e2480123ecc000070080158f107160802a9ff9e4002008237190000c480300814aef0010b4807e02159000ae08de83b00002c802a0828ccf000080808a08035bd0008748042160358000603cd94004c08013d90840e480720803b110053a08012,
  0x76a6240012080015d33d8e080660811a3b00493480de0809bcb001a38800a080045d01b3cc82c408000e501d84483024dd0280036080033708ce948022080724301abc880380805a170019a8801c0459600020261ee0002203207c00503f4e1c01e408ed7c007811f6c4008c08000e512bddc803408001bb11a354801207a6a00006080490d0236c48014a36094007e126fd0003a0206f4002a0801fa5009a68801abffeb40036080405d007ce880186e28e8002e08009590069fc801e0801a210ec1c0805067a1a0003a1952c40042bd1f98034408005814ce020800a0818b530026c4803802496400a808054e900bf5c800c08012470c1d54800408006ad0159e4800e08001a3548510804c062c880030188688006c2736c0009e08016f9003394837c01f19400b6043ca000160800c5f036dec80380800ad9003944803404a97c0002,
  0x3377380048901238005a086859f00004c802e08000e90223f880201ffbb80024080014b5d2c2080240806f17000c88804c0800ec336b280801e08000df0184d48014081b0770002e4802a062fc8004e082d7e70003d4806c0993140078065adc000a02f010000e02905c000c13c60c01780800683003714802c2fc7940064080006d0dd37c82bab1f3b80526080a18d0001a4808a080142f16f42880020b96cc00220a2090000e819a0400420268100012230e84008808007bb0d65b480201f82cc0004185d240024b09a3c004858c13400da082709b000e38803401c560003e0205cc0024080218500c5e4803c715444001e080079d15bf088004688920006204a8c400e4b904740066314be8008808009ef00b4d881d60800d2100a984801008003cb1ff5fc801a080018d8806a88040111378001a,
  0x802c8100056c81aa28b6b0009a0811c0f00054c81be028ae001d808006b962e17080123b4bdc003c07c32c000c081379900012c800c81de8400200c43940028080073708007f70033b5006e17e77800ea77a79401f8080101f00137c80300805567008e6c801e074608002a080b381003224801603cfd800b436d5f000082a03e0000a024e1c00240800aed21d71c80f049035c008cc0793c00162fce20011008078d9016840812c337e98011a08006f10555d4807c1c9e6c00cc08007cf0027548012080018d028500807299b0dc0006080014b382110803e0802e33006584808e0805315013728841408008a535ff1081320cc23400800b7d1af000004801c076f5c0044266854003c033c140052080052f006bd080088eb100001604151400720800665557eb0802408006a1006b5880a2080018d0e2f4480300800185051fcc803e,
  0x80048bbd916c801c0421ec002a08013d90119108072030b94003c0801edd0009fc807a0828715000be08016086cc8f000144805c0815b57000e8c814e080139f04d160808624587c012cc43e2c002a0f2f9800220803f5f00138c803e080023901227880ac05b4d0001a0801835000d9480a0055ac40068af2ed402c20d861801380804b1300d2788026080136701c9b4801009be2c00f608172450003c08008022b10002a083dffd00017c800a080010d080015103c529004a08012cd31403c802e08010b1001f6884460804fbb00087480547dba44000c7227ac0018aed90c000ac32568001e05b0bc0006080003b08001cd3a98010008d5f1f0005e09435c007e08032c900a368816e08018d90042b480da0a81580012093e54001c0800b29007efc801e080011b0152d0800c080003d2db1a8800e4a138c00180800c7700136c80d6080125f057f008020066640004e,
  0x8048310005d0801808025310007e0808006e6e0005e080188f000d8c809c08003a1019884800c080156500c3cc800609163800360800b2d003594804809599400ce89cdd00030028c9000887880400230080c4c9000d60800408817b10000d8803e056e6400162563b00026080283f0006f4802a26bbb0003a080064900855c8110050b6c00be080035b013200832c080037701b848818a3bc5d40036449fb8000c080078ba7475080a40835b430000b88048bd9958000a0b6f94003ea0c7f8006a3e679c001e08021490174d88032b2105c00340805b790007bc8008080612d0004dc801e0800e8700c28080240a34fd7000008805457331000d20812eb10002a481ba08013df007ff8817c08002f573d480818a0800b9b01a334803008008210045b4805608017b3198ee0800408011150124688044081e7ed0002308070081b271001110801a2f7994001e14e7800042,
  0x808c990018e482ae080013708003e5019ba102d42d19680002055e5c009c080319f0214e48064041064003208000a708000e505e33100183ea0e0000a02c16c0042080a24300016880320731a40004312b340068080012509d26480040804c33003ce4827e08356390006b8805a085b4cb00017c80be0800685065dd88008080006d04572880042c004000200800935013d00801c087b2110000d880120804625003bc4800808017b9003ca4802201cb300012065694001e0a839000f2080102b0038e480240801079007e8c820a082dd0300005080de094d24014a08042f1003920827c562be8003402b200000c2b3308002408030a30020a0800c04c428001e0800e590066e4800c0800f7f0d80b4814c04c99c003a0800fd903fb28801e2eb054001e08007b5af6a1080066417e400740198bc002e08286f1000960803008000471224008032040f1c00424cf4680004,
  0x2b9f0800440be8e000b8b746b0008a1205ac003240f358001c0801df500c600801a0e7a4c02a6080cff1006880808a01df9c050ec96b1000ce08011c5359044800a729a2000020801af301cccc804c098c31d000024803c080026b19482c80540809c2b006dd480020753e0000410ee280018501468004808000a7075978802c08055e700b740803606fadc00843d00dc00be08002650536d08030080008b022530801a44545c00cc4756c4004c095bec00b608a13e10000a08022080595d026d3c8026080194901c370805808001af00c120805008034a50044c08112080035f004b2480e02b00b401ae09be80000eb7a75c0058655dc4001e08008f59bae8880200aad88b0000088034037d10001208032590115d4805c0a366400e2040a10006c029ef8002008157c30002f8804808057470195e88034080446f0007e08012,
  0x8025e1030ce480364f2858004808000b513846880440800eb91bdc90800603d3cc005868a69c0042080015b2061f0805008011a7004990801e0843c4900011c800a70c08000542ddba800de08079b7001134805603c910003a13ce5400380800b23004ef48054100c64006008004810242b480360802e8503f62880820d317c006e0b43c8000cc81040002804c3b0004a2bf81c00125c13c800ca08025f903792c80427699e0015eb6dcbc04f0074a9c00da14975000960cfc04002a0800407046bd0805a036e24002e6dac40005ad51b3c0012080085d002748807808006a30ef688801e8808cc00360837fbd0003f080120836b990000b480a80743940018080559700039c80260f5960002a080d84d00092c802e0f3b70000601c53c004a37c1500016559164000e14d3e80010,
  0xa170000018080059f0800685005311005c157168004208002a1008c8c800408066cd00095480560838e9d0000a0805e05c124001e0800d21523b48800e08002d701addc8034080166f164bbc800e085c6c900026880dc16c6b0002c01a25802220805c4701898c844a080051b2ad36080780808e79000490804608026050053f48032080314500148080601f9240002a05927c00f4506e7400a454893c00a20800f470014c8801c08005c9058440800208006850b7fac800405d30c0024133ecc00961d4840001e66b3f4003c080107908bd1c80860800c415f2780805a082a1c9000314804e01b590000a103584003008021e9010cd480660800151080024106e2510002080026b40876c801c03e514002a080283f00bbe080362170d4001e0a510800242ba130008c080010d080052f028a0900e2927bc401b0ab4c14044c0800bf519ceec801208004cd007378801605c8bc000c,
  0x80fe95000198809c030d50002408006410023b8805008010f300d9488024083de850000a0802a1e00ec0088089acc01740801ca301361480c0cde624007451b7640004158a84003e20d1480030155bb800ba65a1c4033ab52ba00042d36a1c002608009ef0298d0803602fbf4002a08005990028108058080101f0022208062088c68f00008c805408000ef1a6bdc807203853001b0100001d9dd9b081a28ac984006009e8c9f00000c804e041a3000060800293005fac804a080050900c550803c080040701a7c880b40810ba90009d0800a4a9db4006050fea400a408d1f401721d7ab000b00800277093f10819e08006650022ac803a01fe00002a080184d003ccc80500803a270029148016081e45d000420801a0800eef00d87c80280800287015c0c80028ebfc800c409735000c008000ef02be3080140801357003e08807c0ba9900018,
  0x64da8009c0a3e38b00001084503f8890000a080011b02e7f4802a08024d900067880361000029566874801a0804465001558801c0807219001830802408028d5071028805a4a8704000e0ff6280024871c9000a029d990007403bd98000408000c70800373014b81001e0597240048080003b59e1c4803e080205f0011c8804614c3940030080010f0800293014f6500da29eee800187688f800640811527000ea0802a16b83400e60800cb52f9c8080408e2f000060080039701854080448514c80028080c3e3001098801e080018547ac6c80120800755022d5880c00390d8035c073430005230dc8c030208000a30800449034df9000a0813d2f001c8c804208004cf0177f0803238b3dc00360d004000181b1c70007c0c1fc8001e02fd54004421983c0082080002b7d127080500805701025670803c0800209080085d006e79001c0800df33d7b80803c080368f07c1588180,
  0x13d2d000241f6eb800300a6d3bb000008800a08687b5000114803208251ff0006108004081fe7f0000a8805001f8f80058080002f0d1cb8c0122fcf9400e0128b04003a0801279126d8080181b465000420812659000474804e08000836e8650801a025e4c004008001751d22e480d4080006708004b105cddd003402694c009c06e694002a4187a0019a080103d3e04f480400803f7d002fac80260946413000020800c096d58001c080022308005cf010711030c05599802be08350db0000cc8032090b48003008050a10010588010080015b010d28803e040eac001208003a98a6aa8800a06c9fc000e28f918004e0802b8d000a3c81441584c40148080561501c4dc8056080051b08005fb003d79000a0ba81c007a0f30200034081de190009a8802008003f100f8c8804c080006bc91620804873da9000200802e07000610802241ab4c00d8080eec9000c3c806e080c313000e00806c,
  0x8001cd00a700800c080e197000a5880100806cfd0081d8800808eac80190080074b03b1a88092312e8403c008000b51b0c34803002fe24001608154b50000a8806827ccf8000a080179f00d08c8054087ccb1000114801202f238002a080468d001c44804e08001f7a26f4880c80800b89003958800c179420004e06a57c0082080007f0c198080363512dc0152c74870007e89f62c0048066454001608013910079088168138258005c080063d05d37080100801b7f00609081a652b44c00a008008bf015624815008005a70673d48180080080f2036ac8032bb0280002e01bd4400142efaec007c0873f25000084805c0e157400360801ca300d6a080228572d400020824e650008c880180800139082718800ca86a10003614b53400220800f4f41ade080180805e5700b790800206099400a008520f90000e4804461192c079c08001c900acbc800e,
  0x1e340002202b88400d8063e7c00321608b800424653ac0090080148d0616e480a80835e40030282b0c002208000bf05bc50805020089000cc080927d0002c8800c080233301f4008064077ad800181101a8004408003e5010d80803a080c2bd001d4c801808304c00060260700008087bdc10000408036a2b72c004e080033d073f28806c08055850062e080422ad0540102080069d1173b8817e0800b89011784803c365a840014080028308003df019db50042100003508efa8807608028c100126c80ec08007b5b628d48120086a5fd00020c83840801319006fac805205dc18001a5463d4007208004cf003770804e19ed7c00062825c8005206e94c00488ff85c0030319a34005a080009511418080a8d7ab7000e608b274003408003292a7a4c806e0f92e00058080430700c6308072031a04001e08011270017d082a8,
  0x803c01004910801e0806c9100023c80400847b010001ec8048073c5c00545625cc002008023830885a4802a28d6f8005808016d90117d8812e07d9540336283850000a696744008a08018fd000a9880027df55400600ab43c000a08010af0ca350802a13d66400260800125032410800a021c3c009608000892746b0806c04cf98000203442c0052904fb000060ecf64032c08eece50000148168080008904eb74800ac5938800080a2a5cd000008805e23dfe40006329c7000320289940022c86da80012080017f017ebc800e083048d0000988022080067f0038ac802a08032b70011d0801e02484c001e08002a10a7aa880c2080052700473c800a1f09e000380803af30036b08018c9f14001365f29ec014401dc1c00de0915f002dc064b78007e185ebc001a0820b6f00081880a8080016104cb68800c,
  0x80551b00182c84440801237130e74800a08016cf02f71880300801ad5005598801a08e10a100001c80104115ac0008080280d0008ec80ac0ddea40012080004f080018d0d7869006c080002912eb2080300801307013980805a92f1fc000c1f145400781b509400263a20e800180adc1870000088088080106936ae18802a01ec6c0012025ec000d2080089b004af48024080137b03b43c80a4d85314003c08055070130e480240801a89001114809a91d8c80032080c3e900656c80ea08001af011e60809c15fea8000a080006708002570674c5005408000ad08002e30334a5001e084478f00027080126e247c005c804944030008c59f5000014803667515800f401bc00001e081174f000c54807a06293002920800ddb69e01c80060801b91000c60801212a4f4000808c08b30000648028080013711079c80180889e2b00014480c808108f500095c800408001d3080033b03fd8d000608180a9001b1880064fbc6c0026,
  0x49748003c082ab2d00092080043b9298000c03f0c0001204eb6401864d51d00060081c94f001c50801e0827dc000e080007f04dab8803c08034f100f5808010076e600050081fe79000340800408069df018d98801829deb800320818f9b001d0c844808016af00b4cc825e0be9c801020801231003894807a0800d4f2a0aa08030080155f009080806408b08d90000a88026108d6c00480873595000034806408003d187ac5c803e065b78000a1120a4000e5b14f800641bab60002c080f38b006848802855f8d80026080cbdd0002bc801e50ad7000344815a8000c2c31f00026056c74005a080015d080023900b0b100120a33f4017e080704f000f30806e01da14002a0800161095360815c4c9af8000a14a69c005a207120001a736bd40024714b74000408006cd0110ac801e04f7a000c8374230019e,
  0x340d402ea08018c7001360803a080ae9d00072c8006037860002c0800ef901eef8808425e2c0001c08013ff015bb88006080c07d00107480140800b3f013ec4801e0800a9f04d1b88088098c880054c1e42000140803eb90017a8807608005032e3014801458c43c00ca033b70007e08000a7080020b0b2e6d005c16c904026a0222b8016608028ed00270c80420c2388002c6deee0002406ab9801cc06cd80005a01b0fc001e276f90001e080cc8b00039c804a0734c0002a041884003408188c3000f6c803c1dccc40008091679d00001480160807e2f000390803c23f1a8001408008830146508012080004f08000c76ccb2d00cc5a133400120801837108a3081ae06e1b401880809ce900a18c83ba080010f080032b031491000a08028db00c63c802c08001bb02c2e4801e03e6f800640800a3d001c80801e0809a5500906c806c08002591073048018081799f00144c8032,
  0x804ecd0007fc802a08016d300ea10801c044748005406b8b000300801fd3042bd082ee08a534000e0e36780010080ab1900610881762d7244037808005810fceb4800a049de800620524540048023cfc004e08002c510d2b880340b361000240939d800060800a6f001efc80181e6bf4002408011c3001df4803c54af8c007208030ef011658801a713fb400180572d4002e3b15e8005a0800175030e0480140801d7d0059d4802e08008f97d1090801e1ef474004e080130d005cb880683a4db801561b70fc0222080700f019ca88004029190000608003e5051d74805a402f90005a080008908f55c80da080138100158880220800cbb07bdbc8042080079f0085e0803e0800b150fbb1c800a08003a90397b0803608005d11d619c80120800095024000808a7bddc40012080127d24ed7880740805beb0009e0803a53c04c006e112bd0008e,
  0x8016cf174dd0802204b51c004408004c108004ff00503d002208008050424e0802604b9f400060800f7f00a628807eb20234003008468e900004c809c080150b01e004807c0812d2d000ffc8032027758004c058c8000500800f0d00f92080062fdb5c0076080025f5438588014080358f0101c08016080dca90001748044080151102e86480602b8544002e08076630027f080260800185100a0c805859b4c40054094eb4000e08000d344c9f080103782d000a401cee80066080032b008d0482ca5eec38018c0804c8d000410801c063d980096080037100fe3481e203fef8019c098eb0001e08007f788e15c80980c3304006009248c003608001751adf088046080046903d2cc803c080018501905c801e08005db011778800806a378004833e308001c085233f0000c080780801619000d50801e080296f00d11c809c20877c006608005950179d080080809c9d002e00801e,
  0x8001f706b7a8800208017d501cd74803608077a700036880662c4124001c080397d02e6a480de08002ab0423d8800c0423c0001e08006171c4d5480de0801ba7004ba8809c08003590496b080bc08038a7000688806a08000ef080015b1d9cad00e6ac7e28009a080028d01a364831a08040df016070812408009fd0042488006284e5c0014080011991cc4c802a1121c0001ccb356800e021e038004603e55c002408007459d08b480080800b47053c9c802a080468b021c5080180e2160004e278df4005a07d99000a80718400064503868013840885800d20296dc007a032a700028080481d0004e0802c08001070800359013e590010062ce8001a0806dcd005b048022094e90016e08635d100012c80080800be90c9a3c854c141a4c002e0800f430035708032082b475000424801e0b99b000480800ae74beaa0803409049e100001880260c255b70000048058b15bd40026,
  0x800ec3001c40801232bff40094cfcdec00b405e4dc008402e20c006c080312701f5b480ea4cd7a800aa0800e3b0019c480940800a8100558c8242cd934801ea49fcd4006601a0b8001808000b5064158803c0803ae5027210801408005f3313a3880880806c31001ba8803208005774788bc811a081ad710005c0811a21aa6c000608000c5131c80804e9f56a400e2080006508000b3044221003c0801acf083d488074081720300014080c6080010d08001d3124de50064080919d00728480060800833015660807e08009d90017ac80300813eef000edc803e0fd778003408013f3053820809631d6c4006c080006b0a7d3c830210b8c800463a8fcc0014066d3c001c0ec2440092060938015008010c125956881f20841d050002b480049ce88c00320800295039dd8805818e77800360a2f88b00000c808a0804067002898802008013370c3548800a2f54c4004e080c1e10002888078,
  0x80025f0f75dc80f018b5240028080d9430003cc804a0206600004134bc8003008008511cc758804a0804dcf008ccc80c403861c00120800c4100766880480a3bd8001419a000005e08004b100f3cc815e5b9e2801980d06a8016e07c51c0240081bfb90003c481121004e8000c0800fad035ac080c80805da9007a30805808383e1000180805a0827dbb00027c802011f95400960802e2d0068608012276434000408000976b68d4801a080010f00dd00800a0826ec70006e48054080039720f07c805a080046921df50801a01afbc0022367308005a081c1cf00018c801a0812409000cb080480dc0a006c63056cc000ac3a20000080931d0001e01c0dc0012080028306db508022080ba530074ac807408009350cc40c8004b93d24004a3074a8002e0800edb33a6a48006080003d077e20801208012472e6284802a019a28000e08008cb03dd8480c6,
  0x148ddc00560808f8d0003888024080018d08005db00d7b10010197fd00020080a0fd0022d081061cf3d4003608000c5018288802c02cc20003a08053870276b4801e0800827045e7080b424b7d800a22e482c0182080048b06ca4080a008013c30f7380816408001eb04bd78808acaede40094080010d01a16c80020a63995000008804c0257a0000c0872daf00007880a4083a50500008080780a21d000cc136958004865510800341e0300001208003a107c344801830d40400ba080207d000bb8800808001750aeb0880880539b8004e0aa70c006608001b1073650801808011ef4696808114080008b37fd58803208125cb00106c8210087724300016c83460839ee700007880120802da1002d0c804808015110380f48026080314b0030c880ca08010c922b29480503f0f5c002a031e400046781e24003c089349300002480500cd1c7900000480d2080f2ef00123880280ba7f80002,
  0x384ce4002c0804b8503f61c801c099640900000c807a0801511002408807808000df143b18800abf89ec004a080f91d000bc080ea080017b010684808a08000b3046348800c08157a5000a4080480800a8b007310800408006cd080083f002f29000c0828bbf0002d0804401f6e80006148a24003606b83000a008184eb000630833e033cbc01aa01c18001a208005150e925c80240fcf54000208001f7014a50805e080875900027c80320cea7000100808509008430800c0958677000018803210ae24000c08772d900004c80220607c8000e080e963000194801227d5f8004608032a700830480660801fb50015c080380807e9b009af0801806d960015a2d4dc40146d55c60000408017b3000fd88002080026b01a3ec803a08007cf007b6080600806571002be080920801b7f025ea48468094c6c000c0800b113d3fc4803c0800cc72b348c805204f7e80006067974004208007dbb5ad188012,
  0x54a340012d008e000760521c400240800d1f0326dc805a01f308003208a6f610000c480220804705005f10802008699af000050802a06083c009c084ced900029c827c02a6ec04c0156594002c0638fc0040080011900cdec801e080907300202880f2069ba4001808016cf00d9fc801c080155f00194480140805dc100394c804e0800f59022ee88004022e600008197e70001207d1f4005808087a9003d8c802a2eace80014058ac0002201a91c000e04cd2000421a8654005408c24c002e038b680024020a30003c08245dd000168802a080189d004ddc8032080058f264860809408010a5171a3880a40a273000d00802ec300e2b0818e080055d0823fc803001db9c03a6080028d0b3d488042080026b05fcdc80a208002e77713c081e008000a304ec0080445696a800040b06100056777e240028080009d40d85c800c,
  0x89fe7c0004ceb8cc007e0cbc28002a2624f400840210e4006202e3780142057474057816676c005e0808d4100037880360de0840014084ff270000948016080b76d000138800679181400203034ac00280393e400927878b800406f9df800021eda14009a080089b02f550800e065b9c004204ea3000ac080b17f00034880300800e17001ea88038084733f0000e8802408108af0004608070a06980003008002511e8520806808008c3019630801c05f568012e08bf843000034800408285d30000e4870408000ef08003f103f9f50006020da0000a771dd4000c087fcc0050019f34001c07173c00aa0353180004080059f0c99c080260804c7302fcb48058080391d004c2c8018081325b00066c8012080067f002cd0804e080191500fc6c80480800de50fc18c805c08085eb002d1c801801daa40034172b540098,
  0x8506b90000e4801a08020c30028288030563468004808007d300525880725106a400127252a0003a0824f89000f3c801408274e50002e4802a080059f1098d080940800d552f6c2881bc0883ad3000030804e123b7c017c37349c027685649000a822aec000460814077000744804873a664010a08017411c9610813008005292da71080da08001750240a48016051570002001ffd0001e1f166c004c08005c904455c800e080025901d6608006080701f004d6c806408011c33d2ffc804e76db50000ca1c59800140801a7d002ad0801e936fd4009a9f9300009c08003a90353b884bc1f8bd000c819694000d059a420004a96da9c00180846ff300004c802a080f50b000208800411d60000140811c0f0000e880640800c6d001650806e02bc9400122b1a70001004e6300038080082902e580801e08013070015dc80120c80e00012,
  0x980d0008c08059db00a20880be0537b400fe08002e70990808030bede6002ec01984800841716c0001e5c5ca400800806d25009e0c801e0832f63000898801c46e090000c0800065080027706c7c9004a0f4684009c118dfc000c086548900007c8006080928300fa488024466b4000b2080ac4f0017f48020080024100772c80360801cb50033d0806408d528000c080014b0363308066080120d00699c80a201e84001bc0806f8500d9988020080a74d0028788036080a43b0062cc808a0808441000998801208001c974334480b80803a31003f9c85780f3104002e19534800140800de7011300803a40ae2c00060802419003780801a01bc740096080307d058520800c0803eef009148804c08003010684f0801a081d3c009c0557e4000ab3853000260a51c400be0800853237408809208520e70000ec80240800dc7002bac80460806251005910803e1eff940034,
  0x800347013e48803c080097724978080141e2dc8003a022eb4002c0803d210094dc801c0b7a5c001808001b108001f3008275001206cf0000447ccce800460800125037dac800e020110001e0805fa10096d48010080250700c06c800208009590066b0802805df60004e1953840002140480002a080d44b002f548010080002f08004a90c5635009602e4a00048033cf000560800083064fcc80420800ce500e860800639439c004608003017ddb88800e08807d30000f4820e01a6d002764d2b3c01581cca4400b40845c91000044801c07569c006e080d60f00096880060802719000f4c805e0805b49000330806cad6358003e080edf10031ac801001e50400983814540084a8793400ac0800eef01a79c80301e368400200800ef912e4348082080016754ade8803608008513f8de48024c97b6c03800811ce30007948028080017b1c767c800847fe540052,
  0x8620000028082da030005d0801e27581400841e4e0c0012092c14b000018801e1a0754000208aaec7000028802808a9207000078800802cb48000c40e2f0001c08c35d50000188042083392f00041480120820a190001b0806664d88c00506926e4002e081a705000348817008009f50168688610080094f00250880c001d838000608089570045fc806808056e70007f4801207d078001808016d3009f28805a0344b400886a4ba4005a08005990567c08014b41ec8004608000b30546b4801e083dfb70000f0804a0237f4001c08297a3000e04801e06adb80030759108003e0802a4f00477480280ce934003e080015b9453a0803002e240009c0800883028358805e0c92040006044dc00024141a380030b59a88002a080430700b3f4803c086adb1000024827e71eb5002dc0809a550003c882ec04cd4000d408026c300f5d88010,
  0x8140e9001b1480480801a0300474480460800a6f1b9480807208065110005948006100001f53b4108054186e5800360d4f4c00440804d650002e4801608056ad0010c8807808a7b7b0000488014080016100a0708030aee4d0004e15e40400402914440008a9130c00047f23fc001818a94400020800095069118807c080280300aa10801408016e10026d880dc080061709a4d080123e058c0030080094dc5f634802608baccb0000408018080afb7001390809c1625f8035408015d717dd1084500802947003cd080961c0e040058080580f000984801aba508000362a1e8c00760802a55043d2880181c1c580044b8a090001c080121f004128802a1868dc001e08023530087a8801201eec400020800a8506458080a8080058f00b770800c3513980028083371f0000a88030086dc0700007880668908740012100002b080005341f209001808019fd031d2880780801fe1005ad8802c,
  0xd266d800380808ba90017a8801c2ab310000c0800409005ef880260800ce300113c800a0802113124d8880122b8b94004a97b380011215b6dc003e0613a0005a09a6dc007c080010d045b4c800e080002924b54880480800199035048802a0801867057b54801c0800d8d00846c80de0806d3f000fc081221bd48400120800167017098802808114350005288048080013908003590198d9019808000c5023988823a080c461003ad4836602ce980090080468b01a238808a04658400080f03ac004e20d8780010c311b80026080005308000a705258d0012080a0ab000488803008057ef00099880045661f0004450c558001c04ae5000180800827019bc0805c02c468001008001373dd08880c20801ac001e0412e8005e0807c310057b48020080315d000a3c80124a0a68005a03fb54001e0ce90800d80801951003968802408001fd3f44e085e608070bb00297c805c,
  0xc2010006c0c5a4800183d2fa80006b37d2c002a13d50800660515940066080014b01d91080bc08003ad147c9880240ca1f000840ec1f8017e08010850a7eec81460c0c40006a0ae0cc003c0801d2302910c800e08000e908a5688016b96f040020295564000a15b8f80014080061f049ff0800608000b508001cf046d45001008000ad1ec564804e987b5800063c2b8c006e080cdf1002180848008013f90e49808220146ac0005a08038e300c93c806e584110004eabf4f4004c5c555400c808230f9000854809615c740001867d47000a008011d1023df0800c080003d05d2e8807808005570d363880260801e2f036bcc8012080bfdd005ed880460911f4002a084cd99000048804801ccf80012080214f103a34805601ed2800520802a6b00209480720800f4d00e67080f6080061700c51c80bc080982900037c84f203fd2800b8,
  0x2a2880036080156b001f44802c0cd3e4004c0ac77c002608029690b1a7080529410f400060801a051b0c6080320805ad300062c801602e29000060748a4000c08111400120d8ee8005a08002e3b0dc0c802a0f3840000c51b718002603ff3400340808cad011574801421c23c00100804e910263dc800208185cb0003e880041f2c60003208004551972e480460802141000990800662e044003e081a69b00008880fa04d214003001f374009008027c50d51d4809c0aa33400120922809000048800c080013305064080120887cc50000cc806008021af000b1c803c2e311c00180800a6f001a348050080354100271c80ca0803127002580803e0801459019bdc803408049df010bfc80060543300072020a0c007e080808f00069080a80800167018c60802c08d57801ce08039a70022cc838402eabc0004080076100ab6c80540384840012,
  0xc49800008080029303e5d0801801bf4000900800713005ba080280808d290001b0802c08276170005a8803070b098002208011a10058bc80963ff768003c080d5df008010809601ed2c001803f8ac00500822ffd00016480220800a3988b6f0800c0800f4f00cd388008081da190018c8802ad5a76c009c090254015c01ec2c036a866bb00170c0797002ac082a23b0000e88046083f9bb00006c802c080355100aa84804c91f7ac0008b8259c00100806f3d003114800c08001070800419056d9d000208014710011908010c604500006080c56b000fe48008080059f00433c800a0800c2f0085e080140809e9500daa880300800ddb017bd8803a38541c002c0835ac70004848058084f19300003c800e08001cd08001cf009d41000a19fc74001808001af00ae8480360265b000960889d4035c08019c70c658c81980807901005b5481b62d5ef001bc258dd800c4080138102b3b0800c,
  0x80048100768c805a89e56002c660d6040084313a440028114fcc001e3b3580004e0853279000144803c204eac0072080ca9f0058c8801e0803ae50029dc803c124adc0014065ce4000a0903e19000018800ccbda80001203b3f4001a080017b0263a8800c080112702adf0805808040a90007e080064d730c00920800d693896908046582a8c008c08002a510615c8120023af4029e080114700ec708014080444b003248801608003fb085aac8036080cd00050083d52b0001f0806006fa90004608068ef00b0f48026165d18000408002f9007bf0801e08000c703cfe4809e5435a80016880b24001e08011f536df50800c6d13880038053d680064080183b054f6080b608010b1327614807608000670bc86882c68a6cf403104fc0ec00260802da901e110803c2d36b8004c083ee3700018081400878679000100802226b794001e,
  0x81d66f0001e080320801bd700cecc8052021ca8003212dd8c008e0809b6f010098809001e22800544ff3b00096080c2a700024c803e080018526e4788040548fb8003608001df00abe4801e08001eb080025f048d81001e01dbec002608922c90000c88004868ef000e0106e70004008152bf00063080324c12dc00300800fd100409c80340805d17000504811003b884029825491c012e144cb80064080004908003a10a9651000e09499e700001c809c403e7c003411d51c00d409286a500001c80f4080060702c4b4807a11d19000580800859008820822808001bb066990804408007514a75c8806a080007fa7eb24803208de2b30000108024080c0d3000cf8800408000e5027e408042c82134002616df900070081f1090004b080a23bf1e400b005801c008408001f70097cc83f6082e32d000098808a0805e27000364801c080016701712480020802fc3011c48802e158b5c003c,
  0x1ff04003402e044006c0e6dfc003208047a5044b6080781b5170001c0b35c8000e080006719eb7480b222d7d800900800e090338e8815205e10c00ee08006071065a8802c080017b0ac04080360801933001b4c8018033d940048080067f005764805828aea403360cbce802f408000b541cdf080300800fad001830800e1d894c000a08001010180008026216164001208315890000b08040cb5d10007408003c701a588809067c7c8000a0803e63001a94801a080245f0041c0806a09427f300000c804208006f10055c8809e081033900073c802208013bb0761e880c632850c0002061bb800ba0abd04010005f0f4004a0800f4f4a1b5080ae0810567002b0480d808018fd02e4a4814408079cf00be3481d2080076d00efe8803808006a10cf688816c080f4db0048f080360800305008664806e089d3801a2080bc99000fb480720800a3d4346a08014080015d08001df00e009004c,
  0x21fe8000a0800049107034805a08000f1012a208012080016f08001850afca50018080416500ff248020211a84006c080436904d68c8066c32ee8000a0818f610001bc8012045090007e08006c522f1f481e208003051ab67081620801d9900803c81fe082eead0000b0803a210a14005a2c3f2800ce1e99ec000c080042d01f2348046080016f00dbd8803008002830670f88024041760003023544000121a949c00080801d3f000a24800a0815f910000a8803c01b000003608003370117b4802008462310002b4809a080502901992080860801b6b11b2a48028506214000608430190002288078141a080048080000b34df28829c024a00004291e21400540802cb302babc802e08007ed1b4218800e420304002e080013d2eec00812208001e7007f64816c2b55dc012c0804c73006f0c81040849a0f00025c805e0805dd301930880080800a1f09bca8801c080003b080004703d081000c08026c9006d388032,
  0x80d0130046e480c00800ab500aa14809a0800edb00d74080e008020e306eb0080a00c8c40003e3ea364002a08031990066708028080139d0026a08020080031d0733a080225f2d04003608002830252f0806ed9c724005208021a1064290812659276401e208085b70029e080e808427000d2084c2d7000054803e399c1000300416300066129e9c014e08007b52ad7e8802c08008236cc4f0802a0258ac003c08001b7192a348022080116f319b00803c2d3078002c080545f000e508028850260001208008f5010a7c8014081de5100017c802208017950039f0801a33f3ec008e0c6600001e080008b0800139041f1d004e0286680090af294800bc0804eb5006910815608eda1500005c81da351df00282341da40022117e88001e0800557027fe480680800821acb4ac80fa202cf800240e32e0000e088824700007c80340807dcb00e0c4810208000e90fa1e88098,
  0x8004fd0049b88006080085d074644808208362c300025881b6080025f0123b483da080080f01f7d8805ebd0dd4002a0801a690171d8800c5dd4100014082aaed000298802e719afc0032080156700fef880104ca7180018cdc1b800383a5a580024081827b0024e080480dae100012080015d01642c809a085079100004880324b671c00b80800061028a1c81620801ad708922080a20e2e9c002c391634002a080040f131f5080e40806571000608811a0818c7d00033480842344f4000a095dd8004e083075b0004ec80f0558714000e080db31000bc0801008000c108000e9021661003ebe3984003401bffc000e08005d10032e080160800cb9005a3c802008013273eaba4814a857660001e083776900075484f853c5940010080030501a8ec8036aee388003008006bb003cd8806008006a3005958801e8d19740006080001f12a0808072a47ffc000c080067f0027248008,
  0x80110546da5880400800b65003df8805606a19c0010397cd4000e0a43000010205320001414ae18006c080135d1e7d6080160808f99005f7c80062fbbd8005408012af45390080140801231030608804608006bb02b29c809008009c70035dc800266d25800340800241b082c0807a0800779024064800408096d10002f4800603f3d800440807c310001d0807e0801319000bd4806a08061130020a08044083b7d9000068807802de48000a1000035048c8481980845eb900003c826608165e5001148824a0805e69000e4c81260809cf100091880682159c8008e0859d9500003c80620804d1b000e9880180806427000b088042080028d0abe9c800c11e25c001ec970c000660f506c0064cf390c004403a03400c619d7e8009c0a44e000040808e7f00028880243519f000540b80c8003204bf9400fa0283500006088014003c08000ef06b5748032,
  0x13ce4801dc2e77d000342995c8002a61ad840056,
]

theorem S0 : RSFrame.seg 52065413000000 52065413998792 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410504104400011105511554015151510114544514144501555554014415515545550455155515554554504155515555554554555515555555555155155555555555555555555555555555555555515555555515555555555555555515155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065412991808 0x0 D0 8090 = true := by decide +kernel

theorem F : RSFrame.finOK 52065413000000 52065414000000 52065413998792 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410504104400011105511554015151510114544514144501555554014415515545550455155515554554504155515555554554555515555555555155155555555555555555555555555555555555515555555515555555555555555515155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065413 * 1000000 ≤ n → n < 52065414 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065413000000 52065412991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065413 <= b) (hhi : b < 52065414) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065413 52065414 RSData.cov b hb hlo hhi
