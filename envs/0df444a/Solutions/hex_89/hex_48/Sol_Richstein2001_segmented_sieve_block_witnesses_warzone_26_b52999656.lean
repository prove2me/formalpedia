-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999656
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:33:23.124272+00:00
-- url     : https://prove2.me/submissions/1d045045-221c-495c-ac39-182ae1cc7adc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999656. Every even n in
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
  0x80824f00984480360806ae70010608010080172702b5c080680800a130d8d30800a217a4c0018080050b08007c300423d00380815f43000f7c8006080401b006ef0800a08171e50000b4802c0a48c4003a08001af0085b0810a07dc0c00280855fb50000548042187128003240e17c000601c8b800d63c789c006c08097eb0052a48546a430e800260801fbb13c16c833c1814b40018085d84004c080340100258c807a080175d000a28804608099af002364802c0644a4002e06de4800300dfde80056080151700205c8022022428005c080e84f000aa0800c08001a30800607019109000a08326d700009c80060801ba7000a08802c33377000a004bf90000808019b50008c0808a0803eb90010ac801e0813ddd00077080062532a4000a080b39b00bf708054311238001808015430017b8803e02f7140078415b7400640dce3c001a08017770093d080ee01f59c15de,
  0x8791330000e0805208096fb009da480304bce340050080029308896c810217b178001260a39400f0080051b1482048064080d53700525c801e0800557339ed0800c056568003c199920003e5e7ec4000a03423000506fe2f0003a02934c00a4050f54000408032f300e5a480cc0995f400e4064f1400186c8cdc00720804ac5004f688258080683f00100883ae086057b00003c8032080047f044f488048080739f004318803c080011b1c5140800a04cb3c0006c3be20008c080866300125880281176d8000c08000890800515064e61000e03602c00e40e040400060805da900a6308054648e9800100800f7f172b78802008019a303b4988040080fdeb00118880741651c0000c08070390054b880480803daf05aa8882440534900626081d3b900023c806608009a35aeb788034080030100fdb08008080038fdc7800800c0800595401858801c041af00032,
  0x8000df08001752e3015005a080c0ef003348809c03f8a003420a8689500000c804e46b5400270080015b08006a101386100f00800aab1348808044085d98b00003880600ad7080006127c64008a5c0b5800120800fd1005b7c802a01f82000940bdb28000e0409b40006026e300016082df13000ad480440dc474008208002f900aa288048085028d00004880800800305387548808a08605b10001fc801830565c001e1fcfa800be6b778c0008080037338ea8c816808020270055dc81b00a714c00480699bc01aa080064744ccf880222e13f4002c080ea6d000fa4803408000b3a229ac801e0842e57000078800c0850eb70000908030038e50029c080387100389881fe08050d5028c9c805e0803e29000540802a08001af07d094801a084ae010002088058b210b800509ea2f8001e0218ec005e080b48b0005d08002080170f0768dc80760801795008280802a080007f11e3448026,
  0x701294001064f3d4005c080031d35ecfc8030080d0cd00067c80be0e7bd0008408021a1002a7880d225cc74002408002e30097ec8002080042708004ff003f99005e0800259080028d03f775007e0800017080001f135601000e16fc64002808001f70e82548024080510d013a4c80c00809e53009354802a05c68800060800c6126f6c48030186edc002a09f0d800022e54f4000601d54800780800283095b88802e080a2bb00393c80720800ae55038f8802408008dd85aa308006849c0c00c0094fa4009c0809103002934800601fce0005608165890001048046080396b00340880080fd118005208002b350e68c804e080a6490050e881e0335b98002c0800139080040f00b6c10042089c40900001c806408007e10080c480202c91c4003c081ac6900035c801e080074508b880805a6645f4002a080017f08002a1009699003a080025100fdd4803e028508022605ec140044080121d04a9d4801c89f1cc0018,
  0x456690002a080723b006594801a305fc8005e68f12400060830d97000060804208047dd01e15c801a0800ffb008318800407b5a000180c4e90002a080010d010cd480140822a2f0000dc802a080125319e620801c2c0e980048087b580012080024b1478dc803e0801e0104101880160800761004af48056080015b17566080460800c6d057c9c80120326700024080145900dcf88152022e14006639a6a8003a8eaf4c027e08025430258c8817a08288c016008002653bfa9c806808020b900ea8c808a082ebd700061080c4080083f0fa06880060414b4002c08001b700e5dc811e080476f001698800e5a68fc003408000b5080010f01f11d004414086401540983d1b00000c800c0328d4002a0885e370000a880a8199218008c0804133004600803c08540800220801af301a91c80085752dc0028080438d01a9c48042085a1f7000060802c3c2de80006080450500601c854c,
  0x8460010000948090080127d1416c480400803d0d001d3481b049a8bc006e0243e0023a1fa654017208037f3038f58809e05e1a4000a0807dbf0010988008080a3f100cb48806c2787500016080bf7b001c5c813e0800eed001788800c4eea3000020802d4900203c80460806c9b0060c0805c080246b04fb8881320802a9700862481ba13b5d000320814801001da4800a36b5f80092080d37500128c802407af0c00c408015c1042edc80020803f650004c080100802c930007e0802008020a1032e60801608001fd10dfdc800608004ff0177d880020800e2f16e0a4809a08ded0013402ee680024c85ac00006080e77f0044e4803c238a2c011e080178d03cf0080080800655308d5084d808008692bc2c0802a588cfc004e2a5e500048125ac000ae4d3364000e0b3c0370000088258081066d0016b8802a2abbc400b4080e32300044c80b408015970485bc804659e9f8003c,
  0x8069df000ec480b63fc9e802400804859005068807808021d7003a28805e0800b89054fb4803c06002400240246b400020a9f88001c080011508001eb11fdc100ae56a81c008c0801b65001d0c810201a9c80016ad3e2c00060802a6b001ad0802a6ac0d4008a0800a7f0493c88024080871d00282080080808a230010f0803008007db08bf10805a08030590071d4841e835380000608008410078b4803608003b303bef88054cf6f60026c0801b3108f288805e2f127c002608131e300028080348e2dc8003851eff80010080026b145308809c081451b000ff0804402d63800f4b053e00174080006708000e306efb90014027af0001201c364006098052400b808005a758ca3480844c275c0068081021300020c801608006a13b9a48811c4befc0005e0814e750018cc803e0210980052080152927983481921371c000da08099fb0022e4801c080016106c2dc802c,
  0x81036d0042cc801e3951c0000208010bb00111480120802777051c9880341243b0003208002ab00c604806a157d2800de087010500003c8392039fe801a808016ed08bcc8807e447b9400500800ad90902ec801802314400a608000b5023310815008004ffbd0e70800c047a48008008028ed008f4880480802047000f68804e299fb4003027421c008e0888e830000f080180800a6700516080aa65332400ee02727000261ceddc003c20d3ac00be1aef5000ae080050913d2bc8122082ee61000650809c3678380046d17e640020325e5c001e2b8910004c1b78480194080089b01f5b0810c08010af011b98803c2e0e0000f251d1840024d62bd400220803ab70007b0805c0b1d48001e0805827003ae4800ac30768001e0802fd100116481b60e6ca0011613f81c01a8080917b00885c806e08182c90001d8815a,
  0x80aa710028bc802408000951cc4c48080080152b000e2c804801b5bc01180800359013344803666a380010808007570a76d083600800d1f0024308206055d84003005e5040048080c2bd0008d4800c4cd50c02940a04fc00421d46d0005e08000e9025ee480025d31100064081110b0001f880500436180088081ba1500124880540800de7027b7080500ca310007808001e7086980800a0807ed300c4ec803007167c00062e1100003e0800f4d0f51f480180800b5702af7c8022080fee9000750803c2bc008000e0e410400b2080294706d6c880aa02a9f401f808089390051ec804208006a300343084fe0b7d6c01e608006a10054e8800a080056506ecc4801a323fc0003402caa800021f2c0400280800be939f81c80186dd694002008039e5007f6c804610e7f8003001b0d800ae08068b10006fc800608000c7886a4080600858000042,
  0x80683f000704803c08001cf216e9c802e0800025080004f3d30b100440800185923438804008052e50384488122080148d0ac4fc80783cfe3c0084050fec0060ac98c4003603d4c0002208c8e0700008480509c9b14005408020110353ec80120852e7f000050805403dd0800600818a2b0000c880e807b0a8003e082484b00113c802e08002d70aed80804e0802c6900974480420b3d600008080180702e2b0800604e88c00180801387305ecc80d20363b0051408044590337088008080251306f248800440b630006c08001eb0129d88002da18fc001c0234b4009c080538701e80484102f30ec002e080e8e50001388074081cbfd0011808048080156700c890802806c1e0001a08080bd002644800c2e86dc000a080e1890038408044080149f1647f880063cfae4000a080878f0128888014d024d0003c08001070800425015db90024238d90001c578c2800180800815001e18802a,
  0x800095080021d096cb50068bd5644009608180490000b8803602a71c004c061734003c080159102694c802a080da5100151880e6099f5c00ea08009eb00846880b4bfbf600166378d5c00420844d9b00015080d404134800700801d2300274880260d29c400222ef908005a080075700573c816408021e9000d0c835208052ff00fd9880bc6324e0002203615c0084088bf9f0000248008044254012a08000bf0775b080c608027d102e97480020801ec7112a60800a08001b7080023b01cd05003008047fb000bdc803208001bb1c2e9880225c3c7c002478ce1c002001cebc0048080161b0016cc800c2cd16c00361e465800b4066ec000a008002a17b7b00832a6f9cb402b80807669001c8c806e08b68c1000020805893d470005c080036d0230f88018081c843000248810e0ccc1b70000048042082bb1d000278802e047cac0014085345b0001cc8064085d70700003c802c,
  0x6632d0002608050fb0025dc80040800185071b2c80260912b61000050801c08223f90001988038080049d003538801008004a90065b8802c10cd50009a080d265001a64801a12de3800060808d710008d480300808a41001d5c80f4a0625403487e4e0c0006080617902911884aa08000c1022adc803807aa14007e08021490009688004a2c450000e073d14001e02b2380058080028d12a81880260985c40024032164004c03b13c004a77226800880837ceb000258806c0672c0006e080d17d0029e4800c0297d4001c0800b9301841480208b9714000a080004f5cf1c0803e13b27400fc0805747001fc4801e0376700022080064d02418c801a081c60f0004b88118080017f00ec88801401d540004e0445b400b26e7e4001f804c29001e808005cb01468080060fd49c0070057c24002a08011a52424c0804e05580c0018,
  0x80058f067f4480420c9f00004a04f5f400880800161026334804e080008309414080020396ec002279723800f208003ad00cb0c82ce0800293053898800c080011503cd20804e023e44001a080f07900473080224125cc006e261d90004204dd3400d60680400438081e4d90007b08036082a7c003e083b8800062ad12c0064047e1400180800dcd00114c80089b7d3400420a4db0001811ee2000c6080045d01f43c801e8579d8001e0801b9d008aac804608000a709c63080180328e0025214151c00141cc2ac005a080202d005de0801e08a8140070080017fd4547c81200804d270055ec82be187e7801d4075ea0000c02bf9800800506c8002a15fd9c0096080010f026cc880120b9a2c00cc0e31c4002a05ae080096080076d00d33c804c086ad3500003c80200800be1694cdc80b2,
  0x117f500144080010f398fa8819808079ab0010b8808208005ada6d0c4801808012b500699c800e01d1080034080016137f500805408002f9006498804e6ad364002a080b11900055880240800065080009504c4a1005408025970059e881d408079b10033f081700d205000583c5ac00014080be6f0015f8807c0800511005220830e01c76c00180808f690008cc8016a52c880008b82778002a6ee934003608005a7030ed8800402b23000b40801a7b01cab88050c66b18000418e040007a08040a300d514804c080760300201c801e08007f70261d8803008000c72066e8804a08025ab0012ec80f00890031000034814a08009f52780b0815a0613bc00380424f4004c08001914e8d9c807208005090e27d080aa0800bcf88f18c809c0805f99005a64806c0800107013e64810620aa8000d27e58740122103d0802aa0876f4f000024802008020c3000ae4802208018d7000cc080140804fcf00a3b8800a,
  0x804735002200825808000c1056570800606b0fc010c0826d110002dc800808018d7069d848046080006d080044904ab51017008022310050b080040800fb508e488805009d8b800480802e19001558805408eda1300001080049f4b48001e4ebab400a80800815008a84805a0d7c58002c08066730040f080d20800f0b3801ec8078036f1c024c06328c0028080872b00147c80322186f0003a0511bc001224073800180800709016458808c080011920a3d0802e0a6836300000c81860465480212059b54001008000fb02a21c808a04917001020259a4000802f09c01f0080024b00d56c8006325d70000c0801445002b38803c0818e630002a080620800133ba1e7c802808d6c3900003c801e0800d2d0013b08018080ed550064e080723fa44c001a0614c80030080891b009ef88048651fc8011222fb24012e080097702c0d8804e0800d010042d480600257e40126,
  0x14d7b0003008006f73e04908036a3bda4001a569ff000a20aae6c0046048ba0000605f0c4004a0800a1f4b4ac08046080031d687e94806208503b90000508016080015b05bb9c801241e1a000147ed678001208002bd00e20c802e080003b1a005882f4312450013808029e3002a6080020834e670000f4801c0802f51002bbc80300801387095d6c821c0804f4900830480180801e490a3adc81f208006530c7db8818c03b3a00090081772b00180080b037a8a0003c01d348003608006110cde7c80060465d0000c04ad58005410a050000aa143b4000e01b740001808008150198d0804e080003d10000492e804d001e080430f0043a880660800b29008b1c806c080a51100259481720843f0015e08034f100b75c80f435504400b404ac340032089f9fb00004080540829ad70000b880040805f950003f0806c2d36d800300800eb901d118802c080082103a1808240,
  0x120544000a01a17800320c028c00043dc164008405157c000e0dd4f8001c0802fa50009c0806608029d500084c8146080089f001b58803408006853b3400803ccff798000c066690005a0fd38c0042080006187bfb88048730ff80008083aff30004d880460800fd912e364803c98c3940018080395b0003e4801808b8c7500002480180a4e6ab00000c804208000ad8d0780802a080010f05a5dc803005258400243fa224001e08107b70013088038080065b01f838803603925c002e087f4530000f0802a08025d907e354808c8e2884065442804401a2080563f000618803c08002233e7240802a08140f300039c80ec8085940010861b64004a0927a000a6294414004a315b800034080035f01fab88048b697180042080005908000710be1650006080e8070003d88024362a90002c49a938006008000c1c457488018081b2ed002068801c,
  0x4a2c3801d00944f9500003880040301e000600257a0007a080015d025bd4800c0ab0dc002a080020b074c00807e080046959886480482fa73c00c6080009d08000b5070dc9007022234801322a7ee4002a0805cd70188d0800ea174dc000676c6b80028334c0800080802065000fb880bea6152c02480801f91030bbc81d4080047f011bfc80be0809257000348806801abd800407f7bf8001e08001fd08002b3055a7d000c04329c002608322ed000998803c080a0e5001ff080d20f070c001e0800fb5004270806608000a301fe64819c0801d7d000f24809c0801bef00fa5c8048080043fce762480440d105c00ae0849ef100016080b468dec800460a62e40006a19520002c139f58002408001cf01390080c0080002f08000491605810046358cd4000c02427c006603ea90038c11162800e408005f31b4c7082a60bfc3650000048016664e78000e,
  0x80008b080048b039661009208000ad7bc974819210d25804302cb7e8024208019b50397dc805a025f00000a0e0cc40060b1f0b40018080b1b300017480120324d8005a06174c0018302f7c00140ac8c4000a9bba880030099f7f5000018801a0813409000b848010db54cc004e080123700fdf880d41892c00058079b90009e02551c0012080049d05c6508006d79474000405a5c400140806bef0005fc8016080290500115880120803bcb023d3c803c0816a23002a3c80020438c800402257c800fe25f42400c42da68c01320800071080016704d1c1039008016eb022aa0835424e568001809dc0170000188020081dc410005788036081d7fd001304805a0b36980024301a60001c080d157000288806e11260c00060803661002780805e080137b000d8c802a0801ce10dd4f0800208001b705cd34801e162f50002a08032f300d40c800a,
  0x8000e9010e908050116ef0001e08034c90026a4806a0827b51000120802621a504005a08001eb080038b009f21015401bd38002608017cb000d0c82820802dc50008388064111c60000c0805d65003a3880ae0800f7f0011348024080246b049f2c810e080e4550007388030035058013402210000a008a0c000721d0d9c016408005fb16b6c4800406672c002c0273dc00e2080002f0800047068431006808004eb03ed20803cd72a38004002665800260802527001324801208031b100330880fc495ac002081e9150006cac882800b066e6c8006a080125f035a84808608009a377a93880ee02322c00c80802a830267d4813208005bf0471b8811a08069b5015af480f0080152b000f64803a08003d1008040800c080f835000258806c047730009208010a300c8fc8006026f2001248993b800020800bb7009adc804c9557f400362b0a10001a08013df11fb0c805e,
  0x23a48003c08005d500858081020801931005a248078089e70b0000cc810408008056d411c80600804f75014bdc80e808002ab00855c81d013fc4c0018043c640034068394005408168df00018c807e0807f63001ab880780807d3f002508807a08831c03a008115f1002544802608008ad003b9880280813d9300049880423abf6c00b0041e4c002a08164930003e0802402a84800be0a166b500000c800c03dcd400141bfd3c004808016d90257fc806608012fd0412408058080e3ff007590802001d5d00190080796900a4d0800e080528100092c818a06dc8000b434d92800980802ba50b7a2880b808047510006d88194029fb0025608026b300e8bc804e0b16d80084a06e00008c059a88003a0801efd000a2c80e608003b97247f8800a080149938e0748002084acff000050808a8d83fc0066080a5e900041080047b1cc800080b78f8007e60be940046,
  0xa301a4004e033da0006a086ad5300018c80200801c81002134806613310000300800b89080b608198084584b00007084b008002c50dfe70800a01abec0018080cd0900810c8020080028100be1c806a080002b29425881bc39c6c00078080132d003990807840dbe0000e0801fd3096d64800c031024004803a6fc007e0800bcb007fa0804008001f7716d6080080801d4b01cd90801c9be87800360804fff0028a4806e2406b000060800239021e0c80600801ca50da12c8028084f07300014480c6082d6670001f8801408044ab0088c08196080158f0024e4810ac40880000678f6a400540807597002ffc80760805fcf002e20804e2c0fc40230080052f05206c83cc089b5c100002c80060850c570000408022038334001a0800c910028e88088080a2b3000198800e08005e724ff34802e08006f1002f4080120c200400060cf270007485e268001e9daf9c0036081ead300038080c4,
  0x802cff002964803808009e331c414801605f67000420810ff700291c80420364c80038c5c85801120836f4024c127404011408025cd005694805a080063d1ea9e083fe03297400160800f070073f8809608006f10a22dc801a04e6b8000a9fd82400141b8944000a05380800200e2388004e0802ce9002e0c80222f2638007a5cc474000a4262a0002408044fb000e88802604864c00a608000892cca00804a0804799000bbc81142c5fcc003c082bda700011c80240800a75104a8c802a61b730015c0674f8021a0801f910071048002080274d005b4080b8081603d002e50801208004250159248332088018008e18e0c40120775bb4012c4ce0b4005411c6ac00180800649006bf480360800ffb45f030805ca819a8004e0800493013a3c801e042c40002e08001df0f7524803e1a3b78000408428a50003608032,
  0x2d7698001e0800115080015b07e57d008c5ff80c01980809e3300070c807e089d0c9000098841408085fd0034c0808408006a30029688022037ddc0006080007f7d23c8808c2b787001f80cfce000240801d210104c8801602112c001e0800b8d0154b0803cb82fd800780801bef060f78807e080052700312c80b40801c45003a8c8054028b6c0020116b8400064c6490001208204a7000314800c0879f5d00008c800a12606000e4080145904753880504f3dd8004c1067a0008a0801da5000a2c844a0ab2e80134613d30014a279694002a4472f8001e1b153400120800d8d020618825808120df003668800c01dd80001e080007104991c809a91de5000a80800329574740802a259cbc0030289ee40006080263f00ab00800e080019900ce74803c6970cc00240800503020734800a08000f106705080240f3b58001a268ff40004,
  0x803761003ad88004080003d08000490f1501001e0800dd3002334802a080285d02a5d080200be6100058080006d48cd80802608017e9051cdc801e0801f4b00242880cc21c8e0005215090c001808005930054fc808407641c003c50f3ac012012231c001ad06b38001002f9b800322d1d9c01721a0130008a0805a0100351c8306080359b009ff082d6162a5c0108090cfc003819fb94000a0800529245430801a0c6ca4001c080403100384c803208035c302c500801c08027e3000e8880e6080904f0001f48012083139d0006c8803c12dc60001608002a50905c4800208b56ff00007080420804ea100c6ec80184b8434002a0821913000e0880300a03b8001c08113cf001590801e1b1a3400500393dc001e02fff80012699c94002a0db1000048dba2d0005a08009ad005c7480e208000df04f0f8800e0c44055000004801c8a4044001e,
  0x8001f74e9d30802e04932c000e08058f90032a8833008004d5004fd8801c0849b350002a0800e082236f0000c4805208023630fe160803c183678002661ef4c00060809ab700053080100812ef5000270803c09b3353000018807e0801dd7002a6c8026314d50004603a80c000c18e6c4004e0802803000d508038029b00009a18d4dc010a0803d803ee04fd94002608056ff00a1f08016080018580bb3c8012080f65b000cc0808c809728001608009fd00279c803e097d800046080f8b300633c803e9c7198001e01e11c002297d38800248fb4d000a82650e00002030adc0058080154301260c80260820f6b0015e080d03c6b40003609a64af00000c80660accc800120ee65c004808003d12dd8e4c0bc080186722a0b48028080c27700161481ac0243c4054024e50c00540d65340016277fe0000c084cdff0000488020,
  0x80044f2e0ab080343c0d98005a080010d0c4dc4804a322a2000302d274000460803a6d005484800208ce7000540809ce90002688070080207d001d88800c08024fb108db0808a03e904014c0a7654004608004a389dfd883e004b38800220800f5b00108c803808ae54003a08005d54570b0805adb7c44005cb9423c00580c68dc0002076ab0003a080e755000ffc8044da5a84001e080a9a300318880160855d9b0000fc807e08005950052b0804209b2d4001208000adaada6880064b324c0078041904001a80d5780040080021d08006d300b7d901be08079ff0030ec8040133bb4005a103278000e086989500014c803006f7fc00c60802077000e208016a1fe8c002a08001fd080040901f921006050a42000488e39b000320801ea10457cc800a08000a7071e08802a9b541c00740800a3105711c83ae08006df7dd70082daac7c7c000e,
  0xcb42c001002ae04003c080952700021c805001d344005e098d2530000188044080b633000d9081a405e59802866644ac03c20817cad000a78801e102d7c000a1b58c8002008001c10e5b38805808000e500f8e88086080b10500115480780801a9300098c81fe0802e39000d60801c08005030062288008080224f001658800a0800bb903b31c8026252b4800040803b810472508038080e2870031c0800408005ab23bfc880240800b7b01d73080ea02946c001e0806341000f6080486aa550004208021a1001734803c080015b08001df0128f500f208007570429b0800676d08c001001cd1c007e02bdb800f28810a400a80a2af5f000014845a08000fb08003590241e1000608001a5c95d9c802678e4c8001e080074f002974807c080076d1175ac801e07c5180042054744002c0554a40082087c2a700010880c612044400080801b59006424811e08001df0115e081fa0c5e54004e,
  0x805bb1006018804e081ace1000954810a0aa7e803300807ba9002dc8815408001e701cb60800e02dd240018023a1c00d80808837000224802808436c00c6080004708001af082ba900aa09103400b24b64500068087b079000100800608024d700e9fc801c279504001e0807ced00f180802c04130800100f2b3800f6080307900540c808c9454fc002e080aec50007088050539cd80070080b9cb000978809e0822aed0001f4822e08062510075b083480805a6702ed008034080009d0cefb880120443ac0054464cac001a49886800100673c8008a23d81c01a65098b800ee08a72c0044084ca1b000244805209568c9000030801e285aa400020863f2300007080100808be1001d10800235bd74001c080474b004f74800808eabe3000044805a0800d8700bb1080541b59080046080582b010ddc803032ab04000e02750001200c2440002a,
  0x1f19c004e08000a70193c0801c082570900037880381f4a08010c083f4ed000180801e66eebc00f00801c5500156c8044a1f55400129446c8001e065b2400162000003a2841080025d065c004e1bef900012200000738abb480107d5f74009006054c00383c78040012228cf8006c08007c3130a60801816bb5000400c519000501396d000184d6960001e080bb69007844815c080058f07e07c8034080040700813c80380802e2502159c800c0800dab00e16480a24365c802ec01c3e000bc08025f900702880280800a7b1ea968801408005fb00cd90804c09ac2850000188074080e9690007d08016c1fd940032080392502cf20806c06bcd80048286238004608485570003b480c64831e000f814437000840387e8014212cb64013e0801025029dd881080a3488000e08002510307cc802208004493df2788030,
  0xdc8ecc0148080142f16d49c8084080819d00606c802608001af014d9880ca8b1b74008a6370e0008a082b0c100009c802c0801c4b0017ec8060080486d0018a480785454bc000411ec2c002608016bd00c8f0806c0806ef900204880066bf90c00540801d21049b14800408003d100851480b0082fd590008ec80820804c7901dfb88066061ddc0018080086902042480505dc3f400240801837012764819c091c2c017c080064708007e1002dad016e1fc7f801aa06973401960802d4904bca880e6080050901f52c8066080017b273a108066148c1c0024083419f0003d4801c0802e570008dc805a05bb900024080004908000b371df4900062005440018663e040008080123102b23480346f657c002408000532202cc80140800a3d14f6a4804e36d56801f608fff4700003c840e0800d85125d60806e20537c006a25e8d0003008003add4b350801a0800d13028624813c5e5ec40044,
  0x80035fa641188098108e7800a00800641002c5881ac0800e17063a6080cc278f9800e408001c1066200802a18f1540004019e6c0006081122700019880f608003c7a1e71c80d40820f8900028c806a0803e33000db08090080137b0018f0808008002ef2dbd10803a167694000e055a800006132c9400400806e9300ed9c80b4080a52b000624802a08002ab007278801a0bd40c039c51ef2c01b6028360001e31b98c0016a3b8b8002c01ade000043557b800300892a970000788012080006708685c8060080096b0093fc809c08010b1160f44800c0805b2b001c8c80aa032e70006c080121f001798807c080358d000de0804a080028138e4b48082080042508007cd003f79000203a1ec005473b254008208002ef088d58806204d93c017e22552800d85b0d88003c080f91d0000f080480800f95006060801e080013d433d1c803e08986b7000088813c08029c300069081e2,
  0x80059900d52080580808ac1005070804a2e6b8c01660800071768270800c6c7c3800440c107000040875d9d0000a8801aa06f5400289b5b5400080bdb9d3000004808808064db00039c80741d0d9400eab593b8001c08001af00b670804408894b90000c8802a39667c00be0800047113d188008034918005eb2872c000e08005bf02eed0802e080110b016f2c802c5bd96c004008006c540f3ec8042028d880108080a4270007c88104080025700fe8085ee0521d4001812bf44002e08005270047b8802c080e37d0019c0802e08042dd0015cc8012080004f902640802a08001c924ad4c80680800d03125074822c02879400020802d6102b7c080280801247009810801a0803c5b029e24802e1f55a000183a3a100020031c9000540804159000e488076357edc0008028c1c000a0807b9b00ef88807a28480c006a08000f11580d0817c0802d07000ad880e8,
  0x8006410091d880184a1c380040080048b3744d88074084487b000070803c0b579170000088034080005908000f118a29100120800dab12beec805008003df1aea84802e0800f5306831080065e5a7400620800b29008f6080423c77d400a014d18c0072080172711c478803c039240007a0803d2102ab0c8012042688002a0801367001f04808a0800623027a40805e080006d226fd480300800101133fbc800808af84700002c837202779001de080033baa519480de080166d019848810808a5c8b00001880260bd095d00000480420825e23000088803c080a1ed0005e080340802a5f003048800c01a16000500800ffd003740800a08000e5080020b01289501e012ab3c005c035e840064080055104bcb4802608072cb002ce080421d6264001e080132726fd208028b39fd000020786a40018080013d013a5c804208086990001b880520804de10005f480b60a4d98032816a74801ec08012712d8a6081680802a1d000f308038,
  0x800301080c9c80a22637e800280803ab700a66880020808ecf00b21c803a03ffc000300205e000900800527080063d006fc1002608216b3000eec800a080003b0781e0800e03f40400040801fe7001cbc807a0800cfb008cc8800a080044f2b9ecc809e041738000a08010af00ea6c8110080040700d8a4809aa3d97000a8037d40025a6ce744002808045e300252c803808001010ab7fc804608005bf05b2c0800c088a9890000a880021da8740024792124000a8bf5d8004e08007ed0895748014079c1c007e0da46800060892f1b000104806607f250002e08051df01f4c4806e84dc880028080f5510039d8810a020aac04d4080341b0167748016080001d42a140838c0416180004080035b0107a0801815e670008608004270d03c48058290784001e08000d30155b880120801f0d02094c80320446f0002408020e700185880280811abb0012d88090080008303a4e88038,
  0x25a8d000180804409001dc080820800f2509ea6c8134080009d05a49c80340801cb5019c74800c080cd670034ec8008028d2c000a08358210007b0801a75ba2c002ad85c9800640809aeb0005a080080805ebb0074f08066080611b00071c803c080ac630010cc805e080ddbf001650813a0804a7d023824828c0801d6900882c846492c6b4001004cd4c003e49a32000160d9e6c0042080441703ca508048435d2000260807019004aec8030085f25100004480460802975000858807e080010d012fb480320857ae700003880d008010b10251b8801408043370433c0801e16648c01740800b570e38548012080502900f1788064080040f008af0800c08052150016988006287cc4000e68983000040802ff502ee18805a0801525009f5480b4029a24001a08004b10d09d8808274b32c0026046bf8006c01d5100174080188f0767688562080167503e184800e08003fd44613880a6080006b17064c8008,
  0x37c23800781e39f8003a08001390345b4802c12439c002e1f51e0003c082089f000a3880420800a7b11facc8006080004f1604b880300800ef903f4388078138f78000c0862cdb0000f081580802303010ac0801c08089cf0124c880440d2500004003d380031a080ac930013f4831808000e508000f106025d00705d7a7c001a08013f32d82a880040800599023d0080204daec0000408010c1043278800e080336b03112c80340800e2f008f4c802608006fb410df8802ac74d4c022c0a781400120a7718005026648800160800e4b00e31c80e0069b140172025fc800060800be101764c80445bbc94001008000ef056ab480e00800e8f0099f4809c1027c4009408334b1000054834a32a740012a08021d7001134805c2c34ec000a1a5e60003c5d1668001e08003290acc2c801a0800137031498805e0802ff903e64c802c08018b9001994803c080af2b00c884801e,
  0x80bd59005e5c81e605059801a4093bd000c008001e7b59d70814c08001b157035882a408b91dd000090810e6b4ef401888946bc001208005a73142c08042219d84003002ba6c001208028df002d28801808004690630088076860f1c00145b7344000a23d12000209f1e200018080d1410004d080040800b2d07b34880320801d87001d3c80120801e9500fbe0807c0801bbf001458807208da083000024807a0802f810aa870801e2baf0c008274e050008608df59b00002c806a083068500087080184f5cc0006c05a198000c083073d00009080bcbf15c8001208158ed000334849e333bf80078025b68021008004c1082708804e080c18b00581c8010080877100a0ec808a08278e10003a880144f1290003a32247c00140800095029eb48018086b53d0001e4804c080003d13446c805c08102f5002504803c1750cc00580800d3f001be4801e080065508008dd002491017c,
  0xbb440003608002b308003cb00f2ad007e0800a630e701880620816c6100262480403ff18c0020080004744c11c88b654ab1800360800b935f952c80140b55ec00160c94c8007808007cd00c648812c0801517142260800c0533e8001e4963ec00261516c000120800cb336277c802a0805a11003ea8800aa9b564000220b850001002ce500002080069d01bc4c802a080e7cd0013a8804ca37760000e08045d90039ec802a0805b2b00bbf08046a5c54c00380803bff00053c80582bee6405f4080004908000a33f6ded0098080909d00073482400801f75001e14802a5c733800340801f990d731080620824d87000a348094080103d000fb4802c081d0230001c480464ac3a000240ef538002c072d400004375cd8003e02bad400220800a9700a5a8800e08021a10048a4802a0e8fa8005e0652a40012080cc410001988084c10920000e1448d40040,
  0x800eb1138618807416e520001008028ed043f80801202a114002c0712ac002a082390007206f7e4000a0247080036080003d14622c80060b514000322acb54007209fd7df000008800c100001d3298a0803601a30c0054349cb40030080207d0009c48018080008b04d674809c08000e303bdbc805802da2c000c3da004000e094ee000d00319800024080edf500091880740800ddb02af508054080064909683880280800cb9558468802008067e5005c0880943e6730005024d85004c808010510031c0824a082e4d5000114801e08669ad000030801a0440e4001e0801253177b808040064b00001a084c561000044801808c86c00220405780006080033d4d913c802008a584000a106d28001e3b289c001443f77400580872379000024808629ef580046240eac00300446c4000e08003f112b8f08088,
  0x844585000118800439b4900008084da1f0000808010180000b6c5fa0806e28fccc010e080a561000178814482d5a001c80254b0000408006c500be98863813f2f8005801ad7800120c8b2c003e08040df0005988058100007f472bd8803c08004bd06e4608012080089b7dff7c801e0801ead0027008020080227f008fc080360801b9101310c801c09be140012080010f01bfa88018021978003c03c1b000380249a0000a7efcfc00720812f49000198801e56badc00140804cfd00ddbc8010069f3c00c2046f60005801e6f0004213ef9c0020080006d08002410d717d002805058c00840851cb900009c801a080049d00ade0801e0803037006a4c803608112a5000db8800c08001b103da2080100802bf903a200802a080071f004fa4801209de18002a08002f50268ec8038086bdc7000164820e080275304cfc882f408000e308001610a5b410504062ad800080802c59047d088010,
  0x81b983001f5c80320823a890007b8800c07b200001e09f205b0000148052badaa000bc080011b016b988018057358004e06580c00060295d0005a0802f75020b4c82d00cc66df000004809a0bb8d80038c16ca8008401a090006408001af080061f00a939002c080017b00a1b080a008003a9003d5080b00a99700012022fb400781283e400160802e9d0031b0801408030ef0011f88016080326f004a1c802408024f703270c803e0800bc3004538800c5276e000242cfd28028608011f50c5fdc818c184584026ad9806002160802d49000ad48152082d12100019080181ff06000362a7a44005e4f53d8001a3f81c40034080007f08006d302a8dd00d20800a991922888030057a9800140800647005bd0807c08017770de2b88008080035502c76880180807c310002d880103df4280098080059927b3c8801227a9fc0030080009501801c805a0800eef038fb0800c,
  0x288f0009c1ca598006803152800060803a13009c7c803608017d51bfc50801c0f157800060950b1100002480b008012df0a15ac84fe080026505b930801c0802e9305ef38803c08000e508002e305e74100480802351015f3080300dcb90002a08068d100c444804827ac74001208005654c3ea8801401ace0000a01ecb4001a0800b47001d98804829a33800f40803ea102e0208150080059509024082060b695c00660804b13000b18800c0744b000460537cc00380a04bc00100a782c000e03192801140e6b10000401f008007408029e300368080283d28100006510aa40032080be5b00014080700c1860006e18772c00a20801645004540804608157d30001bc816208356d70003f0816e08112210008c481e66b60e800cc080cd570032d080060801fe1011cc4803e0848817000098800a0803b030006e4803801a92401260800e6b006e08802e,
  0x8024050b460c800808190630000a4803c117a54011e08009350109e0809004134000244e3eb8003e08002e318949480400c3c9c0018081437b00060c809008007cf00285c801408017b3000a84804c9548c4000e23129000a80808843002800801c080a457001f38800c0800355338b508018080020b02208080cc0803b59027168805017c7c801aec899c400840802d43079c5c804a080c221000f1080a804bd00003a0803b21000474806c080006b0cb40c802c10369c001008030cb008e2c80181372a4014c080ea11000b24806a0801b6500096081da02859c019e081fe13000f30802c208d68004e0800b15001f7c80187a416400f6080100f02332081d40800a5700419881c20805dc1005cb480ca1b5b200018082dcf1000450807e083e8c003674a0d8000e44b93c000a08000c7038268809239a0dc000a345f600062d2eef4002e2e62c000d8,
  0x30148004c021cf0000c08000b5080013902c98900624e7604005e0800ae52350f8801247808c00488413ec007211eaa0001a1b8864011e0800239064410828e09dd4c01be34cc180084294f10003c0bd818005aa16b94003086752c0028080001f08000678892e5002a743be0000618ee74012e01e208003c08018d7107980800408659800080801af3023f4880303bbac8000a08343f90001a480120804a6b008b50809c080abfb003cd8819a06d6f40268167484000209c9b6d000010801e080081500331480ac391c7400540818b53001e248068042e5c00120800737053f20808e66aaac012827e45c001608096e50027d880200800655024c688042080032b0c823c800402b614002425725c00d202a270002008008239a961083ba36eb7c002e18ba00005c0801d8903d58880422978240010,
  0x80018573c888804c080001d0af800803808001fd080059f00a19100a2047e6c00166eaba0006c0d43b80014594fe0000c0805da900272880049ec100005c08001c9063f3880160803fbf00264c806c0800d81195e4c83f00376d4001a04f1b002020a167c032021f1ac00160805bf10012c0806234915c002a08002330368f8802a080086900997c800608022ed010358800c104a5000220802089013c5c80260800cbb05ada080ee07b084003c0b2764009023e4940012080028d00727880080802af1003688800a08029750bd2f4803e06a2680028139d88004e99825c004a117aa8002408130690006e0806638698c004c083ab400600800dcd0012e481fa0811b6300291880ee080772d01041c820c08001e700a024818c08039dd0157e481a40804c7f00041c800c05efc4002a0b4e48004cd63410012e0279d4001cc8583c001a,
  0x801511006184801e08149d50000e880300806df7016468804e081b9c50004dc800608000470670d080100800d69045510801408009a30168c880300801615001738801e08168d9000674800608009710629e0802e440fac000eabe28800180802d9d001358800c079360000a0800b7b0dfa3480680beb64002e08004c70398a08170080002b08000832ed54100f0022c60023a080d8a10026bc84381b1e5c01140800185080025901b0ed00220c47d0000c080014b0f5e388014024ef00018178520000a08005db01d4cc80300800cf100e5bc80620800295038518801e0803299007cc4801c0800e210101c480182bc0d4000c081ef1f0000fc805a535248004e08001df00d4f4809e08001a30b162081de0800eb70afbfc80380671cc00225626500084080285101c09880f827c3f800f442b5500074081c8fd00012880641da120000204b4c400b40804ce100152c8016080045d0103f88006080654b00327c8032,
  0x800b2300609080084997e00078236ab0001001c770001e08005290051fc801808050a1002e14802a08000d3333330806208086ef0001ac80221cfde80008080d603004268801e0800a675ff74480d00dc95c02ae0801613008d80807807e290006c0800b7b2db468847208012c104b5648030080919900978c801e08000a7062ce880020800641080089f0028b50096998ba800041bff000018a9ef30002c080388f000a48803a080474d04662c815c080006508001750a0c2d0060047c4c000e797510001e084a0db0001348006080042d01d57880300802bf9003748802845d3680012080002f0df05c81081fe84c001432f73400548dd16c014e089dd80264080006765aa5084aa080092500399c80740800e1d007f64804e2c78680034081dd6b000090805408bb83b000018816207e63c003e08005cb0279888004080009d130620803c0802beb0061c8803e0800907006e3c800a085431f0000788002,
  0xce964008608009070af1c0801c0c28980014075c2000120afd5c0004064a1c003c07b5dc000608000c10964b0805a0800a570079a480c03e4f6c045608000fb00fe708138080249b00432082ee08000a708001072e34950054808aac00361f39b00080044c500018db16c0001e18bca40024080013308001850265fd001208237ef0002388078027e38001e080109100714480164950c0003e05c9e400300831a7b0000dc80a0475b6c00720801b050347408026080835300f65c804208008c330bb90800608009251b20a480100c44dc003c0877a2300003c80260800f47006a00805a0c54519000004804c0826a1900036c876a080089b009b208066080b46b001c6c800408001d32c8854805c0854b5100008c800a08003f1047f40804a2638cc000a0800a210058f8806c0800923c1a4c0805008079570006a080fa08000490d128c80f826a55c002208001f308004ff01f1e9000808205550006e8801c,
  0x802821000978810a1d996c00160c7d28008a08011f50021fc802a0867333000030801221b04c009883eedc0028058a4c0002080030100c7188036080c6a10011ec80644f622400ce0809373004b08811408002093232f081180827b6f0001e081c20807bfd006d74853460dc1400d8125ff4000e01e38800160800fe933c7ec8014c5dc0400062bfb88002a0803191002fa4804e0a6298000cc10f00003a03339c001208016e1003dc880660801499000ec4804a08003a100d378801e2134cc003608897ef000020801032a0c0001208002d7049c5c807404384c00d60800d85003768808c0812be90004f080de08beec02ca08197c900076083e4080026908006df00bc09003003ff68000608009a300a15c8016081a3050003c0805008001d30d08e080160800565213804804809138c008a084bbcf00015080306c3090004a080a3e700148480460203700042,
  0x80011994bc8080580804b25008610805a08004551c893c800e0801499003400802e21a3a4001283cb80000e16027c006c0800dc93319cc800c080078b001de48076176f8800d40801849039be080be0801a210a4d2480de08e188003202d61400180803ba701b2e480ac08051e300335481620801d410014e881d001da9800040801a510f237080020236240028080230300de9c804e08015430011a08332368b0c001c080172300444c8018080016702559c801a3fa820009005dbc00042289a5c003c0800139080022300bb2500060805053001aa8809a08080a50002ac80181fe114007a07e020004c080186703d068800e0402d4003a0802327034188802a080071f0800727003a4501220cdea0022c08024f7003228832408000e336348082ae080032b01bf1c803a36e550000e080431f002074802a77ce40000608044fb00107c806408022750f911480300829c270005f480b008001616264f4800a,
  0xaa088010409780c1000010813e39417402a426667c02d208000ad080015d095d09007808032f907889880300800f1700ffe8803c4425200004098c2800080810ad70005788028023898000e01c5dc003a08016f702ff28803808a09c7000038801856d298001e33dc940046028200001e099dec00560800a9f0015e8806a08018b90ea93c801247bf20003037e9c00018080694f00c1508024080018d6a6d2882a0085019d0000d883f066e478024e95f3bc001e0c35f00096080c9df0017fc801612a7e80032080020b11c69c801205dbb0007c0818f550000a8808012af780024098c8f500001080ac068cb8000c08d9c000300800821009f6080020804f6d0131cc803c0db82c000a08006ad0032708012080051b1ba1348020062594003c08002b315107c80a60800a99002c2880ba04a7e40024206214008a08001df0db138802c,
  0x80094f3ef4d8803089d7f8004e40413c005a02df18005c0317e0012609843bb00001c81b60800dcd354068822802b35800100801445042b58800e080051b005e0c800608132eb002b708016093ff8700000c800612796800420802897000d74808a08018eb0cc78080140807b17000e08801e0800b3f2944f480460801ca30019b08200039c70019608011e70cc5c4806603e898001401c3d0005808000951edd4080360800233893394803008019ab0021e480d20801381039930800c080ae4d005aa880262a59e40084b76f34001c19953c006e0803c43003730804e0800c611526248022444ff0013408029230022b88124080173301c8c0821202ae24002408009c71bcac4800a2f6ac000260801ef70132d4800631bbd8002205d6cc00241e75fc000608145df001b30802a0804b1f00069c805ab03058000808000fb00e99880b8b1bf580078154f3801e0,
  0x8136fd0001e4804608533c3000048806605421c004e1fcad0001e0801faf00291c8062a10db0001c1a2428007208047ed00180c805c1ea46c0012080571f023c9880ee083fa4500003c834a042fc8004808010692a8008800a1be37c0060080012508001f704bfb5000cb6b77c003cd0ae2c011a02244000a408007f7167258800a08001a3017814848e080065301208880820800655008bd48068080fe63002d748022d9d7f0003c0800407b81bc88008080023b080026b01b6990048238648002408008f913d110806a03e30400080809f23008bdc802e0803fad00057080a20802f57002ea48012080217d00718880c008465bf00007880e00b3c7801ea080010708002e704f71d001e080004f080006104ffc9003c080032b3d9fe08062096fac00482562ac009a0836bef00067881e207f7ec0012b73c50038a2caacc004e08068030004c080340800c77001ed8809c08002095951a08008081b26b0004708004,
  0x1abf34002a18a8e8007608006070a2f8480204688fc001249f348000a0800c9d003d7480080801f85113fb4802a0800b290296c0801008003010718208086044294003a12e3a00300080003b08000bf15a021067e01b59400180800e8f012564803c08025bd0009fc800e56a760004222411c002e1e5280000e37bed4005e0800de705ef98803c064590000205bc84000c027724000a0800e1d03b40080bc0800b9948d208802a06d72400161ff3c8000602e5cc0008022924000c03712c001608019db1c4778801408029ed001e80803004f6a0001e0b093c002a0800d21061af0809c08000ef0228c8832203c744013a080006d041ea083840866719000038802808b047f000048805a0332940056024c98000c75bf300094250008003e150c64000660c2e000720818809001b1480160803bd105c9108026,
  0x405e0009a08000530574d4802067ef5c00421d03a8017208003fd0165e4859a047fd0003608248270008f480e008019cf0013b48024680e1c0018032a9400483afb34001208010fd014948800655efdc00068b8220004e5d0db40060086e45300010c805a0813bdf000c50807808002f902bc608004080133721ba4880300804b07006798806208003b3507bcc8018084bcef00011c80be080ebdf000138802a08004b103b67c8014021d9c003638cda000340425b800662de52c0050080413f000f748010080303b0374ac800208009f701d0d88054080044f3d3580802e08000a308001af04d88d001401ba94005a0800a6302cee881e40f018004e8b4c0d000f4107e3800440803db501b6408064088f73b000048803801e1d800241c5640002808021fb0045f08030c47370003c12a788001a4d11040082080136901b7e080b4080146b002958800e,
  0x1bbe4001c41000400480804fcf002424801402539c002e0803ba5001068801408006bb1ebd108034080f223000d6881a025af38042a0800d131df1548152081413d001e10803aab5f7c002c103474005825c7ac0002076690006008035bd02a8f0801e0f0604001606f348001209eb740020c652e4000a080018d14c1f0800208007e10a11f4807208005570031a8800a0940849000024807ec40848003204af0c004e033778003007f918003a0800617033eac8066333fd802a208c7d40022080f3d1004530801e212e8c009008003130076ec816e105318049e0800eef627564800ebbe26000360800139080030101675d005e080044f003558801208785f900003c800e08005ab00a048801c28728000121800005a7becc80360fdef000a4d5e938001808001fd00ecd880060816ed90000f4800c1d2cac0138081673f000a248042,
  0x801349000bf080040802429000cd88024080006b080062f04d701004a0803ebf038ef480162ad8c00036080028d005e14801e08008c300508880240800175103650800824164000061829bc00d60800b6f0028f8803c6716700006020d840042480a8000720b9f7c0024c3693c00720803a4b0016508030080617900ba308012080019902879480660259200132081ed3f0000848092301fe800760831f7b0006b480620801b31097bf8841e0801e4f023a9c825e08010f33ae5d080a212efc40014a7fd34002a69e7d00010080103d002c108054080011900d3c8800e7225b4000a0838f6b000138804a7177540024080408700c4fc81500544b4008810c2b4004e0fe6d0000e0819f15000afc80dc0286bc003c07c284000c0808095009b1c801e084af87000210800e4df3ec002296c1500030080434f02b6b081f40803dab002558813603d374002c,
  0x8080f500022880440800241081bf0800a08006d90107ac808c09a724d00001480160801ce10175c8827c08411350000c0868a0800517b058cc800c47ed940018080035501074c80020804cfd010ae080340800c890078d88024c200700036080079f016c44804402ce0c0012053b280042776b4c004c0a47cc007a0c88b800340800f290e4c60801a082ddc30006f4804e63ead000060815fa10000a4801808001252bed34800ab32200003215398c0042c290f8004208014bd015d4c80540809053000d4c801e08217f1000490800a140e2c000e0800cf7086180801808006f127b5d080120800acf0913ac803c0800841101774800c06a3b402100801a1700141486cc083bb6700044c8046080079d0e9778802a080091d0c66e4804e0857739000078802c08439b50001108010aadb1000140a50280012079f3c0022080b4c7005a608024080625f009348811a21159c0012080038b004bc08038,
  0x8129310013d08138080078d00b8a082520e1cac00a01405ec00060801a35015e1080600815a4b0000f0803c066378001208102fd000144801e06e8680072080085307cb54806208170ff000af0817a3c3dfc01ce080010f03e12080dc089380b000078801e0800fef5dfc3c801247554800366002dc000cd388f400d8080258d00111c804e08277eb0003188014080201d001f708006080a76f001b5c800a0de930003203155c001e07ed7000240959f3b0000288058084d0810000a882128f173400f4078e7c01f20801bd900e5388098415498016808527c5000058820408018ad1e13a080dcc9c3780006ade71c0030080002f171ffc801a08084f100a228802410288000420800f4715de5c800a08000530a7c88800e08016a900218c804e080011b00f8b0808a080004308001910a7e55001c08aa2c004a08000971d8630800a080963d00abfc807e0800abd00f9c0804808253790002d0800c,
  0x8039410009ac805208018e5001ab880264ff07c004c05bca400240302dc001e0801741039d50806c080025f01ff08801e08005cb00356480600805345000dec80065a159000020801ddb00c4ac808a0b97f8000a07cf74012c0800607002ea481ac27145c019c080004f5b95b4803e08db8a1000020803408599290001c880324f2794005a3ea32000d8084db010000508076030e640006165978001e5a441c004e080160f002be080080823d8300023080044d092801402033c800040802f750087c08014104c1800520800493516d1483660804cf300499880120801625000e048098080312d00060480de0813bc1000148806048c45802be08009eb03f034803a027408002a0d9e54003e0801565001ee881ae1abf14001e0800ac101c0808008080022361dff0801e027574005808066410004d48002080004f080050303778100402178000044030c6800b4,
  0x801f390094c880062a1cd400140a400c0082080b32d000210804417e7a8006c08019a300181081a8082a743000240801a08005fb2a8744834c0801231015cb4801a538540001808c84cb0000708010080279d0068108048080061f08fa60801e6cda4c009675b8c80240080341301d0e881a0080214f0018b88006238f0c000c0b339c004208102290005b0809a08001c11d27dc803005832c005a08000830225d8800c259170003c2800007b8b648c048080155f2c6fb8800808108110000f8803c0255a0012c0800ad90c0c6881067ba25401c201a98801320800a49988adc802c432d4c0006080015d016990804e08001c103ad14806a08003c74534808068044f30007853bb40032e08264d700044480922f944000dc0c71b800380400b80078080d6d90023f8800408001eb9ec2e0800c0800101080026b0e80f900207544d8009447aae002480807033001d3081da,
  0x800607002b48802808003c7005f28806c7bc5700048080001726bec0801208058c700054c80427895280012083855700018c80500d6364016608018ad007008823c093a7b500001081f60800301004f2c80c62ab5080048022ff8001408014b7001820804eb2715c01184bbbd400d808000d30b3ba4800208004ff065720801e05fbf4000c080071f110e24801e3a8610002e0800755003bac803e09e9080064080035b0096f0804a0939c400a6080057703ae3080c81104400004cbb338001e874dc4001404080400f60801ea1033e7880822c633401d0083362300005c8102085ac5500004081c221ded40070080025703467480923bc9c8004e08055ed00160c818a080f805004248812c116f10000c080038f0a1d7880063dc674000208024af0105e8804e080a289002314805e01c71000120801fa500393c8050d9afcc00ac08006ad07af7c8036,
  0x4258f4000c0531d400304c5ca400344c17cc00420b8560014a080003d08000ef0cc7a5024c1283ac04521bf59000d00800071024a50800808a44730000a080187493500054083038000c08004631fddd0804e4d440c0040129c6c005008029470022b4802e081023700076881580819913000ab8802812406800201b53080012049bac0016059b38000601f374006e080044f3093a0807c080900d000408807e0892ea300003c800808019fd002e84802a08efbbd00002880346d30e0017042068001420ab1db300000c828a081f3850002488034080a6e700a9808006080024108007b500b70d000e0ab118004c08002d70800805006cc100d2080244100ed6c809e0bf3e00276ad543c00721cf19000420807e6b00317c801687df2000c212c3140054056b4c002a080a699000fa0805e0800d4f356b448006081b6a3000258802a1c46f40026,
  0x80010708003a90100a5000c080151f012f24802a0803db50003a88026080227f0008a4802a0800a67017f7880300803ba701689880b214c9f4000c73c53c000c027bf4001a032aa000340800d210714d88006080042701497c80980800f6b188a1c800a032e380012091a06b0000248032031ca00042045a6c007c03ef34001e01d688000e048d9c00a830d2d4007c08001b7095cac801e2baf28000e0802da900d094804c08d804000608001d3061ff8800c080486b000450838a09398c500002483d40805e49000b2480be0800443085ff880b4097a10013207878c005054706c0040080128f0010bc8002080cac9005a28800a080214f033d74805402ae4c001a085dbb3000028801608013d500563480020e7d78003c080023908004070129b1004208024f50115948016068ac0001408151db000308803c075ce000940814bb1000168800e0840f2700023c804c080056525f5e48020,
  0x80329905cee08078080002f080024115fbd1004408028bd00716880960cdf4c007ea17b00008a08077b9001fac80b20800971002aa88116bf0d2c00f470f1940006080cdf1000288803e0804db3005bf4801c08039bf008a3c80d40803fbf028ab4800a0801e4d034b4880140b0db000181b87a0040604764c0224157f3c00482ea68c002e4f2ae0006e0800dff559bdc801208adb27000020800c2564080070322998007a08005574703fc800a08080150004e080060855e7700003c802a439b0000080800cfb6aff90801e08013910012d480be0800c0700ca0880ae080045dd2fcb480562bb970003c080099b059b2880840492d00030081cbd90005f0800aa5279c0072942948003808181f10021e8800a0800335143214804e098a16f00001880ec01d6200010c795c0081e0809a570014d4801e08000d3080011901158900b806f708005a4a412c003819d3140070,
  0x80210d0008648042080153d00a6808050080014b07ea608010080008341f7c080b01000013853ae08082091f62900003c8032080010f02e108856e04c64402160802b27080a30801a0818a9d001784803008010c906f314803c8a326c007005c4540032113d200040080051b159ba0803c0802a6b02bba8804a07148c022601ce1800140800ad9008ae0804608002c5080044900c66d00180a4898700000c80204d2aa4002e080f1210007f880a20804e3503bf1c80b40841baf00009c80c82b2ecc00240800e09021fbc8048462a6c0040081b70d0000cc804405a29c00a00390cc000208031b100b7c8804032c62800b008467ff0000388054080201b0635e0860408000670b6a4880b69823e4001c08024a10d856480068453e8003046d5c800080cd528004ec0a3fc00363c5990004c7e0eb8007a08005090031c4801c086cf550000548048073d34000e11e8400010,
  0x166be4003c08050030009cc80062019a800c6080065b2e0c148132080184d21b0e8806208001a3080043f012af5002e080007f037158804a08059f300668c837c109c2c03ba0811f75000108800e1b988400ba0802fc300d658805a081c06d0004848004157884002a0f2e98006209bc0c000c2412dc001e4baab0002e0816baf002cc4805a08001fd01d1008008080028708004430213d1000a073b24002401a8a4008608047bf007ef8802a110774003a08039dd002040805a0800823001e6c84ee08004cf178a90800a08000c108001196962350134401e6c0042054ef00024081be53000118802203345c005a186f3000060efb8c00360816efd0013f880741a0590004618f90c0008080553902718480422ddab000a82938a001ae213aec0098080a6910066d48046d35df80006227874000e0a56200030116c8000881dd0f00036,
  0xae8550007e0318840162080833300123081b014f19000a8080004708000833cde0104a6080580f00047c8072080485b0003b0801210dfec000a0808bbb001c98803c0801073020b2080307a64c0002c080017b707348803a4a15dc001e08005d1039918800c087b7df00006080020802e3306236c80240862213000064807208b6425000070800408005a7002778805c0800ed500a91080307417300006023a4400240800061080017502c1150048086b87900002c80ca049b1800bc0802c2f019ea0801c95d558019e080202900336c808a0e0c2802eab5159c00ca082204b0002d0800e91901c0046438f1800620801343003d3c818c0814ad90000ec80060803c8906152080b83b2fb0006056c91000560bbf9400a20800f0d007cc080a27ba604002e08005990500a0805a08002393476dc80260803367052960801e01aa74000c07759c003c084616f000104803abf99a00042,
  0x819171000c4c80229fc33000088a412000580801345001b90800608050ef01beac80120800a9f012cc080920ce41c0040a43de4005a12589800800800ef903801880fc08027b9001370801005c010002408005bf055c38807208270590008f480a23b89e0024209aadf700001c803615b47002dc368ee801b60cda9c004208002b3006a48803c55acb00022c12e34003c081b90d0002c4804e080013d277248800e37c6b4001c05be240006080041b02a5288018049cf8000615699c00600852c9f0000cc801808004cd0054cc80d206859800563fe284000a08011a50dfe48807e0800d4f5fc54480186efa24001808039ef003324801a08057a9024bc880300801b7f05d118801608000ef022644801808089cf0001bc8066345f3000660800c0b16895480240e05a40002080008b080010703d749007608001150118bc81be0346d0000608023830008d4803a,
  0x87f75900002080880801871006450804a08017d527187c80040c506404e20800a7b1f3bd0803c0801d7d0d76d8802e80400c001a0865459000028801e08082d500044c801c5c5104002a0800025063ba0805408006070059b880c6080008b1ca8d4804408003a9005104805e08000250bb278801808003355f8248801e0975fc003e08001a519ca808052080079d003c9c80120800481057468801233c414004881fe34002a080059f9290108024084abd500022880240800407b17c2081460a01295000014802a0800b0300b5c0801012c36000d21c1124003e080013d016300805808000c70240f0806e4c40ec00d20809aff0008508088100000b177e40803c080548f01e798801e08015cd002c94802602b9c0014808020e7001b3080323b02f401ec08003b91886e48012080286703a7f0805a0801bd900788c835a080039706b728802a08000bf0bc6ec802208002a50dbdb0802408002d7021048806603ebec00960800bcb0124b080ce,
  0x263cc00400801e890054fc801208114b9002a48806c235320001e3debf4009e080980500036880ba513adc00107deefc004a0800443006880800408003f50047e88018080538f00265880207e546800220805f090274a480920820add0007608180080091d0330a081d801db50005a08006ad00ea24803051ede4001a0b3258012a073f2c035c091d54000c086103d00007c802208001cd171b40804208306b30008c4803008ac5b500009c800608006b9089d30802c0800751802df8803c0805171000b808094080510701d6288002080085f02b6e4808202505000961fbf9c012c01fc14005654ce60003c0802fb303c59880243f32e00030081700008403aa7800f0081a77d000148804c08038a7000780803e0a867c0010453ccc003603d9380042080015b01ac6480487cbec4003603ec2800680344d8009608001b1413594816e,
  0x80017b08001bb00e4c10026081812500113c8048080040703319480ea08047fb0008f080e402bbc80070083192b0000a880060800dab022e848018080022d00a734800ec2c530000a09a6d5900000c800208017950084588058080032b0165d88006080183708610c80302baa9c004210f6c8019a08000c70130e48034320c1c002a0642d804ca08e02b700007c800408579f50001ec8080080048102ee6480286743dc000208032750041a8803a215b74013a0800dcd3fa55080460801ba704b3cc800608077ad0018d8803e080a5c500e3fc8042148b6800820805d1700026480980800a678961ec8004127a1c000608189050002d0800c08050d5001ff88012ba89ac002c4d2094001e091760000608001750b460483e203d8900236081fc3300053c806c080378d063dc481da18be180066080049d06056c800ab1cbb8006c028620000608030e50127d4801a55a0600010080003b08001a305cd010032,
  0x64a7cc01f208009ad7e5fd080480800c5f0c372080720e2404002c42121c00ee88c278009624b36400360800ae7009450801808000b50eb2008002080091d001f54801e059240004832b39000c66da4d402820802aeb01972080100800cb3072a80805c08f9dbb000028808aba4fac02d00ba73b7000004827608001f79ff838806408000d302a060803214f9d4002e777ba0007808002dd3b8ef0802c082ec2d00024880220800c8900219c800611c0e8005a0801ec5023fc4802c01add400700eee0c001e17436000146cc5d8001c04ea8000d208387370001d48012080007f0263b880a20800c954ba8b480c0080137b1d2c8c80da080202d0e674080460805d0b015ec480020813537003d308004084ec470000d8807808178a300049880fe257a3401b604b73002a02064500102080364f0067348022080005908002872566c9006006a158013e64a1e40066,
  0x800fa1007634801602af60001252a724002609aeced000010801e03748c0016080092504f038807a1173c4006cd71824001e08000650724c083720800b517e3a84818608003b90fdb5080583b4de0002a784314006e0801fa50845f08034107508003808029a1001c4880046aa7f0006ea1a44c002e080169f006018801208034a50005f480243f9f240036080006108003b304ae81000e11491c04420802275016f2080066c23dc0020252434000a0800283008e8080542286d8001e5a38940078080076100a4348014226e640022080b98d00354080140802051016c58800c0800557857000807c01ad780068037378001658df0401b21795780022080026b00941480a408001850d6b94801c080030101bc9c8044080a4e10019cc806408000a336f99c816a1075c00064a0d1d8000e080025f02729c805a0802fcf003c58801c081267f0027f081ce,
  0x8060e90024548078080048b8e1994808c0cac9c000408281ab00006c80860803ba505e4f8804806f7e80052080007108000c78121fd002a08001af3f61808294080032b00b328820c09fd400018055630004e08065fb000ba4800408008cb009c848030119a6c0008080074f00e1dc801c07c0d400f008042c5006c6c80c00800053080009d0390e500201c0acc000c08022e1068aa4801208015c10042c8808e080043f01586480a408008f5025c0c80480341d4001808012af01c4b48004078a2c001a0803d910059a880d03c817802f43c9f0001bc08041cb02cc2881e60800d690d9ac48042d0b318002603b444008408000c5056ecc807e2ed768000c080758b00c410801208001a30c7e34801804d1c4001e0801b2f00a6c080c40818f35000168811a038ebc0008080083f002d64802aa9b4a00012085aead0000dc804608000df06225080500801993003f70813802276000760800dbd0027248014,
  0x8043a5000408816a080401b0063c480221dafc0001a08013d50540c48046080007121d6808014080587b00039880b20801d21010884801a0801d9502a8c0802e3cdf5c000807ebcc00641e324c003e0800b89060770801802542000121006ac006c2aad14001c0801ab107419c807a08a6def000028802218e814010a0451a005040803eff003d78800408627a9000030805603b5fc00b2022bc00048080068303609081823902ec01620ff3f8004005ddc8007808032a7002fb8800e19af9c000a3a73280012122334005008004a90e77fc8048080143306042480349551f4001e08003a9967b308006080ad8100021c803c9248ac0048080889100221480120ff438000e067c0c00121ebfa8018408697002460802e5b0016ec807a0800dfd0079f08012080062f03b89c800a080166d0682c8805c05bd20008202ea64009c,
  0x800c5f336fb0804208145df002654805e091349500003082700801421241fb0803c0c8778009208004e10083d48024403de400541926a4003c158bac00649c4d7c05100801cb7002064804a080358f0034f0803c0dd458000635d7dc003c0800d8b050ffc802e49432800140805eaf017cf0800a076764000c94638c003208eea000700800db70216c080382179100028080006553fe80808c08016cf008408801805b028000623b07c000408009eb3a9ee480aa6f55f000060e1f14000a08001b700b4f0802008004a902699080ba0808233002e0c800a0800d210107b8800e0839cef00011c8066d54f00051c3bac380172c930e401ec71a9cc0042080366d00a1b880086519c8002435b75000120800e3508ddfc803c5071b400420802e0d044e70801808d2817000020808208012b3054084800c080023b08008dd008c1d001408002bd03ad248022,
  0x21878000608009eb005554804090d77c02060800371232b7083be0801565029c4c80ae1149d800260800161080061101471d00660478000070080531d007c20800e084381700020c80109a6c14003204528000242ec0480054071990000a12b85c00b40de09c00ba0802eb1009420808c08000e308001150178190028081fd99000bb8803252a7c4001c1f81ec0024082a1450000cc8008080170f01aa1480f0081c58b0000c48082080022d08002ab028c21003e362894002e080042502a0a8800e0805db900f5fc80ee65ac3000480800977007200810e1e2acc018608005650d7f888008081d2cf00072880fc032f30029808006a10055e0823c08d7995000028806c0800a8b9d93d0808203360c000c08194210001a48014080708d003d5480a80852a400c40803091006f0c800e0800139080029500e879001608008a51176b480300800851010b2480ea01d388000808006d90196b88018085bf80054,
  0xab444005a080d65d000810807408015c50116188004bef380000608063d900a944802408000f11b4464800c02418c00085155cc0016c6ea18002a08186d1000fe4806e0800a7540aaf8804203a354005e080298f0a88e880120800d0320b224809216b320006a12f20400540800bc300b8bc800c0800c77005b2c805a0800e87002148801807a448000637ef240050080038b00968c8346080469d03e43080f02b779000420d22c4004a13f4180072080f2b3000fc4801c0803095007c74807206a3c800600815adf00025881d6080023303aad481fc0c7adc0072080387d001a10800203658400be2e20900036080062b005dcc802a1fb3f0003c08098a70026e88002080a4ff007e4c802403edd40060020adc006a08042e30071e8803608001d329bcd4801a080245f029158802a589a1400061bdc48000408002690a3b3080740821455000ab88090,
  0x166fa4000c02bddc003008cf80300008480e608003770bfd708084100005922bb98807e1df894000a08033eb00dbd8800c080002952d400800c083b1d100019881620a8594056a080cef5003db080440238b8009c028010007c0809f77000df880ba080048100e004802c0802b7b0059a4801609e7600008080f017000470800a03f09c00de08001df00ad4080542b2558001e083aad50001ec80020805c7501d6c8802251cbdc00140801505003874811807116c001a0801025010108800ca86ef0002a01b9ac00062a2a100018026aa0001e06848c001862d77c00160803eef007878804a038e7c00ba080055d099ac0801824de10004e080075100cf34801c5b5d740080048934026418fc04009054d61c018c0808771004b14805433229400300806697000f2c83ea5096600024bf4fc8001c08993cb000060801e,
  0x8001610362c48006080051702203880b4080004f080006d28e9c1001202d9fc003619e870009c8624b8000c3ffa200018080160f064a10802c08124070006588034080040f00c2108050804a3000167c272c001e2c6ef8009c08a762d000090800201d0ec00160805a1f00738080069da13c000c3bd7ec002a198f18002a331494009c0800be923319c808c01a2fc00c00802089002b04803408047b10014f4802c0800427215bac810ec33cb800241c65400682243f24002a7ac2c80014080295d000ec080280878d0008c129ba80070028788007e08004490dc014808c08009a30043e48012081707b001240800a0800eb7002a9c80aa0c206800a2080013d05684c80220eb1d000800bacb000820800a97086004807e8e8510003e08000590800185032b55002a080016f043100801cc63e28000c08745000020802ce103d174801c,
  0x81fb6500056c802208000ef08004a9019f09003c08007cf00c8d0800e0801df500ea2c803a0801e25004920804408081430149a88004080a6ff006b70800201e3f40024033eb40072080a7c9007ea0803c082f53100056880b40803871001e40838808005a70038d080c208589070001fc804816483400060605900036080d35500052c80c608250b50001e880d208402c500005c806415458400424327f8005021dc1800160a2f6c000e0808cab0011c080820800e0909501c8006080a649002a3080120800bf576fb3c80ec03259400102110ec00300ad60400560800eb700c668806c350690006408000c107a0b880a2080464500ae84808c29ef24004c06d1dc0048080fe69001e84800ccac14c002c08030cb00d724804c193a64009e080041b02222080d871239003d8d9ce4002c4052eb8008e0800557399fb4805c080008308002c50b369d003c0802e5702e8bc807e1423f0005e,
  0x1719bc0012080aa950002a88052080c3130072e48002146e900018086fc0000a0801ad5001d1c8086080a0f10051a080a2080096b04678c837006c90c00aa08225b90010d88018083a5b300009881502c4ff802940800bcf001390800608009d93202948076080157d03a758803c080b381000540802022c18000300802b3d0005608016a21a34000c01dff4009e0802ddf0b1da0809470615800900231a8002a098afc001e080015b08001b70a1f29003c2c09d0000e0bf2dc005a4cbb80002a0800241033d4c80480bd30c300000480240a14a4002e0b77f80036080be8b0006e480720801e2f0300d8833c08005570d9ad080500812173000230802a67de7c000a09bb7ef00001880080802b9900a708807c0801675101fa0800e310cfc003c0800779002b4c804603a80002a00800955164f408170080118d01f960825008001010120c0800260ae04002808006112b11fc8020,
  0x80319f00fca8806e081d1c008a2f60d800186028d80028305c5802ae0918c400160388b0063e08020ef0022e4805e080033700e8c88008080057701731880640800ae7002580800c0ebbd8005a0801d87032c648012274c5000c6cc489c000e0801003006088801608038d7021834805608003291141d0803c080075503f0988028080007108000e30eb399004808008291bf5e8802663ccd4002a0800c25004fa880282010d80080971828000408178df0000c080240800d3f0153d8803e0800e2101076c80f00800709002284801603fc30018211c89401a208004a3630168819e0804417002c048030083e51300003c80f00803e650095c4821e086a9010000d080e808011a1006420801e0800a99012684809c08638750001a48048b58a8c0002100c78005a06745c007808354790005e4803a0800aab00ae00801a08011e70255c4805e0802b6d019590808401b138001408167390005e08012,
  0x80102102793c8080080069d01da4c8022028650000e0814ee500092c805a075dc000a608000670800139042ffd012804db3401ae7f6548015c0802345001fb08038066220004e08002a525be3c806a03207001f80800755c3714082400bdfc0006608020b1007314801e08001bb00c288805c08000b34c66008070cd8f6000561c3c34003c08b36d500006480181cf4540018080eb090007dc800608e2500022096237900000c803c08002bd0c726c80380833409000134801208007370731c0801e0800265080027700787502f8080038f2c942482c40807af500369c80c087d704001e0804dc9001ad0806c066fa80002a75a14009c0536140018356884005a020618002a0c7b040024080045d08006f700413d0072599128006c068180004e76b2540022100002f3320a08092080508301a1bc807c0800b7b813744801e0247c8001a05788c003616ce580010,
  0x141d140002080006708000975c9a990010886b48007804dc8801ca11008c032a050f30007eab797c000a080002f0969c0803c0877771000108803008002a5067338800201a864001e080052f0041688178084de37000078806631389c01ce25a5500162059244007a06213800180803dc90008788006af918c00480568ac000c55b574006a2a22e0006849bf50004204b064005808008a500555c802a07d208000c0dc770003c0474d8007a0815c65000e3c815403dd0401ca1726e800c6081f54100035c80e808003d701f77c80300bf61c00140800061080029506a695007824179c022838f83c02100800f0700116c80183d457c00280890d1f0000548018082ac250002dc802a0800013255a8080f008354050001e0801e080cfb50004ec800e088319d00003880100801a7d06b5f880080ab5a8000a741b940018,
  0x10eb3c014809798c00da08581001260823f09000d1c8232080ed6b0007208146b52a0c005e6087d801280800e21009808800408004c1011e808008089a10005808005d5002940816a0800293080059900d1e5001c08000a701b2c4802a080139f002ca0801e59460c00a20800d8100e0a080127316ac007a0826f4b0000b880760a2337500000c80960800dd306a7d08032026c6c00060fde4000520800c2f0017ac8050093a940210080029508002cf03764d018c07dfa4011201c62000420816cdf00009c80185e2804003e2ba4d0004808402e30000e08048105d7000a60803ea105a8ac80e608003352efce8829813174800060ce43c0030081f2cb0002ac8066378cf000360973d2500000c802c3243a40054081186d003e74806438c1fc000c0805e57005b8c80380851bfb00008c801e2170280040042b28000e066d7c005e0801c4b041580805a,
  0x8214ff00017c805e0800071319bc080060801247019c44801808004e1006eac800e03d5380018051f5800be6f683400b00969b8300001c8034599214000e0a02a5f0000088076082258500093c800880659c0058081ddd10006e4800e027590006c08064030003e8800a0cef7c00960bbc38003605073c00f8068b0c033c08023450264bc80580800053aed2b4808c084cb05000094800a0259f80006085f7dd00006c80ccb0c79c03860803659000758802203b7b4002608006ad046a1880520464dc009c08016af03069c802623a6a00018603af0004608e16fb000024805c035914001202db7800100800607026208800608edf40008553abc00d20c0e78002a92fc44002e08005ad003228802a36eb5c000803d16c002214fa30001a0802273000a64803476d79c00240854c4010a2b68380102,
  0xdac9400a8058aac0012080c88005076e9f8001008001f70076c8801a0357140094581cc4006e0801df5040090807032073001bc080116f0e9418802c3b5b200018146e10000c0819def0004b8801808006532a74a8801808a32800420804739017e348022081d31100009080a808001c9034da0808c080326b000a2880d208085d300f94c80f0080009706933481120800251051de080c2b9275400700801b41008fac82240a9ebc006609de6800340802441014040808408009eb27a9c8806c04872000f203aa44008a3770c8019008ace17000048802008006d32cf558801c08184310007b0800c0802d0705974880143158b0007c0492d8006008003351b061880260813613000ecc80580806e950003fc806e080033b6b53008034caae08002008097f7001378801003c34800801e5e7800701241e80200080349106b6a883ae0803fad0027948240,
  0x8041090009c4803a08000b369bda8800c0800bf5021c00804488e368001808003a1100ac8802a08027a7000694800a0802965000ea0802644c3b4002e711be8002408005ad00fbd080140804bd900a9a880580802225010c38800821fcc800120800a8b00ac04805208006fb0b0f40803605b71c007222cc50002005d43000781384400160080026915b100803c1b65b800980804031001058824a2d13ec00f808008210059fc80d608ccb2900004880b008023a7010c8881e00800da3001bc8814408004097b15808058080b07b00339080140801df90017988046192864000e08040a300080080a01623c00008080d04b0066b0801020fb50000602b3d4003c08016cf08b674802c0802719001a3c806a043e6000143910d8003ac64fd4001ad4aeb0006608013490297d4803a01f9b000a20801d35013bb482ac21824402ea05852000180803b8904cbb0803a,
  0x8000130d02f0806e080827b001e148030081843f00010c804c14ee6c00361ca370002a02fdb40084080022300ccb480260901d3100002881245659e00024c4cde8003808000bf08003cb037bf90036080055d07ca5c82140800c612c964c800205789000e20800dc7043a6480a408d46f900004c80d0351bdc0366222c4801880d79680028cecda8001a04769c0010080269f00078c806e0800dab3c0268803a08000ef0cbe8c80020d97f0003602e22c0066080014b19395880dc08000951f04a0800e098f0c001802fee4003c05c4ac000a08050830013c880563720140028081135900015c80540810b5b004a9480540808065004f2c803e08b0a8300004083760876cc040a08043a9002540811e08001611704e480682e001c00049098dc001808007739ff00c801270f87800183c3a0800420547a400088ae174005e08001013896588026,
  0x802c0f03d69880560e5da4011808001fd039dbc8048127cbc0018080078d020a84804e08004ff032a308026080759d00035c800c44feac013e08004cd00c710826a03ee6400a601afd002ba080368b05dc7c804e080028101bee0805202ff4c00060800053080006b03cf9100240805eaf0006a8805410fc800048081e1670011d0812c08405e300043880d41c8e3000d0080cb170004b0808c332d6800305790f8005e080028113233c800c28cfa40032080035f00ad6080283c2d9000420804aef000834809841c68c00825dcf18012e65f08401ae09f960001a082860700049c80ae08004430800665007811002208020b9069234837408003e51b0d1c81c20d05e0002808008db002eb080240800c110095e8802008011a50d9aa880161c056c004e01e000001896d47000560802beb0009c480780800b93045b8c80be0800397004128805a08376c300012c8002065c000058,
  0x67bbcc00121fe89800640809a4f008bb0809edc0ae4003608c13b1000038800c08000b301b61080063943c4003608048cd000b3880c608038c500137c81cc0887d2700009c80da0a1900003c08121d90039f8813e52140403880800a21002bbc8014080029307f37c801017a65400480800bfb2a5ae4803c0fcd8c004818dac400382861b400340cd8fc0072083a873000660804407a168009c2bc2e000e8080009711481080da08003a901a7f480160813ddb002df0801408000a72e1788800408071ad0008408030080001f0cb3a0801a080002f052bc4845ccfe95c030a0490e00050110740002e081270d000d14803e080004f080007f0b7279009ac62ff4000802d124001003459c00d2080079f1273e08020080dde9007b20800409aab80060081adf5001338806604b86400020806e93003e98806c13b770000c08000e302007880289902880030,
  0xad340c00300d89840002021e7800940801c730052208006080060d00252c802a7d0a00042208009a33008d4805a053b58001008000fb0d2dc8807e0228e40096033cc0003283c96c004005918400364c9a70009203436c001e04dcf0001e6f3a3400060a38b8003a1e4ddc000e08083d7000268800605ecdc000a0814275000138805608469f90001ac80cc0800b5711533481b4037ecc00260c01a000346a42c800cc047b2001bc080556700592883cc0800493039c30810e785d9c0008080f42500032c8012100092300eec0800ab5efb4002c041a44001208e1f000d0081afa70002d08032080fe05000244805a080003b0635d88028083a1ff00016880f001e168002a1be22c00021043f0004e08019a9021d4c801208021a10142d080941e3ee8005608038e3005d4c802201dd48000e,
  0x8042dd00332480c6031308005c0da3b000286ecac000b008e2f4900002080a014c2e0011a083d4b10004ec800208003f5003c08800c080218505963080180800989427ae080180800043052cd0801249e63400a80899b4006450c40c001409f20c00280800f0b007b6c808c8b325c00a208056f3002da083bab7763c01360800013445500801a080098f0027c4802836cc840012087a3630000a88006027abc00180807c1b0002ac802a080199300f25880a4aca1800240159a00003a0a3d4af00000c803cd5b45400d808009710e550c80140800e4b06220480225cca180014080062f4caad0809c10f5c8001008005511ad948805a08005770037148014080144d0075bc800a0800b8d04a08880200526280120080136918cec8805a01fcac00a0080026503645c80ea08000b308003010141c101a008009d901450080b80805dc1001530806c0fffa800622f84240004,
  0x30fad8000639bc6c038455bd3c0040302d3c00060fa9f8004a080b2a90002b480a20800a974aa46084140554180126080467b00034c802808001b700bc4c8026278cb0002a080baa30007b4802e0559200042d5d67400362a3b7000240802bbd01aa7880240805a0d001fe0800c0760f8005a08002d70ce3dc80480800b1b003a4480ba0801241001770801290e964003c080286100bb2c802a0800977002b20801e0e3db400360800101082c38805608006230be6f481b0081152500146c801e06173000ca81795c008c0801e6d00205c80287facf4008c08572c013c089155b0000b480a80943d0d00000c801808021b50025748006081c7330000d8805c02a9e0000a08012970040ec80660802753010800802a080521f01d64c8030057c8400921d0eb800ae0e85ec02a40800259067d4c81ec458d3c0162080002908000d311e2d9406e08023630059bc801c,
  0x824f801ea4c8774005409b27bf00000c80500807cf70043b4800608008270047b0803408246bf00007880181e86b8003602f0040002079a18000c08c6b0004e04e3a4001e082058b000988800a080113903348c80d20800c11042ea0804803489000d403bfc80360080107b008668803cb71990035e0800c8946215c806e0823201000a788030080085f22ddb880107d8428001408105250001d08024080bd41000668800a08001d3123234800808026590a1fe4804c080019107cc8c800e08079690038b080520d52dc001e026bb000c60814b85001fbc80380896eb100003480220ed4b0002408009890620b880ae0802c3900fe3480420831d77000948803c578490001e115eb4004a1538c000100800047055b60802608045ad01b104800a084cb190000c0802009568000040838a0b00010881d01088c80016080d397000594810e0800c5b078990800e0802acd019e6480ae,
  0xa44d5800940833f650002d08032af661c037207ad68031208011fb001cc480640800b5d02ae648072080023905e63880300800a97001518805a0800407014424800241512000100800d8d60df80801410000f11143b880049016b000440800851720da8809605eccc007616ea50000c080119b093dc8800c0801c8b05508080f6091584003c26bb6c0096365e50000e0800a3d0036bc8006082009f0000b88004553ec000aa080136707cdb4800a12ed1800d20800047080061f079975001e08055f30006d8800c0800dfd0017a0804235a00c0030080f2410013bc8002080018d4de5b8801c6f27c000060800d2b09cb4c808c0803059003c4c8076086362b000030801e08003c7011b8c804e109ed8024601b18c018808071c900041c819008000950441b4810abf06a8001c080023300c630806e08028c10052f480789659fc0022080079d024240803e08001d31984cc8054080bf89007b1480d2,
  0x3823d80268080460900baa880060a125c027008034a5006b7c82b20800161032148815c08018d9001e9080920804735002b3c803644ba0000106fd260000e0800a578967a4805a213ad000100800b11020730803e08010930870dc807208005db003a908024121e9800220804d1b00062480180803d730157448066080038f0967f88044039280000c0800137080026b032079003a08051a301116c807a08000530800059445c010012a4a0940054080145900837480060803565007bf8801e0906ec00a2089255b0000c88054a1030000120c171850000048034061584004201e69002640807fc3009048861a08005fb0e966c800a08350510000608036080008338a42c802c76051c0028d9ca04003c0c44f400b009c35c007008006fb01a784800c0683640020624ff4001e080ba7d000e80819e214804002a046730004e14d9dc001008023f902fdfc805408002413507e4804a,
  0x8003130107e88030080040914acd8804808001b11a3538805a0832207000654813e59f9b800e0a61b780292019f14002c10c3e40184080317f002fc48182084ba61000040801801c970001e0852b1d0000d480280801ecb001134823c08034810007548028129dbc001e0800869035280800e0ffd24003c08002cf266cec804c080018d018e4c803808917ef0000dc8016967c680030080683f00061880a4080037798cf308012080cad90002a4808e050df0000808096d30005c080580800b999608708156080a4e1000174838c0800be904d47c844e080dabd0003908122b74664001c081a4790011948018c7ff5c001a0800d8b0217f0802a1566ec006608044db000e50800a08466cd000054808cd25bc4000a24f210000e69dd24002e04213800540321f0001a080026508003f101022d00120803121001778800a17aaa40044080158f015d4c804e08026dd00614080284d2b900104,
  0x8002572761688012080173300a2b4800608000a70b6fb8804408001eb4ca530802a3dc2f40010128e8c0014080d0130003ac80e80270fc000c0801d5d0278648030080049301f0148042184b180006019f2c02b8083956f0001a48108128a84001a0800035043918808277fa24004408065ff0005548010029db4001a187a68004802d60800300826081000b1880520d8ccc00500800b8d25d31480587b01ec00266fc758007c01da0001380cbe50002408001f3d99518802003ec48006cb3c590026a080e61d00100c827008003e5011cfc80700801d7d04dd6c81a4477b64001a189ca000280800fa72f15708048080e747006fc0803847f0300024080539500cb78802208129fb0018b48002043e4000580f75f00020082ad0100023080580801da507f020802a0a69140008565cb400720801d53015268803c03e3e0001c,
  0x800949001db0800a575ea4001811f3f40008080ac4f00aaa480340a9ddc007201dcd00140080290503337083cad1402400021000035056158805206cf24005a080002b08000a30eaae100381824d0002e0800823064c14801493101c00ea08032f300e518804007b1980042487a0400c804edc4002a08001fda05550801eab8b64004605de5800bc04c3f0015608000e55b1fe4802208039eb003180800e08400f300004c8088053ab40030c2efbc001eb31e580014028d50003a08007132ca984801208016330075d880180803f91002fe88038081c7390008f880ea01f714000a4b5790003808000d301e400802408004430081b88030080c24b00a73881e608031450014d485520808509004a38804009c648006008019b5000d988048304c6800480560e8008009d66b7000008804c02f3d000180800047080023b43f741005002db20001c,
  0x3abb4000c07098c005001c2bc00e40634f4006a08000a3080010703a381001a0caf5400d608af600176153be4023819718401101d1164004c08c390d000024806608008bf00a14080440222880010227d78004208001eb1ac55c802c080074f01109c8046061bf0002c08018d9000e98802e080060d0227c4832037a76400060aba9000160ad16c0008031dbc002a8b83e0009408003a10a02a880800300c800e204e7a4008a05cca000da08109d500481c807257af28045023e798004cabd5f000120800ffd008154803c2f4d5c0008080e12500157c805434ab4c005e4ca340003e0803637002684805e080076d017538804e0810c670008f48002080bc41000bc880400f2598005c08040f9001c70804634469400c2043460001c08090df0002e88024149160009602d51c0002,
  0x3f510003e0800805187054801808179290001848012021680004608002770a1b748050088fc4d00010c802a08002e3148300804c08068ed000258805a080074f07dab4824203db7003040fe538005408137b90001808012080051b0039548032080152b05ebb8800a0848bef0000e4800285492000e406ef68006c080130d000dc0802a02b2d4004e08001f7080033b016991000a02eeb4000c080302902895c8042080015181ea60802a080011b0146048396080156522392080140801625001e98804208001250589cc80460b4b8800500800727cb1dd8804e0310cc00060801e01017320800c0800ed50082288066080b07b00b704806a08001670160c88128020cc8000608047b10006a4800a08003df49e198800e0b4e1400280ce5ec0026525c4000f608191b90000a482b808043bd001ebc807235428000160800b5d02ca248008580334003408053410004ec802003191c00060801c730e5f90805e,
  0x37e2001080814ce700095080d208020ab011d04803c0800bc3062054800a0d94a0004810533000e408000ef0f5a1883f8082a22d0000688096b973d40018117cec00823b4af80024080097704e2d0801e080783d010a9480320e7e900084c43da8001e08008a52393e4801ca1dc3c0176047f48005208058c7006bdc8060233cdc00860808963000fb8816e081539b00080c800c02162c000a08012c1008c70800c080009d10a53880124d273400a80801cf914562c800cc6c54c018e0851c1d00005084ba08006df02bd7c8054080263f011d0c8024080003d08db948018080684d001d7c804e0c1f80001e0800259026244801203426000b40800d8d02d52880480803e2f05c118802608001afac7bb4801e08001010136a080180800dd30018d0803c08119ad002db88010163c080086c40fb4009608004550423e0807eb532a400d00800641620dfc80561322380004,
  0x378240006318e58002a08078ad000b0480bc084f51d0000bc801624b4900048080161b0034e0807e0800a390059dc800ca53d2c004808088ed00546c800c06942c001e020e38000608361c002c03d6fc0012093820008240000034dd72480060a119000180804c01004620806c0800f0b008ef8802a08025d907974c803017271c001e080017f010608800ca164c0001a0367dc00a6d4e44006da0808f23007154805e080a729007f50805abd831c000c0801247002934801a2af350002a51aa6c00160800eb9001dd080260855aab00007480160800137146c588014080748d007c70801c080136725e0a8803c0804bdd00210080c00802383000d80808a080b82b005934806008004ff00dfbc80c85ca52c008408005cb00bcfc802808014591facac80180810dff00045c80080895ab90000c480066638a80018080279d0388e8802ecdb72c002480408400c2,
  0x80150b0a47a8808c7033d000300803bb9000cd080fa048b34003608001fd030ff082ee0800b110023048698080470500bbcc8030c314b4004608bbd8f000078802601f1ec002a08047fb000b68801c080020963e3a0802c0810189000c9880060937e400040800125080d9c8012082b8070000f0804ec1cefc001a80e90000240831e8f0003e880a04fe318001201f50c002c021fc40012adcac80070080187702602880382a5b880066029d74004601b210002a08301e100015c8002080e81b00515882c457a430022e1caf8401ec388fdc00660802e850022f0825e0800eb7004aec800a08016f9002580802a06612c00260800647190d20802802eef0003002d390001e4d42040072080210d0d9f5080260830929000064801608005a7290868809208017bf0059bc8016971d7800180d1a1800060800ddb030084800808005031c25848004,
  0xbc08bc001aa3ddb000180800371006ce0802e0805455000ec4800c08003730556ec803e1547b00166080143300423c83e4080074f0f5f34800c08006a10212dc802c03385c001c08019970008dc800208120790000d080580ec640000808605350002308018109a80001e080ed55000c4c809407f7040008080005904e4e4803a08012b309cd68803693804c0092080801d012a78805a08006f7d680dc803c0d38a4003c080374900708481a808001f70698f4825e08004c108004c70069a9000c979140008c08007d300ea38801204fb7c0048081abc3000244802a08035bd03ad208078097a70300001080301cc870001808019db0072a080040b19780024084ad190001b080360801e950b2be4807208005c908b50080020802b6d00b26480f077b40c00243d016c003c5df64c00d073c35c000c0803a1f000564807a080281f003310800c0800463438b988018027cc8009c08000bf0294b08094,
  0x8012b90530d4801e081589f001d60818408006cd0b3ef8817c12932000e80b99100002086e9400700806661003d44800e0b8250000c95d508004006e7d801340802c41016010802401c9780022080146f00123c800803f73c00304c83740022769290009eda3d4c00221a84100044a5b398007e08ffcb900002c80182cc8cc00ee0aaa0000180800c111e3c90810ac7b1cc01ba080416500b53881ca0800095032014805811069401082c945403b43fbd6c007202a5e8001408004cf022e8080303f5ae000120e4ebc01180f15540044a8182c000a16da90000e0800e7d0193cc806404722c000c0800067028f74804208009230022b0807a080091d001fdc801e0805dfd012f8080240802fab0152a880520202ec004a49c600000601c37c00fa0801b2317e80081ac080083f00b64881d2,
  0x80434f0388d88130047448000e2ebe3c001e08007f700c7d08006080033d44f2f480dc31b90c00140803f65011b04806a5a3390000c0814f530031c8800c0d3f20006201accc000c0811a13000214805e08066eb00094881741924e000e608003970cb94482a0080060d002cd482a6080332f001dd8801808012b5096338805808b165b00001881322d8c94002a08001b7779610800208098c300089c80e8080004708001cf15ef950018aacc9400c2a03ce8001608071e100123c80061f293000327cdddc001e08101c900023080dc0800e21069ca88026080259307958c80ca08001750213188080080003b0f12f880fa08010f3018a5c80fc0800bb700cabc8036080083f02f46080c6082d0a7000b948002084e9d1000070800608d50af00001480406b75ac0038080019908007cd00d4bd00960801a2f01169880ca080478900c1bc824608001a504381880cc080d1ff001dd0805c0800a75135f38803016ef98002a0821e930001f480b4,
  0x812e4100047c8006082c81900006880540805245026080801603da04002a564c0000740847def0002388042080065b86777c804608b02d30000a88054064920004a21af1c004e34ad500052ab761400e60800c7300f2c0805801d5b000681b4fc0001e080058f02d3bc80d808319db0002e480b403c67c066c080017502b5dc801e1014e8001c08002412bf3208048080046303bcd08018081790f00042080200800fe90ec860805e08003a100dcbc802603b968001c170160002608aacc0052027c900090096570000810834000280800443ccda1080f0028fb0001408004cf010a9882040801afb0d0fa0806a08010fd001524801416442c00281835f401a0080142f0d2adc800a08003472bc14080120802f0900ce1c8002024338007601f62c00601c6734012008024c50249e4821c0806e75000624810434f73c0178080148d00333c807a,
  0xae1ddc00bc0805c89000b548012b443000004081c8bb0008b8800208024a100098c8058083fa01000144800808007c3017b24819808006df00fe0c808e02bae8000c1c77f0004e08003c70142bc8044080025f074d3480220806db1003af8804808004cf01936880060a62840078083ce1700003c81380a5ffc001a6dfcd80232080018d04106480aa080009d03ef8081a2450f5400cc08051df007e0c800808032f9001d9c804e08047870005f880d60800bcb016b248008880cfc00a20800a9f0199e88010c928c8003e080a0df000514804e87c04000e808136f9000690811607c7ec000608002dd642868807609aa7c002008028d5021224807c63d0a4000e24ab68013c06a200001a1eab4c009c08018c10149ec8052065610007a080b213000f348286080080f001ef0837208007570062dc801208037f3000ca88036080ebdf00114c8042080017b7dcd78803e0831cab0000748024,
  0x4b88c010e08027b305361881ce081179100070c822008092f30029ac807e080006b0decc0801222de4400080c380c00780801f51004f2480040800185a8dcbc800e080017500a8688040022c98014a44580c001405f0d400b408001d300a5c481603e43b400f808003fb00c99481d2080049d02ad8080020803e8700330480820823125000168802a02c5a4007808004fd006d8c804408013df281464800c0800c950035b4802a0800c5f0040c0816e047d4c001608005d106bec8805a0282fc008a0803a63032730807a1a80f4011401e4e4002208006171aab108056020494001808027ef0025548058080100f0349a48018080078b09204c803c081673f000a2c80a8081aa710000fc80b60811a91000620805421aaf8059a2722f4001208006fb011260803c1fae28001cdddbd0000c0800083029928804808027af00a368801208029110431ac8030080038b1a4d2c802a037050002a,
  0x215880018051198007a781d9c008a01c1e00042080026908cefc801c0800455061e24800202cf20004208009f70051a48004838f8c01626e0c100138080007102436081e0d60ce000c60800b2d1338cc802008012b500da0c803038a6d4003c0bd7e6f00000480040809fc700023480060883657000048802c080006b0bc5f0808a078f14032256b338014a080062b95628c80ba025d10002057e450000c080a47500222880420807a2d00334480220800e9b4baa708014080d433007da88024a4f4a0000c2706280090470a5801a802c7a801d00803f670037a8802e26c0f4003201af780010230598003005c2c800961b477c006c0d6a4c023a080008314c1c08062080062302ad4c80b404c7a40010080159700216c814008026f5017d14805a32684000040398b80020080062b002a088078080d397004df8802a,
  0x7e91400004080028d1b937880080b9158001e080a27d000f34804c01c10400180801e89001b848024082df8b00009c800608020e30051f0806e29d4cc001e83ce280024a51e50003408000e9080037100feb9008a6d3a9400fc0800a9300941480024dc558005808545ff000048801e08055a9008eec80141b640c00840a2074002eccab00002a33c4a4003c080187f008c94804e10489800cc080009702be008338080166d015dd0801808001c100e2a0842003aa60000a04c56c00aa08006a10021c8801e0814fad00025c803408403ab00003c806c080684b000ef4803e080116900f64080b80801e07001170801a082ca430005b480340801b65045fe4800207f1b0000a080463300462c801a08000e90e1488802207280400180b4e0400240800dfd00780c80300296ac00020806fcd000268807e0807dbf005fb4804608003059b2440802a02aad4001208003550059888018,
  0x8000e50198b880100801bbf03ca38803608005d50cb57480b6a09f00008a113d2c001c0800097080015101e745004808000e91ef0fc806c08016a900210c800209dd0800460c3b4c0066604590001a08744c01980806b39013c3c86b41042ac000606cef8001e0815bff002b0c80940d8b4c000c039e04004808020a10ff234805a08000fb043068801210011c002c080026b0e678c8004080378d0007ec802a0800017314e8080500fad2000b80804b0b01bf908026080153d03d4cc801008071c9000aa4808c081312900010c801e080250700491080640809feb0018a8800c06969000963f20dc00960800bc312aea8805408005d10050d08044080079f002ee880280804937000918804e08205090000b4802002dd24000a081b14b0005888042b94744002a0800377007170822a0801c2d000de480d8080051b01174c84c208009250034e8807c11271000246ac00800cc0800ceb0056108008,
  0x1cf30010e029174015a08028ed066d2082a810ec5003c0bf28100004081d1fd0013f8807e071ea4001e416550000e027304003408000710b598c800e5957300010080a09d002a308032080091d0cedc4805401b554005e080025f12c978802408007bb03bb8080120802849001674800c080142f001ee4807e08008e9c2a498806c080031d090ed0801e0800e951626fc80423f7d1000140dc6d80004080007108006fb038881005c081f691000c088012082c13b0002a4804c0805f7701c3748062654fe800a0b45a1800de080006b0651548018031f44007201bdf8040408082df00109083dc08011050728888002080a099005e9c800c1432ac006a03fc48000e02c7ac000c0a6424005a6666a0004604422c0032080075104fa30800a061a34003808013f91a1fbc801805575c002e080e5370027608014080049309a17880a2c16f34001e,
  0x8010a5002ae4806e0357500084080345700056881240200a0000856abf0002a2e498c000478578400b6080055d09d50881ea0801e2b0133448012025050005008016a9026e10802a0806cfd000244801808093550030c48012c74858001602ab640054080011508001610cc0e5002c24835400d20800ed51071e88010080c7070005e88072077634001a080010100f34080540772d801480802a6500061882ca21216c003008e64ef000024805c47aa64006a0805bd502a738804a244e04012c8533cc0376080022d37c170815e0809275003ee480040801127010b8480080800a390052b4801208011c32d1fb8801606c3fc00622b03b80058080153d043b78801e02544c0056908810005e90a494001e066d98001e45ff54000e0802225001e20800602b18c002208148a30006f0800cd4a8880050080179501b998801c6b45a00038,
  0x37cd40014584cb4005208635630001088024442d7002ca09f45fd00000c80540800edb20fcac809808010af0180ec803008137e1002e94801628fcf80012128664008c08025430007fc8010080c56f00033c8008887d7400241c418c006a1e2af0002c080d2bf0006588004095730003e0817c95000e14800a06fde0001a0370b40078080078d015d248090020dbc00820802635003198809e0801d63000bfc80fc080277300079c81bc080b14d0003a485e008001e708009050089dd001e080158f021b708098081405300094080221c76dc000c1b3b7c000c08015c1002ba4802008069e3010c04804e0802ed301e4d0804e085dd1500006480300804e91014e6c8022080afa3005c708002023cd4004208000891587b8805e07b86400540814ad30002dc80060835a950002e880140808d79000bb0809c080229f00926880229490ec00380a981c007c0800269019c5cc0f608002390800257007bc1005a,
  0x800989001b8c831c3e676c000e0800745126af0803a080c49100021c80361f3d1000300800407011eb08030080a349000c3081a41d27e801b6080006507a994801a05c998002e64233c000c08009c73ba9548048080c221000e04801a08008f509eb1080123559dc000c080071f0abcac809602bf4800340800abd00d26080320240d400300801e130b2c3c80ea04fa9800a047e12800780809d150004c8830c3cc6000024291eb8005408006f1018ed08008208900004208023c50deb8c80ca080025900e9e8800e08012af07aa2c81020808edb00021880943b2fe0027e080e3d1002a8c80d805fe0c00060802653015248803c080008b10f450801601a18400300a6a7c000c080154904f974806e0822963001070802e080017b01bf0c80981e2c9c0004080f595002b8c801a080095500372880960804e530022248162c83a68024a1355c400de01ac5801c2,
  0x800119466dd081fabd2da400b2025128000248f2cc000a08004bd0ae0c0800608000473ab3e4802003dd8c003c0be6b810000048046081a3b9000090805601b4b400040800f5b02541c801e613b00008c0803d1f0008c8806c08001fd559c90804808024a1011c80806c080103f0580e8801e12a37c000a0800a616fd6c8803005d6a8001a0804d05001394806c573ecc0070d1a00c009e082008d00007081f608061e100389482880803e57003a8c82ea080029501430081240823545000258803008004cd1f35788020221708003c080b6390024e080842308a800100804e1d0018a8800e0805297001984800c0806bef001d3c807808018d1010bec802490a39400300801855001544804608007730176a080060abae1300000c80f6080021d01eac88036acfdc400180800dc95f39dc80600818f37000864800e081aeb50004f0805e5a57fc0008080007f08001f3026855014e0800e2f00454880b0080048112dd388192,
  0x100000bd29d808054083600d0001f880ea19eec4003e08000e508001d30304a9000c0f8e900066308344015a080001f0c61b0802a60a104001e08006470029a0800804d990003008000fb0136108088080058f005a60800607452c002c08021fb0fec4480300801025001e048346164c7000080802cdb00ae80800651ad14002e08003d11f6a58803e0c26d4002a2e9e0801fc08001916daaf082060800b154ba47482e2080275f0a3280800a03e58c000237ead800721c5934008841f7e40036080045509bd1880260809f610001ac8010081199b00048c803c02a7bc001a0aaa7000100800133080056502ab710012065304000e65be5000300800d03146950806602b904012a08011c5005af08044070d98007e080c29f000184804008000b54ad2ac805601a320004c086eac5000168808c0453d000e80800e6b0070e080b4aab0c801d608088cf014f9c820e,
  0x474280001c0c1038001e02db64009802f8dc00360802d49000a90801e15d4a4003c080903b00c58c808a081646b001618803c080151f19a950800a0800493867a8c805a08063c5000a6880bc2e1e9001ec086057b00003882f40804b85006eb08168078c2000180a13500094084071500034880500804e3703068880220817f510028d4802406893400502de2040094193734001e080121f009af8801a209d5c00c6037808007e080393d00232c802408496c70004548004bebd440066384f00000c08a17ad00004880660cf36c0024576534002a080008b08000c7934981000208102290048d480e20254b800360803e2300071480620806439003148801001b8b8001e0279240024088ea0b00005480540800b7ba536fc801a1ceba8007608256ff000a7482f008004a95c9ce483820803b9b036a6880560839e570000a48088080a9df00078c80260865db30000b08058,
  0xf77b80026080016100f1f4803c0804b650012348046080045d00403880180805a5b0089e881282a398802c8026bc801e2080392500c28c81c0080f8a10004d480080808eaf000f1480a88367f400540801223001b2c803a029388002c7be330003c08007ed0035d880042253f0003e0bf11c00120819bad0011b0802e0c51cc00420800c9508acf080120801a2f00a0d4802a080311905c8c8801e08006b904a2a4801408029a10023b48084685fac00580801597057abc80ae0800c892cf34080540ae978000e08007e13844f480a80805ae50003ac8040027ce4005a0ba198038402ce5004e00801d3f00231080200800dab469af0802444fd68004e08007c30026e4801646a0a000080804c610036508006059fbc006a0800bb700b31080080291200090081196f0002c0804c07c1e800202309d80004019f2000680805399003590801808007518c64208030,
  0x2c8e0800068e591400780872cf700005c821c0801a8701186c8030083f85d0000ac800a083e6dd00045080122c5e8400680807aa50004e480461800011677e5080965700b400fe080d3c90060e8801808147070001e8805808000c5067908803c0801b0504b690806e0800281080032b0107d500160836cc100010880080801eef116db8805a09535db00001480160802861000b888008080150507fd7880125369e400a2b78ea00004080011909b7d8804208011d70f614480902ebc6c00c6081edf9000198810e08003c708004fd006595036c3d7f1c016e082ec8b00097881c8081cbf7000ac88066bd6c9c001a2e131800600803fd3000868814a080030102432c8010080cee700477c801808001f77d9a3c801a08054f70243b080220c789c001a01b148002a04d8c400240800c41055414801e080002b08004cd11c8a100180802b5501e95080060820239000074803c01d384000609381b7000020801015f180003e0800a8501528c81ae,
  0x8009770a870080120d363c00220852a8007a08001c12936ec802e08001bb0080e8819252bb64009614fd78002a0800577002de4820408122270025bc82de0807825002660800a04830c00080807969005ffc80240806f8500400c80880800cf166c21c80800828d8d00050c808283be6001740816c43002bf880684c9648006608002e303299c801e0800185080025700dde1001e080136704ba3c8018400a4400100800f6b002184802c0801b3700086c80360804091006010802a0800c2f5ea59c802a080070900708880b40922239000040804c080067f4d7a98811c6c5ef0001c08140770008e8800e09e72c005e08000bf038fa0802c08000e344e8e8806a215e740002082315f00023080182e100001480800067080011902cd9100200807b3b018df0802e086f65b00003c8066080046308006d90033d9001e0816b9b00026482ea080089b1180b8807e215104002e08002591d8260806c0801e2506ad28801a1b6b2c000a0814699001f8080a4,
  0x7e83d0005c08006a110d60880820dc25400a808007eb013bb4837208000592d3ba0800c5c1558003603450c004a0866691000068805a033c74014a085c411000080822e080532302849c80a2080183b0113e081aa08096d1001264802e080428500b1f0803c08001c10800337013d2900300801297001398802a02bb84006008045d900dd7c80260d29c8000408003d700abf080120800b8909faec8068080af5d00bcbc80180800dd50029b4806699bb00003c0b6dc8000a09e28c004a02ab600060a96820011208005cb050c648054a7127c020a08468fb0003c0819e080050900ae6c82121ec7a000a60800e2103b5ec8002061010003c0800ec31eb918808816cf08001a06a8d4004c08000a308006fd02790d006284d298003c080025f01ee00804c04eee8000e08016f912d954806608009f7006680800a01b24c0002301418004ec05bfc00780a2bd402ee,
  0x806faf0073e080200b8a6000d20812815000154803c03190c00820800821036240808c01e6b801448024e0010e0834eb90004548012080016104c8a0801008002d70204c0802a51462c00729187f800304a362800240802aeb0017a0800601e2dc00860800f290c7ec8802208006530042e480500800d1f01d56c80d2084d6fb000040800a98a48c005a080035b01594880140800c8935a31080c008000fb032e70802808004b100b100805408001bb080023901bf7902de04749401720800d3d006438817c0802c0f0005c0800c025d38009408018490c8e80804210fc8c00920b25aa7000008816204c2440010280eb400440804eb500065c80100cd944000e94c090000a080092f0054548098084c3bb0001b4807608003971f6200801e02588400420805f1101fec0805607ce8c005a78aba0000a084950d0001bc8018136914003c240ccc001a1d36900010,
  0x8011d1056f2880d8027ee800480801271011d18805c08038570106708054081a2c1001738806a071634004a08006ad123ce0801ed58e040022243ea0002001d720001e0802f8300ef1480540690a400e208005153456d8815e080018501aa1484d40a0355b00001481020805f5d0285108096080033d0064fc807e0801d53006718801e1b82c4007c06b6c40006080025903f70880240691e0000208247c10009bc80280b1b1c001e080005302d090803c080e63f00181880380a38d6f00000880ae69eb04001608193fd00066080c6d42dc4002423a774000c258dd400a80800e3509627c803e1000011c29a98805e1fcbcc00a808005031096ec8002080d45900053880e211b674005a0bc1600012080022d080069d00a46500480801709007c74803602370000146fc848023e02dda40296082450b0001908096080003505ee5c80040800151080033d0142d5001208002e70098e8809c,
  0x8000ef061f38803814eb280216046f4c03a808000d301159480960801fe1018f10830008030bf00187080722a980c0052082f5550004f8807e08000b31ff19480081645fc000a082ae2f000b288050083e60b0001e8800a27fb040054026a9c000c0802cff016194809c08056f30010a4806e080031d27b500801c1938a800b40800c77012ea0802acb48dc002a080646700748880240802a97021090804a08002cf080058f00f43d0028050c34007442730c00520800025080009527600100f2080760f0005848060080a247005bdc8028bb55c400020868f1b0000288064080442300b040800c0801aad005ce8802a15045c001e089fa4f000018807e08016bd008124802c18025c009a08000df060b10800e01dd64067c0800fa100414c809c0295ec0024080062301875c8014088f9c00100b2494000ea4a7e8000ac111cc007e168bb8001e080017f03645c805028b43c0022,
  0x260c000282f3730001e0801d5305e43480140822f490008d4801e0903d0005208008e1005d5480aa0801b6b002488803c7770a0004e304bd4005208669eb000120802a0800d8b50565c802429a2340036036108003835ecd800042c0ca000740803fe905bec88094030870017c082f4050000e881ba080101f00189c805408000ad080033505e5b504d603bad000460817ae50001ec80080800083078d348048080d62d005774802e03a4b80006080016105255480061a71b0000e0961e5500002c801e098018009a09453b700002480207be29c00343f91ec009e343dc0001e023794004604af88004e08091db00264c806e081370f001e80800a026b2c004a28bc3800240814d53002cf080460820ed300126c801a080296900e1d0800a91e08400ea198768007408006df1fc0008090080ac370003e0800a080263b043704800605f1c0003c,
  0x3753401540801c8b0012b48048080032b019134801e080033d055c98802c0846bb90000b080040800de5116ad8806c08b470002a080018d5454b48014408acc001205915001180800281005dc0800e0801877010ffc80182079dc0024afc18c004c0403bc012e3004d8035e080042700d10481f8d778c400061ff2000012c9de9c000208027550251f8803008007eb1994a8802a081f26d0005d481c608000df063f7880420801af301e63c80440802531002344802802f1cc0026278e90006601ec7c006012969400b41dc4a4005a10a5580028080033501f4e880244bdb300006080010d3ce57480500800eb100148c808e080254f0262f8803c02dbd0051e0c3274001037c8fc0006080010d01e5b8801a08000ef01d36c80ca084309f0000c082d808021e900ded080a0b77b900044080089f002a388060194de8001c0800da30272708008,
  0xa02d0c005408061550016c4802e030108004a08625a300011c800628db4800a00804f250033a880ec0835a530000b080ba139034014854237c002c329e6c003a0648c0003608007d301c1dc802c01d42c000c08008690162ec801c08001e7009d2c804a08209c3000098811a0800859001fe4859203e1c0000e08059ff0060ec8096080a511004408801c080035fb84dc0806281fefc000ac7729800120f6bac0006080045d027c48800e0807be90037cc805e080020b18fa20801a080062b014644829436c7dc00cc0801a170b4e5c801c08000490330cc80901457ac000e150968000a0804a6b000e7c80020800151013420801c0800a75012738802401c86000300800527048f008024026508005408016a9001050806c08147790017e8802c08e70970000208042b79184014802883c01ce08004b1601e908044039c68004205421402d60800133080013d03216900de,
  0x86589d000038801c080002963a470803e158f0c00160800b9b10bb588012071c4c01560804261000eb8801241856c001e04e8e8001a052f0c001808045c70007248034080322900e58c803606db60001a080b8c7008d6480402b308c00784def8c01a036535c00ba0805f3b0033b880b2467754005463b094009e0811cc5000500832808011a101fbf080aa8405840106080001d08001fd1347f100083701c000a608001af00917480140821b7500007c803a050238000808011450e21a880660813f2b000704822605d6f000c64e5dcc001e3c106800da08007570149d480244fc9240028080052fdcc4648080080269b005e7c807608845a70000f080301613700048090240051e0811e73001acc803a27c030000c080bd9d008d1880140f46f0005e0800593008fdc804208003716f9ff0801408005d100d13880183169a800184d4958001e,
  0x801085004178801e083d0bb00008c8022bea17800260806557001ed4801039057c0006080165508fa00801808001e700d1d0801804de20001a091b8e300001c800a02f38801221d215c0124080022301494c80860800557129c4081da0800ed1002b2480160809d550014a0802c71dda8006c83e610003402002801461ac85403dc1155fc00206ee81c00541b82fc0064105c3c004e24e68800780801003016188805c080490d0013f0803a01f85400020344380004080010d080038f0570f10068dc5bc00058080154925f170808a0800c110014ac80141bd2a4000a08023c9001ec0806010000b312b40080a8080207d00405080120e919c0026080a649001dc080060f7f3c0054ad73a40006083ceef000080822208021f500346c80cc0802abb001b34811208012b9004980800c07b8b8000c080050300cb10808c9ae3080228471c580300,
  0x805c090079cc807012a9a4000208019a900153881180805ced014cb880ea08320e70001d480f26771e000481b85700052080003b0a6aac807408aafc001e0296080054080157f085ea080ee080040f1cd274805a08559000fc08001f7010ed880fe080ede50013cc80360800a570339108156080cfd1002b64806a0800059080018d0b3d3100aa0800125080019901ce1d038e080000db4e1008002d47f64003a080009d029568800c080028d0800463009f3102be080026508002e70185ad001a080ce15001cc08058092bbc7000030802008023290a46508018044aa0007c08161270014e8800e081ed15000a048016037fe0000e0800be11254648022080010d0800641022e01000c08000a7036348802c9a693001fe01dedc007e081fe610008388292b06994014c08044ab0021ec81e41b216c000208001cf007f30802810000470b9640806e08e087f000014805404324400049d950c003608002ab080033b0055f901380cfa6800720800bc3005a0c803e,
  0x8006fd038d748030080021d1f6d54800a0f8ce8000202182c0028537384004e08043c7022278819a08000fb08002f508c44501d80800199059f4c800208017f3038600826a5fc60c008208052c7000528802a08000df0113c4801e092c880024080004932ff70803e025d8c002a0800e9b054f8080465dc53401a408016d3001494804e08000431cd6d0801408010c1007be8805a422b4c001206e1b0002802afc00006411f6c0014080e9d70025cc804641c40000080cc070003479fdb80054d928a002f41d0b9802f602422c003408010e700a314813408000ad0ed2fc801c08579d30001a4817a080ac7f0001508002072a24000408007cd001f8c80060806c8300151880680501980018080dc75001f48809c7e13c0007e080142100cd3c807c044ae400501f197400960800f31001300802eacd85c01201791cc000e081db3d000088804e,
  0x9602740028084714005405453402fc08002dd0266d480300f1b1c000c0207dc0060080893900543480520800043080028d3139e100960c91bc003e080099b001e5880300800ab5136e888034140fd0001a080b33f003434803c5c7adc001001db4400360dcab800c80800397008ab8806a01ab8c014608003f1080049300467900c60800511d6bfc482e00800a9f02ee6c804a08168bb0001a8804c16281000240418980018029f580030095d75d000018824c0803ff102a120820a08008f90ecb1480060811f8d002040802008028bb0032008018bb393000423aad2c000c080040738731480100800dd500fbdc804a0800bb9001d8082be08000650286c4800a080039701c77080548b1f58002c081c6bb0000d0803a08009d91114bc803e0801a4d006700810e12c1ac0052080156706cb40810a080236b00080c80165fc400004206b2bc003208012fd0135588054076c300012,
  0x818d6d000c7c80880800b1502817c800c22d13c004e0800805042ae0806608001a50129fc80d20816ebf000390800608027350dbc9c802402460c00620802c6900509880240dcab0000a080229100b424800e9df2a000067068ec003609c2380052313974001e0992580060031c68006e08002a5007594810801f6b401de1406a0056008da51f00002080540f47c8008e7a280c000808410ed0001dc805a01abe8002408003b30c21d0800a199d7c00023b5538003a08002b30cdf5c80662ad1b800969a8bac0096080ee730009608084084f28f000048801a086f2c0004082f01100009c80440841029000244803a04a160000e10000259fcee4800a0f3e10008c9a47f8003008000a3084aa8810e08175d500033480760802e0100ba3081680800de54de020837a165694000c0800d2147ec1c800a2d6cc0002a080017b00c7d48020,
  0x801b230017ac802c0801807001084806c02a344004c080882100309c800c839a3c002c4a15a400180842ead00031480660801a3f1225008004080274d001548819e2d5034020a0803ba70126d8820c085b1630000d0800a12cb1c00140464cc001c080029300afec804e08017330d6380800c0800071080008309f079002a0afc2c00921795d0003a4282d4023c080038f1783248102179c000066815254002a0800469007e20803c0a4825d00000880960807063005414808a100007f417ff8808408000fb29f960801c0406c8007aafdb7c00ba0c77800004031ff80006080296f00ac5c8020080abd700058c8070d986e4001e08000650800649023c710012080890b00191480809c044c00400803a150027cc80320524d8013c0803b03001650802a0802a1305b284806e081ef830000a080821461e4019a08001d302ba4883b46829c0002a08000e93ca33480d64e3840006e,
  0x80051125f0a081367f934402b20f62100092243fa4002a05d3680066080002b0c54ac800a080085907cb18805a08001f313e0b48042080035508004c1006b41007e0804453036e4c80aa1749d000640800e5700559881a41ace2001e0080007f08000b36110a1001a14e5ec000ca0277c0010080268f0011f4806008003a92f6fc4802c419224005a08098410006f880dc080136d018c3082300a687000aeb2081c005808302710000b4800e0861aa10002188024030b6000c02e53a0008810c590004803e94000680a61d57000010804e08f7beb00004c804e082976d0000c8801e09e264000a08009c700caf8803c080004936fc90803c68d738042e27ca7c00ae3f07c000460800985043194803608566930000a880180800713884a488078443aa800d80802773000c4883860801a2f0009ec80120351080040080014b241f388012080048b08ceec803e085e3f9000158803a,
  0xba4e9000b4b8660800180800bcb007de880202d539800341e3330003e0c31c4001e8114a8007e080552700076c804864d4a4013e3326b005280637400162bb085c003cbece8c007cca3f5c0024081daa300023480e0366d3c00dc106fec003c3f3d8c000c080035505265c806e604be0000c08003737a77788028080170f000e58800c0801d390a00e0803c0801b550015a880145b1ec000040804c010004f8802a7328dc005c446e4c0102080042d00377880e80801f01002718817c0801b8319252080340800c2f00580881622ea3f402c00822591000b6c805808460c00360800c950073f88006081b3e9000d5c809808001a303d19c800c73f36400d2100011b063260805a03fbbc001c10b5340012080051704a790801e0954840062bd7ed0015408065ff0002b880563b71840018080207709a8dc8036,
  0xe2fc80050080015b015f0880480800bb700225880900800fa30015f880de52ccf400820f9858000c08005e7116460802a31010400da0801843051728801e080185512521c802808e9ec00aa0812dbb0018b880a00807957004cf8817002ee28008e22a34c012e4540a001c60802fdd002a3c805c08148a300206c81a40802a2f0610e48046daf3b80036080094f16adfc8050080480100190c802e080a7b90005a0803662ca6c000824776c004601c1580038085ec150000b88016045894003201d4e801ce0804f9103b5dc82380802bf30137f4800e55fd5000f6c5e2ac003a2a7050010e0acdd0900000c826c080ba7d0017b4811879c1dc00481883dc003608adcf900003080080808335003be0800a0947f4003001c41c003206bf0800660800e3b00174480520801a69000948807e1a8bb4000e080099b02164080a808002950693b08070,
  0x800f475b8e40803e111d54025c3aac0401020801ec1000b5881344d0c6000520804a2300165c80420808465004d888002188b0c001c9ab7a4000e739960000c0801b3b000868801e0695cc003a08038800ec08003e5004d0080600807dbf000bc080900781a002b286240c016201e608001c08000fb080020b035ac10096080006504833c801408053e902506c807608000e3053b80805a2b952400020811d4d00200880940879cdb000120800c0833605000078810407a080015c0800a6100de38806410d7000006080028302387480360804bad003618803c080b1f5000d50805a080b65f00275480540800dab7f4ea4800c0889303000024806c08004e1008e74803c4c3b54006208d4e57000028813e0586cc00040576e4006c0b133c004e080127901a5508036080ffa7004a1c802a1a6d9000120803d43000b4c80660800f070034e08024080035f186ac8802a24627c001e,
  0x800cfb003de8805a080214909b2248190d5aa1c032a08029470010b08014080029301b208801c080008308000a30348f1000208119ed0010c4802453534c001001a6dc00180801387008a5480141064b4007e05b330004e14e6e4000608004c1dd1938810808092c300d3a880340800fad001ad08006148ee4003e027b68006c165490001602a2f400140845ec003072fb3c00301a29f40042080018d0cbff88004080025f531db080aa02036c003605f4d000602290d0005403c0e800246b0500005424ef1800240583f00034080076d0430f883f6080092f009f84805a08293e900040880560e6bf4001243dc68001002f68800140800c4114d8b080d005ec500026080d4dd001fcc8046080011b0108d8803ebf7a3c001e08049e7022040802a4ae58c006018b6a40016051a80003208000df0146b4802e,
  0x765c88001c0af5f0007856f7c00018477d50001a046f3c003a093a38003e0800de51d06148022088df23000108800608006cd042144806820ab44005e08be865000030800c080490d0027d88096080a88f002454803008016b525839c8002080014b0497c8801c0800be91d2d70813208966cb0000248056080244d0150e080960801c550290548004080107901077c8056080336b00dfc080646cb62800cc09cba002ac08333df000048805a08135fd0002648054025af40372081595b0003d88258d4047800262629dc003004f0240036794c0000640802c17008d48802c08159c100016080060f9eec003c3e9ad4003608001cf00f3d0800c46b0b8001c08028490013e0801e0aedd40068889954001e1f32880006080074b0b97c480240457ac00420800815010b8081fc0800595641118805a09918c004808055d9000ec480a8124df4000e,
  0x4a53e4001c02bbcc007405de540006084ccb5000050800c028d7800a250207c008a034ba000be14be54007e08002950104e8836017ab58038a03221401b00c45cc0026080bb430083f8801618090c006255c588003623eb04001e08027730381b0801608082310069cc8006080be930007f8800c08016e10e37c0801208055e7001d4c80080244ac001e08000a30c21b080108fc6d0007e0803037005dfc80d2083c1bb0002d08008080058f00c50080060801bf700ea1480240801f0d0182cc801e02b570004808003d101b5e0801221bca40078080045d00aa1480900800fd90013b4846808007d3007ba480160805b79014c70845e0802c77001724803008002ef0ae40c800408001a563e51480422132e80026080a20700502480160802a010726f0801235b50c0002d894d800041034a000141152e8001c08002511d7600804808a4c290000908044,
  0x801b47000ef480147aa34400465efa70001e0864e3b0000fc8038080014b080015107bff50042c4ab00001c0a83a80042080006d080017f031d7d004a1268b0001c0f6c48040875a63803300341b800140cf160005e484f8c001404f12c002435b8ac00720802bfd08d650803008004a90a4c90800a0800f0d00684c801208a233100001880381a1db8005404a020000408002ab02ca48803e7d86fc0046085aef9000030805408006fd01f788803208b841700004c80041f1bec0038080d65500036480480427fc001e02ecc000c0080004903fc40804607d7cc002a080783500372085d23bf10401cc080014b1c8bc4800881269c00e808129dd0018fc809608004810175c88114830a9000020801459008d34802a51abe8003a080033508005d1008c7d001a2d353000601c2950004e37f4fc004c08e1f4000c08000e9018d448014,
  0x80b6390022c8806c24a8900020325e70027c080155f02fa08846e0804efb01630c800608039a7001e508004080f91d0006d8801e08b15b9000024800e0800df3011f908070080539f0002d0803008013df09e1f0805a08030bf000a74812e08005810049c08148080051b0045f080f601e02400180a7d03900000c80380bdcd4000425b9fc003e0440200012997d44002e081fc97000120801810b7500090080201100123080300f807000080800293141260809c7f35380010080008308001070244c9009e08009490030a48096934de000ea751e2c0502080153732eab8808c08124130009508022782f34004a08562cd000268801005d0a8000c0800061028320802a080ee630000fc805aa026a8002608002090517ac80360803bd100a8e08010496ec000780800377011df0800e0802467042fdc80460803be3016c9881b80b6d8800720801f390016fc800a08001390b4cc08050878e60005e,
  0x466c2c00ba080481901c5a88024080017b00a050802a073df4000c080015100f4448078080329901464c80600810efb00021c8008083ec930003f4800a0be170000c08002c501303880a208000e504533c800608267bb0004c8800e080143b25eee4800a090be80030080094f0336a8802003fa28000a029f94009608b1e7b000018800c08001cd1e08a0802612781400300800e5951d5c481841b4df4002a0823209000168802008035650059a880940800047316230802a08006d94b9bf48026080028316f030800c080032b4ce8f880b41d917000960800727003784803c0804dcf0008b480b40800a9f0d435480c04c542400240cff940072080011b02ef78801c0802173000de0804e0817c650001a480c60800b650013c8810a01ae840060abd4fc00340a866c002a0229c80014666100006a0873d0b0000b4807a061868001638d4140042080fabd000258803e14e1740052,
  0x3aa8c000607fb28000408003b9101220807a080738100031c81da08b488d000068808ece88e400781d586c0048081556f000e948020080059f241de4804e0800aab621a40800a0802e37001e9c801e7f4490002a08037f100051c8060082353d00012c80a80801a6b1962b4804208009fd0038588014614a20004c20c9e8031808003a9099f7881f240266c00140bc76400fc02249c001e02b7d80028080062b012528805608089450002848022080033b080060d0089b9000c1b7e0000624ed274001051030c00380800101542ef4813c10b51c011602b1c8020408002c5011c00802408018d900a5c880220800509a42cbc800e02ca68000a08013af000e64803c035ed4005c08068170003ac809603a95800640b41e0000c08a6f370000a8807e08011d700dcd4805608b60c90000208342064b94024601c430002a0806a3d000e0c80161098300072,
  0x19ed8005408bdb1b0000308036100f8c0006080088302764880742ab890000c0f80d8000608002bd03406480100f66cc007e08023a7001d10809808000d302f00080641dc9b800780800aa90b5758809228e0f40060be7ee4019808001b70800295076c0500c40807b5f000bac800ecf25f0024a02988c00b008000e5080022d111105004652c710001408014bd1cd4b8802e080dabd0008348072085f06300004882840802419059e60814205175c001e0970e00002026194004e031c40000a05922c006608b4a000c6c626f4004a4878400060046280002a25b36400280a272c004404f54c003a080341903e160803c08085a30015d8812e08011e700215c821420f664000c04d2a4002c95642c0006060578002443b160008408028210162e8819008837590000a88042080011901806c80e6080229f007b0881da,
  0x8538390001bc80120800443028ed8802a0805a1700054c80420805dc701aa008006080833500a98c8038080483d000d34809a08b950002468d19800ea03303c001a080f5c900460080460ae9fc00440827e1700019480060e34a00072080227301bdcc813008c8e610000248140080003d08005950bfa8d003a080013716ef1882f003326802682df6a8002c08512810000e0801003d380018801e9b000183cf1c000060800035080018513f4fd000a080003b08000e51ca8e1001e01c2b4003210d380006c1f4018002408a3200004080040742a578807a084148b00008c8034080eea3003d44809c08d3e4000c080b74005a0fef8800b40803145006270803e0a85b4006a08001a32298c0823a0bb644019a08002a501121884b00800a9f022fe8800638d584003a08045f50186a880980a3d8c3000008801c02f130001a0805bb10009f4800409f464b00000c80420802fa5002610800c,
  0xb82f2000420800c77085cfc807e08002cf494d20800a079f44001402e28c003a080366d002370803808077f90016c080a00800335098b80801a0ca9a19000004804608004ff00c5408086459b8c00549d436c0016066a200150080003d0800059345e41008c08010f117f818805a0801145001d9c80722981900682047acc00c65268000038687c100018080031360d8a0803cafbe4800343dab80000c09b4780006439c14001a08002390800295006939001c081042100015080140805189011e788028080dcd30008b880920800e1d0013b4805e088e771000108805c080026500c6a080100800dab2db7c080980cdb50011a4056ec002e0800c9d02fd00804e0804c61027f848042080021d1675e08008080c1190002b08064387e280042080caed001d94806e08016f904ffe88154080926b000300805c08137b90005c882a62c094400c01fc8f402e202a068001809e4680046,
  0x793a7001800804f8101ab50801a3e2214002204bbe800540801e2f004c508014081690f0002188028085f507000048802608006230178f4804602ca60003008014b7055e00800e044dc4015c1a9d5c0012049448002a08077cf000604801e0800e21000fc8800c,
]

theorem S0 : RSFrame.seg 52999656000000 52999656998380 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404410510104110500554550555114545554510515514115514551555511554155545514555555555555555551555555515515555545555555555555555514555555515555555555515555554515515555555555555555515515555555514515555555555155555555545555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555155555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999655991808 0x0 D0 7611 = true := by decide +kernel

theorem F : RSFrame.finOK 52999656000000 52999657000000 52999656998380 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404410510104110500554550555114545554510515514115514551555511554155545514555555555555555551555555515515555545555555555555555514555555515555555555515555554515515555555555555555515515555555514515555555555155555555545555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555155555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999656 * 1000000 ≤ n → n < 52999657 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999656000000 52999655991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999656 <= b) (hhi : b < 52999657) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999656 52999657 RSData.cov b hb hlo hhi
