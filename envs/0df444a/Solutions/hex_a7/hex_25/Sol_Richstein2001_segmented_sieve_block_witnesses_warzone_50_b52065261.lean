-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065261
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:45.799267+00:00
-- url     : https://prove2.me/submissions/1f233a45-5b4f-493a-bb68-6f407bd56e9e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065261. Every even n in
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
  0x87e35f00015080900804a8f0024f080243ef83800020801a2d008fd4803a06051000381897c0007c0803cdd01c428805608053950006648024043a6c0022021ab0002c4f01a800a2080431f02bfac807c08214e50010ec80d8081dd6b00030c800c080006d60447c801e01d838002408008833dba50802aa20684001e418020000e080146f01e0a48370058ecc01c808631150000b4802a0800a7f7e8ac081f201c6ec006e027380003c08001613b98b880366eed840004080012508001f3119d0d01880800cc700970480122c3fe00016644a24006c081a30900009c80022f43880004080b58d000510800e3bfd7c00cc1a935400060994e73000010800a0800557002c04800c085dbad00003c802027154c003a0800773bf3b5080020a051c003008009350044fc80480d72fc00160805e13004e90801a08004bd05d0ac8034080179f02f4fc80387c6f241606,
  0x61ef90000201c66c0088476acc004808014cb14af3c802008322a500097c80a009c2d7300000c804e080003d10347080303c6ff0004824f720008c080122300192881020806f4d00817c804c59343c00601847dc00140b95dc00341cff44006e08001df0092008058080c311007cb081560b2a04025e0672a8014c5cc330004e4db0dc00540805b25001ebc801c0801a871434e4812c06df74015619f110007809cd200038be165000180249400078688ab001364c9fbc001a5b7ef00010218df000c208004c71d1bb48066080135d154b4080f40800bdd0088f880240e6190004a08000ef0226fc8060080042d0a2f1c803a0803b2d000c4881b0080b0b1000528802008003b900c118804c021f90010410ee48040208045af00a00c8162080106900c5c0800602e8040022d803f0002a080109d0052bc80c6,
  0x8007db040ad8800a05b64400488fc1e40006a2d518015608fddad00003c8638080a9df00130c806a080071f60d518804a0bf2c65000004801208004071adfb08004080035b026a1880540804d050060c0801e080bc990010ec8032080039701f1e0802a3df96400340800233080094300758500505430dc0016080049d08005950033d9001e59e95c0054080307900228c801e08c340f00001880aa0800d1300b0fc805a080a52b0001708004080035900abd880380806d3f01d4388010084194500004880ec0801915023500800a08098e300a71c804e080158f00171080200324b000180fd460012a0249cc0150296694000251c188003a33531c002008013f901f5f4801e08002659c1468805a0800f1703e42c80e40800f4f06afdc829a08041e7054d78843808001bb012ba880ee076b6c001e080602f000540800c08225b90013c8801a0805a2f013114800a050be000780800f2900b1308002091c20700002c808a08001f30563388064,
  0x1edd400f82099bc005e68b2f0000cc955c8001e080233503993c80060806aa30011d0801e08019a30335f480120254d000680800223081700807008001fd0149a080240802903006f1883180802c1702e90880320806d250016f48024bfe4cc00420b0738003c0800209d06a008058da9d3000020800f670018ac80220dd958009c081155700111080120a1caed00000c800819344400a002c04c006e080016100c5808094753918001808008ef72100880ba0800e71022bfc82a208007090020b081b606de5c00900832d0d00070480ba0807fc90172f0802221e28c00560810df5002f80819e085753300002c80b804b09c000e08000ad026f38800a0f6dbc0020d84bdc009635c068004c080214f0776a080360877b63000054801808001a503945c8018080055d11b3ec80747a71f400820800d8d013668800602b6d4003c046cd400a80500340026,
  0x800d870af3c8808c0343c0004e03022c006c6f20fc00041422fc00060800089080016f039559002a05f28c00f0057c3c032c6fccbc00220803c43004d88832001e718000408000c5080016115bd610030080b5df0030c0804a080207700e5dc80220800bf50409f8800c0800f2500d1108090070a1000740800be16b22688030080064d005f188024077c60004c0838cfb000258801223e9bc0006080229d05f538808a951f84001e405228000808000e92e4ac880dc08002652349c08012080037700ba0c80a408019a905a29c827c066004001019274401a008006656447f4802a5939a8003a1c24ec00480800cb5004c5c80480805f6501c26c80182427fc00360398b8007e080018d013b548006080096b003e1080cc4ffcf8001e080da0f0002dc80720800da31987f8801a080087100a5ac800c595d6c000a4958b80014080164f0d183080521f319400a8,
  0x414e14001c91e6cc003c13e60c0006154f200020081698700046080040fa5d80008080252700cc68801e0800611cf7cc4806c0800c89010b1c8474025b5c0126080011bb60c008010080026901ad6080a42605b8000a080364f0369e48008080057701dbcc808808026d508d08480369abeb8004e9ce24400180829cf30001d480ea08095350078a880240801c8b0049b08074080094f00c7d880160819f5b00149480382d90440174080028124da7482ee362338004e0800eb9135e1480048a2e8c0026080003d05d95880640800529010770800e067aec00820800a2106639080b0080061f8d15d08028080179b15c84080720b2704003cbbf26c0056690028017a685d0c00d2080aabf0039e080820272dc00aa08003f16d70a8801056a9d80056057184005e080116f01f14080060913c3300003c801802accc001a16d4b000540800a390026688028,
  0x8460210001d48012080172702ad208038080359b001f108054020a98001e08011830037c48012080275f003b38801c08005150041d080c80801edd00cfa08024084b0d10000b8804c0279c0006602615401680fad940042108d20001a044a9400249e582c0078083ee990003ac809008bf471000094800403f2f4000208325c7000988803c02b750000c09b4980030025198008e423a140002037af800120805f3500674c807e06564800600c9538001e0800425080294803a08007bb003258804210355400b00c290950000048324288f44005e08176d50022808008282a30003408000710e88d88024977040003c41e6380042080037708009d900438d001807881c006008057c501aa0c81d6080480702d90880f6080008908003df032a6500280452f4004e081bbef0010b0801e0a545c00062558b80150080063da48878806c08001fd076530801a,
  0x801ab1063364802a080012526ca40800a082616700015c80120674b8002401d340000c08002cf82237880146cbd80000c08046810006388082022c7400141a90540006079790004ca85a18003218c40c001014ed940008080004908000a305c9b501b0b0e65407120a93800044031118004608961c00d40322e400041040ac004208003730c7308804402171000060800971346d6c800407383c005008062fb01eed48006080059304d450803c0803a2b0026d8801e080439300155c802292aa38004a08007790072bc800a686430001e0801e07008184801e0e2b1800121c0944002608000c1096d78802808004ff73567880901b3888000c08019fd006120803605b44c01c40c4234003c0819b35000cbc80f40987ab700000c865a080008b08000df027fd900448f5010002408015650044a8802e081bd2500012c803008009251cd8148024,
  0x331c5c00080eda0c00a801d77c01188f037c00360803661000fd88006080078b3d7e4480266595d0008e0800409005d8480200800e6b001d148042110b300066083b71f00024481ce8bc468013c0f95700066084137b0003848552085320001408006b9004058803c02168000480804d8d0002f0804c0800859001c98803c0b05e000360806a91001704801408007550026cc8018b3012c009008001a503b04480280800223013284806c685efc0002080380b01a8d08046080058f00767480060800a3900c31881682ded48007227f21c00446fd36c0012080031d1552d8802a0814aa90010548030080187d001ce480b40a86bc000603857000720801ae3000f448070080387d00585c825a487fe800dc08007ed1ecd8085dc0b6928001237c8b4006808016bd0ff6ac80120800edb004b7080a60818d6d00024c800603a0f8004a080521f000d948018,
  0x2e33a802820801051110d7c817a08006490071c0801c080611b00e508800653ee0c0030082529b0000cc8020174ff40028081556b00024c80120811f870004688024ade1a0007208004a3003384806e16aaa0007e080008303afc481e4080013d1be3dc8210a5b70c000e080017f00a8a08018085510f0002b080665ea2cc01ea08367af0002d080960a2b3400e0060244004608053e90002e8807408006a14dfad0806411e068005408009eb00edc080781d4f300056091fb4000410000a3060954802c080091d02354c80068f9c08005a0800a210c382c805408012b30ea0bc801802626c004c080125304dc1c8050057e8c0090067c0404d808020fb0130d4826c0d205c00e208029e9005fb880360733ec000c08005e7bcd2dc800e080092b073198802802f9e80014080d7a7000a9080061a5754002e95e458003c0804a390022b080180801d87032a60801e,
  0x80001d14b760801024a14000180811333002190802401a9b8000e080dea700751480280811e4b001b8480186edc840062080020908002ab00f1b9001c0803cc700f810800e08040b10028cc802808006fdb4ec6480146fdaa4001e0802da9014620806a0800281005ed480367f31a000780809bb700885081b81565c0018c0767f8002a3a9bac00480800ffb246c9480160805c77000e2880240800f9500c3f0806c031758000c0805a130076208012081889f002424803686e8f000240d56a80090080007106154880020800d870f3f74802e5105b800668fcebc005a061f3800c8223b08002e147114010e0ccc00001a7e6fc4022e11ce1000640800d5500376880020c328c00580803b810009b480260803a6d011b48818a12a4ac006e08009d91d27f880721760440064030f6c004208003df00c58880149151a000dc0800329ca8a688038,
  0xec0c400180800241460be4800e080954b00a0d8801c2cd99000120804db100129c803608000e93aeb40808a087006100003c802c0800773003a4c800a04b9c000123194dc003c2daca400300803d19018aec800208028ed000d40801c64ba6800129340ec00e008001d306e39c803a08002a108006ad005af1003001f2900020248bf000840801ab900092880242ef840000a8d909c00060800515011be0801a02bb7401a202adf80438080483d0005e881400800aed986be8804c31c02000060800b9b009114805ad151a000620802975017b0c8066080016701a3b080cc08001b708008510089990030080002913d34880a216126c000a079c80000843e610001eb304bc001c08005c9006f548018024c3c003c084c6070001bc808c088af950000448040080011b0800283024475000e26a92000d00800ed540b000808008000a70b4b00825e0800a1386e6b4814a080118300283082e8,
  0x9082e300001c8004080009d1caba4805a095778004808012b91943e880080a56bb90000088034080654b009270806008012d100555080180800449a1d0c0801e02c67c000e0835c5300038880be080061700a38c80840802ed302fcc4822441ab440004080003d080008307d0f5002a080041b0240c080181dae10003c13d208002a08ca3c00a8c1f1ac002c08016cf0ada6483ae2b60c000900860b4b0000e0802e0803e2f03f7748006080abf10021488050cdee98001c0215a00006080023900b01c805a28902000380802b33001130808e0804e9b018a5c80320805300034080089b00e8c88012542c4c00060805c0b003738803e08001e75325dc810c0806cf50002f4802cafe1cc002417adc4001808c22ab00007c806c0240040058084e5630001ec8078080102527f354800e080545500062080e4080a7b90004d881f207750c04b66a3198016e0802b7b03d07c815c12d2140010,
  0x4719e400381a8d24004047f13c009c080b0ed00039c803c08093550066cc802471f28c00860802a13010010807e78b84c029e04ee5803a4080040f009c10806001cb70002a0f904c0012080260b00830880222f1c2400240803991006564807e2800003776430809c101b980116080251900151c80460ea480001e41ed34010a0536f0004008002b3044df0800e123244001c0800c9d0247d48002094528004e0800955946ccc806c0803eef0221a4800a333db000320807dfb00029c80cc080494500036480d0057ef400ae080166903bfb8803003a6c8005a1307c400960800685ac6f38803208065c5000fec800c0801d89033dfc805e0802735045120809808071950016d085dc08006f7008228824cc66aa0000c31e8680028080158303c9d880084776f80028081be8f0002b88020035ae8010208bc5af0000748084080055d00878c806c,
  0x80017f0f578c800408000ef038f1c80180830abd000054801208118db0000f0800203c304000a08c67f9000048800c0f73e000e00803001000ee08004874488009c0800133080026903a6e1007ad54184001808137c9002df4818a0800035138a98817c02e0f0040c110898003c08187ed001320804e09ec0400020800fa330394080dc08170d5001818801a031f240018080c07d004f3c80420802a6d01f5e0801808051000ae0803ec900178c80460a042800c008017331a49d8800c08006bb21d0b08024080babf0002b88014075380006008000e3023cc080be0670740062080035523a380815c080069d006dd8852870abe800cad2555c0104bef90c001208002e7d24bc8803a080060d0037bc806601c908003c0d3e00004a01acb400940836f0d0000e4801a03e9f0001e08008db011884804804bc94004008002a50358bc8006080022300f438803c08000b5060540804e,
  0x80047f1b89c0816c436de800443891e000640800043ae34688294080008b0800119490891002008136c7000670800a08043af02750480260806a2b014050801e08000b30e815c8070080849500053482ba080b5730010408190080033b11292080a2080061100600c8012c84678000c0850e000260800dd500f154803408001390114fc800c02c1fc000e0800de514388880165bbc240002b6d778003c0802f51005a70809646f2ec000c2b57cc004c081d5750000b48026c89138002a3ef1ac00900654ec007805767c033c19eb740034239d24005608004250183f880540804273053d508010466b3002300801d9f07f49082a008012c1012e50801c0800679033e2880480800b7b007fc88042081693300033c801ea500d80002d9ce5c005e080015d0799f88008d461c800160800841ccba6c8054080100f008c1c800217ec6000582af1b0008408003b300ba1880fe,
  0x24cab400605a178c0072ab56c000060316540084170a3403fc08007133e4824804608055ed008d18806208005150271f4802808011454d460c804a0801a5101d480800c02efd8003a01ceb4003c2202b4006604839000180814a95000180800c0ea85801ca0800161013f7c805a7eb3e0013c04f72801c2080098512e7cc80a88c4a2c006e08052c7003058801e0807ced0006dc806a080010108b27880182dc9d80006779484003208013370030688060667318005e08002cf18c1148386080001339fbc0809a08000a70465fc801a01d6c8001c080092b005b20805c08137510000c8801e4b026c00ca080125f003018802408051d3001b9081dc02c87800760829a0d0001d480260851485000320800c8abc78005a13bfbc0046a92ac8003c08007c901d250800608001c900929480a495774c0006082a7c30002b080100506d00068,
  0x8078970012ec849806232c00186352ac0040bead54001816f0740012024f1800140885d15000050805e080cdfd00162c8024080006b08003d1091b55010e080078b00b4f080140801cc91871a8806406c840007803ae30000c38a318008a08009a900477c805c0cb1c3100000480d808374930004ac807e5a70c0021c080202d00b728802208038d701923c803208005ab044ae0802a080006d123c5c80580801ac9000f6c807209c7380024080597b000330801e08007d30ebf44801e08004a302a3488048098d78005008023f30011f8803c080116302585080d008008db006cf081384e408001ec0813997000af882c408003710090608030080076101584080320c6f94000c080073701e8fc801208000a7015fa08040085f9cf0001208002080048100ae2c8022080093503037880020550b4002a0800f53081d00800a03641402f0080254f0025fc80040800a61006d8c8042043680016e038e8c0020,
  0x8028bd00e7908032080009d06953c80120801eef000e9880a07092d8001a9ff61c00120800dfd0670d0801e080a2830002d4800608140dd000148801e080ab8900016c8006716de0002e08014710176c480080804a7d0006dc806a730c2000a805f0d0024004773001380691e000c60800d0103c4d481c404c3c4001c053e1402c0c855d40006080015d0512f880065b1b9c00720a6898002e0de08400f608006f704191080322511c40030705bec00400b9904000808071630002bc80225c923800440803bb701dcb08046045e64003004a40c0012029820008c059ba80160024d3800800817f83000358807805e1d80010080004908000c50308590014031df00028080051b13638080323b3c6c00a00800d7900395481e80594dc01000803f590281ac802a0800239052788800e08c7ae300002c806a08000130800017292ea9000e,
  0x14bbf8003c0db0b0001808060d9009bc0804c080205f009858808a084099700006c80980a2ba2700001480dea47698022806cc68008a234c5c0132027820016204a5f4003409bf23500000c800808d0c1500002c800a0802fe7044e50801208001990c8e7480c6080dc3100312080b00801ac918e30082e2080a2290001ac800a40d7a8003803fcb80028b7a7e800420801efd014c4c8036080045d73dd78801e084264000601d6d00072023364000c1acafc004e1acce800540801d9908709080245e9d88003608001615469b4807475898c007c068d0c00bc0801a3500634c80221ba920010408016150066888060077d0803180804e1d0014188010080189d01a898800ed1f8ac00cac43188004a080026500a52c809ab2c8f0009c08008f50025c881b008011a5000d98817408006fd2a60308008080009708000c1027881000408037f70080888114,
  0x80033706596c8010080238f0020c4800c080070946d28c80120800871001b7880060806b8900026480a88bd85c0024457fd4003621f978000c05c8800054b34438001e4f5edc01d661885003220800233023fdc800c0a45bc00bc08015c5000cbc800c090134001e099478000c553e50004008da1f500003080429f25d4001a0803e570011a880540800e35002630807e58730c00182d12bc00060805bf30094488004080005902c19080185297a00006244ee4017c080009707bff480b2080017500e4a880bc02698002384aaa50057008016eb04ecf0802a0bc4240026cc0d30000c31dd08001e01d00c0024885c14004208008dd17413080100593d0004403416800180801fb5046838803a2729dc000c08d0315000084800208025f700dcb8807608004b10031d4807e08005294d2fe0801a01fce40042,
  0x802beb01e5d0802a5285dc008a080062b0042d8805a0ab30c002a0e5ce000483e27d0003008019b51a4c30801e0803c8902b1c482060801607001868820a08032a700170c83ba8cda60002208c784005a7335780056972dc400280a7736700000c8158080b17f000784801808019fd000bb48046707700000c050778004435a9a000c008359290005e08004080f305000378800602873400421d044800300800db7008118801e080074539c144807809da4c009003c42c004208015cd06e9e88038080120d052d68801008004ff08007c3002e6900480804609011628807a0802e0d012574807c3fa1f40066081244b0003c0808c05a028008e0800529010b0c809808000ad08001010270f501200b7c7400300818f3700035c8016080089f006990803008016e5051090804a081057f00020c813e054320001c0814f95000258802008020c3007d38808a0800af307295c81d40caf7c0234,
  0x2bbee8003e0ae3640012080074b402fb8801e2d1504006605a8b00094080008906a33882ca08014d500528c809c0800f252f9acc800808009e3001b648006046660001e080263b01608480c608028f7000aa88042080629500023c800608007eb0932a880280801ce100a8d8806e73cf8400d8080223100ef748018080260b01505c806c1534e4000c0fd1cc000648508000040800eed0023b8803003b118008003b8a8000c08075b5011b00804e077d4400b4080025f00de44809a09a0f8003608004e1037fbc803c080b7c1002d84802a09051000260860d4006601cc28032408008710a14b0834e08007510ceaa4805e0869b3f0000a8805408000830321f08048080001708000292644e100020803551000ddc801e08010c913b8e080460767340050080729b002aac802847754c005a0372f00066363264001408288c009a0891ae300004880240804de10014408018,
  0x3159c00260801d4b078f58800c08000ef03020080520800ceb0049a48038080219511078c80d8080ae9d009b9c80281ccf2c00320843a470000e880400808f6500bf888068080116900b90880460805e270006b481e6d0ae2001a00800db7005c20802801bcf0004208035dd03f5ac800e6cfd100012080f4db00182c8046024c000006080115f004cbc80860803c1103c478802810bfd800300817ec30025f88008080017b06839880f001cf88000c085aa8d000050837e2847ec007e08002ab01001880700802803005688816e2168040014467d7c000601f7d80064071b80003808002cf006a9080821495ec0176080a2890009e080e4145588003a0ebf8c0018080e8db006174802c080221b00168480660806f3d01bad08058080198115fc6080661cf5fc001865f544000e08038cf050498803408007ed0695a080a808000d301aaf08108080010f04620080f00804859004b6082c4,
  0x30e1c00200801e49144e2480c0080295d0021bc80460daaa8001e08005fb01f7c481f408bfe5100001c802e0800b9b0f28c8804403a4e0000a080013d011334811a08003ad0a7238800e9498f400a0562a1c0044081cc33000094820452adc40186080063d048e60815008000c1016c00805e080045d3c19448020080110b0a297c803c09237b5000014801608000b30209a0804e080003508d1bc80a208001cf015a8080660801ab1000b4c8008080007f04cb04801008123bf0000fc802002fe7c0022023d00042c08015c1146ef882b82ef008002a0801b4100297c8096081262b003d688062020974006a0802ee7009ae08018080029301b750800e0468ec001e2df0b8008a080326b0006f480be08013d902a91880180800abd0a3c68801e03360c001208003fb031c98801a0800aed548c2c800608010870046188030027c2800a845a35800660800f1700301c80d8199ad40048081d94058c,
  0x89917f000088800a0800eed0f9414801e063ca8005ad47abc00960800167010cc8803c08000c7080015d0495010014c80828002208003f108005db004ecd0026056798001e127ab4000ad7d7c80036080d7a7000414801208010e7051948803e0862d5b00025480d20800fd91821e8804008009230c84788084100002b22d940805a080307905b89c801e08000c505415082b208010693eebe485d20804b070002f880300818b35000ba8800c08007d30e0a1080340809805002208802601b97c002a0cda68008808004bd00b4488050080cd250006f88016080eef100030c800c0801087005c4c802a080015b027c0080601eb7c0006c080058f073038803217071c00dc11223c000e9dcd50000c560fd80022273da4000e043b6801147c6e500028081e41b000540800c0800c77001c9881161182dc01366459f0014456d91800bc08013ff00a2d0807c0818d570001c880fe0802b270032e48034,
  0xa55b0800500801a7d00f23880760801c3d000e64802a08017bf0691988056080006b080044302d7e5001c080092b55ec84802aca27e0004807da9000480735c0002408022db0b2f98800803ef7802dc23d6b004ba240b1c0098080631d00297480580801ca30f8e4480a40800409003704804c02bdf4003208001073702088076083acdb000414801a080003d080009d0fa679402207e8f40050087f66700007c804c080247d001f14803c1d2fec005602cee8001c31b420003650bb2400080807b5f002864806613d9c8002e08000c1016f14800210000ad08a188803008118ed0038088040b7a8a80008082490b0007a8801e08012fd1b4e14801685bae000ba08020a1003abc808c0800a6f00182c805408001c908001df02e115062a080b65f0001b88004080009508fa30809e08016f9000f1c812c080711500070c8034848a24006e0807c69006b4880a65ffb2c000c08001070b7e4c80380812479000134801e,
  0x801777042c3c801e0da7180002080024118a75480280802e3901476c80503028340004080021d0443648024086979f0000b4808408188050004d4807e0800a97071b508164778da80420d938e80052080095984d29c801e08002a108005bf007ae900480855d8000e6d753c006a08016a9143058804ebb1eec0060080025f27d4ac81bc0800aed06573c8042072f90002413fd8800b0092c47300002880b40805077010b808084082a1970003f880100800ac10160c8800c080144507ecc0804e0800d87002e14803e04a218006c04eb5000720800c2543381480de0800cb501759080c408000df0543a8802a35ecbc002439fad401e2a20c88024608fc6c0006080062306f29080040800f0d004ae8803208017b90041ec80a00819ff70002dc804841397c00140800fb500329c80760801b730137a08008081095b00091080940800af301a178803208532e500022480a001bdbc000208006651c25008004,
  0x80507100614c82fe58ab08020408000430800049089761004e01b4d403542d7314003028a01c005a0861bcb0001c88018168eb800a8080011500e80880022ef00c001e75b3f8007e0d83bc000a0801acf217ff8800c08091990005a0800e082625100014c801e08135cd000238802408010250033408066756d3400a20805d05008db0804e08030a90006dc8024080012508001b10184f5006008000b506259c801c080a387000174803e0800a8b003358803a085e133000264817c123bcc04f8c5179c00461aaab0003ccc532800321a5814006c51cacc003c9fbaf400100801c2700177c80020800b93006d6080344f28e80026043274002a08068d101f778802408000d3028630811a02ba0c0078353f2c0004080023b08c3648026684518001c125160001e080b59900666c801e08007db05935880800802ba5000e08816c080058f00c810802a0818abb001aac8054,
  0x804c01007f208024a59a38008a0801da70035c4803e080020b0363088046080024124fcfc802c0800c0749857480245b659400160e0a30004218cc9c01260800f5b03936080c8080c433000290807e086c0c032a0379c0004c08003d122bdf880060800065080009d07fc7500727970b8000608024c50aae74806c59ce5c003608912830000488024083df430003608038020b3000c60818181000fa484620800a3953fce080420802e3f00ec548004c3f264007804ea7400121e54c000140766a8001c565c200068080138b03b7708006080028108002d700a3ad00160812c13001fc880306d9cc8002c08001fd015a608004080015d0800757010f39002001f1a8000a9fec64005a0800097036c9080361697dc00360800977001c0880363a5b6400bc0661fc00fa08000892bd5e08002080006116a974801608666e9000030804e074ed4000c0801d3f01d55c800e1933a0001e,
  0x1d2004009608021b5001cc08004080042702dfd8801e75503400428dc5e8001e27ac2c005c1c22ec0166080122309d1e8801e0800209a6476c803e1c0d00001608003fb817f5c80060834ed300007881047f5bc0008208005fb09612c853c2d70e40058dafa6c000608003cb0be33880360800133018c0c804a0e0008003408052ff00126080ae4395e400060800e6b00dd88802401a6d0004478c08800a208008c3005d348198080049300d75c809c08036610062bc805408643c100003480040802353000f24804e0e88f00002159344000c080283103ef74803a1a3b20004e081ea45000474806c0811c170002dc802008005d11d9624804008363230002348032bd362801cc2d98700072080a223000174800205e44800c00800db702db988492307ffc001c0800449047f7c809680e440005022a9200030080006708004c705b9c1000408012c115ac08800c,
  0xcb7f54033621eb20005a08001cd02978480320802c1703eff8802a8e1bcc00160a91b8006208001330be4e4803402715c00800801f0f0068d4804e0803835046b40810e08b657500001480220800e5d00342082c01daee0020a08003c701967c80040824f2b000f6c801a7ba1b0003a03e7cc000208024a1004448802a4d2184002e080010f018018801a02d37c0010080018d4d64e480660c1e48003c492030003c0801a05007548804422cc7000720808ce90036ac801008009770047048018080582b0004d48086cd6d30009c1211a801200801867004238803cb3d860013608037ab000414816e080062f052e4883bc0231a0000a2a396c009219b9c8009402ca000006346b0c000608002950071e880360a8324000e1d1ca00034070a580018083866b000048800e239e1c02160800a3d0e7880806c046348001e,
  0x80049300439880ae0802f8103dcbc804a053f6800e208005f3080094f00276d0032082c70d00043080a2609a3c00461f1ee000500801733001400804607146c000e25e988003c0806b590020608054192c28000c0802b3f02eae080400801e95000ba080440d814800d02966e8009e0a7714000a0816417000eb8802008002d7080041b005de9002ac5a914010e08035330039b8826e05b38c00a47def6c00280830ebf00008480140807a69001064806413a2ec001a4997e00064189fa801be9a2694000a0d9698003208084ef000dfc802819350c0098080d6a5000a94805801c23c00141bcde402160800b4700dba0814e08a2340086080534701acd8815a083d4470001148096023238002008296db000de8800a080012500fb7c800e0805da3008eb8803684ee34001e080df87000800802e14b4c40060080095f00b2d480488a56ac0024,
  0x80008908007eb022121002e6902ac0006244f0802a80800b930023d8801e08213c0004082fd170001ec8032080025900c6408040080006d50f94081dc08002dd778b08819e0da84c02c202c65800147782a0001e049c840016080013d419628800c27ed60001e0895eb70000fc801a080146b08de90801608011d70389dc80120803a6703d920807e08016f900e54480b01310b4002a1ccf10009c083313100006880ac080058fa5bd60800ec8a224003001eb5c00100801ec501a1548048080057700a62c80121697d0005c13634800a008026d5006b58807808016970074b8806808043e1004aa8806a0804a810251ac823abbfad000c8075440002208043a90030b4802c081ca0b00010c80245433340042080280d0c25d880e8060fd802ea7ca21c005208103390004b0806619eb1c002a087570001e08004c100caa4801808001070d017c8048486ad40036,
  0x80008b4f3d4080a202259c004a080610f000e0880301892a8002e08071f5001404804a117598000608005d598c10480340800683675e1c802a285e700014164e480094100000bbd600080680800a6700509080f40800c8922327882b80d273800f81bf7b801f00801139045738809808002c5009e98800a08000f112771c803e51f718006696392c006a3141d80026d3a5ac01bcc21e54001c03b574002a08001eb0180a880b0144fe800700801613235cf8800e03e21c000a08abe8002608548d100007c802a080cd1f001e3882044a9fc0007008ea27500006080329074ec0262087197d00004880120800a31329844810208010e7006b10800c080011908001cd192fa9008a08105a10001bc803802878c0028b0493c0008808624006004cec400904fc3b400a027a6d400246700140042080030100cdf880360800e6b0267e4800e,
  0x3a9d4005a080051506093080240819fbb000168800c6a8630000c03eb68000e03b03c001e0800d8544ec00801608009a3007404802a0800b930ed7808006b99b2c0042080396b0005d080bc50775800a80829999000b188276080160f00fd8481d4098884000a084d8000180977d00012080067f01bd148020484c3c002a0801147002158805a0811f2d00248c801808003d10588ec801608004550a18388014300f20006408000136de8b8802c0211c000647ed7580036081bcf500050480ba9249a8001808000a708000c74dfec9001801d0b80002023a2c000a08010f1009a2080cc7e223800cec2830c023a080018d07a49883d008009251052e880da080541100349c800408076b700ddc48006c699f000180813d83003d20803208150650028cc801e312dc0000a473b74000c0381240006056fb8000c08231c5000150803e0d94bc009a,
  0x398d4000a008000b336e280801ac817ac00160800da3426060802a50478c003008006f780d564802608002cf00a1e08028046410002c1b0f98000a0800989019c14809e02ee88009606cc1c004209eee8000ab22d8c00020460a00048080060d24a210800c08a81f30000b8806c08118510000e0817a1ca1c400b8080051b0610ec81e8803e54022608010c10052e0804e080395b00648c82b409af1c02380301ec00082e051400466b8ad0000c41a618002c08121d5000a608006080903100085c80045e1934005404af3400660eb0c80066032994003e0801edd0197908024080704f002a08803450b1a0005a0ac35c000c08034d300069c800e8709e8002a08023530907cc804e0802af1001088800c08021c10f66d0802a0801ba700a24c801e9c406000461913ac00bc0332fc0120182854040c,
  0x8004ff00446c8066080285100f188801e0802cad015cec8030080015d080016f063975001608000ad05e3b0c0242a59b8000208005d50076e48102058c00003c0801159072358801608014331a064c8050059bfc0006071d10002a0800af10085348018080749b00362c801002144400140801aab0023b480d2080d6850001408022443574002c08006ad018064805e0806d3f0055f88188080006716bd2880607cdbe8032408faae700001080060800a1f0039bc803408078d900d524806208031ff0196b880586bebd800cc0369900024d7cad8001e08025730127a4802c0815db1002c8c804e08018c7204b08801c080010d011ca0802a08e87bd00003c800807b10c004c04b4bc001e0848f59000198802c08010af31697080180800709055660801c0800f5b0e170880d40d9c0003c629b9dc01366bb1b802640684c00246080009709138c80020801471001a30801c0801931000d0880440449300018,
  0x80005302c33880580809073002148800c58ae20001e0802ce908f1cc80060800853003e88801408049690032b0823e0bbaf400080802ba507321c8046087c00d00007880f83b624805640807321008ce0805408003f5007e388096082fb9700019c8006842a400036081d7a10000c480580801021072f9c802c0c4a0c002e08003f102d0f080620802b1300098c802a0804f0901b3288034735ab000846a4958001e0fc6e4001e406e90001808007ed0500408006a5117c00500800b51043c3c8060080d1870014b4803a0826a230002a080062f208c0012080722f0032d080bc0f1ce8002808001070c4ab88018031b4800ba08a1ec00260804045007108802434f510001c0800061032358802608008e1da3e648148081b1c9000c3c8708080289f055554803808016e10022e480360f2bf0003608017a51253bc800a0805dfd017a308014080753b001058803a0ed2c4004403a72c0054,
  0x9a23000123776640080080010d0261748084b4f644001e08023ef001378802e0826b2b0002648006060fc003c0026940056a08a131b00003c8036086dd81000180803216b0dc001e126260001008000b3080022315d741003e0802983001b34802e08001c1a347a8803208145f900286c8034531024000c34fca40056080121f1a92e88022055e0c004e080061f02a0a880480384180078b92fc800080804aed0003e8800c080264b001150804e0805a9d00cd3c80340800bcb00b4e4804409257c001602287800740800617008d708066080489701624c801c08007f708a5948018c4d6c402180e347401ce08005f3014ff0852211a5b40006080975d002620805808003a903bcd0805066e530005a4e1d2c002e080188501f380804e080015b038d3c803008000890800199084ef5005a0800035080026512291140720ddb5c00120c02b8000c0829da3000090801a053b4c002a,
  0x8875cf000120802c0800f0b00189880780806e450012288004080bafd00045080304b5af00090187890045208096d3007364846008001b1020b5c80e608325630000a0802808001af01d970800e080062307d524801e9e3ca80018306028002e08009f503903c8014063d7c00120812bad0015a0806408001916055c8801408043690003d080e208067850089dc80060dd8200024243df800fc0305a00044080406100ec188034080490d006ab0802a0803fd302a4bc8090080035900ae0c80b0083f2ad00004c85580802a8b01f4d4824ca5751c00180807bb3004a5c802201dd6000200802831000aa0803632b474001817d3bc00724fb4a00028080008901ad30801a080b26d000bbc804008003f50070a4808415d314000808001df04238c800ac4797000320ea404004c081924003608000950580f8802a0461dc001a08000650800293057581000468f208003202da7c0082,
  0x1d020c0022081057f00112880b6454084001203db9800ca080023927900c80681a904402d60802a8305d1d883040801e89013770815c0800425018ee88066cfbb4400202afe6c003c08004491344ec8036db53d800040861e350000c0801e57fd5c001a30fdf00090081213f0010d0801c4e8fb800200800eed0d1b1880b2080335f00102c803c07a2ec0020080127900119c800a11ac480080080771d006f688064080004326a84080188a91b000080802f4b0740808042057af400220800985916fc8818e92460400ae08065b901ad4082e00800a63008e8085a808049df0009d0802415e15800280569b8002608024f50012f480160d4ca000120801b2301a034800c080033b04110c800808001192b4a048042036d70000c0803f3d0060b8801808009c7008df8802e08979c003008561f100011480240803991003d14804e08008cb265c3880783337c8000c,
  0x284c88000c080006d0800445030661003e64e3c4000c08053e901ff84801801ee4400061b2f3000542db048002e080058f00540c8042080021d3b995880180802485073ea8808c08009f700824080600800a816f6d008046035034002022f604004c0815f29000d4480a408082b10007cc80060800fa105e3e8804c20667000060800e2711a684801808004250065ac80d2080074b88e3f0810408287fb0002d8804608000d3b34c6c80ec06679c00a0080010f0199ec837e095208022208003d70099fc8080159b9c0018096b61d00001c800c028d3c001c08039ef000864801a08059db001b508070081d4d1000c30802c0805f65003428802804a8c800aa0800d6902026c803a0818de7002220801a020e4c00240806be100805480064efa480004080221b00baf0801a12c7940168093533d000014801c08004c100815480fe0800de5006128804608023270010448066082e77b0000c0801a08468e900008c8018,
  0x1a9610004e0d5b4c003c03096c008a0800d8700cac880840800101b03c408008080004708001250383f1002808000610a746080543d4f5800060807255001bfc801e0800cb54099b0801a0f63a4003a047268005a24d764001208001cf029e50808a08001e700aa4c800e0803b0301ef4081fc08002a50371b883360800ae703d0d480b6205eb0003a0813cc90002648026080581500b630801e0818f6d00094c803a08003131f53008020033040001604b7d40026080ba410023c880a87563e8007806ac280040bdf79800200230f8000a080af4f00408c800e0800db70395d880a008029bf03fdf8809c04aca000ae05277c01880995fc0004080296902a714800e02bcd0002e08024d90010d480360801693015cd8800e0801381322b74805a08005cf011348806a08003350495cc8084862914000e08001cf08002e70099810022080413f00080481a6080073706a630844e0807a93000e1c816e,
  0x877800032080010d06b86480305ba24c0004060f84006056baac002a08041210023a08018cf615000680800e951ab52081cc0802e9700d998802c167590012408000591a1f4881dc0800827011350802808397490001e0801e08001b1080042d0233ad4386b742b8008208000670800089040be501b0080cdf700048c801e0800829b156b8803008077b9000288801a0802fdd00dec4800c8125f400160800d850143a08002746af400540800da30406c4819012f9b40042ba15900036036b1c000c0800373005f6480142c13d40036080275f0108c8801870bb680040149058015e05f22401f205cc38000a08027ef002ea4800881b39c00a2c7cb8002c4080a079000b38821c081a863000c408004080017bc6ae48801e103fd400140810b830003a4803a0814395000d208068dbe99000280804fa900b9408006080016100ab54805c446e940006ce64100040,
  0x802e1904caac808a08740e90000308080084c165000050801e0803d3701313c80900801ff3003a9c801208002e71b8cf0808808002d71ac7c08066443f04005408021b300377480060800259021fc08032c363ec002808edd5700003c820609298001b4080003d03a488c0ec085deb900014081a408016d9010a68803a08065c500cf0c823c0800511bba24c80640803e57009f24801801a5bc000e18f8d80082080058f00579c801407c43c000c0800d850093bc809a0800761002b80802c0804d8d001da88024087e56f0000e0805a082fac0004080535d009f0c800601a418006c2700c0008a20126400fe08018d10017f0804020c2b0003808b54001680242300018207f400084ae1ca8014e080082107a8bc85ba08038c9004268805408778c90000808010080094d09ff608054021eb800300802a6b0336d8801208004630a8d2c80120800943ae32d0800601e75c00080802a6d051ab4803a,
  0x80050b002c708030080011555023080122df6b4000205232800b801f4e8000617e22400c809a2111000014801c0800065080154801e08e4f5b000018800e1a887400a80800eb10015f4803a081656b00031880500a22a9300000880100808735000378807eb5abbc0596236a4000280f8610001e080038f00693c801208095ad003150807208002ef00e004805c1b1574000a081f3b1000ae0805402d6a8003808087a900686880640800eb72e5600815e08003d10954c4802208027c503c900803808001370e0870805408000df0e2a9880061298bc004e2461400006083247100007c800a08259f1000060803e1b829400301caefc00e2080575f02f280808a080135712a61480920817f4b001b88821c78cf7003220691a40002080085f016bf880348604600024310e4800320803b7b00e1dc803a0800071ccfb40806e081e3350008a4800c3ec0ec00d2096c8dd0000288022,
  0xffe6c00100800445031704802a0801e17006258800808006110024b88012378274008234aa00039e08004b14214748004081cafb0000cc807431f4bc000a080032900e04080300801c45025ce0806e16b62c003a0eb7d000680c4640000a080045d90b8ec80a4ca1a94004808129fb0011bc80160800f4f0feb3880260800eb701471c81680809715003d7c810c021fb401a008565f70001b4802494e10c00308b06e400161a50e00072080b2490097d4801a080006108000a70f2739004009bd780032034acc004c08024b5014c1c818003f60c01d408000352cce5c81040800f59001e2c80fc0800773af5f7480940825eb50001bc80027c0d78001ed46ef40040028284001e08000e302358080020800be11049ec80280800161026304802c080359900086c81bc080321d001904823e13eba00080080329f00a0a0805a0625fc003a080a05b0001c8803217c9e40022,
  0x4a964001808004eb01d3dc80420800f0d3d8a5080540dace8004a080023b007f3c806408095e900582c801a1aea38000408003df01809080120800b1b295be4800c0a2036f00000c80262d5ed8000ca362d00010080032b088a7080201139b0007868a92000340804c2100ec2880a8033b58028836c8e8004a0b812400fa05a21001fa08058df0055348004084a0db00018c802a08003b300b1008036058b3c00200801bd701804c8030080425301fc3c82508b15140002081188d002e108034bca61800140800be913f54080ae71379401780db12c0056b701d8000c09bdb0009c1d27a8004608478390000848072080ed3d000b2880380801ea100168881600800035080008b1bcc1902a20ae27400600802cef051d24806608001e751e54880520800641013b84804e053e98001e0805a6700039c806c0806d4f00b52c813818dd4c01344419d40018,
  0x83128f00072080b6080b5ab00058c80180bcfa400a60e72e8002c053360003a08000b501ed2c802008158b10031cc80306fde64006c080079d0043e4803c0850aad00017c80720722f8004c023a0000a21170e400ba0801b91002b6881380282a803180801c4f15b5c8810e0807e0500941480d446f73c004eb9f4280006080636d021f8c805e080010700fd8080080237d0003008018d70058308040080b983008190800808025cf016a80802808000b3a79e5080800810337000a30806008017b30045d0800a0800239296fc48008054d4c00580803f8b002bd48002c13a78012a08004bd00a6a4806e2d674800581574880254135a3000303ef33000161b080400140800599014224804c519b7c000e0393b8005e080f043006a448042080348100847880622b7abc0372064240021c54a5f80040043338003e0708640004,
  0x84f6430000f08020082d92f000430803c7ae078008a01fff4001e09e40800340327c0000208496bd000434806008000e501afa4800a08003fb009ee880ae081db210000e480080f60740024049154000c080017b0db614801208068ff009d188052080004f0407f480fe0800551024ad8821c0800ec30291e082b208fd27900001c812ca24a0c020e0800097a81998801e080150b0186b4801261e22800180800ae50501d8800808001370d6ad8800a0317f40018b7317400129c6b4000200818df7000200803007cae0003c070b680094080002f08000df0ec40100b6049c7c002e0815e47003168800c08cbe00018c911100072180000b347fac802c08078fb003db4803409fe8f300000c803c080a81d000f2480c20801aff01109080de08029a702425c80580807381009a2c822a08000b532f15080ee0809ef9008dcc822a096190b000020819601e03c005409927c000823518c002e,
  0x8010690207ec801c08002c508003a9005cad000c080059300774c80080809113000404800c02b3f4003c08027e3001acc805267a028001a2fa8a4027008083dd0086e48348085507f00004481ec0823c9500031c82761f31c00028084d6f3000090806c080250700b328807e03966c000e0800427013400800a39e30400300826f8f0000b4802c080c93d0013e480100802485100cd4800e080398301458880040803e2900189080200cb4d0001c080062b002e98800608004b12d8574801208001d33d4238806c0801159046d70800807e460002a08008c3004574808e08061f100039080080505a0001c08464e9000408809c08051c1005b50804a083419f00004c8004032ed40030089772900003c805c022c4c03ca08001f3080028301e5e904b687270c00720805b1f001ed8809c0344a0000c100001d08e1e880360800a13af79ac80060801565003cf0806808003d10064c08010080006d026520802c4b1328001808006470060c88034,
  0x80038b9432308036081caff000234807208016af003d80805a8d7734005a0818f37001e48807e080a27d007c4485f60800a810fc1108148080085f0091e080080801bbf0daa70801c08041bf000c48802c080010101a000806a0800053065b2c8002102f98002803c168005a08089b3000a148008098aac005208000e5080076d00f8710054080a6930012d8801a080009dbdcb6c80400807079001344806005f064006e0c816800a80807e9d003ec8802e34428c00bc09f094000608093b50073e8803c18acf0016c01c0c80030080019106ec58876a0801693017b04803403ce4c00203b0b9c003c3b98fc001608020b1021c48808604c94c0024080bfcf0003748004597c6c0002100005957b5e8800408195010001b0800e10a26c0046037c3800c01daee8001208028030501b480a401a444002a080048b1d81d880280811cf90016c8804e08000e50273cc802608008f9022510805a,
  0x2fc1c030608000290e0850801403b5a80012150f04000a021ed00030080121f05d3f0800e70af5c003a16b660000e08012bf00311c807e08002f9006158803c02b930007008011810010508024681b88002a4520040008080c06d00020c8054085d3d700002c805808000431ad6b480021addd8002416f2e00016110a6c001e08003139ffdf8805c08000b3481f40806401a9880140086adbd0001a8804e6a65bc058207a91802fa5962c4005202a3c0000e0800b93558334804c08037010010d4802c0e9d5c00640c5d6c00020810a83001e28804008000c708001cf04bfd90014019e40001c0805387026f58801208003f503ad048096c3b1a800180803eff007ba8801408010af01ac60800a08005172bea8c8044d96834006a080013d2c7d508054080130d00b898803c716910004e025224000c08012d1137b748044066ea40022,
  0x82bc9700009c80386eefdc003caa5e2c000408004fd40ee0480140800251129c34803c09f6340052465c180042ae0f9c003c0de684003c2fdb7c0036022ab8002c0801cb5023d4080400805053000cc0806679ab7400180f903c002c0800679129d94827c080ad5d00022c8124080039790d0bc801808001251b9b7c805a0287e800060800269080042d01566d00020810da70041d8801e081143500018481ccbf2b8402b8037f5c00020aa9b00048080501b00b6e08012a5cd3c007c098eb67000024803608011e70050b880060819d29000204800e08109d500047080422fa7b40064080927d0002c4800e8246f8007008cd8a1000078819422a440001c080022d04dd48803205b72c003c080013700f5fc803008003590136b4844ecc90f00032111a7c0010080031d00c78c8074080131900d6e480a6080adf3000348801e0374c400a408521630000ec807c,
  0x80075100339c802a031c98002c080023913ced080220808f23007a048024080a74d006f248072174de0006c0f2aa800181049b8000e081e3d70014d4801e08002a102e280801837eb30006c03a688009a08021f500068480e4080138b000e6480b001d02c02e60801f4b0028508048080036d0156c0805008017b9017c20803a080125f001b6c80720248e800c2081f7450004f4823e7f5a3801c2080946d00bf64802003667c000a4d331000140abd43100000880120803a5102e1ec8012032c80000c58de4800640802bf300066080244a41980020080095900a2088094cc86d0000208000bf034abc814208000a70800175053f59015021a00801880800943021908803a080244d0396cc808608029d5004a0880d81c09280018115588005808008234d26c880aa02ae2c000c0861f15000224831e0801c4b03f200801808045ad00f850816ebdfa240106080e6210002e8801e,
  0x8003df026228805808006490857b880ec292f6000ea04100c00360800cbb019120801e0801a11018f8c80480802cff001114801c08000d35ea9c4801e0801039005ca080306174c00054080014b00e9b880b005d4a800541db930009a080c22f0001d4801e1d41e000ba083124700033c809224c4a8011a08102170049c4804c03b82c005c94b43401bc080247901d4048028080010103fd14804408a9c400a060dd04000c083951d00024c801e03102001140810123000e88807208006a10ba114803008b2e61000084802477bb24006011d9fc002c080024b94e1cc800a181a40001e97ad0c000c080004709ae84801e080016f0717f080440800fd91298f883602f3b4801b66ee57401c20800397313be8800c0812fe5000160805809de90001808030c7011a00800e9c5924001e080ce8f0053a880640a97a00002029fa400460e8170002a,
  0x81db2500009c82ae0806f1f0065a88046081900900081c804a2d19a8002e08101bf0002f4811406a3ec003c080092b005a3c80680804e85000f7c80240801af306787c80fc080009508000b56ce6ed00d0080392f001194800e4d7ca0001e088d4d900001c80b2c5d600001408133d90006e8808803b778002a08b4a1300003c808657239804c81839e80156374eac00525ac8e8002a19434c0012092850000cc808f8003008004432a84a880140807b350001d0802a08079d9007414808808003370e6d848008043f04006a080c96b005dd88018080036d009a08800208013eb012fac806403816c001405ccec00a808034c9001304802a0842d8b0000a08148210510003c7c1688001a08000496895248058080006b08b82480980814afb0003bc80fa0800265039ff0803041d630000c080904f008d4881b801f4d800be16e1ec00440825a650003048058100e3c02c6,
  0x80062b05385c8032080a89700026880485c49c8003a0f32f40036081f907000af88020c3fbf80006100001123f8fc804e080889300511080040806d7b0003d88014081548b00022080a82cc3b0006c08183970007b8816c694020003209af8400940ef39400141308940040358d64004211cf88000205c2f4002e080020901ad48801a080001f82f9e4805408007b5003e3c800c131294006408001671231bc806c08024dd0057b4802414f1b4008a02c9280020129c58016208031ed088d44803c043264000a08003fb0040c8814401f980009c080160f038508826408038d7008e808158080041b03eed0800a080565f0006e4800e0356e000720805fbd028b94813e08001a581e0c08030117fa000640803cbf008f288024882ab0002c04be9800281f165802cc080228707fd30801c080017b9a8bb8801e34ba44009202e258000a,
  0x800ec369168083c008003df030c00811c0802abb00ab8880940271e002be08047cb009564801a030f70001e3cd3540016080002508002690728e9004438ea0000540805e39002308804e4062ac0034d738140062080250100a51081060801ebb1571648032080307d0039a08036531bcc002808406510000cc801a0247300010040dd000960801b25000dd480020800fe9163a2080c408001bb08001e7049c9900381784380012301b5c004c080079f124d04801408017e104c40c84bc211b6400e42f8f4c0004080022333b49c8062199df800dc080038f12f840803c080006b03eaa88014a3ba60002a080028700653c8006083bf17000040804608037d50370d48054080317f0498b4801a08005152d1c788022080122903776480b60a15a800040801b3101fda080b6080b6e30006f480221d9df001da080062315e0c4802a080092f00ade880de0800e3b0feb7484ee0800d871d41908004080065b0050e8801e,
  0x8026dd001844805a08041f9001be0805e080101f01ab148326084f4b7000188800408001390161d0800c08002d702c058801808008052ba268801a08003130800869005205002225d2b00020080576d0158b08028080059f8514c08098080300102ee1080e20800c0b0035f482d6080629f010b60804a019934003663d22000160800bc30075fc801e08002090c74b8807e08001eb4e2424809e081165d0001008024080143b004ca880e404b65000280812323002ca0800608020b90008f4803860639400040970975000024805c080024103c3d4800c08028ed000fac812a08cb4a90000788264080bdb300147080080802441000aa0801e1c55fc00300200fc000c06ac34003608002ef62690081545646a8001a080120d005104804808021c10419bc801e022e5800300800d4f0014788066029ffc01200801feb0020e4807608022a3005700800c021048002a08001a30b12ac8002083285b000110803abbc0a40008255ecc0046,
  0x8002ef365d6c801e0809d15003b88800808002591094f8800a0800829070254813808005a70800779002b5d009e06384802f808068d1004878814008003370800841004599000a5e64940054039c6c0098080078b6ff764803a08000e9108558801e080017f01f8fc80060800029080002f06600100ae19e38400620800d8507ada0806408004b102e2488030080f77300037880920802ff500a364806a08040f704e840800c0804cf100ce8881981119a80008080174100b16880420437b4004e0405c800d88db978000a080036d0fee8c805a01d37000140804d9500885880542dd9000010783c6000180800a671cc3b080b4080006d05d648803c1956f0006c0804a57013e4880fe081fcd300145c84b058cb3400640854bb10000548092082d2e100005080161ec9e4000c08001af00ecdc803ca4d654009005cff4002001f14400120ad8d0000408008ad0e8668800608008a50737dc804803de3c00bc,
  0x4e3e0013e0806fcd00046c83040800dbd00549c8050084c28f0002bc8022081183d0001c880120f7524003008011c3000f3c804e3f2e080006b1144c00260803c5b0014c0803a01d04c037408237d1000124807c7f6404001e086c1c70000908078080c655001bc0801412d08800345f82f00002028b8c000c1946e4004608c33130000188008115e28000c021d6000460801fe10007a4802c0807e29015b2c80baa627e8006422ee40038008087c70035c0803a08542f500005480c24da93800a60800fb50388d4806644c73000bc9f2b78006a0801d7b007284804a0802813079bb080420d963c02f4080006b08751480966611d800166c6dd40048088c17900006c8038080a28900ab0480280800dab00111c800c080144d00114c80a80eac54000ea94018000a0801091003f3c808c081755d000164807604c02000d2277434006c,
  0x800cf1016fa480ae080c4a500036080d8080015d080024103c6f100380242c0002a08006111b9b3c800c080ced7004ff48004064704004208069e500bef8801e0800fa1006624804a025d98003c0800257080038f007601013c032178002c01981001b00808bbb005410803a080009502cb2c80f208011ef001d3880160da664003208001f302aba8803c1e56b0001c080016702aeb8808c0805cc30042e080280800c0b05aa5080680800b3f001a008132033c5c038e080215b007080800c0800b934c23a880260800409080050b003afd003a08006111e7638805408003a91611008006081a9a70018e48050260bac008208005652c391080660800edb007a94809e08007db01160881800801a3500350881aa1da76c002405bc640022125418000c37d9d0002a080060d033f8480420806e750016988024080eb39000150801a01b5440028080092300201c805461055400620902c00016083fe410000e4809608007cd0097988164,
  0x8086a700945c80180aacb2700000c807805582401b8143a7c002835a204003c0809bc50002f4808a159dc80132cb2b84018808000a302cf9c80761f6038001808007ed122f588002080156b003f1c801c08895f10000fc801ab7843801800800cb93a9258821c08003d72f83a08010080025fc2160080b4080060d007a88819a07de6c00a2250120003008e7c0000a07a4e40090032d240056080247d01402080b4308a98003435d090003208004a300dcb480400885a47000054803001b20400120295680066069a2c003e08025430036e0806008026d5001720802208000df03d53c80ba081d7ad0009d882c008014d50d0ec88006080003b08000b396e72d005a0940179000028805444e000000a01e2f4001208255a1000468801a07b734002805109c006808228c0034080078d05cb748012811cc8002408001e7609ae081260801327005bec83cc,
  0x809b59008390801e0800ae7001964800a0835ec90001e08012080a56d007f148006080149f35433080360255b400b6080017508001af03b129030c0800751651f80824603acf4003a08004a9006180806c0fb5c8003208000f108001070179ed01867916080024080260f000ad0825ea05334005e08004fd0032e880080800ab50109b8803c1feb5000160800133080074f011de5004208000ef1881c080183720900018bc0fa0000c08018f508c5c8803e0d987c000a08007eb06a7888006086bd400b4081708700051c80ba08005271e7d70801e0800fd118921c802408032f90021fc809e02a230004c01c66800308095c800142eca3004f81f7a80016e0806b2d0015f4803a04c470007e0f3a2c0014086e26d0000f48076100001d27612080260805a5b01a7d480d208dc70000c08dd78002a0579bc00405a78fc00320861e850000e080700800089296d0080120a39ec000c,
  0x25d8dc00060854d80072088a28100001c801e0848223000178801e01c414001e0805b2501bc4080880802e9701c83081be0800ae50a5ab4804608005290037c880020806c9b005b3c810e02912800940804a5d007620806805a2f00012080013d15ba2c808e544cb001440b91a80050080042500d618806608011fb00e86c80220824143000198828e08000e90dd09480b608ad4a7000050804853398000100728a0004a0806cfd000a84808409773c0040081dcad0009b4802004eebc015408005d5024d7482a208004070285988018080476f00120880400349380026080038fa9e0ac805208006d35ce45880840800e270080d0804251fdec0008080034701d74c822c080107900138c8342080023b01a10080185021100014080507700c08880a2666b0c0006ab61e80018080a60d0009f880100802eeb0a3278800c9e76f00050080085f01e6b0800c022a080006110864001e,
  0x80312100ae0c806e080014b1111008022080095909f39c80420275b800860806d9301690c809008003b907021c800a080006708001250348a9002a08005fb01524c8036054ca8009c0800071095a008038d673b0000a6079bc0014080f7ff000f64801e0801393006bf8807203dab4004e08007bb0abad8806408001cf15d1d0817c08080030005d8801c83b26000141f2ef80096029f2c00284b684c05a2080e7910027f8801c080013301158080025732d400820800eb703ba488002080ab5b0002d48006080107900e128801e443a7c000c08032d1000494808a08005f3b3d80080c60acd2c0028081d311000084803c080391d02217c8050080108500389c80400804b0700e5a4806603eac0010878ecd0007201c284000208000b30352a880400800293069768800203823400be080a729000168825826518801268b82dc015c080061f00f8c481c80c594c004a0803ad50182508006,
  0xa46c0400540a646e900000c80de080181d0009d8803002062800900800b5d015ee8802405f5e0003e03866c0084080215f004634800c600cec001e0800647005a68801c5614b000440800277007738805e0f072c017a29a8e802400802681070db880323248a4014e42175803267f432c02500818c35000294802a1fdb98004203a64400328c2750000c080276b0078c8801808001c137e4a8800408207a9000420800207b46c0018080178d00281c801808a09b10000a4801e08000e908001372063810070080033500c4e0800e0852f400060264f8001c6d64400132080e16d000aec801a081397b0012e8801606021c00120bc0e8000e0802f09022954808a0806c670082888064080011b014d60823c107c68020808024190011b8803001be28003c080518f001b00805c085b44d000058805402c9e0002214007c001e40d22000a2,
  0xcfeb080020102a18003008001993a72a8800c080006ba6a620801608001670eb07480540802c0f0043d4802a080003508000fb32aca900780802b4b0062e880cc080004f08000c723da5100e08c2450000402f1a800d40b0f00000a4b807c00ba0809e8f001c9881347b5cb00052046884013a0811221001528801c080014b0c54c0801e57c87c024e01a278005808024d907924880300805b0f002838808c0294400084022498007008346a3000198800809c74800a2085875d00004480289aec540326080ae1300213880780805c7700aaa8804008000830800445071e3900020826e3d00016c80460800a75087798806c0803a4b00051080240801ab100cfd8803e22c25c001608022e10043e0805a0800e350060b4800605f220001808000431488f080301df01000180a632000bc09cc5bb000008801208040a90009ec8192273f20019c08f9c01000048802c080d427005390805210e21c0090,
  0x8268ff000dcc801e08058f10025d8804251acb400060228280010080c3830053e880260801b05021374800608016ed0717e082d008db00014408894190000388424080401b023a90802408d91bf000018805a04971c0080088290f00004c80640800e2100357c80125e51c800480800347005e68803c0804357002340813e08001cd08082c80660804b25014dd880260800761003ebc803608008ad07f54080401ee640000e0801a4d0012bc802a08030fd0078b080b8027de000ea15873c000854c89c00940801c99011a0c801a0805cd7000260802e269cc400620800aab01bc8080ae080c70d003f44802e08005570922f880720808bd5005b74803e08003c750d9c8801008006b9044d188036080123701e08481d4080394d000414829a08000bf048900801a4be12c007e2e06d00066080163302f3bc80060803fcd0035a8807e0312ac00e20800097051d3880260809da9000344801e0804bbf000a70842a080028d080063d0065650042,
  0x8000470739d4804e083cbcf0000788080080115f002048834008000c5160e18808403036000020801f91000fc4801208174ef000ae8803cc685c0003a08004d550fe748008915ea40034080d7d10030fc803205cd5000ca73b114002615a6d0000a0800971510c848066448410002a080010708ce14801a0800347004718801c0b073000500804f8700463080660afc94002a080014b073db0802e0c978c005408000c502cf1c8102080075104fb788020180fc8002e062634006011a72c003c388314001a900e20005ab706c40502062f58029a0801421003d8c80480b877c005a080363703507080121e894c00380e944c00309c99d400160800f6701a73080080a3640001c098f5800260827c7900040c80ac06a824001ed42f3800780803aa5022a888018083d3af000048801808000a32f8bd880ec030280004e,
  0x800269080043f005f6100481833d0001005a870015c100006d0ba048823022ffa8046208016d9004ccc803008044bd0019c480c0310204001c021504003c083afbd00018c802a0800a9f031830805a08052eb026d54801e44bb0001740811f8d0004f8806608000e9018d748032080099b0020c880182988b800280bd64800060c5a3c0008c564dc0030080085101221480a0083e76b0000b48026080f44b0017e080fc08ae33d00002881a2218f94003c080038b12d32c81081158e400f2b4ecc80114033e50048025699000340e4d98000801fa9800461f0c740006121980000e078a0c000c08010a504d2ac806c91712c004655e4680030337368002c0807735000770802e08171bb0024cc808a08001330183c0807e080189d008eec806c062ed4000614472000360abdbc0026080c551007288803a125a6c0018,
  0x80136d03dc5c80360800bb9002610808a352f5c001a0930680138406a7800363128d4007c0805c4700153c802408003f5003c54800808092d50018f480100d04c4000e080040900bb40804c080d0ab00181880680aab75300000881ba08033410013148012555cc000062b57740018a67364000608009e3108a08812e493e640052080044f123a38807a0c959c00a6080018507ac88805c16e980008e0803661036144803008011a7000d8c8008b18924001208010c109aa50802a036b3c023e08000c7027300822403ccb8006a080004fa5be2c805a08015cd007b9082d2080002b080004918390501180801ad513e96c8044080c96b008fa4800413c70400080800067074b6c801e08024d7000c8080a8080d5650042b0805447aad8006481e040002008001250117808018038930008e080d60f000384804841685c000615955800420800f4f0e30c4804a09cf800090,
  0x80016708001d301a161003c0802ec3000cd88092080144d0a8cdc80340acac3500000c803e01f2a0001c022098002a5eae7400120800ffd1c49d0804e5803a4024208001af034870811e6a437c00060802c570b1918800e080326f00a24c8036086870d0000408022080139f0f19ec804808072250004148006080221b0cb520800e081230d000944803a0800d2d1e77d0800c08001eb0800287015139005647415400120800ae5b18888802a4cc28c00040bdd2c000805fa44008e451260008a08012bf0a362c803e08003010066b0805808133cd0037e080bc02c8a8002a6d404400be0800dfd4b790880a808022210ff43880e60381bc01ce4898e003b80800af300f7b0801208135e5000bdc800608001990ba78080140af688001008008e9013d88804208001eb1b10d480b4228fe4028428c9b40022607e000014da8048000608042230012dc807204e2680070125c280096,
  0xb30fc00120802203009fb0801e0800565007634801c32414400b60ff7d0003c08005b31d4a48802a07d35400840c3135d000004801e1259e0001808096ef00c410803488f6f8000e08c8f4000608013910029e0800c0a1a9d3000008801e08182890002ec803c2b56440042058a90006408000430800125083b39002c0a0d4df000010804e0ade9400ae0802f8300c56880b8022db8002c0290f00096080dee3004a5c80d00802d6500434480120805323022f80800c080003d080020b22c15900620800133080095900c1cd0018080010d00f4f481c808099950003f482520801ab9041d408028080074500f750813808003d16cbb80809e08001af07e85c813e08008dd0bb828807c0814741001050800e162e2400040802fdb074a3c8066080909500c36080181eca500140277ff000520801cc903906c808a081ebed0000d880782e15c8000e08006d908476c804204d1f800b8c72198000808001b701f3888004,
  0x8008db02a7e0807406bd08007e037d54001c080302900ae54804408016ed011fe480b408000fb018074805236d89000206178f00082080093500404480240800a6101ac34805a080002b165b7080120800dff00273c802c0807c37001a3c80123796f0001e0875e8d0000dc8070080202d0e1cb4823a0800049080009d51e34102b808020c50165f081c80800dcd0d1f4080080807d8f000dd0803008001610162b0801808005152b9360805e233f4c002008003ad03370c80ae08012bf34004880460800595005d3c81b603fb7000f60800e3500354c805c080189d0021ac801e08011813c8a70801e0806ff70101bc800c08107a5000364800c0800a1f001fdc801e080035f006e088012080a1050003148028081b5e70005f4800833bcec005a080013d042590802a088cb7b000044802a08032cb00783880186ed748003c080dccf0002c08010080058f00576080d202e4ac000e080281b0057e0801608002ef13403482a01466dc00080802eb7066a948138,
  0x3773080010078fa8007208ef893000024803808006f7192b248142147a8001863d3434004e080201b015d08803c083b017000060801e080042718168c800e33b7e800840800e5d009700804e0817ee10000d480880802b3300aa4c80741dc5ac00760801cb7022980807a078194027c0802e5700206c828c08006cd03bc4c80620894fc30000c88078312bf80118149268009808006d313722880ac69027000ba06c354001208001fd0d003880ae19dd9c0024080008b0800449020c65004213f4d0002620fbf400600800a670491fc8006033c380054156f10000c08a077500002880300807d4d00857880461044cc00d810e3540530080346d0012ec800a0801cf91a2758809e080154300d4bc800a080f7cf000168802a083bca50002c4806608097c3000dc88056d8313c00de23093000580800a3d01086080140800cc718f5388034080830b014250803c0821bd50004f8803c,
  0x80b92f0019b0810403e3d800460815bfb0007148026080f18d000110801c622fc8023c67fd00034608eb21f00003c825256613000565053ac004075192c00420295e00002c765d4004c0e0d0c0006021498001208005f31a3bbc805608004cd01ecc8800406852000ce02262400540804ec100a52c8012080061f01cd18800402aab0005a08055ed00420c800811458c00667f3a200058b3aa5000800804f1900947080de27d31c01e6080006b045f58802e094420f00000c806ebf885001a208030ef01302c804208002090a58588024082f531000060801a0802f450056cc839a20afd8003e08035b7000afc80764f8a5000060800b51003ec4805a081133b0039908032086c08500011c800c62cdac00d608005db3c31f880440809401000220802a08016cf00443c8010080029301f824803080dd44001a0801ab11a2a6880040801327001650802c,
  0x815cf10000a8801408181670003d0807c0800eed00ffd880cc08004c108c16080080803bb900a0f08018080254b01cbe0800a03066c00080800f07017b548024080321500595c8046037d280038080092f0128d8804c08003cb0358e0808cd8f658003014ea6800900afd421000008801c080025945ebb0802002e9d00222108f14000a09d6c80048081182700025880180800cf1066e88801e202bcc003262571800c408000710294f0817408ade8b000018804e080c14900038480e608005cf00cbc083f6080298300598480880239c400180801a690037d4801e09a9de9000018801e109224009e0240200012080003d2c2f048004043b54000808027370019c4801001c914002c08001a51c1c24805808029e90131dc80b6080218500a990806c515e28004008035410096a880f002dee800300801f97005aa88008052148007006e238003208097870036d4808a0700300040,
  0x80017f08001b1015871002401d3e8000ecfc2fc0010023394001811cf04001408722d700002c80480851f25000154800c01c25c00340262a4001a080735b0191908540080077900ab70801c08011d1000e58801e2ca054003033b904001208003df03cf48803811d2680006081b331000bcc82be368c000006c7b2d40082080001f0b72d08050081a11d000490804808003d10067c0808e3014f40012080065b02f580801808006b90195908018855d200074421c78001003de78000c0812a370015008006716e8c0096080a44d00a3f8806e0805683000fa4802e5a2730008a0c16d400122955180020080060d485fd883fa05bf2c003608005f3124038805a2faf54003208078ad0004a0800a0800a7bab4ee48030080353b0015e4802408001eb2ffab480ae055d2800ba3d73c400b6080d5c70004d88096180b3c005e08051970081c080b4,
  0x8004b10174f0801a08009f58edee4805a080229d0071a8801808127d300078880160802e1f001c448030087e49d0000848056080040901fee08172190a1c009c0845c4006e02eb9800f0080555100620883784f2b4800d2083de61000254831803ddcc00121f7e600028d536f0006602fff4002677d15800100800f5b0ade6880181546c8003008002dd019938801817d288002c08152c9000d40804008000e9a7ed408030080268f03ab60800e08028db002efc80c408020c301244480da08003d700468880ac080024108004ff0134710018080e94b000600805aa961c402546e549c003a4e7ad002ee0f852c001808963d300006c8024096e181000024804ab95018002e167784003802f6e4001e080993b0074c0804e15ff64015008008c300509c815a080357b0032d08038c9086000763bf154000c080349102987480c808006a101e0dc81c62858400018,
  0xce16b8004c08005f30cf180802c08008e1007a48809c08031450087b080046f613800064861bc0066cc42f0000861f10000403a4b80008a089857500003c802c03f34c01308d464400e008021c7007c94824aa1262001320b7f54006c06ea6c003008016db003b4c800808048790216d4802e6827b800240800151794eb0800808065a5013000801e029ecc0048696eb4001204c4b000221db9d4003208076b7004dd8800c080150b000c7080d008047a501e39080eca3dbb8000a27c99c00c03da964003ecc4418013c01989002ee080018d08001a300c87d001a080008b18634080061b1a8400a28c25500030080ada500bdb080c00821ca1000770804808629f500008080e422d7c80058601ff802e808064010022f880120e94cc0042971cd000200800397008390803606c6940030213fc4000a,
  0x112d04001e281ee0000e095f54008423ca94001664731000da01c6c4013608008a51c3950800e0801d8910eb2481303aa2a401460801613123e1880180811cf50037888022080059f39a35c80e408000890a6eb4816a08002bd019a6882080807dcb001a58814008017b302868881de2b4f94000c080f42b001c7480300801345002cc4800e0810f33000ef880060303f4005e0802501008a30808c6037a800820803a4b00a9d4801820ffc4000c9f00240030c9cfb4000208a4ee100002880303b48d800343e5620002644141c001e69d418008408003a9080055d00523101e008065f30059b0851c08036230136a88042080060712293c8010080317f01a0f48048080503f00165c804e0686280002539e9400340800e35001cbc809c0802fcf0a0e248036081ce01000b8880300559c8006c0800067052080802a0337ec00600818103001b54818824eadc00a2,
  0x800af385fa4080420a9b9c0002082578f0000c8801607d004004e080013308001a30168f100660801ce1000d2c80a22287e0002408009430218b8804e036c6c004810278c006608201e9000ba08138081075d00039080ce080343703d0cc8340c9abb4008010012b5009cf480ca08002c53e3b80807445da18005a080574d00566c800c080095f0f74a480221118e80014080d73f000d608012078284001c082145500012c801808029f306d9a480302464bc000208f9473000010800a08be4e1000024808a08fec800060801f8510cd94800c091622700003c800e08045af001b3880940344a00080419ba000300800ae700ad8080789b7a70023e08001d386c36481a6884728054008007790e5bb880520800139af7d3c800c04af3400240803805001a1c801492600c000c02d94c001e0801f0f00098880040d4340001e08054610007a4804e0802ba500c9a8802407fe600042,
  0x8002e301b79883620804d2700119c803c080121d01051c8018068a34001e100007fb418808094080011516d20881d60525bc008a231868002408025cf0015d0803044c290011432dad800f40358200008084339d000050801c096c480066080004f080005903f715006c17124c0068080064700b44c80101753bc00b630eff8002801d8f800020804fa501fc6c800c020464007636bac000300804b070376e0801e08231a300030c804e3f7728003c0801c09001710805c080c66500458886a204480c01ce02dde800480252b8000a081951700129c801e028e48003e0e68b40022a79418009008000df01c2a8801e78f48c002a0801ec5000a3880140800dd500958080103805e0001e08058bd00bcac8050019fdc00160800a1faf42f8803251b77c00c4c372fc00920dc5b80168186f98000413af700018,
  0x6a908c00021e29a80028190e48001a41c87c005e0801db30b575880922aec3c001e08006a30117c8800cb4a1e00070045f0000620802b6f00053c801208040bd002d98800408005ad185f70808ad4f1fc00680802f05000fd4824c0800ce507481c835a7e9e60021622ed2400a80800bcb045d04800a0f03300020081d5910001f08004080153d2b18c8806601c1c4001811ac3c002408003290800425015055003c100000dd2560480620808bd90026f880e25d34d400da08195000280845f310000c0801208009d900201c80483b15f4000608000298e0e008054022f980012081495f00155480180818c49000324803c2e743c0050083517700004c807e080b3450091f0801c08004cd00a008800208040250047cc809abd7f80003608fb44003e080a993000b6880361fd17c00d63aba8000d2080017f08001a3019c1500d80801bf7006ccc80ae0804717000b708054,
  0x80103901bd8080240800115095028803c081b6850000c080c20806c77000b5c810e3bb2a0004608039950421ec803603f94800300851799000078804e01a574003e080038f139f708004080a46900d93880380803dcf0397d8806409e430003c0804f7b038a18803008de58000e01b344007e0800f59000e80800419bbe80344046030038e080045d08007cd005185002a07c3800008a15b10002a0800b7b014a14803408008db00f45c802408014710029948020082ee2500008c80540832b7f00040c802e0800833534468805a03ab240086080f47f0032d8801c0800a6f00ff30801e08002a51a20448024615d5c0020087d3bf000064801603f24000620800b8d44afd480361d2b7000104c88d0013a09edd401ae0800043100006b0577210432262e3c026c0800f0701000c8054080505301276c800a0804751016de8804e0800313011814802c08085ff00095c8030080d3750088ac801001cc5c000c,
  0x369dc0006083305f00005880460807591003aa48068080ae2b003d1c801e8263700010080006503c750807e0859149000054802c1988440024bd17540022082982d0008108074080640300ac88809a08012b9001aac804201ce90003629ab0400b6080115f1f8f8880280800b1b0380b8800e085ae110000ec80760800355533a6080aa081177d000cd4808a08d12b7000028822005ffb800260830ed10000ac81500801517294b0c8394080028d110ff4807e16db6800fcb68d1000421dbecc000c08052c3008c648002087d10004208021e50609f4805e080020b0a5b7080b6080864d00c344800457c62400cc02e8e4003e0d99a8001801ea18004607ee04000e0802267001b10808a08009050036c480ca1800a800140800d01027ca08348040b10004e05896c010e0807361005438817a10000473205f480ba1b4070001008000710a8cf080a408016750015f88004,
  0x8477f8001022a298007408000172aafd08040086ca69000030804a0803daf0019848004081037f00027c803c081a2f3000c848012080050336904880120800071080050907299d00b4081d58700018c819a712378009008017c9000b48801c08000f108003a1011581005008021a1001ae0801643feb400140800a974aa224806606a84002a68e60f4000a30daa000f07e0a8000f808009ad0c599080d6080044900c3e4819a154bd0008a0869fdd000044803a0800101d57a288008080038f38eaf8807c713520001208000e301674c803c080d82f00099c80180823dfd00039c8072080356500051080241a93b800b00800517036a8882aa0801d410327848006080105100a5a8800e55e83c00241117fc006004940c0004099b8b100000c80f60800089028d1081b8080024102ff20815c02ba08001c08013ff002df082a0082dafd000150800601bf0c0018336714001e080197904951880240804c0702feb0800e,
  0x80052f009fd4801608009c701858880a808039dd000a08803c3ecdc000380803be1002050806a080047f097cd4800e08001e73caca0800601bbd4003c150fa4001202817800a208e46250000148028080184d002a6c807206a5c00090080010705586080d40928a6b00002883a608008c30ef2ec82ba6931b80006509b4c00f0080f257000a0480362ace600042080010104c724804801c2640064036b6400081b56bc0004080425b01b09c801e287f10002608134ff00373c802a2f2a90002e05e38c002ab17ce0000e08013af01f8448054b9fda400a008058c005c094d5fb00001480b4081692d000154801e3f5c00000c080804b0012388060036f28001808012b9001318804c080ca37006c60800208000b533e35c80ca0803cb5003af881ac16d0f0007c08021b500235885060807b4f00c4548004aa8a9400560808735000fc8801691effc001a,
  0xca74c00014095858000c0809b2700290081189b37300038168160000a3781bc00420800167017d78806c0613b0001e08046f900c294802a0805e690002a08030081755d00180080121a5a04000ed76d4000d2080024108003a10071ed006408022e50f342c817a0800295007fe0811608023d50027c4803c8f8b44003408041cb021cfc835035596c01720a70d0001404b4d8002a03cfd4000a0800a49006fc0801405cf3800160810d21002b2c803608003a900678080781c8210001402939800100801367000be8800e025e74001608036bb01b300803c336648007208002a10155348078ab79ec00320820e2b000310802e03ac8c005408014a103aaf4806808059f300703481ba25168801d00802cad009bd8810208243d70001fc81e0cc637401d813efe4001a08010bb009c408016082a7490002ac804402678c0016353b200056,
  0x8006074ed460800c0801a6b1496c880e4da60800088080072790f1b08030085ed89000270801243137c002a08083210096d8800808005d1013f888078088458300002880b40801ecb023d70805e5a5e1400060800f535c3d4881020803cdf016e6c80189e5f74001a882d00004c226608002601f3f4004603c9f001560801e4900093c811c1062bc018a080305b00475880b6cd6a0c00d6bc0b8002ae080860900704c804e041a980094080040f339d20805c08001cf16b0f88046080e80f000144804e0801b9d061f8080a808006df02b830804224288c00081f6dfc003a08001f726f0e88020049fd800462faa8c006e1a6680003a080d65500783c804a176828006c1970e0026a08001af31abdc81800804807000874809001f42c00460800f0d09fa20804a01dee400243c496c0052080049363a1a0808008023ad00e5a0834e0801b83000a1c80e2,
  0x80110b03d268802e6b961c00c0028d0400f608001c1024c00800202380c001e08001f70800223014b41008408004492e6528802404ff7000780800dcd097d80802a0800fe921a37c808e0800b1502871080422f40b400560c84a0007e080928d0118dc8046080052f1d93b8805a04fbb4003004c884000254cf400054080199902b6788006140d340216080ca5b0004a081ea35a63c018e09d1b0002a0b4ebc001e080151701fe2080e2080009730c12c80180805c510209ac800608000c108001154d99a10008030af00010080c99d000bd0801831cf800048080009d141bd0803008152ff001dd08122080099b0b48ec8214080c541000b7c801e08024bb03a548801e08030a3001fa48062c6159800060805bc90004cc80be08016330092a0805a04d0640030080026ba805f4800808e8b95000014809608016eb0543d080168b88040030080028d3ff78c805a99057001b22f393c0306,
  0x8004d500acbc810402b46c0084192d4c0276081aaf700130083ea04f33c00109df47c0030084838b00027c80600d36d4002c0803dc1005af480ac084e0d300003c80120801915006d98802c080006705a1c0801008815a500012080061152fc009034dae4000c08000fb0800241065ff500320cff0800406a7aa8009275a6340012080dbeb000110800608071950020548088086058900003c8086316868004002923800020803d0300067c80ea08013810097308024221b18002208028310008c4801e080089b012558800603735c000808008293aa83482ca106a68000a0800bc337403480124b0f00006606180c000c080086924885c80180803e3303e6c4801a0800d010072288004080035b34b3308018222480002a0a05240024080013d14ff64824e02ebf8027a086706300006c8254044f5c000a08102790016f880120804bb300341480420800b1b5b4e508014,
  0x8296bd0001c880062800003080004f61083d40181b3894000edaf650005208000bf080050302bc15003208004fd032398820208000a702cf94804a4cf0700006080e8a9000184802208019b5004e00808c4ee6180034080001d106f80803c423d08002a080045d0068648074080018d080035b03ca85000608266890003408006650a7c00540805261001d4480f620a76000d008014b7023880807a01f70c01080bbdae100000480760800d13002a90807836552000021002dc0406080215b0fe0d0805a0808e150013bc801a188918003a0ac6e9d00000c8014141f440072079e98005a02314401720801e010007b0813880e4a00044371008000a9eb6ec0014b5acbc001608e3acd000030800e0800bf51f13bc802408007f71460ec80062e414000dc080020b009b2880301e022800380800dc714b91880280327180032088a0290000a48096222188001e05b3340010,
  0x309b1402800ef19c0042100001f0748b08014c210c8002a0802113046cf4800a99e34000240804fbb0030188098080184310218880480800c5f4b1df8801c05e38000265f0eac0010141e1c001e565cf80008080a351000ce8802808a84a9000018803c4ed8000060043ec000c00802027002940800208cdff300007480640d167c0042080364f0302108050092b100022080467b00507c8030b9c6ac001408000ef166ad48070080061f0dec848084a4ff7c003208008296d7498806a09b064005c0784f400de080c39d001210802e051504009605b6f801b655953c01be080013d27070084ea080b8d5000e6480fc081b0d7001e54804e02ebd8000840d288001e08004c187ac9480220be51800620800a31004784800c08002d7004e94801e019d90004008001eb2462d0803e080074f03b90c806c84d6940034083abcd00030c8036,
  0x51d084004808216ef00049c803002caac000409de6c00240d8ce40024080394d00252c8044088f94005808009fdacf22482600875ffb0001ac803c080034772d334807008024fb0033cc8026363b500054085408f0000588028080098f019608803008039fb0019c8800209956c001008017e10009548050063b5400cc0800e75002854800a08003350b9358801a3dfe7400a6055f6800720bea7c01560800fa1084288825a080da5f000a24807059e34400120800cbb3c45c081520362a4020210000119f7ea8820408001fd00a230809e080127313fd8c802a080001d080007f315b0100280800065029e508020080963b0003b0804e0801faf04081c8018089704005e080316702df18801e5216dc00060800043053460805a10e054004a08004c101e478805e0800ac127609c80ce08013d9000d00805a0e0744001607422000320801ab1000e2481020356c8040212f98c00f0,
  0x80cedd000cfc80de027e70000e0800ab585990c800a08f149f000060802c0837397000428800c080006755b9508004080075500625880421f52ac007210000472d2340801a2050e4007608011471510e080cc080015b0800359041689033e08009ef02705c800c734464003c0a45f40018021e2c000c08965c0016075f480050080c365000d1882be0c8bc2900000480ea0d5ec801ce080708700143c8048048784001008016d9001cec80780802f0900528c800c08002dd005d0c8014080c9d900337c8004072f3c0024080008308001071e47f500020373a8001c15cb10005c091cb8004cad1e4000240fe298003808000c705a898802208006550070a4810a08bff5f00005082702ff470000a0409bc003c93e4cc00060dc9380036083c7e500005480ea2b3ea80038aee3d803de0e2d44023e080006b080040705a9f100320802a5500d36c8004d75ca40038,
  0x1e254006008029bf000c1c8016589a280006080032902d36c8098082264300008c80180810bbb00023c80060b0270000a080777100387c804808008ef00b0dc8026080ba7f001400808201d04c00a46f544c006c0831a570004fc80ee284100011008020e3031ca0801602e434001208ef50002002b2d00060389b90001c0b29c8001a0845ea10000a48042080549d000820804e092b840088775b6c01c808054c501cee481d6877d780072084f00d0001dc803a16b060009c0770b800185b1fb8000602a18c00743c1ebc00040800b93004dc4803802a3d403a60808c890122408086202c34004e0824acd0000c880a2476914002408182e1000a9c803651a5a0004c0800b15023478802408015050018c0800e08007510130e4806624dd0801cc08020b1022740803c08022630c889880080809247003628806a080f6dd00036c82ac,
  0x8002b310b0148108080cea500037481c2083d229000070804c0800e590a9908806ed1471c003a2960e800600375a800e03bcb1801020800d3f00242c812c080d40500579480c6a473e000463632ac000608020650b50f88006080863f0041648054080074fb7c69c803ca4c5bc0018949fd40060145d9400300802c6900156c809e03e3f000a008001a308c730802a08003cb0800481004cd500320a7258004606ab9c00ba274ba801ee2dee3c000a0804ce7002fe8808009bf78005407eec0001008000bf1bb520804406b3d800d226630c00dc03ef7c0060080026b03bf3480240693fc00480c17040008024554000a0800443aa9880802061564000640801c8d0015788488080279b001e688006915afc00165dd95000440819f6d00191880280a7688008c080e8af000340802a0800d6900add480ac0fc4ec0020,
  0x1087b4001e0800b2d44d3c88030080146b027bc8808a080619d022cdc818ab85cc000b00810133000b2080660802e3900b19483d889c2c400a60801d1b015108800832514800a682875c0018044844001e080224f01c0b0801e0813a03000b1c801413f594026407105c00847acee400700ada24001a080085938c9a8805e0bd624004e07491000120371f4002c0917dc3000034802208000f1488430803e2e85740028081e21b0005dc800c08027ef00063c811410a6f4002c0802d1d09193c803a0800a8100fca8802c080560f00a7c0809c081886b001568831044452800920801115005a148018080011508003d10151fd00221f6dd0001a080023b058874805826f364003008071d100e13c81e0080018508001c10250bd001413e6c40142cda2200020081563d0001a0801c080c3950001988014720580001e080157f0489ac801c03e094005027734c0234,
  0x8043570020e880446153e0000601df540010080139f00f7ec81806c377403360800d0f1308a88002082b55500005c80160800295288df8803c08000350860a080e0080546b0009a081242d45d8000c0818d6d0004808050080b33f0036a080167ba53c001a0805c2f01dd8080781e98300096080875b00303480040805c6f028e6c80b00823bf700008c80a034f0bc00260801b31003cb0802a0800955001fcc8066080da5d001a308052080953900a764806e5ac47000a8052280001646cbb400300803347000bac803c080a59d0020f4805c080041b263bdc80d8300c14069402cd54004a83ee5801a408002831eabd08028080187f011f40800c08027af00598880180813b8f000a088054098eb000200801b6b00307080160ba4bc002608000ef1f7548807c06c06000365030c400720aa250001a080ac6100142c80160800259169d108048024060000c08004b10df8a88062,
  0x19f58400a8080c42d0027b480a80800c610b636480480f5904003865086c01743eea54046827049c018608013810011c88024082fa41000580805a20c0e4008208005fb005fe8804a237164000a316260003603a7c4003e0802fc30005f88004beafd0000c0800ef9571ae880300800133161e988018080276d0ad20880140ffd60008206447c00085fe0c4002208011ef0049c882601f7518000c875ed0007c0f58c800865fddb402fa03b8b8026808040b7000708800802f42800047cae50004e08016e5026a0c80540800fd1005b74818608002330108008056084aa4d00006480227c3fb0000608003fb04d7248002754100001c0808d23001ab8801808019c7043b7880bc080050b0eb7e0808406dcd8001016573800980808c39001c1880120339640352080043f24540080bc0800abd007898800608116db00263c800a,
  0x800fd337b0ac8016144060000e083e21900016c805e121458000660c11400720800551080071f00460902cc08003f104774082ac0800dd500fe188046ac3ca40006080067924e070801e1672d40032096bbcb00001080540acd08001606c624001408000fb02d35c80a008000bf0267b4802008011050031e480120809f23000410800407f9c8000608033830752c4802c0804e4f003cc4806a03b970004a08000a303c64480540c4437f00000480520296d0004445d028001008000d36669d88006077484006c2d3e64010a557e70016806070004f0080063d0bb92081280800a8bd3fdf0805e371d0c00060816b1f002988801208010f30020dc8008048724000a081282d001a40803008000ad1622a0802a08001d3185c7c803208013190019288034080f80500024080263e0fbc00409bb8e400380821e4500008c80660804d2700053880781097c8004e02a92c0040,
  0x1caa0002c0945880118080010d031368808471a2100014080ac9d000788801e08069e5002384800a081557d001e18801a080399502c54c804608000e904ada88054aced50003008003c7007a7080600f70b002f00813915001810838408006a30a14c8800c0b0ad0000a1b25440014103c34003408103910010bc8080080003d07571c8034500f1c003c32d36c001220ac480030080143b0225d8804803547801280b3488007807560800160800b7bb6d474805c080071f0b97dc8010bd1b3c00200817a1f0008d480540be34c000a337a28003008088f3001008806c080029308b38080a40810d0f000718821602ffec00360836eb70007a0811a0801d2100315482023a075800a217e47c00a808014330220d4802408007db0090e482ea080024b080035502fc3900161811c4004e08758dd0000f080a40806cb3000658800608003a9038f2c80787d72240030,
  0x80685900dbd880e6ba6c7401300801979051b64805008127250005e480220806f6501e558807a08a304000c043994000c120c5c0088080f067004434802a0802e9308c1f080c80803e81000ec083c035c840000a08011fb0071dc802608006f102e72080ca08030370087e48008080011b0bc00c801e08012b50e8a80804003b4000030045d20001e08046d302f5a48096271d58003c0800359004440819a2b673c010c08ec7401f20693f00042c4b0840038080229d000d84800a0801499035598800e0802ab906d49c804c0365c4003208000670241d08028080077963dda0805008011274ed180812603c49400e4504f0403d008310c300078c802008015f7051e14801e080319100a190800a0800119080013319fa65000e080275301b46080400800151118c20805002e0000028080da77001e90824e1e6724006608046250006b8800a0822ce700012c8032080019103cd70800a4cc3a4004e,
  0x81bf370000b880880e3c28004408043ed0042d080a008003d10050d08006409be40038080735b01a56480040af134003e1d3f30001c01daa80036798e0401d408dcec500003c8374080017f00b254815008e3640064081ee2300083480720811695001a70800e0801d41003b3c801608000956695b8804e080174100108c805a08009a983bdb880e0080141b05b7d880b2080011b0148d480440806fd7006b5c8028a20ffc0002080e7df003cc8805208001b100b28c8008080467b0008d4801608026d50065888050425a2800120800b0307f684801e0801eef007e6880cc080015b00c6a0805a08002331b4e3480220805ea5001398800e080048104114480ac03884402cc080010f080017b02cd9501200b735e9000004807c08021f109eba48138590a84003015a71c000808059890003d4805e08001af0427f8804e08018f500635480503ce5fc00520611b8007e080244d007a9480bc2026e400460800de7000fd880c0,
  0x7c0e6803189b8d78003c080033b01acb0801c080186701a868803003b8f800501a6008001641ee6c00fca5e43c007e08004c10037c88026a9936c0040080120d006204806c080599900189c8018b5a1fc00780804dcf03f57c804e028db800620324ec00d2082d2e7000050846872284000f601db04003a080035f0284a080780800d01006330805c08005d50070d8804c08006d30367e08014080058f037a7880e8081984100100880d40800971641300803a2810340080988b2c000a75cb28007208006174fe45c8006072c1800540800515049c208042080af8b000744803c57c9fc004a08064db010b10803c08088ed001a7880360b29540010080052701038c80ae0804285000750819a0800f9500118c817408010034da29c828e2008b800ea080684b0164fc813c10dcac004e0201f0004408001fd1025988016081b655000084808c032d8c007e,
  0x804c8d02628881181c7f88000c080235902f5808012756c54001e01f6e0000202876c0036080950500187080a804b5e000dc0b887800b608007b51fe724800406b844000c0fc2c4004805156400140801a9300b5648094083ba4f0000b48036a02810004e080a41d001434807a0802a25025340804c080018508004810245b90014080260500488080480659b0006a239ba40084080023300c3b482f0066b14004e075f0800180801f67001958805803c978017c08003b3012bc080ee0804f19000c6c819a0800713390e90807208d764006a0800b15019b1881340800ddb0148f08048081100002202db4c00360806fe3000810802a2ea43c0068237554001c08002ef134d6c802008007ed00548c809a08038c5018480806010000439929408024080010f4c2e5880ae1b18b4000874c12c0106080015d00f90080b001d9200156172ccc010e,
  0x4eb8f0001008103c3000690803608014cb04aa6c80380800329011684803001a65c007c07f44c00a808003a1005fdc801208054df000e288014100004725d7e0807c081ec5f0004f88050724dc8000c08035510014b08010080098f00c5d0800e0803e2f000be4813208008a50e1d70801808145bd0000e08348081b27b000a108108081006f0022c080f008000fb096020832e0806be101cf44806ccbc5140072087b88004240e0fc00300802e85000684800c08010e700d3a4801208032e9000948800208001cd00ac9480160803c5b05473880d408025f7002090803a0800e2f06be14800808015050072c480160520e0009e639dcc002243eba000320800bb700a6b480060803ebd012430803c8ed8e801ba080ac570019ec805608025ab001cd880047e1f50000808001150a988080de08005094c9ffc818608019150a9af880160a7316d00000c800608001a500ac80803c08004a300f6188152081295b0012c480d608264370001c883f8,
  0xd6bd2c005c0806df70107bc804e343e700024180d4800840800cb50814c08036084de3d000034801e0801f0100171880040800419003f30800e51c65c002404541c002a3ee38800ea4909cc01900801a0503875480f80800bb900cc648046080006108002d70a77190024080042700876080a4053078012cab6c800210a30a200310039cc0002c0802d1d007e88802203057c009c0802e1900153c816408010a509d9e4804c3bde040032080f6cb0004888018094759b00003880a6080022d08004490233ad0012042348001e080227300aecc801e019bf000140ad6ca10000088054083940f000340809c08008050eceb88004080760f001980801eaf66d400840242dc00300801d0900609c8060080058f44cd54801a02ce280022517044000e12827801f2080055700698c802208003df73ec6082ea080062f00526c8502076668003008005d117a4f88012080002b0bdb7c801a,
  0x80417b0030f8802aaf03dc009619fd080082083956f00017480ae080051b00a7e8803808031c3001d0881d202b494000808038ff011ee4805e08015290017b8803c08000611102e080b60820e970001348006493d38007801ddf800820801e9500b7fc8018080534b00212480b409e5a8b00000c80b00800d5507984c80a0cdb2ac01ce0800b5103d3e0801208002d7b6c13c8062080055700a7d880b40800a8118bb10803603d36400160800b57002088804204a40c0002450430004c0800449c370c88068080064d1ae1f883fa08043af000924804808311930008dc803c080113900dc448060582f9c004a0802b99000cc8809408000172525108002080030102763480280bb02c0050db14a4000670b6d000960801633005cd4802a080006d5b49b08028080002b0afc8080080800067284450805e08652e1000054801a08002c51dde80803c08018b9110038804814d3b8004e0803899003d84804608002390205b08036,
  0x346d0004e080026b01a17c8042a47cb0009c080062b025e38802201b504005464cc2c0050080036d74942c80640841ce7000204800c0811d770002f4803008013f3041ea483020800edb00761880a808003d7005b1880180848080028208728006c08000a3019b00807808009ad61fa7080080800101017c00801e47154400580809b170029c4801e08ab1e10000188060080148d116fb88086080d2fd0013048072080092b0a5478801ed5823c002808009a300b6c48048080277f04db74807e03b01000aa01ec940046080064d005730802623e4ec006608001f31ea07880fa084342300003c802a424a10004e0803b4500344481c208789d90000f081100801d990286d0813c3f45780108080030508004c100775903500803dab00f5c880300800d3d3960f880420765dc00c4080085d03b04c800e08044f9036aa08058a1f3d000380800c0b0100c0802a7b4ef4000a080021d0242e88018084964f0000488008,
  0x806949013b44802a081e90d000080809c390968006c97ef10004c03a158000e0804b1f0098a4800c08c21c001608001910167e880140807079001390800c080037168ec58809a57d32c00c206bd80007693b994012008021e509ecac80200802f2902c45c810208006c52867f0802e065bd4003008064c70033fc80261c5ea8002a08004a901c10c802408070ab000ebc8006089957d00002080cc080254f08b7f88066080001d29327c808a080adf9008f7881f8048688034e275bc4004c0800fb5008604800608066cd0057a880441a779000040809a9d0006a8805a896eec000801f4b40022080011b00ebe0809c190758019a4b0d0c011808000c7bd37ec80866e3b5800121f4774001c080078d002904801e0801f91076b608018080dc6f0019b0801e08005cb94949480360793f8009c0808eaf000bd0811c080072700d8888006082894b000614822c080096b001e3c81b2,
  0x31fc800840802cdb032b80801e21ffcc00da0ef810003408009890a5d688026080017f08003470148b500600801cb700dc4c807008046450047048258080015d01a784827008031db01a9f480560d25000064514cf8000e08001330a6924801e1617e0009c5c4f68003a08153e50025a4832c090fec000c080c7190016b4804c080741b018144800208007f7130f88808a4c682c002e7e607800800801ebb0036c8803a0fb2d4002c080156b0a2974803608007bb00628080101e7020000e0808d9b000a34800c1c5a34001608000bf327f00802a0793d40006027060000e10414400308081fc00580945fc01ee100007f3c2db8807c0802077002820818c080e6ab0003d8861e09719400a296f4c8001208004810133bc804e080c2530003a8800202bbec0022adeb000080066a00000c0801d9500198880062702a4001c080563f006b7c8068,
  0x80177b16ad08802a08013f3018e2c8030a37d74003008ab8db000064803c0805c87001a54800c08009070a43ec800c0947d4001e15a0600036d7ed7400de0421a804ce0801fd3010cac804e08422d10000408024080f925002db88012447f2c00840800737196e04801e06e33000100835bdb000690801408016090020088022063b34006e08b2f80076039114007806de9c000246f888002e0827c2b0004748162080b4430007988024064e600018080028700e8b0802c3ffc5800400800821008c888024098a90002a035a0c0030024744014608006fd005cb083300804297001c70801c0802519010b188006080d82b002f34803c0800e354a6ff480da14228000f60806f8500022480280803b89034e6c80180800a850d98fc8032c01e7000c40800c950ec5f8819ac92e3c025c151cd4000c8567c4000808037030017448012080215b0622f08034,
  0x802821000ce0800a0800185080025f02811d0006020700001408004490058588060237e18000a080f30b005ba4807208000d339a32080c8080aa570003d082c4080031d011ba880241054400016080011b00ede480120809caf001fb0801808004ebb7bac0800c024fa800126c231c00780c52a400780c252c014a020730026c08002e3008de880e40800a93113b90809409d368017c044170001e0804e37004334809c08031c700202c8004c56ba400202359240082080036d0040b080440ddca800109f54a80042c3443400501e5b7c00960198980016058d1c00380802e3f01612c80821440a8002a2a4194008c080130700dd548064043b0c01f208001f7080022d00a56100d80800101018270803c09970cf000018810204d7cc00a87bc0b400cc0800685259e54802408024c501089c801e08003b9088518804a08051110004dc801e080671300a2388030,
  0x923d78007e080374f00fb4c802c080a5e900734c800a08071510115e0801a31bfbc0022c15828005a08005fb009e4c81d0080085903105486007ecde400060ce578001808002f9034d3880042b5030000c08014e300ee388006033c0c0018081480100054c803601d9d00038082dd8b0000e0802e06c08400784ee97c00900821ee1000e7c80500801223015a8480220d7bb0000208198bf00085c802a0b8688006a606204000c0801ea10931d4802a08006f14ace38807e1a0bec00060d29f001820b200c006408000711634c480a808000df0465cc801a3a102000120584ec00280800a819aa49c8014080043f02995c81140823b1b000164800a140da800ccb6cdf0006e0ad4a401e608027e3061ee8838a78e8c4000a08077e90013e08060080f7f10001e080020806fe3007fc480882dfc3c0048080015b08001fd00b9dd415e08062dd0093808030,
  0x7da0b4005403f9fc001a0803607016c8881c00800eef0023888020a301d8000408000b3137d90802408003d70043f8805c080bbb1003d1080602684b002be0cd294000418b4e4009c01a70c006803f544003008037ab007c648454080aa5d000564804808000119b3ed4801441d9ec0012828020000408206270005e8803608050a10163a4801e08011450314d08072148b3c00440e6794002a0fa7f0007608005bf2b436482960802da9006c28801008011fb001d288014019bd000162b4634001e0800083613848c06608008f50089ac801a553e98002a10345c001c04140c000c0800125080016f11529d008c08051a3001324801e07f2b0001608039a100d56c80023d7e4000b89a68900038c366e000461ecfcc00ae0801511252ac88018036dc800240801709001200815e080586d0024ec806643e928004608002c5bb0cec8012,
  0x19bea000180807bfd00acb08102080130d1c989c80801850240124080690d001254830008005db01514480ea080044f0888f080145a1ca800301a799800780887f8005a085c9290000d4819226eb8000d6080a1ab0067ec80565a2458000619b2d4003008beee9000094808802964c00d808712c006608000590800577028bf1003c08005113b29688030080009782a7a8800e787dfc00242cec64004eaf7888001008267c70000d88012081977500033c820006435401b60800277ca881880640801a93009d2081ac0801619018ad8806608006cd007eac804808005510041fc83c408095e9003bf480187b2bd4003808113dd00055c806608036cd0022d8800c0807e910005e0800c0805c7500bbe880106840480020080e61d0000f880701f4e0800ba3ed8340030135a44000e0800b11048fb8802408018d9008b70802208004e1003ec48020c6f1ac000a0800aa90b29688042,
  0x8060ad001158807a0309ec007e02955804d26c543c01140809bb700449481380801fe7000c6c8018a44b64003c04439400620828463000130800a0802c5900e4b48042384c18010eb6874c0096080dcf90016b0805c08128e1002288800c0816171000da0801681c4ec003801ed3400540b58640010080701f01cdf4800e08016d90a1a208006285cbc002a294800004c0801f850c19c8802a0801e890026ac808c080022300adfc83f00800b89002eac806608124b5000af080280803217000f008020080bb1f0089c0802a9fe48c003c54d99400be01e4f8005a04b41401020804b130084c0804408016a90b6d2882340800269019f3080581a322000060807ef100a95c802c5522140016024510000e0800821063a3480040407c40050a83f4c00a6083e8bd000180802c080048b07c70880fc177250003c1a9fa8001c080142f3ac3808030,
  0x800679024ea080361d634c00081ae4fc004c3b807400aa663718002a0830c830002bc801e03f598003438000036297808002094c45500001c8058088c8c000601aac00006080121d04748480a40c239a30000048084098e04000c32029c010c14fe74006c414e4c0014313dbc002e0800241006ca8803206ec8c008a080ecbf001520809c08001250a67c8869641a30402880801fa5037804804203c03800340809463001e0080300334e000020801bd1000fdc80347b576c0006080526d01c608802410f3e000241d2518002cc3f2c000241387880064333c900066081aa4d0000cc80065df5b80066080004704b12c80360800593153c60801806d770000e04df2c000608008e91043a880460d1cc40054080083f1e7be48048029934001a0800827002d5080540802d65002308806a08000a706a7348096,
  0x80006d039bd480726468800012bd3ff400a20d0be801000800239021d68864808176f5000768801408003b90bf620805271c85c014010a0540028094aac000808035990005e48006038e10003608100e1002c5c809608014d52d182880060ea094000408157450002c4801a03f310003c0506d8006a109884002a080148d004a7080da0bb2ec00281f8024006e082771900019080160800bcb008c9480d80892f290000e48054aa4b4c00080800c610012d4804608000610800305029e510014080463d0120e88016081d84b000f8481742a354c01200e627404c20354300044080020908003df00af59001029cbf80044241060004623bdf400420801bbf009bd0800c08049df001f6880268039bc00d808082bd000254803c237aac0042080015d369700800ccb04b8002408001b7024320800c04ad0800a00800ae50055c8805c0647f00058,
  0x399ce0009608de50b00001c810208237c5000190810602d24c002a0806fcd000330805408007c308dd98804a080901700941c80c4081138900015c8006088422f0000c080380c37d00052048f3c00483b745c0092282698039a08022e5000edc806c63b24400025b57b8000a0a3af400920800ad923c7d0806a08004a342f084811408003c701de5c80120e5d7000f6a430c400142217f40006100006d4efe30809006c710000a024b3400420801d9507c5d880620800edb0487cc82460205a8041201b1bc005c03823c004e08252af00031080fccd406800224e7f2c00500801cf3006434805e08010f3001f98801a03f2e400ca02d0f0000c08112eb002d48805a0807c0700077480127814a0004e79a334000e0802fdd033508805201ef8400602c8bfc001e064ed800260802a13000dc480040804aef000b648008,
  0xcdba2c035404cefc029408000c745276c803e0801fb50df8a0803a080095f248dcc8002081dd3d0012f880282fbff8000e06d6c400422162d8001201aa7400300815ffb002774800c100e04001c05337c0008021b84009c0800503003934805e0b68e0001e1c9aac000e5bd1b8002481508000ac080036d00f16880e0030bf8022c5a735000de084468700017482a6028b1800140809cf10028a0806c0d71f80066066ae40018080122915479c80044ff5fc00de080096b0024188020080bd61000b3881de0802239001cd4808608001010151c0800a0809f91008b5c800e0265100024083768000a038bec00360803ab7020b38804a1da0040046080008301d77880fc0759f000260808ebd0014bc8120080f60d00051480e4080030500658480c40803a1f05e74c807422351c000408018e5004f5c805407f4dc000e,
  0x8fab40002c08086170154e8801293b1ec006608002930800515008ca9003c100002b080009d13c2810006080039705dfdc801096aa3400140210bc00a80bdc4c00de220120001c3fcc4800029c86740036080083f857a38806008001c185f5388118172158008a08000a30c9e4c8038080138114d97c804835f9e400c00801c270b69748366080035b29648882a60803c35000424801e755620009ab68314008a0ed108005008007cf0034b880100800dff29c8c8800c08018ad00348080200810127000440802808006830079508042080015108006d3016a4d003e080b63300ae10809409f348000c080266f000a508012084046900005481da7cb3d80012b2f6ec000e0206f800240802c09001310803408008bf0074e88024080002f080014b670fe1004852d7300008080a8c700740080040655980012080a457005604805008001cf05e81c803c080358d007fe4803408024290047dc81100800b1500412c80c4,
  0x8075b9000a84801e179a68001e116b54005e05043000481138e0005a0451bc01580b8e5e900000482ee097f08d00002080aeb0b324001001b75c003c75bba400420ea7c800300d1688001208008713196ec804a213eb0005e03d08c0038080820700023c806a0800d87003ed080320ac97c00220b4b880026080d0c1000de4803a6db618002c0801c55005330805402129800400802e0d03949880140804b85026a40801e53701c010609f85a500001881c208022e1025af4850a0800089080027703d1a100120510240002034658003008803c900014880880b665800aa0b029400100808891000324802608250d9000ce8804c089ed2f000090807808000bf36cc0080500800a63109a20800a0800eb7002874802008002cf4e1894806408002870219e4800801ed04005a08229c900008080040803f0b007de880384ad1a80036080074f1d7f94802e,
  0x8021b3006e0080a008001af2ba340801e23751c0048081716100168c80da08003552df8c0805805ae70001a0b4ddc000a039ee800c668f3dc001209b988001e0a4cf40020082c69f00057480240801d4b0555a4800c06845c012608023270ee9f082b0beb0f000300829dcb0002d0801207d91c00961aaf600024a199b8001e05ada400240484a4000cc7bedc0302d2c3f8001e037c9c004c0801b41003d148024080eb09000d74801e107760002c673d7800a00802ff9008718818834eec8010c080095f00252080020804c0f01965480dc1c706400c6080172703dfc88006086326b00009c80240801b3b02ca24802a04d3d0000808041ef006c2080120800b1101b074802a08019ed00354880120e5e2c007c0c91d40008080f071000154805a05c1e800780803b03002fa882ee080e4010002bc8034029bec0038,
  0x800443004d60813208686c004608002518bfbf0806e0800065080354803c268fcc00160860499000090800208053b900119c801c080ed790069fc800c0800a7b02e3a4804e0805b2b004bc0801a2bf6dc0022080102b016d588096022b24009e21796000d61ffb0c016208000954abe308002080024b0541b4801808026f5000a94808a1276880082080020b04884c8014080010f0800137112f7d0226080cdbb000e708002080de4d003e9c801008000b50cab0c806c083408d000444808c0803109099db4803407b084004a08006df3a8da080640312a801700802e1f000868802a0800a614defc4806a0800f531932f0806208080bd007ad480040209c4008a08002c5080042d01e69101740802a6d00df38824e13f9f400e8080006508000d3032d25003208006533fd708807201b20c002a03ef80001e94fafc0034086170300005480aa080722f000368804e08012b538041481f2080091d0109b880360800da3001dcc80460801ec5002bb08008,
  0x801ddb19794087f808003730800425008d91000808069d30079c0806008079d5003b0080060804f2d000f8c805408001af065fec800a08008e1baf528805a0820ed9000b1c803208020c307e56080240d2c08001e080011908004a902ed75001c18f624001edbe41800503ec288004608003a9011a8480025c3bb800540902095000010804610161c001a08000c108002cf012bb100340800e5700a008804e0807415013e0c8044094654003625c958003c6fc760000a02e34400440816abd0006f481604b5e14021e3f7798004e2fd8ec0070081551500072c80380807bf101589c809a01e7c801d61d175402860800053147b7080ae080351700dbb4801a0217a0002a0848f5900004c8046080507701adc080b00802527001120800c080a6cd007c88802218134400240804bb3000f3c806608033cb000bd080380d90000084be1d38005a03ca64001ed454180034090c600200,
  0xc64ac400262f465800640800be90122a0800e9024ec0028080386f04f194805a0804d8d022800804208018070031ec800c080098f0646d480aa672610002a080002f080041b05240d001208015bb0af198801c080357b005fa0800e1d2b34003c0800a7f008ac480068f8f40003408008ef11f688800210673c001c08008e9112554803008002cf0074f480a41832a40090080044901689481780804d0500a0d48542080127102f9e0839a080078b65ac548008080085909563c802a0802c8700b8788010080005302c028804a371884000612035800160809b1d00b4b48008080217d0c2bf4804094cdc40024080187f000ccc80360801c7300a878801e06d494000208001a500bc7880100801acf03e328805a080220f038cac808c174f94001c0800da319982480140806a7b000944801008024d9000f54802608066cd0033a0803a083c9e500003c80f0080676f002454800e08004cd470a10802208004eb1905248072899e9800e4,
  0x800eed0038dc81d6080206901dc308064080715f000948800e08000c508000e907ae35003c0de11c012c02fb4c001c02853c0002063040001c08000d3177bb8805a080029501a52c80661cd6280026041fb4019008067c10141548188161e5400484f815400362883500006080d211001e5c801c1cbabc004e34daf0001821630000180402f00042042f3c032608035d500460083fa019bfc000208000c1a789d88022069e94000e0818e6f00032880be08005f300b3dc80060801cb70121e080062eb24c000e080134f3f5068802205b404009608000df1fae088020667d080048cff7e800d20800f1700386c803408004c745183c806c08001df00bb2c803eca9528001e9c7ae4002208001e70088f8801e0800dd500a59c802a080004fa35408802c0801a2d0034f080306217d0056a90e0740370058b54001808017a50021cc803c,
  0x2f90d000f613c92c00060810be5000258804405179000061fc394003c0800d131a116c809a080308506ebf8801401a170003c081b4a300009880c008062ff0025a8802208002dd12b94c81a40871de90000e4805608002c51e4600801808050e302dfb0807e02d6f4003a028b6003600800065080010d06bca100de08047a500b94c8132081437d0025808032080095902227c800c08001d30aae84800a0801b0500147080084579a00030080120d313d80802208008ad003ef4801e08024af002400804403630800480807e7d000908804c61185000381d4fe000360807e2b000df4802e106218000e06b2e40066080490d01bfd080180800029080013752780101324161440208b24bd4001207b258002c12019000160801aad000ccc802c08bbc400460800e7d003000804a158194006005d13c02141e2b5c00f8080055d0039a4805a741860006a0269340018,
  0x80d5b900874c80060bab30000a080008308000bf0bf61d000cca6bcc006e0800313005f3880940cada000260837bc00241c203400060800cf725d140800c24e878004608542e70000fc80020735f8001c80c8e000320803e1d00a00c8148054a7402302209ac001c57b70c002c0be6149000004800a0801d53003bb88020617798050a0814db300022c80f4080337900152480740800dd531da1480584be78400080802b6d073a14801c54675c00960284a000200812017000460800408000973ab7f88024080009d01923080080957800078080016701a9b0809a0800293007fa4801a0800b1502a84880360802ecd0116a480164541d0012c080132d007548805a208c2c00864366b8002e08049630008dc80180864397000204805c08025bd019dd480460802da9007c3880da10fb5c002413f63401ae0805e4500033080a40dda08019c0e8cb00120,
  0x88fa4002a0800bf51647f083c2080127100fd54807c08001af080022d084ded005003a0dc001e0802485001e98810e2bb1f40480167a4c00040800b4700242480140800c610013fc800401a82c000c01f3ec000c08009434045148048028eb4003608000c10800a49012d09002008cda9900002880120a90cc000a08007730101a080140807f5b005c48801e0802c81007834800c0800da300c54480120820a5b000ac0804208031f700a41480469bb23000360819b9700069c8032c50f600046080decd000a748024032c04004e080134f091a7080420800265063bc480180801025002f64801e0801b2f169980800c08fad63000018801e72ad04006e08000d323e61080780800d5500ec60800437e40800ea080d6ed00018c800808001eb146dc48136080f15500403881ce082012b000114803229e68800582edf88016a0801ab1035044839a080040f175dd08144080149f002088801e08001df6a7c4c801a0801bd70010e8801e,
  0x8bd9410000188650294f880022a1442c002a0803dcf0004b080540800ce5019f388008080122b03d61880be04a6040140083bc6900027480061a20d0000c0803b23000c08801c036780000208000950a661c8036080041b004bb080a0081603d00033080240805293005208801408006fb02d6e0800408005f300eb6880240806be100357080260802a2f003c44807c0822d090005c4805a080b5d5003258801e08003cb01d49c80260800581026e30805204d4b400260802065016760819e88be5c07de08000bf500358806608033eb00102c80140d1e34001e9fd418003018fbd80028080121d00eb08805031b868007008004cf0b0fb8800e08045ef00d094803a080103f01acb880500b05e8001e0216bc002a323438002e0801d35019adc802a9f52380042080015105bb0c800c08001a516dd848012080727100031880209f8648002208196e1001b54804406cf6400be0b961000c6,
  0x8024dd00cf30803e02c1ec00480811357000fc48040dbd50c00140800dc700347c802408a807900001c805402291c007045072c009050628c001405b0ac000409006c000e08016970315408012081244b000d34805e1be6a0000e13aaa4003608139eb0018288246083602300061c80240800ce315ccdc803c080060706c8cc805a0800f0d0034588004080102b3e6910803608034690012e480f20800a212d2a808492080422301573480046cce3400120801d5d01c1d080a2080031d033474805623dac00012019fc40016100002521e0d080360a240cb00000c802406c44400180bbfec000692c700000e080dd0f000454807c1abf5c0018080050b023bec80205398e4018a19be58001a025f0c001053fcdc003e081a579001138800c083a873000080806a467274001e1fbf30000e5c54fc004208000e908002bd015e5100d6080004908000f1044eed00ae,
  0x809a1b00a5308096079b3c001e080254f0022f8812076e7380068082951b0000b8800a0801fb500246c809208221b10000a080180ea190000408004bd8b11d8803618c1a4005c0800bb700f7fc809ccc2734001c080211301bbf4801458aefc005a68028800f00801d1b01175883547e13f000120801a2d0042448028080078b021c6c8042174e5800620365e401aa08150df0003a0807c0800115b3761880d20806109000e1c806c32cf9400960ddb80002a08076db0038ac801a0877f4b000068800c07b1600004968b08001a09e9bc001c0812a010015b4802a57bfe800320802ec300754480780825ab300015481120278a00018080015b08001cd00d9510078081882900018080560806c59018824839c08001a3075dac823e08065ad002a60815008006b900ee80802408015370050b8801a0270c4003c0832fc0004897c9c007e08007130117d8806608154d90000e480c6,
  0x802683007c2c804e0800ae701c9808086080031d015704801cb36a5400aa081bc55000698803c02c5900012080169f07d21c80543ca37c00180800ab5b4fb0c804c0807b9b00bd84808601ad70002e0800af3004a7c805024d544002208000610afb30803c087bb4b0000488068163fd80012303ff4023a08063ef000eb0839cc2964800280817edb002208802408056ad011ee0801e0d8b94003608007e1013428800e080c01900052c801e0800e21224360806a08001fd0080f48012080fc4f000c1880de081104100051c8074080299b0007e4804e0800a7f0342f88034080161b000b40801208003fb0c1dc48066dbfe700008269d4000a0687c0000a20cc09c005a082060b00016880180806faf013668801808064c700dc98804808005d10e125880320898fb9000064802208006fd060210810412d5c80006080007f04310c816c08045e3012e4c832a0801d9502a0f081c80800ab5002b20800e080332f0011b4803a,
  0x1c7700116093f94011a080260b005470801c12e148002608007f700ad8c800a080619d000c48804a0801039004474822803fa240118080049d01fe0c80a409001c002205a678001e080df8500129c80440801d23000c44800a0800a63002760804a24100c0060612ed4007c20115c004a080017501514081263c3334002408030ef007c5480ca080003d926e6880681e6c58008208004a9006b4c80b428d244002493696c044a380100002471dac8004e4032cc003801f88c0006080a12f00ba20809008023f9032a8080040dc608008c0b2c60000a080fe9f000a74824c0800dc7098f94814a3e0b20003e0802e3300050c80300813aed0004c4803c480ecc0016080486b0007e0802601c034001642784800502928f8003008450d10004d8802a061dd4000614a1580054ba3d60000c1701280076,
  0x682e6c003208035810007a0810208010c10b665c8094080038f00600c8086080589702e5c8810008039eb0006d8800c08001cd08003a100f8710080080f2ff000c5080342e5c480192080016f066ec48050144f7c002a0801ab1090e308030080737f004f7080f008004cf01bdd0841a08001990220cc806407d22c00080804bf1001bbc80580806bef0021cc801404e49c000419a3f40038080141b01b51481367b8088008406d740000c2ee558000808351190001b8803a1d2c2c002408038e3000da481fe087c337000060801a0800d8b00a12c8012b766f8001e08c22d50000a480244ab4a400040814425001164806e080668b024760806a08023a7004fa48096080e9d7000120805603d0f40046088172100007882060800b57079a6c800a01fde8005408002956bc760801a080026b080055100e805008e0800d3d15eaf080de33c8ac0048abfad400a808000ad03855c80920800e17001430802a080055d0091b48016,
  0x80188f03b0a880a80800251940f4880580807b7100c528805005dbc8001608068ff000294808408025cf002394807808019ed0a818c80560940880084804da00054080207d0d3ee880300cd8f80010289ea800140801d4109341080360801ee300082c825608046f900250881b80643e800340800059080028d1879e100ce22cf24017e08046c901867880aa028ec40246497338002a1ae13c000a0805e9f001b00802408038330009d880c0080ebfd000138816803d0980030082532b000078803608068b100075c802c080c4a500149c80245d243400045c48dc001422958c000c080035902ae5480527676d000660800cf7004d7c80c2082eaff0001c084fc1852c8010808004198e8828801e08017b30750b4804a1ef9980070bbf608001a08004a902c704805e127308000e0807057013c6c8006080413f022a9080120c4c4c002a3945f8001e061204001c,
  0x80085904bdc880500801aad00d568807c0800509b163308020020cb000b411dd4800820801cc9000d5c80120800a9f3e2fe080240801e89004f98801e0819fd50001ec80421606980032085174017e6a6068014622057c043c08492b500009c80c608003595b35d8804e6baf24006801d88400240806e33001624804c09058e90000248032080b6e10009f8803608000e908001c10174ad00dc0800647002e44800602d73800f80ec8580012026494001c08005d121a9d4803ea97e00004638cebc0134026e84004808011f50133e4800c25a2dc002a025bd0004e0808e250049dc801c081878d0000b4807a0ac056300000881782abb0800c02117b800187fc7280018019db8007a288fac01240848c403c208fa580024c2e250003a08020510f714c80420801d390278288068080078d0114c880ae080024b08003df00868d004c0391ec000e,
  0x8006dfab1cb0801242ccfc005001f15400600800139080015b01249d0346bdd7a0011a7878e40044080c97d000644807008007d300e00480e452f734009e080017b051e00803a0ab881700000c800c042dec00140813b8b0008d48078080015d080075100feed001c442d7c003e080037301e93880a06e24b8005c080467f00c610811e1352c4007a080a3af000280801e0801de103dc34800c080022301e29c805a0476780016027cb4007e033f9000b6d5e8cc000c054ae4006c0809ded00d2bc8168080387102ee7c83c03a78e40010082c093000324806e0802011177b388010029e98001e08686630000fc80360800f5307a46080c208000c508002f502732d006a09361110000188024825cc0002408001672403d880303b3928009c20f2200006080485902c04c8036080136913651880260804dc90037e4804201af4800040800373014c10801208001a501de5c806c08001c908001eb01f26d0006,
  0xac1594012606eb1000340803ed7005e9880120889ce9000084801a8ec370009ca6e188002e08004b1b8563c810240dbf800c86f35680004028d40016a6f7cfc004608006ad00c1e081a408011a7000e588024b7db30000e08024a10016c4802e08074a7016a588062091d6c00728af7d00034080015b080016701ab39006208003f17e1c1c803c080110503ef2c809c05e87402a45911ec02420801ff3000ab880480385a8005e23af0c001a01ea48006408007570afd408036086d6790000e4803e080038b006c98802a09bcec002a022090005e0800e210010d480560804855006b688012074dbc000c08006110995a480540800eed09e974805e04f0c801a6022bf4003008451210001b4804e868c6000340800f6b006a38800620163c0002119e7800180404c8003a01e06c0060080006509ae54801403d0e40016,
  0x46ea8001e2c9064000808bcf4008e7165500038076c400084019ac8007c08005fb00534080d2088450f00009c80121df14800f6080003dd1b38c809808000df0356248318080003b05701480060802519009fe0802e0a86c5500000c801a080658d003f70802808000b30b3c40814a08012b30264e4803c39f33c001409572c001608013ff00eca080f20806e77000f348210082c03f000afc805a49a618000a08013eb2c04e4800208027b300fe3080100801a9300d110807208016eb00dc5c80cc083a99100009c8020024dc4007c08000250b8c14803602613000480801f0d004ec0805a07a79c000c080ebab00075c800803ffd4003c31eb740028080014b04c644806c1a1a8c00180800fa10b1714800c08007cf5707d4805a260a78003208086cf00025c8022084aa610000608038080259d005110810201f3fc003a03f8b8021e08035e7000d04804c60bff401f4,
  0x830c47000848854004d7e8000409c990000c0660a8003608024cb08355c80ae080078b0100b0800c0aeee80044080553d000bf0804c08007c300286881ac0879dc500004080a00800035081180808a5f1c0c00124e5088001419b9200048048df0003c48aaa80030082856d0000e881303c01c800d8080026901225880060801a89035d9c812808009ad004d4480341817dc0042080151703fea080140802309037358802206dfa4005607a07801440800bb7037ac0801010cfe0000c8249e8005a502f440036549438000e0530bc02160800e9b1f646082a628f064000408001a30099cc80180d21ec0006084911100021080540800bb902bff8825408001cf05c740819807999000d80800101079f60803c0d6648002a08047c300224c808208008e905ded08072122b7400120800943054f4880240800481010bc0802a080201100ede4802a,
  0x8301090000f083740813c990016e882e00820617000078800e080098f0073c4800604b280003a0c8cac000e10001510b88b0804c0522a8003c02e9e000180435f0001ada7d54000a4dc74800140808771004cc0803c080bcff000868812c1f2d7000460bd68400ba08001b1009930801a080026515708480360805e85009ef080ba080cb0500134c801c08003b300435c806009d6a4004e0800565003078801a06f58c004606fc7800240801933152c408006079e3c021e505e6805a024adf8004808003f598fb2880220f6774000608a287100001880680c66580016080087100990c807208026b3001ea8803c11d6000056080006b0d1bdc8012044d50016802bfa00036220654000a0cba60003c6ecf28004e1accdc0098192424002a080913300d948814e087e3c50000548002aecd880064080013308001c90b85610014,
  0x83d39900052c8012524c80003c365408007808028df01a138840608053e9011e14800240010801080802359000e988070a46b6800c88849d80040033d68011c080341900e7708298b498a00030193d4000120803ff1035004804a05343800281f0cc800380802fe704dcc8806408000ad028e008020080066501b440801c08013bb01b7f88002082ccd70000dc809a080007f01c7d0800608020e302ddd480c6080363101207880200800a7f0306388082079b6c003008003cb00af748452080047f0168b080040800935006b2880c008001af1af838802602305c000c0801471126a9c800c3abb9c003008012df01839480465764800030083de1d000060800e0f45a400580a5ce401ec01b48c00020198c80006080f7bb00049c80040800d69003234804a0234500016019d34008651ad68002408000bf0d10b080522f2adc012c08000bf08001b701c7350102,
  0x8d8e350000748004080246709bfc4800c030f9c011408265eb0001a4814c08003290221d48192081f4150007608024209c980108c670e80022080004706338480020800259008200808408043af000f58803a08000b302e3ec81021ec78000740804a6b001e98801c033420005a5c232c004808001cf080038b0117b5001808be1cb000054803c080052746343481aa047520052e0f44ac00680801949061994806432d5c400440801c090111dc800631fb9800780bbe0800b486a7c0002a86bdfc00047c5084001a0805c33019730807008008dd049b3080080801d710026c0802a080061f02900c806a08000c10a96f880020804d6b001d74800c218b24000cb2819c0012040b40001c080004f080031d047ce9001e08038a7014ab48014080316d05529480222f8f20003803b47000521556f40014080077900acdc809408001c90800445012f85000c3f171c00060915039000018801a,
  0x7144c800cc08001d3085e6080d81c6d70000e080933d00bc54800c01f864007e028b40001208011c52abf4480c47403dc00780751ec00120801343266b8080080974f00004a1fc2800420802d1d053cdc801e2a70380030132b28020a0822dc3000b0480326ade700022034cbc0050087d8df00003481ea032448001a08571402e228a9e00018201a90003408001fd01c788805a9a773c001a06dba000120801723000efc8042034ce8001c08008c300264080800800029080004f23d341003a02a39c00c808011390029bc8214100004f14c724802a5136c0006208000b303b86c800a0800137080028d00d549000c0214b0000c08043f90003788014080002905e550809a0800a57070e24807435cc8400940800301b6931c81ecb6c4240114080c9eb005154805c0220340030080f0470024f4801e68fee80156080101f000ed48114,
  0x7ea14001e0800fb3047700807408aa7800100f5988001808006bb1ba6f8805008001850ecd08809c17831000520801fe709fdec804e0800ad902d4b0808408f739d0000488014080281b00f38080b4050138000c05980000223da274000c08002c500cbac803c0623f4000808021e9000b4480642f8c8c044c05104c04020802cdb0008f881c201ec7c0004beb2f4002a08cb89900007880840800751077e50801e08007d3023e8c8026088cbed000028804e62edec000c2513cc000426e2cc0026080014b3d24c0801c0800cbb0018d8806e08001990131b4803a0800b1512b7d8800c080018d08003cb01cb61002a08052eb00231c803008028310035ac800c1a3e14003e0810a11001cd882ee34f75c026a08004cd0569a880280800815001cc88048050688004e0b19e40012b733d8001408039a101afe0800a0896f2f00003c80300801003437f1c804840cc5c0012,
  0x8006bb008ae0804c08007b501ac5880725ae85c003e08001750261c8801022e9a8008a70a6c400060803b590052988090c17ec800240261000054081dda70000a8800293e8c400401ccc8c00307ed9bc000c081605b002cf4803009555c00380804ec100345481f6080010703a02084ee04039c00240800923001bac80c4080094300246c801a082ae0f0001408040080d9a90018c08018085830000c080032b4cf1588162080800b0003e4804e6e3ce8004408361b700041080704e4290004230996c001a5affb8001e08001b101a1d480540e38f40060082abbf0001fc802408013430137a4800c08050e301cf6480421a40b000242eafd800960800b7b4d6bac805e19d640003e44302c008e080009709874881881a346804b6122bcc00e40c1970b00000480520800b6f0cb340803008bd37d0000608020080002f080003d19ece1007602abdc003c,
  0x59c0ac00080800fb512a5ac80720800829060920809a08053ef000804805428553401a421477c005008146e900055480d801b5ec007c092f3ad00000c826c0803103000ddc840cba84e4007a0523f0004008006d3626bb0806c8255e8001a080038b075694801606be68002c0800e71068200800a5b76f40026080043f1e3820c00c0806a3d001708803a13fbfc00380800b2301612480700802d9d000dd4802003409c00340f23040018080738d000cb4801a0821ea5000658800a234774004205f820011c080746b00ad68803aa0227c00607774a4001e448b48008c08f56d500002080780800cb30073d08028187da0002a080ebc0096057c60011c22095803b4053900022e08007270022c4800c3224ec004c02bc2c00380307fc002e0c5f5800840804717002be080380344b000d801b4000030,
  0x1b6fd8000e2dae7c001c080118d015a2c80140800c8901bf1c80280519b40072080014b03cdc880ce080380b00ea4c81f20811cb90006388150086ea6b000068808208010511cc6bc801a080017f06eb40808208001913e853c80180812371000114800608165ef0007808048ab4a7000060800b9b01434c80cc08fed400300800bb9001464804e0800ce5002f70803c8217d800060825a470004a480080804e370090a480be080033d26f6408006046434003e01b5a8003a346ecc00360801069004968801a080024101425482d60806c83006c8880c608000c506f05c804c195f9c00240800f53004dc4804208006ad007f088050600dd8009a08001cdc84e1c807408013810040c481060800c9d03fe408026174ea400160800e8f0b5f38800808025b1006b08800a0800c7305e704803008173ff000ffc8096202098001a02f4c4003a08014b7001230804408001f79a3fa8809a080617900c5dc801823b17c0018,
  0x24244013e303bf80064080149903f0c0803c080015b08001b100ff7900020803ebd00333482d003329c0012080179b002300801c,
]

theorem S0 : RSFrame.seg 52065261000000 52065261997382 0x410400000110500114000114100000414410014410104104000000110004010004104000504004010414510004414404510114505141010510451511555504550551505555154555554515555550155550514554014414551414450114515441515515014155550415415414551555514511514155455514555450551550515555054555450515555554515511505454154515505415454554455515555554404555554555555454555555555555555555555515555555555555555555514555555554555555555555455555554554550515555455555555515155554555555555555555555555555555555555545555555554555555554555555555555555554555551555555555555555554555555554555555555555555555555555515555555555555555554555554555555554555555555555555555555555555555555554555555554555555555554555555555555554555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065260991808 0x0 D0 7652 = true := by decide +kernel

theorem F : RSFrame.finOK 52065261000000 52065262000000 52065261997382 0x410400000110500114000114100000414410014410104104000000110004010004104000504004010414510004414404510114505141010510451511555504550551505555154555554515555550155550514554014414551414450114515441515515014155550415415414551555514511514155455514555450551550515555054555450515555554515511505454154515505415454554455515555554404555554555555454555555555555555555555515555555555555555555514555555554555555555555455555554554550515555455555555515155554555555555555555555555555555555555545555555554555555554555555555555555554555551555555555555555554555555554555555555555555555555555515555555555555555554555554555555554555555555555555555555555555555555554555555554555555555554555555555555554555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065261 * 1000000 ≤ n → n < 52065262 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065261000000 52065260991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065261 <= b) (hhi : b < 52065262) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065261 52065262 RSData.cov b hb hlo hhi
