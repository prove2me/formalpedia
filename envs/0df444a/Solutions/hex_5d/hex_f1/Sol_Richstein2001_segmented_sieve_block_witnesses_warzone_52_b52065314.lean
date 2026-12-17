-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065314
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:08.005383+00:00
-- url     : https://prove2.me/submissions/92403d89-488c-435a-9e26-194e37063994

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065314. Every even n in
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
  0x754fc800ae07a3ac0162034de8000617871c00685553040094082634700038480320803775004c9080220800b2d00243c80500800925001d8c804e026ff0001e06f6a400120808e7900c490804e36e5cc002e08002bd0111a88044030c70008a08032ed02bbc4803a080743f00f6d8801a08222e90003c4813608006df00ac3880140ea1400492080ae6b000a348072084494100003880180802851004c2880160805539009e94800e1ad2c000420801b9d0079848036944ef0002a08017f5000eec805a0572d80064080032b00a500806606c66c000601e738001a08001eb0327f4801015a55400180806c91005664810208c590f000060804e081a33b00102c817c0f413c000a0461b800aa16e2fc001208000df03c880802a1cd9b4001c080285d00069c80360800d3d0054a880308f2758000cda0fd00044081609f0004d881240429c014a4,
  0x8038e10463bc8018081172f0001bc801a05c41000362a53540028080125f009a8c800c0bc54400a808078d300077480380826ecd000554809a071a18003e10eaac00301d0d34007016347c002c57bc9c0010085a5a100005480420800d0f065c70807a0836347000544814a0881da500003881e6080941300abbc84d40800d2100812c800403a2840036458a0000080802ccb0005508094080019108002e702179900540f56a0008a2a051c000c08055c900bf4c8012066030003e256094002e0800d6900c58880020800d87001144806c05312c004c08158690011dc801a08021b50046f0802801a400004418a5b8007c8d2580000854ecf00078080037301978080460eb4c4002ad5a26000060808c99002bbc807e083a8110000d882a80800a3d00252882a40816c37000f0080f2ad9284001c0803fe90059c480080801c45027dc4802208007db065670800c,
  0xb9f974000c08024f707703c800a80790000084b9d30002a02ece4004c3e96dc001a6a8490001e08005ad29958480404dbbcc004807fa1c00c8302f14004e081f5dd00026880ac080003516e90081100801e4d0195e0817408001253dafa880f60418ac00a20800f470ee76880300800175033428803a8672040036987b58002a0810c8d00258c804408096a7002cd4835a08001c1014d98801840a7e800820810f690008dc8036362448000e080073700325c801c1bd17c00363af7e8005a080015b0775bc808a08017cb03d470800204253c00b261e9d8003c081c051000210802608005cf02a9048262080a7c90001e081d608018b9083a04805a0800125080029502738100400801337017a00805a080189d03336c804e5681d000480805675000ae0808a08001df042ffc834a1486a8003a0800dfd09173480260800ffb0284388034327150004808005cb9b07c08036,
  0x8407f300003c8012080041b22437080360803143025be4800808000611167dc80280800827009eac8002c597e0002803e3d0005a080a00100017480380815c41000194802244daf800021da83c00240803bd1002cec808a0976e8039c09ba72d00001080a04b7b3000500806c2b0094f08024081f2350002c88004080010d02cfa080e4080002b0800133889ed9017008f828014478499000a808000b30590608028080317305b3b080481017c0005c11cf6800180805d65002398805408022bd0292d0800a094134002646f870003a08000c1253df4801808111290014048002b09b5800460542940036080015b087450809c080a0390003188060cb79d80180080049dc61d2881ee394ae402520801b370bcbe880100801ce1092c2880b4082f1730007508018147480002408001af09ba48804a08005270288dc801e09cbee7000008802ec96b94002a806cb802ac080092306cc60801a,
  0x1c7cc002e3980a00014163a780022100003ba11e94807e08000e51f1e68801e06ee74003e70840000520b772c00120a6e480006080023b080033d00bb2d00a25e8dc8003cbc43f00098080e48f0002c0803c37509804da455bac01a208b5f000120801349002bd480180800167111ec4803c080013307d88c800e0802b330191388046026cac001e0800bfb01b960800e080587b00220c80a083c424003042d86c004e0803ee7000678800e0800e5d1aa2e4807e080143b007430800605ac4c0028156d74001a080067f09dc6080fa08021c1007a1c800e86041000042ca048002a080489700cb3480d208192af0000f0803c08003a11e9fd8812e08f46e700001c80de080055d3a9180807208006f700a62481420800ab5002aa881a60a6b7402e608000c108006ad0240010018085db3f000030805c06321800121e002c004608001eb0764e880060800c7700f9cc8024,
  0x73338009caac0d0004a22e35c00e22e6f08005c07c4e0001e080543700e414802a080541100c41080b406170800fa08063d900033c8030101fdc04b2130310007c08390050000a881a60a0ab3b00001480040548f40054069b3400140800e9519e6c48028178efc0050080068507aa8c8006080069d00adc880220ae48c0038d1e3c4002422cf0400304a39bc0034080149f00ea9c802c409004001c05cde4007e0800c9d01e7c8801e080033535e91480680805bb100038c80b208029ab043b48803c08082430010e080140801c8d02ece88058c74e68002a088a7c007808027ef02f10c80440801127000fac8310072bc401327c28b8026c137020015010ca00003c08fbd89000058801e08083210002748058080207d0013bc8024a2a32c003208005d511edf0801626604c004e052ba8000e05be1c0048,
  0x81878d0001cc8066813040000c059518001c01d9d0007ed8c4d4004801c50c01a636e1f803403bc058013a01ea0c020a0406f0000a18c57c00d423a034000a0f66c000062ca75c0006080d03d000948801e0a53b400120818e290003d880140888f2d000020806c080050b010388802aaddf64001c16fe5400660849d7b000270800608004eb097e0c808c08008ef00221c802808008bd007c5c800c080033d02001c804e096ae43000018804a084416100004c801ed38d8800102e44a8008c3be3c0007c080682d01f728804e08023a70008ac820620d3a000a00eaa2002520800371005cf4805c0801885004d74806a080041904c1d0806e24197c005208016f900ae3080781a2740002609b1ee3000014807c249c240038080a3f10088cc80220801367008448804208317fb00021c80320800259013f608072080300d00b8fc800a,
  0x8015bb0fb5b88046503124008c0772f40034080ab4000808969e5000104802a15e69800240800dc747a7d0803608122ab001034803a08014210031b0800204993400820800b5700a51880444bf32001bc0805d0500051882e0080069d016b488066080615b00acd480f8033d4c01120800bcf2d0318808a0803dab02b86c800229c330003a08494d70001d4807408006f100574c80de08004b10dcc58800a08001c1027e3480147c81fc00160802e370011108020080bfe30001d0804207f63400640802eb101791c801208004550a1e80803c0800373004e78805a058be401227ef0100186128c3c018a940770012808178af000ee080a0080298f000a20802420665800ba08201950010a4812c080344500092481b806505400940a9a6b300000c8002080358d00b1d0801203291400240805ebb014894800606f568003a0416dc001e0d4b6800062269140038,
  0x66a5b4000c0894d51000024801208004b13574c8806602e014000e0801d9f000ec0800c08770e9000028809a082129500123c8078aa2fd4009008d8d93000054806008013bb067f8c80442c9ca4019801ed84032208004090159488078030cd8014c3969e00258295ed0005e080103f3747b4800608006a1005f8880085f2e580012080006d09194c800a08aa2000620800595003e7481000a2d5bd00000c80060d7370003c2e90c80026080220906b8f4802a48a05800340a995000060802011000d2c80480807f4300120c80200806d390081048028080114500363c802a049710002408001d30b5ab880140803703014aa08034072bb8001a0809f610010248214081cf370000b482166471f0024c236d48009802418800c40800137014fa0812602bb54002c0803aa9017dc48022040ff80050087a627000038803042f1a8001609099c0062,
  0x800a13866e2c8354082b51300024c802c09056c500004c806aa4401800240cd8c000800800ffb001fc0807e056c9c00b434dc2c00420804e5300822880283e71c800aa080065502bebc80280816fd9000c6c80680800f7f00267480a02c2c14004a081e4a3000c408036452f5c007608002230226c8804408016a9001d20800408028970046f880269044440004096be2f0000248014882e24007c0a1f9400240800ffd077fac80440806371000484803c0802ba90006d486d20a1ba7f000008802402de50003a05811c000ccbde0400300800a9901116c80a808000d308001751780a5007a6c760000660893fe500002c80100ff21c003008012bf0af2cc80021004f0007655e384001808001eb27047480121482f0000e080029502f3ec80880d1e5c003e054568000a0802e7900d17c80200806e7500043c806a080005308001393386a10012080055d162c9c80c2123818000a,
  0x8016af001990803407c248010a081962100010481020800c91001c3080282352c0003808015cd009a308036080a2d7000214800a08047830155d08024080015b28a4a880060af8fc0032080d0210003e8801c97fce000ae513b3400120800fb500276080120804c4b004d34807203df38001409a910003a08000b308001d31ece7d0080354f14002e065820060e08057d10004f48094096d57500000c805c0800bdd1ca344806a23cc1000980e716000700843613000180806c02a168001208b7db700003c804e713e9800180800a7587ba78801a08001b7210d3480043bf8ec00480805a5b003ccc804408105bb00014c806a0807e710150308024228ca8002c080fe7b004270800a08045e30124d4806601fd1000682587c0001023f0a0001208004c1513fcc808c2693a400f428938c008c30baac004e08002dd2190f880282ed35800b40805219007cb0811a,
  0x80f941000c1c809608080c90005788022047904007e08004fd17e5a8800806e828004c0800a9900189080ce0800a57001964804605629800360e9c4c001821df14001e0805921009b10802a07dba4000c08047fb004bfc803e08c038300005880100861199000168800808031ff0900c880100253380036279bdc00d408228bb0002bc8018080667d01af3c80100800959010cd4808c19837c016c0800125037f2c8258080198102f604804a08003d700bde0847407725800240800fe904ad708006080009d080051701983500dc080448f01476c8026257ae00036080fc5900016480100800623142ee4807286037000020802fdd00074c803c08000c7080018d016a0d00040948e4001808000e3080049d024925000c01b78c00360800b6f4c3b488054080329f015870806058c0b00092080062f00ae1c8118080539500464480260801c81001cf0801008009f728a1f08098080222507ca60814a377d64048001f49c001e,
  0x9d924000a086141500015080060804a450353c4803603c7c800182f2cf8003c08001b17f9890802a13991400060821857000c3080120805d3d016be480360817fb3000300801a080febd00041c8034091244b00003c80b608001e75aa58880be0801a7d022adc801e0801fff0018c0801202619c003608001070800139165db100b0080097102a710804008040870003908182080013907a9a4810808cebf900005c849c080281f0082a4802c0335d40016080008308000ef8a4801001208010510d8bdc804808023c5024a2c806e83bb70004e08d372d00002c8010080af5d000b64802c0802a250c2a04801004182c001e68df0000360801a03036f54809609a4809000018800203a7b400281eb4b4003c4fa04c00026f76e8001c083c22f0001e0806e02707400040803cb50656f4806e01c1e00060094160004e068edc00ae033008003408014bd1d65808054934c08026611b60402c4,
  0x8026650081908036216a44003808003ad16578480223fa59000a40259a800e808010a5000f1881f40813dc90002508046055224001809bca8700000c800608002dd176fe880060800101046adc80783847bc003e5549b002762ff174007e080b59900141880cc080645d006050800608008bd00bda48070080d355003f8480788017a4018e0800773059ed880c00800017625d6880361b2c8c0022214938000608001a3022374802c01ed6c01cc080c6a1002a0c80540800373400314812008004d5062e44800841f60c00280800a4900267c80181e357c00140ff554000c03b714004c08001190800265022b3d004a4839c8002216758c00780800b93003d8c8024554d0c006e01a7b0003c1694d800d09875280020080f8f900227885c408000e5019ff0808408156f5000478807e039a0400de08075b90036b0815c08008cb18c188800c080094f46a3c0804e,
  0x12a0cc000c439da40024080035b0e702c808a08001cf5327f080640846973000198801408001cd0f5120801608000710218f4803208008e100e65080160e8944003e0802b6d0582e88024bebd60003c0800dd3006ce8801c080022d014c70806845d42000460a7667f00000c8020081a45900032c80540807b2b014e94803608151c3000680801c2e1c880020080786d015308801245950c000c133f4c000608013450082408022080062b65c70c80240984ec500000c802c0800a7500650c8078045a640006205ca0008ec8ca6c003e08018430b904881900803b2d001ae880d412de8001180364b0027e6f824c02620487500002080061f034744800619bb8000400803e2f00cf00804204f59c000c276c24018c08140fb00324c800e07ceb00024062978008e10dc7c000e08001c900b0508054053a88000c0801e01007fd0802a22f6340016,
  0x80033b31a5a4800e0a0c8e700000880300c8f78000a0804325000564804a0808edb001e20801001d10000620ebe940034203ab400020802cff03073080940800029080004725e2e90008080016700cdb8801012dbd800380877c5f000028805201a13c009608056b1000498826008000b301a1f884c60ec9c40066080007f06e160804208071d1002bd48032080281b000a78802820f058002c0803119008450801803fee00028080017f42e4f08002048c4c001e8f77d000120c04fc0016d16280000c72d518009e085d02b0000dc808a08110150046a8801e08009f700cf34803c4f816c002e1b9f78005411f2e0002008002e7174b20802a027a7c001208075070023c88054081bc7300010080224b561c00323992d80034080001f2487908030056eb0002408000e93c5388826a396b1c01b60c47e8016808007bb01e078841c058400001e,
  0x184ae40030d03cf40006080008bd6fa30802408001a302eaf88028080f679000198803637a97c008c080519700223c8048083c1bb00049c806c4c13e400d80471c40252136df804b408002330cfbd0800208034690222ac8058080a6b5002dfc800c0701dc006e031e8800100800115032a78800c027ff00030081568b0002d0803208099fb000dfc803a080001f266208801e02f0dc006e234520002a0657ac003c082ed030001548076025a280048080373f0390a88080115168007c0801c13033660806606cb94004e059a18005c081ba07000880804c08004191b3bb8811c0802c2301b970807e0800aab28d35481240e28b4004808049df00059480aa0800ddb0048c880720e2b8c01120800fad050e8084b608088210119dc8072027870006e3fc64c0006584368000c080008b02981080280815af10010e0800e6cac5400280800449005b8c8018,
  0x6785e4045c0ea90405880800329006a6480240806401001b1c8016080002b0a2ca8803e2675a4000a6e33580032a875d4000aaca3700012080010701431c802a19b168000608a90190000b4801e082e093000a5080020802f4d008ce48016319e60002610b494000a8aef40003c37d208001208000534494548030083aed1000084803e0802b1302f468812407e600000608047bf0011c48036ab0d9800020801231011794801202eb20001608001b1155844801808a5fb30000cc8050088e67b000034802a0499d00036080159b0078ec83ba0801db70035b081a80800e2f0280e080e40665580194079510006a024e64000808b28df00001c80e20801c730012188024800700012639ed0c00180806fb50005f4802008000c1080017b15467d0072a799e00028080150b001890800e2fc39c0024097d3c004e5e8e3000280806db70002408002,
  0x800199009d00805208318190000cc800e08034010031c080700800851038d60800240fc640006085f105000130802e0800679567144801a0803a2b02a1c0802a0ac5ac008a08088eb00831880ca08002e3b1ad7c80322c80a002bc0812aaf0023b881a6056cbc00060805003002030801208023f9000a84807008087a100021c80c62ee60003860800d137d06cc801e0800337130a3880520800ce3002fdc803813567c00060bfde8001c49c0200020aeb920000a0802d4d006b34800608000494a5b00805caa5d18001c1738b0003c027fd8002637aaf4009a080319102188880420cecf4005c08011052124c4803c080759d013484808e0809a4f003af8808c080dc49000170805808002f900618080080806241002e7080a6080051722c29c800e08005932f1d58801e0aebcc005e08006410521d0803e0299e400182c4344000c080628d01a14480220800067026dd880920803d1f00436c8048,
  0x131c5800180d5dc800183b0ef8002a080080500729c80540803cf105f8ec801a08083b1000208806408000c7080042703c001008c08d3880040080023337db08801e0a9fbc00260892a000100fa5c0006818c9700042038b64005e08020ef037bf080f008015f7284af081160804ecd0029a4810208000fb0330a0845c08000b51197688072081479100019c800c08009554cc624800408573130000e4801e08044510158e88062089e99300007c804e0802b270121d880c6308e7c004608225e50000908048080007f1852e080a205d1a40030082f6db00012c805a084991300007880140885aa50000a080700800acf03aa40800c7c82b8001a080463d02f51c807c0801b9101e8f4802601baf0012024ec3002da88703400e0080006b024ac4800a0801fbb115488801e08066f5002cf48026645c2000c4080068585ea98806635505c01bc060e04017a48cd200030080cdf70056408020,
  0x80197900a070808a080264b009c04806408001b10340bc8008080683900055c801e0801c550011388034084b8f50001e08014302528002a086fa3700004c80160692b8001a08061e10011e4804064ddfc000608000591141f88066082bba70000fc80c00c137402220801223000ca882f63e7f94009009b67400240ccb56300000480101dd414001202b590000208007d301caa480b488fa8c003c08010b101b0dc80be565530001e0400a4000e0f9908001e080bc9900082c80069f877000580800ffb10fda080de080bdb30046a480e677f8780396100eec00280800283045f6c80080337fc00341bd9d4002a01a01000300800b2d119b50802005a71000041420380054220080001a08058ab00b5b4800c08200b10000dc8084088e26b00002c80be036570008c6d8c2801e60806c730016cc80fa09424f500001880a414d590001c,
  0x48e280014080049322679080ba0804c15004b34804e08002f50ac6408028091323d000030825e4aebfc004a08d60fd000020806c08000a302be58805a0800c730e92b480480a27f4003447919c007808001a308001b1011b8d02de06c1d001060800e9b00945c80141c6204001c0804de1000b4c800c0c0a44001401b4cc003ccf81f40022081557d000108803c08004c70108f0803202b6e401f2560768000c08005b3002870803c1910d80040d6b588000c04ede000900800115b2f800800895087000c408000a7086aa88002080016100e4d4803c17dd4c007076f4ac0012034008004e08014e70010bc80ec08111fb0041ec80780ad36c01a8080063d002d0c80560800dcd0db9388276b993d4001008013913959f4806e0c896000222abacc0024131e740048080187102c1cc80f80800cb300a58c800a0801b73060180815c019d58002c,
  0x89d04c005e0d4fa000447ab408001e35839c0058080021d05514c800c560964002ad9c5c00042c2133c00320d049801ae080065b08007ed002cf5001e0ac2c0017c080026550d38880b833610802880807e6b000618805a0800259080033d0194c50012080044f0ce190800e06d42c009608729800128effe4004608045530054d8800e96a32401140802b8d02ab8480040a052400503c9824003a08006070041b8802a02a20400da01ebb003be083e36f00003c81402ec3540004080135d00417c8074061c4c001602b4b80062082c76b00006480300b7510d000004802e0562c80014080af9f0001d0800a0815aab00125480a8080a4ef004ddc801e0800dbd019890804208237ef0002f480c823322400280afeb4002c0805c7700ffa48094962f94013a07a3f8005a25186c00582fb5cc0060091c14001e,
  0x1922c4030e0801727052be0824c0807f1500d77880a008000b30146b8809623fd0c009e0800a6300fd60803c0c738800100800971012ee880b4080020b00a7a080240800cf100b56880180803ae1000738802c08048ef012170802a080758b0012ac8034086de4f00006c80240918273000024801802892c0002966848004604050c0014082060b0013848004129624003c08005ab15e2ec80180800209015ad480f8975e8c0090a0825402ca026950002843a640005a0801a930a3fec800608013ed00198080240835ac7000078801808008a5022e7880900801b83013d28800c52bb10002cbee668001048b8680068080010d0800355049e99002290e13c01be0851780262080653f0253d480260801b4f00716880d00f74b80044086eb2d0000d080400800a3d016bf08012062bec006608021b302f5e080080800ddb0783708174080046900720881c00280c80014083e31b0002808012,
  0x5542c001c24b5bc001e32c940001e1000007080007f6fefdd00261cf62800160a37640002080092f002188801229b06c00a29696e0006c080004f05052881440361c002c40860073000088813e080128f0017d4812a08130450000d880189c5328000604692c003808023c912640480a80ee864014a01ebd800580801393001428801e116d54001e0800061080013309aa1100488e662000022c55dc000a0800517012be880600802753027c18806e0363bc03b40805b4b022354813208822b90000208114300b38000403f090001eaa9ebc0024931fd40018080006d8ca5c480060806ebd00ad708098080bd35006200803ad1dfe40002080010f596d68808a08114df001c8480406ea114001208001750a18508030080007105a2d08026030be4001002742c00540411fc00ae5a030000121de8cc008008001d30ec0448070,
  0x192f080034080a24d003630800c08003a10877988030066858004e080011503f0fc800e48a2a0002e080035b06cbc4800208008bf003a40800a0f051c005602b28000d208000c504b0c4817406679c033cd01c3c03660580300054082059f000238803c080033d0097f08058bf81a0000e080539f00d6e48022080032b549180805401be88005c083350b0001a08010080191b03a20080120428dc0018854ebc000208004c7050d08800a0603540024080082301287c803611a1e000321c9504000444367c009c080715100750c80c208002e70293f880de12f0ac009408001bb014f4c806008020ff095f34805021c4e40582454cd0001e05f47c00220eaed0005442280800781ed99800847ef3900080a2c670000a04140c003c08027c105361c80060293280036080004708001a30320ad004e080015b03c0f0803e,
  0x8aac00018080047f4cbd308028948b40001406f75800b21a3d3c003c081f3e50004d4807408005c90035b480101bef4c0032087dd0012c0b0a28061c3d05c00038c420100004080051103bdd8802c3fd790001e0801d3f09e07480ca1802a000540479b8005c0800b1b11d640800c0800125031618802a97a954001c08004b105ddbc80060a137000240802a1d0ab1c88008263a58002808003ad1c9ae8802a0e89d4001e08178f10013f880447cb2500034180001164f878c06e080729500b674811e08043070476d080500819c5b00055081f208351ad000134819608012410080a080300800043080015b0c1a4101385d0090028a02adc4003a080048bc198d8802601eba4008408561e3000044802a08012df18332080607176e0005e0800edb21e34c80128f6b80015c0800dc90029b8802a3af98c0032080093500bff0801c1f51080050,
  0x80e6e90007a4847a0800ce3711600848603da1c007802fb8c0014082068f0000a4800c0a94d40052032ca00012080425b000744801208007c90127388002a0c68400301bd9dc00520800565061e90800808009f7002ec08042086a68700002c80600801b23002f6c800a08027d1001d8880020800ad90071ec801e988108004e073d8400040800581087c54803608006d334999881fe08018eb0a4b44802003118c0048080733d01ae1c81020801cc909afd8802808058ab000ca88026023ee4001031d28c0006080015d08001b7018d810026020dbc03300807a4b00379c81080814def00111482940802b3d005314803c128d340004108144001e0803b1b05796080020802ea3009d5480360b3cb000520801f670f03fc800e2397d000101905f0006c0596e80092087694500011c804c6636cc00780802605007ecc804e1f10100066c1e9cc001e2651880014,
  0x137a30020c0809275005e2880ac0800067221ca0854e0439c4001c08001396f4adc8018086d4510000e48024080222b00882c801e08004e1024978800c0801f7b001f80800c4ad5b8000e0801a3500194c80de080098f00a2d08058080013d0dc560806010f9e00056080023300c224800c080028105a4e4800621b6300070080092508511080088ea6e000be082e1bd0002648038c571fc001804706c007c08000e5080035f044ae500c0aeb1fc01700810523003bd483cc01d2fc0348085635d0000a4800a0d8570003604719c00024040c0000c08001b101c26880520563f4000e08001cf0f3788805208005171e9e3480321306a0001603afa4003c0800e5d0060b4801a17c0980004087a8000440ae4e800520800293094a948006080008b08007db026329003c01ecf0002008212ab000230800c080009508000e9070d090006084116b0003ec80c405cc040054081bd6f0000848024,
  0x800aed00cc2c809a08000e304b6f0800c080120d022938802c2602400028080047f967dd08002084919b00017c800c5de45c00280803b7100090c80240800eef3c7d1c803e0c18400040080006d08002f903894100380800283007fd080300dda50011e5532fc00e01141b4025cbfed4c0006080557900033080020a6f7c001c71961c00920801a890a2250801c0c883800240800061080020b160291009c16d1a8022a08001df0089a48252027e600070080035f0bd3c0801e080043f7619dc80140c12ad7000004802208db5db000018801802c7780080080a1e3000e38805a2f07c401d4081d5e50000ec800608023b1095f80804c0806c5f000e8880e008d842b00005880a00237780044082d461000b60801c05449800d2080026b02c664802a08002bd00c8d0800c34ea0800300348d8003eaa1c44000a08091450066488006052404000e080f4db002c00806031d6c00058,
  0x8001cd0d9ab8800c114ea0003e0609d4006a08052e501bbd080f20800cfb0545748136080003d8dcc0081d613badc008e08000b50ff3d880a808040f90009d880480800241015258801a080b6e3001f9c801e44bb3800de080456102ab0c81ec08045f50169e4800c0f467c009a08001f30820f880420805c6f0011c480780800833057b1c80086a2374002e0803925004ea8815e08016f7000fec801e08003d700b39081d8b5e780000c0bf868002408002c546dbe080540395280020096fe800a8021058015a0986dd500000c80062a40c8000610449c008408e1040026127bb80040022d28003c08033f1002e5080a8ba0a80007a100ab4015451bbec001a080024b0c5350800c0cb2d8026a0800a75005b0481420360c000d420a358007c454da0005c08017f50011f8804008008db05518880260820fef0000c4808808988570000848014,
  0x8042230050c8802a06dd24000a2411a000120804c1b001af4802a08072d700388880020803173014edc80e20800fa1004ce0811c12f1a8020e04e1ec002a08027c5074b3881f20808b570008ac826a0285c002040800d790213a8800608051c100102c800e036590001e080a26b00949480a807e1ac00240806dcf0007c4804624e0d0001a61055c001006faa4002c036cbc0018844fac00060801ba70014a880226b228400020800af38d0b80802a4a6074002a8f81d8005a3534ac005a082c2d50000b0814409b9080004080148d0269a0817008001511bd000809008057a90018208072080700f00133c808e18f7e0001202c994001862f0f400660805d95007d40800e080510d01d87c811ac235d0012c080094d72cc988046080024b08003b3006145014001bf1c004050877c00442da61c007e0800d2d00d9e8801ed99dfc000a,
  0xdaaf4003a1100880042019dc4008405a29400620d3118010e177f5c008e9ed9f0023007b9d0000c0805a4d00eeb8804c080096b37aa6080600800133018c60805632fa8c004602df78002c0864a3b0000d0805e06b664004213f6b0001408016f90023688028275388001a080014b0baa54803c7f97d400dec0911000b408090730024c88012704fcc000cd747c400340807f6d0087cc80140813d330002d48012791408001c5038e00050080003d080006121d5410034080031d4161188002080076122ea3c82e2a5b93002504811d002606ac99001543b03e80002081f49900019c801c023a24002a081c32b0000d88038080026512a4a880360cae565000004805a38747800180a5bd19000008801e0802f6f000524800a220ea8001e088bb49000084808c0c0172f00000480160818587001e78804a080c39d00124c8006,
  0x8000475ea254806c08025d90b9504854c201c1c0102080060d012f40804c0800595168108800c083a90001e0872e5d00003c8020080872f007064802a0800125080028700e0c1002225620c0002081b37f00011880523ab9e40006031398002413398000aa080279d0a89f48054080443f0004b4800a0d94700018080064703654080da08007c302e50480540838f9b00040c80c4021f0c00540802717070284808a262fe000140800bb900db08809c2c96c000162a12b40054080008b10c38c81a001aaf402982ea7e4003c01a19c00ba0800f0d004bf0812c08021d701ff6882f60f43cc000a08000e5043638805019cd480022080529700183c802653cfc800160803bcb01b1448014100ef4000c08001332f1e3c806c0816c61001384801694d538005a8e47240032b47f0000300884a370000208006351b54005a080004908000ad85b3e1011209582c0368,
  0x8006b904d0d0801808000950d632080500b4a4001a80800c7301cad0804208001f700b13c801258b9a80026080002f08001c11d83dd005403961c006a08006cd932100808a080211300e49c8018025194002a080568d00367880060801af300f4ec8062080146b19ce98804008007b50159d88038027e180006157a2400280800097080028704b0e5001e0800871014010807e166e6c03843d3d94040412c2a4001e35e0e800842bdcc0005a0810345000e748046803b8000fe08115f100020c801c045a8c00480800577003c6c80380800a390018ec80300476d40084019ec40028024414001808091030018b4803c08043e1004974802c0817861001294804608029d5020ad8801a45f2e4009a0a8f60002008007610bd560807c08001eb2d50e8806c10ad90003c080f3410067c880321220a400e808e07400ba081b52f0002d081340808bdb000368800a08015cd00711c8020,
  0x8020ab0316f4803408005290070d4801810865400560815fd3000e98803005f648006a8988b4030e1e255800e868fef80020080013907f3e88256b2775400380254e40042616ce800ea021cec007ed3be3800b20806745001d1c800c02dedc001e03c7e0001a080141b00f334809a2934a8001e56fdcc002410d40c003c0826f4100047480022d7408007804fb98000a080139f3b6d248048d9af34005a5709f000060802921000654802c050cd4005a0800641935018800a080311900b2bc8026147d8801680802d650128a880ee08ba3a700003c815e08037490014f08354853c18027c0825d0011a1efab4001cd6a724001a021b90000408009a90039d88018080524b0034388032026ecc001c08012af00119480300250a4000c03c6540026080c595000b48800402d5d00030,
  0xf64c4003c080184900426480180803e23000584807693c420001e0800ae77f0bfc80501e24f4001c14304c000c0801ee300245480b43d89fc00320802da90006688018192608006cb4c3e0001e0448c4003a07d19000486c50a0000808007f7078f508040945870002608008cb6a18fc801c09c93c003e080010110ce708006080060704e734802a2b05700084080045556834880700800481059658800e0dd5dc001808012410191148006020b3000782879c001da2220ec00f608b622100002084240bea58004ac2017c002e01acb8001808032a7021378802613da94002837e3e4009e0934e1b0000208006080040901fd3c801e0800c0b00300880ee6e05a400a808001c908002ab02e4dd00ae1b9750009c080187d001c98802a04a1e4010a0800d0f0daf9080160800e75002274804a08020e7002ff08096099334006c,
  0x63a74400240ba40c005e080663100b1d880121cc5b400a40802b7b0022ac8012080052f0800761003489002808004c70e218880b408001b108002dd062c41003c08000df9ba468800667b75c002c086b56d000034801e080131900122880e4d1ede00048400f9000523f4764004208010c904ef48808408021fb005ee0812e080a5430013cc8060080044f08006cd00391d007675cbb802bebed3f4027e26f62000a60919f9b00002480ec06f824004624b490002c06fb4800280d22b8001202ab7c001e0803325010218805c422e10001c2bbbb800121e209400120800ad902e71080866a56140030caf97c0016080127d30286880560800943c4599480060ce4e00024b6f5a800b2152e2c016e52126801200801b7f00178884d40800c5f00f990803e080210d075f9480c608008159c1ef880340801f4b037c80800e080028720012c80060817a13001a188012,
  0x8001850d133480262bb6e800067d0e3400160510900048080309104ff208056081298300021480060802e6f000fb8807e080076d92eb7c800a048198000808085d500f6c8801803b48800161e9fe4004a3a0a680034397fb0000e080066500269c80600805d95016c9c80307bf9640018038e5401a20812c77000b40803c9b0a78007a08008e14a434480c60822b2b000c0882ec080034735919080c80e6020014a164354000608001674681c08010117f600012083bc650000cc807e100002b080002f1fb001033c01b3d8000808023510203788066027e9c001090b40c0050080134502260c801e08003c70152f08046122c34004208005f30871208038080039707ab7080820aebdc004ad82518005a3c46e400c44b75e400a2080580d0085c8813e08046130173f4800e06db8004aaa4f0e400525a34f8000c08009c7011eb08032,
  0x8052090028248042157478001c08009a9003f608012080025900819c802a080246704beb8803e3c1e4c0036080025f009e008006080017f07598c807e6f9488003c08096a70011808046080010f315a74801e15970800442a7310000c02e1a800360803e2f000aac8010065ff400a2080059f2cf988830c080193109dfb080200a1b700024080007108001f30b4209003615b1dc00d60fb67004b0080042500a1d080840810187003f488002080526d0051d480241258e4003403be5c00aa08000b50258a0800408001bb2f7618802c1b34c0001e10feac00160800851057fa8802601d0e4000608024fb0323008060080006508000950b734100480806d0f006fb080480813fbd00022080b41096e80010080028700ee9880b40735f000360800ed1002ba4804208062510030c080082326300036082253b0000ec801008001b1013b0c81f80cd14c0026080c4f10007a8805a08003050069148040,
  0x8007610188c480380801d3f15a18c8022036f7800300683580036080ca070001bc80e40802c3507f35c849e08009f5024e588258c11118013e08057a10080f48020092d140036080090500e450804007be100032082ba03000194800cd0eb3c001e0801645001318800608fa8190000148004080541102148c80a41f073c002a82908800348d61e0001208016b5000f3c807a092de8003c0804505000f70804c3799f800540cc63000440800557037d98802a0800a75002ac4800602ad1800060801f5101208c80580800425030c5480780800dcd014c7c803202fb78006c080010d08003ad038541000a08004b10f3c3c80140802113094804802a09ec3000c417d3480240028098000801e868003c08015bb00ce60806a080024b08da74837a0804ee9000388801e4784a40130080085f003ce4808a080026502e8d88156080061754daac8026035e30001208113950001b48078,
  0x17558000a099504000320b20c402d0080085966832c804e081268b0001608082032c64000608039a1002e508078b309a000481709d0005a02ee3c00140805e8b001b948004080735b000e1c800e080160703b090804c4d1f18001a0801a35041294806c2a33f4001073cfec00a408003011f38ac80220801609135e4080500801cc909886080280800115a576b0800608003d108003d700665500860800989002248802e080078b020a84808c10c7d4001609a21808480947547000028800c2d8e70000a08003f5003d8c8012080187f001068800e5144fc00120af7bb70000088052084eb0f00006c802c119dac009c9965bc000a239c10001a08000f1080011b0240f5003408008c30be1dc806c0800a97002f1c8090081e8d500072c800e080e7550002008046082194003c0800e8f0051b480720800737152cb8807808004630d2408805613f064000c0800655b548ac805e080a3a90002b8804e,
  0x84e4af0002bc8028073014002a38d960003008002d700f780800e1e1de4000603f9f8000a080792b0010a4806e08012af000f2880180800fbb20f728801c0800e950c240080200801f97000740803a0b89ec0032080079f00d8588058080020b040e4880aa080080f397d6c807807fbac00526265500080ac391000ca05f4b405be2dd14001ce0803c110011f480240802dc5000b7c801259374800840805b6700519080140a2aa80012080dcd5001dbc802a08003e5010810800c0802dd30011688042080020903df0c80060800257046a6880400632280038da366800300801b65000d28800c080045d00358080100880e0007808000592ec890801408000c707758880120803fd30019e480720275c0001c0849745000078808c08000d306bad0804647a8c400b60860eab000098807677d06c000c7145340026082b1530006b880a20801a510014fc806002075c0312,
  0x803481048b3080040800101135ca880ae08004c70193a4805a0801a3522efa8805608008db3cf664802e08b9d8b000030800608002f9008bec870a0801445005990801c080c46f000258800808000e508006a1012719002807c008005a082b92500015c800e242158006a25e354000e3c203800100c610800188f779800f00801777023418801a4610e40018080c739004c94803029b8dc002a11bbd0000608011050c79cc80fa4cf2f000320c1aa610000048024080173301f8648054081d2d9000994800a080371b0359b8802a0363e4007266165000180800a99002280804a077324001c0ed59402880301a406620660e0000a6d29cc000208ce4610000388018253108002ec011dc001a08000e308001b71fb2d9000c20f950002a283684003a0801e89026b98800c0317d0005002a91000283083a0009208002575332ac801c3b6ea40020,
  0x234b28003208004cd7984fc8028081b2170000b480121f848000ba08002c503c18c80ce09eb10037e1be4c4002206db30005a080016f08002930588e5001e08007370579c0801e080178d003fe4800e080594501ea58801c0800c9512a4d0808a08000e314a08480420801a05125f8880240803b71002c10807a0800335009afc81d8047c94001e08000490ae6908068080aa8d0092608042080061f0bbf7c801c0382bc001408187b70021a480880808d0b00090c8002080685d003ef88018030a880102084318f0002ec801c080034771aad481080278040056080089b24220080de4380bc046208374f30000808022080095900575480920824c1f000068801c107d60001e08001d3018d748024080080f00ca74805a0809e81000978808413d3a00032db883c002841d87c000c08095e9000b34801a080a321000ee0802e0802ec301596c8038041d34005a08007570cdbe0810e6c526400a0080002f085df4804a,
  0x9430b8003412f5d0005c024368001008086b7000f78801202136c003801fa5c00b250f940007e080020908aaec8174080005303609c80f203cc680028026e380012081d4b90006cc800c080098900fa2c805608030b903dc408018080025901c970801008005e70800108036080049d1b9804801e027bb80014081cb2300052080460801c2702a62480020807dbd000d10802e080082300f924805414ff1c003c713ebc005403e0f40042082338f0005b8802608cda9f00007c80f6095556100001080d808005d5028b8082b6080448f034a7c815e4a7038007e0800a61001b1480f4d900a400f222b550014429e0180006083bbd3000064811a0806a8d00f598805a080061707454c802a080094dceaac08010080015b080025100e2e100080800e0911a61080340325c800660800565002cf48006028650004209fb0f500000c803c0804bdd00c0848012080055d0d09508062080199300265c800a,
  0x800137a2227c809a080157f004ed88078080386f04e468801e2ea7540014093279100002c8040080d9810004d4808c354754003c080271701a1d48048094ea2d000014808408067030007b4800c3ad0440072081c85b0000b080060ebe040022028ec0001e08371f30004bc8024994e84006002ba34002a022878000601ccec004a0801b05000cc8800c0803e29002a10800a080009d0472ec804a080033b08004e101310900640800ed5248e8085fc080490302087880400809e6f000378808638326c000abd6eb80006080016700a374800e1729c0000c080020b221708800408001fd031aa0805a19b21c00546fed540054824e74014c08013672f305480046695c4000208e73c1000028800c314d2000240801ecb000878804208000fb00e78c801005aa14006e151e680064080049303f390801808096c1000420808617d5d400be0800c11078a08808c0800529060e808444,
  0x9073e10000148004019854002c08035090010b480240808c9900069480600dd4dc001808023a7001fb4803601d158000c080004708002d70de8f140f008d50d3000050801c2dd0c801146a39b0007e0311dc00aa01f2200012080eb61004aa4804c03311400ba08003cb02f8508050080065b5e2ef080cc0853e4b00005880304c4dc8008405a95000780800d550e2de08252080038f138d6c816808527bd000134812c61aaf40034083a5400365c04c000140800ae50017c88040084a6530000a8803c0803cdd0145e080240804f63034cf880740803dc90028f0804e0800815107f74802408132410001c480220800d0f009eb880860803a6300a414818408011a70060cc800c01f5e4003c2bf434009e0800089080016131b489000408000b308000f1035e2100243135a800a80801d5d001938803e0803d7504a20480460801b6500a8c080aa08000430528dc80ee080f50b0007b080200801b55005a50805806db6000f2,
  0xba3ca40004086f8a700002480260801cf9002408802e085bf3900009c804a08001af022af88066083155300005c804e424a900064058e18004208098c3000dec81d008024fb000854805805a30c00020440900030239dd0009415acf800b60800a9309c16c83fa080018d0a80a8800c310dd0003636b46c008c01a59c000608004c1449a8080ac080150b00b7d880380b0b7800f40801567001d70800c7f4f88008cc77de00012080589700ed7480100801c09182a9c8038a4574400421264480004a252e000320800611381d1c807226f1b800700c65e80152081fe1d00052480ca080004309ab0080c00f5e80021c08014751efcd883cc0832e870007b0804279e7bc00721af32800800800757228428800c080098f06691080040654a8002a0800565014f64802c08000bf043b4c8090084f355000124801e0705200004080008308000972acb590026,
  0xad99ac008008c64b5000014801c76b7bc000e10412800121e5b0400160802c9f039408802a08005ad22bda4806e34fe5800040806e9f006f0080661b6a5c00e001ff84006c080006b066ebc804c0800ef90fc414878e0801591000ea88034044b8000780dc890001403c358009a08011ef3d2dec801e060b8800722c4f9c00260806191000c58800a0545c400300800ab52c966480200270ec006c0c2a867000004800608013f3003ef080720801ec5018bbc80160268e0002a0800ce519b29480627edee8002a0806a910005cc809c0800fd903250c801017e2e4003608004eb19db508090080a535007ef082d00803bad00b0d084ee0800fa102f4c48028080309501521c80142a1694001e080100306e2a08082c502d4001e08c465b000060802408000674ac92880cc080637f008880801a08053b90337ac80221b3a38000808024f70087388028080b0690001c88026,
  0x69131800dc080036d480780807203ff5401c218e17801c80805bf1022bd8800e6f00d4002e3a1af0000808002d702810080300800a990035208072080041b00718c80240800a6104487c800c9adfcc004857d304007e0800059325af0800c89dae80030052fa8002a08028510d96c4803001fcac001e4cac48003a1101e4005002078c00ac0800d0f01a25c8014080050b076714824603deb8002e08019ab05ec5c806e08011d70097108010520b3000060842d3f00003c8018a57f8c00426879f000a208168c50012e4834471c2040018080dd3500077c8078029dbc001c4dddd4002008012970e44cc8066080022d011500805a18c7b40022b30868003608008dd0271bc809208014bd2e64c8800a08001cf071f4c800c01c9bc005445ea3c001a020cb0002208000530385d4800829bdec00280801b5900132c8078,
  0x8028bb003ad881560801a2d0453f48024080229d0bc05c802ab27b30003a05076c00543e5fa400127bb1900012ba336c007202d0d8008c0660b0001e0800565023984801008041ef01ef3c802a080009d0800161049501001e08074b100252c802a15591000360802531000eac80500808edb00a3b480a2080001d0800683123fe10270639ec0001c08003a100bda8803c6de6f0000c08029e30335e8803608f88c900005480480802195125ebc80c6c496b0006041dc30006e085a1750000c4802e080167504675880ae080325d02325c801e0802ecd00cd20801435c5d8000a0803991003774803845c004001e0807b8b001b08807008003010ba31880960622440396081badb0012c080140ecb5800280802b990012488002b3bf04002a080e22d0077f0808a08007f7361c848058c0e52c00266808a000a209189a500001480160803701003510801201a874003c60cf84000e,
  0x1d0820001408002ab04bb48801e080064d141b9c80880205740002113438009494338000064b63e4006c0e5b24000208325d30004288018082bded00006880340e790000680800fad0012b08054080d7bd004fb880caaa724c00680800281084e8481960800b5108a7c883783e377802ca08110b1001a64800c022b84005603287000340800eb70495a8803208015b500199c8034080163d169ac4802408035ef01476c80026b1e900012026d04001c225cfc0056080d0bd004528803a31371c002a0836bef00006080440b4d369000008804e0dff84001e080017b294a00803401a3b8009e0800397906dac800c08000ef12f4f480a86016ac003a080002f080003d91ba81001a7ee57c0090083674b000044803618b2c0000610af8c00820808df500afb0806608001071b48248066255df8021204acfc02f409b50c00c008011810028b4811a,
  0xe0970000805db2000040800035080011b055c39000c0e6b8000144c5b98002854b0b8002635770c004c19851c006e75dad800540669a000100802e3700c18080500800935d4b960800c2aabe80040080972b002118803203ba14009a08005db157cb0809c0800cb509efb8802608069710007dc81fea9381000fc08b179d00009880c40800fd3009510802c080be79005cd8827a086abe30000e480420290a001a0083faf10000a0800c30e27800342ce860001208013af000ccc80060801693212970805a0800c25013cbc8032164f08000a1e7d7c00ba08006d94057b08036164ab400b0089273d00003480061a8448007609833b300000c80060800427003a80809c08000650d4e6880080818325000218801008041e7003528804a0802af10006d4804c0800dbd026cc4824808114bb002104838804556400060ed24000387c1cb00004d5aa280054,
  0xc395c00120801d2113e4a8804860a418002808936cd000048801a08002ab03f4b4813203db200012077b34004603519001f2080363707c7f48014204644004e0801eef0008c8800a080086900f09c801408013d51564ac801e080006dcefe70818a080c3670002dc82d8080091d05dd54806c0817f5f001ffc819e2f511800c4083358d00009080386a9c000006897754002208000a70181b080449a6be800107a41c80086127dcc001c080062300f99c8036080013d0220c8803c0800761096c60801e080981500ba9c808c070414002808038e302db64815c0800209554cc4800202a380007207b6ac00fa0802fdb001c3883c23c9e5c00a008000fb08001f708d1bd01ec0802209001884801a08018e50068a88018084ff43000058800608087bb0001fc8042bda288003c081844500016080720866e2900007c802808004c735186480320cc0e8000c0f4d3000482d40a00058,
  0x800ceb001924801e080e4f5000958800a09b656f00000c80081aaae4005a456f80003402236800aa08008ef00835c818a0801bf7006390800e08183b900065c80102bd0c400980800107062a5c80960a5e38003008004bd0c4b688034680d30002c3b97f800280bf02800064abcbc0018260e7400320d2d880004080034700a8008042080028302580c802c0800359008f6c80480800ae76726f4803616260800c663baa40070080029300f5c480aa0800a7b112e58801208015c11e5cb4812c0801499003bb4803c02d2ec0024080723b0128d48072617c7800700800577002868803cbaaa1000262d9d4c002a02e330012a0801d5300347481b60801b31186a5083424e02ac004208002590800443009fd900020811b6300019c80de08000b508003470371f9003a080f31900033c8012121dd0003c0800d690043f8800c08002770b08e080020802821071e648024080150505b6e4800c,
  0x802b6f004ee4800e080007f01e30880460803457002214800808003c7154ce4805a0815fcb0003e88256144b94024e08207000540800d2b0276f8844e0808c47011a8480260d9520002e0c47c4009602278800060801e7101e33c80082a800c0058c4caac001e08040b701fb30802004a450004c08072a3002358800c56dba0002079dc600006165b9c00340809725005eec80180806c7300645c800e080345500092080220803b7b000414805008306850006ac80580801d710029f480c271c098001eacbf4c00d89db14c014a080b1bf0086d8802a080529300037c80b20800a39013470800e2cabec00760800d4f007098804e107a0c003e0800dc90a33f080060803e0f035f248004080230312aa94802a081a4fd000108801e0a1b1400144bc004000403426c007a080017bb59708813602c7cc05340b4684001203a6b0000808062db0009e08006,
  0x8032ad001338800c08018b303405080500287f0000c08095050021c8804c0800d0300780080869dc49c017a08002dd614c008010080002515a020802a05d9e4002a4a68f8006c6dc8600020080102100142080280800427080076d0047d10030080069d0287d0802c0b5974f000008805a21ee4c001023de94003005fa54008cd30724000a0872cc5000138803c289d4000240801885003d08800e0929d9700001c80100a16c3500000c80240589bc00780d983c008a16b9f0000c080279d0151f8800203691403d0031aac01ee183ad8015008011d1004b9880fc0283c0008a080045dae99f4803c0e8a540018270404000a021030006c08008db03f04880080a3258004c08016070302d0801a02379400280d131c00120803b8100fa6880060801727057024803c0fc89400420800ceb010a4080120532ec000c08014cb00b9648030,
  0x22edc001808007610058b4801e3658c0002808000490800067306f31001e46c5540104626f14001e081d7730000b0807e05636c0010081228f00396c802a08002e307a100802a0b12ac000e080058100d97081f6080001f16b354818008013df0031d480ae08001cd6b50c880ea39c48c004408940402da6b6a48002626b19c005e080016700f990808a92c28c002a0800949009a98802410000e5028f80804201973400740434a4005408019b102a824808a0807a4b00077880121d20cc00ae080ac15000328809c8a8c2000121dc4940016083118d0000f0808008ec3000100e09100044080059900bb788052080008904bc0c806e087db750000b88030097ee8002a0840b9d00007c82340818a2b000cdc817208031db00e2f8826603040c024c081c53b000884800a042bd000180800061054480800809a4575000010804c57d068007e080279505d65480ba,
  0x8006d3007e388018c78d48000a1c9254002409cb34005458353c00960803eff000b8880060817fad00221480a40c5572300000481e0037d3c015002bdfc0004080008308000c7a6139500060edc9000e401e8880080277e280040080041b030df880060800d4f0015cc806e080008908001250df8e100b8080a3010009f08114080002f59cfb8825a0de3ac001208003ad00aff0801c0aaa48000606b33400ae048c90006e0370cc00220802027000b7080b49005b8002a4b3eac000e08013d9012878800c0865a89000140800c081a93f0002688030278fa8005205136c02b408b1a402ee0fd7e000767ce894000601f7880002080612d0019dc8036035ab8000408f2d9700003080140800de700fe188040080008b08001bb12cb2900740222a00016080149902e5cc80e6175e58010e0800223043d8c807608002cf54e6a0800608001a308fcf48014,
  0x8b8d9f0000b48066080e62100021080de080f421001614805a080071f004c80800e042ac4002e08001a300f768801208018df000e948038082354001808091ed0115b4810e06e6f8004c0802abb008d3082ee04b444003208009e3bceb50801e0eec940018080cc91000464802e7b6c78000208004072736ac804e0826ee70000b880540803071005e4080a21f5454016e3cfbe000e40be79802500800517165738809008086d7000e58804e2f0ba4000208369bf000508803064f228001c5cce2000a24b6f2400202a2e94000a0809fa30001f88030066b280104080490d00206080fa080031d02c604807401bd4c001004b60c000e04e21800240800dff009e00802e0800dbd5e421480aa0203f0035402759802100831ec70000c8817485d7e0004608036f70017648078080112700246c800c028464008658000027e4baac00476ee880020,
  0x80064d06cb10805a08008bf01386c805c08000d3080019105a875004603085801a601cc9c019808005090050e4804c06dbe400427258e000125c8bb400060531f0000e08000c10461d480ee0b8b78000c047b2000200803277000b2080a6086f03700003c802a056280005608f522d0000348022032c100026628d74003c080c88f003214800478be5c004a082bf4b0001d0802a0aa4c403ac5f1d74002a9c2cd0003e088e24d0000a4804004e684005a08000e901c680800e08079070005d481f2080141b18da808054080f0e90001788018080ba5300510882a403d1a000080800d55048610803a51ed0c005c080020906b014804c080092f054ffc80021548e8002208001eb0081cc802402268c002a055638003208003a95a9e4480de0801c2d00689882b0080014b04f0f880b40800b4706114080241a4e58001a47c84c00428113c00082,
  0x802f7d000a68800607ed8c008a080009708001b7037e190024080094949c9e0803e0808eeb012a8480b80810b9b0033fc802c0c8d1c002e0800b7b2d54008096080006b125a6c80140824c590003a4805a0e72f80046208524004e080022d1c1fd0806e3400640186047be804480547f80138080768500a2a880aa080076100439480360c0f6801481286280060080102b36a15880480a8048004461d440002e07a7cc004e302d180006066804000209d5f8006610de9c0012835fb8007609ba9df00000c805c0806d2b00422c80344fc67400200801393232e44803a0800371031b48803c080011b080080500dd11003e0803217025d84802e3795d801040a5eb0001608000970227c4803e0815913000f0880941a65200080247de0005abf566c01740801e1701c7cc82680803bb901847480200800df36cc334805a4c2e800004080067f0026288024,
  0x6eba40005001efa0003a0801fb50373a48038529ed4018c68a4fc04da080006108001075f6151020a080405d00688c8024081b76100080c80727028b0001c080046382a1d8800c0800a9f03cae08008021af00088080283f0bb2c0804a4dd38c00161000011577200800602eaf4003e0801d3f017578801c226140005a0e61cc000c080142117ce14801208005b31545f08036080491f0416c4801808017bf022cd4800c0806e450003fc800ed84480002e08002c508003a1004fed001801ebc4005a0531c000420802573026a848012080191b068598803e934784000a081c180014080004706b4e0809408136b10000d880ba085342300027c85120747e00006097664006414aa5c006e1ecd90000408049970010f8801e68afcc000c0452dc001a080001d0800059d7ee21006c0808077009f58808e080079f004524815e19f870008a08003a901972c80060316700004,
  0x4b4948005a7b526400b208000c508fd60839007cb0002b4080ca930016e8819036610800500801f0f001168804e0f5e24001c0839dfd00009c8002080bcd5003700801803239000040d0ab8000c08357ad0000f080ae31ea440014487294000a0804111006e8880445ea3b0006608005bf16666c80065ee728005207db440056087f5800841e47e000a0080002f08002e32455e10062080317f000f4482b60806673004c5080060856779000324802408015bb0171e4801e49a220009e0867c6100011c835e08a72f700004880320810be50012a480761c43e800ba347604004a0664100024080539900600880341357e000021eb96c00240216ac000c0a01a4006481810c00140805921001c0c806408056f300468c806c0c01bc002008002872faecc803c08004430049ac8028086138b0000b4803c080018d058c8c802a84bf58006c,
  0x1fbc8402040802fcf037dac805a080e369002a3080f00801d7d0fa410803e084d95700013c802a080013701f000807826a5500082021abc003c039204006e08001c100ede880240801b25001450800c0478280046051d5c0014081f627000b248082080322900e16080381a35900028080041bade920805c080049300a118800402ee6000320805e4900fd548006090bf000e40292b800c04b2968001e0800fd9004d4481065538600128080017f0107f080cc08ceef70000588438090db8011a396ddc005a35e8e000467c73040012080090504aa3080420b5fbc00322d86c8003419abe0001808015b5008910803608000e3918c8480c0080db670001a480022333c0000a5b7b8c0012080345500070880b40811ca5002760809e099c94005e080024119825880060816a750000cc807408051df00031480060803c53023938804e039c44002a,
  0x800c6d00327c8030080294701acac8036019a88003c0807d8d006660809c08331af00061882c002cf1802b608019b1000f6c8084031ac400140802f5702902c80282fc40c000235f308001208003f100f42480940803dc102c154800208060bb000d488004080d355000720801e2652540044080b40b0042ac80580801c4f1b2c0480320803d19065608808e0817a350001bc80c00801b4f0efdb48054028554001a080116f026f308004080028d008928800ecdac2400c61284a0004808076b7007570849208007cf027f5c807eafb5b0002802cbe000b608003c70097cc81920800c611f63d080e8d1db40001408119ad0002488060080079f003548804008007b50449288060080058f0027d8801e080071f00a3d4804461c05400049f0abc00b423d7a400c66b6598009008004a900928880541ea110001a08018710037c48010080035f01efb480080809949001b14801e53dad002c2,
  0x85b0cd0000608026866fcc00101abd04001e06ad280050cdaa38002e08002dd00e994801879413c000208005cf002cd8808a026a64003608043f1009188801c0801b910064508032053f840096043d00000a08ddec00300800f0d1e212480180800b5d687f2480de080c455001020801e60cb9400600800e5702e4dc80e60800f59029428801205d794000c08039a7000eec8036080080505521080120c280400a00708fc00bc1d086c051c080051b4a36a48022115938005008028030010a880a208b13dd000044804e0802507037af880c609ef0c003608001e702a9a080a01eba6000060801f0f01a7fc804e33442800240800bc3007f508042147b34006c31ff8c000e080555b0007e880b208001bb03ab9c80121a3f70001808005fb063000802a1f233c001a08030e5000e38803404f5f0003c08003f1135b588012080001d08000a709d1ad0048,
  0x13641c00060802ab907a418804408021b5000850803601c70c004c6ea51c004214e3c800360809e47001cec809c2c09640006080c0f100025880180800f43001fc880181e3fd800140804aed000e50803408000a308000c7114a6900020804e53011dbc802a0805da30192b08028080023900a5608026080017508005b301672d008414a12400900808bbb00031c80161881c002160800e8703e3ac8276b704680128080061101eb68802a08125e7003364802a56e6f0010cc54dc800120cf954002c04a0fc0012080025154d68880b4080b99900077080460a227c001e080416b004278801e080024b00e874803208407e90000f8801008156fb0000a8803862d23800d828971800040804285001560804a07e8a4003608010bb016a60803c08028810009c88034b95b00001a080083f7b20b480723447b800a808026b30a51e880a808001cd63981880ac080026504a4f085060818a9d00052480e2,
  0x55ec64001c08033470360cc80840801f750055748014032e5400464cb750002608001393af39c800c08162b30000d4801c0807ded000fe4806c080141b002274808401eeac00120801885000ff0806808000e301d1208144116b2800f4093ce2b00003080da09fb5ab00001480160776d0002408743890000d8803202a08c001832a7fc00840373640018390964000c08004cd12d3c4802a171d70009408016b502d168802c0959fa3000010815a0801cb505139c81bc09a0a40078080085307c494804a0806ff500e6e08034080015b44bc68804e08016f700d4f4807e08011ab056ca0806e43d7340036080017f080020b081e7900cc080078b2a7940807809f709500001083640811d3b00025880140809509009a6080961c9c4c0012051010000601cf9c003c08001512b0cf480100801fff02655c802c0801a51000f04805a63b860007608028bb06ecf4823c093bf2b00001c80b401d2640028,
  0x1b80b8007e081ae670002dc800c080064900d8cc802a080c95f00315080242d4a58002a976a9400360809cd7002f88800603404400120801e2b000a088006089528d000114800808021dd00775c8042022408013cbf0ca0003c082763d0000a880380800035080009547d539001e08253670002e4801e0805e0d000280801e0801a7d0025e4800a1b111000181c2c0000560804f7500fc1c801201f1b000220801e95031cd480240805ebb011e5c8018080007f0be16480ec02e4a400240802ff5025174812a055200003c08040db007ab88062a1fcfc0012bdb120004c057a38002604c24c005208178af0002888024080ee630002d080542376a802ccc240700118080051131ae2080200803821002ce0814208006410304ec82a24f6b58000608394030000a480726ccf68002e6866dc003208008150d80c88030282d88005207077c00120800fa707f380803e,
  0x5ef0dc003c080170f007fdc800608056ad0113e0800a9f53f400380800f29266174805e08001333f2a608054097c3800300800fa1126588801e2781fc006208015910010a88034080008308001a30591f100202ed890003408000d391fdb880500b9bd800243e2a6002440800329011e6880a808044d7007c68854611cd24005c08019b1000adc801e233e5800040805671005ac08024080030500ecb88036080394d0013a48050094754000a0800139015168802c079c0000180804f49007930800c204d18002e33c8f4000c17a63c00b628e6e800ea080174100573480cc6a988c001c083e45f0003fc80180802c2f0044948062035b4000c6080043f1f050485520800c2507ccd080060f010c0016108858005016efb80052081639900039c80440800067080022d0549d500400802ddf01c74c802617cec0002e02fa24000c08006c5004704800c0801ad701080c810e,
  0x143a84002075edbc004e0802597013fd8800a080059f07c614801e08034450064c8809e295924005e0800a6f0157808044080279b02ca3880480800c5f001348802e080930b0013bc80660800dd300dd4080328b9034002a70ac68000a0800cfb001c8c806002435400ba029940000e27054401082412dc020a080107300110081f204fcac03721535480006080e63f00010480c6020d20001608000b308001fd06af2d001ebdcb58001e0801a8905f604801808000c5cba384801e01bed0003808051b90028a0801893485000040803b4503ba78801e035d9c00064915200024050b6800540800d2b023c1080140803325001b98810089a5580062080457d00262c8126106c2800280805a3b000378821c1061d0057e080f4750005d4805208144c10002d080143bd05800547d5e80001c3b0fe8000c08001d3020bb0801e0c12240008,
  0x8001fd080030104b9c500a20ffb080016080010f08002090a25c5004a2d05d8004c174d20013a082b76500007480520802ce3002aa8817608331c3000094809c0800251051acc80d608000290cc708832008015bb17046881320803c89039f948004080189b21daac808c081bc5500020c804c0800cc70e8fbc8002080e90b000b9880120a189c00c003323c004201f3f0000a0fd3ec003608000e90140d0802a0a4738700000c80260800335004670804c32c298007a084d87b00017c801e082e9750000c8805e0800815112fd480c6125640001e0ea7ec000c08002c508f25c801e081c5df000330803845e840008e8d567c002a085d70008a08004eb0608ac804e1f2de000f0080100f025bc0803c0432d800a408003b923e700833a15c534025a02d448003a08e644f00003c803608230d500130880380800277013c18805e1ff3a4002c08002230800407010bd50028080098505316c80ba07f1100006,
  0x201c2c001e7804280024080dac9003c508072080315d00ced4804608008f90c3120815e2b74dc003a08002d7023b50801a08000590b040480040ea21c00480b7dbc003608001a500c7f8801a02d8b4003c6d2e24068a024848000608071210002fc802403c8840028082e3c100012c801208015050863708036227e2c008008063c50172b4800a0802e07000870804401b248001e080041900e9a480826e8ff800a408ab6bb000020801030af8000060800bf501013480140ca3135000004806a746d78002a0800db70158048024c6ea0c00a40d09c402385fef7403427624e0004e084727300048c8246080006b4fd1a88012744cfc00261473c8001c0801051001110802c349d68003c080016f00d00080164305fc00301f92840014d5d26400100516fc000208024f5006338803c1c70f0003408399cb0001c88026,
  0x10762400460802eb70025f8804408007bb650120800408a98ef000048807a0809413002f24804c0806f4d00b34c8018021e0400080e415400300822d8d0000dc805808002b382ce3c802a10a1a8004443642000600806e950070a0848608029f301127c83ca0800f5302c0408074362918005e0800313005acc806608000e50c82b0800e30a5f4005a0800a67012380803c0e8dd8001608000a708000df06ab6d003c17dc0c00200802ff9003b8c800c2a3fa4003a47acd800446aef500004091ea3900001880060801105004e0c80721dba88001202724c007e08002870082088042080015d08001991a910d0050080118316b134805e0800107801a6880d808183650001c881820802267000f6482465880280058020058021c08017b9069c30800c080025706caf880060800e5701da8480a408014a1002ad480300802135039314804e08013af0018c8802e0a392c00326d4fa8004c0808da70002d0800e,
  0x208b1000ac0801d5d0c3078806c080211308e860803208024790007848252086cd802280807bfd0095f8805e080144d01248c8048035a0c00261521d0008808005bf0047a0800802cd10000608061c9006a24800a0804bdf0024f080240803ec3053658809608ea5b100006c80323e96c800360801ebb0040fc801008564b3000054800608295ff000b40803c08227e3000258805a48123c003c081ee5300012c8008080065502a2bc81963d39e0009c8dff1800786fe11800f20dc1fc0156080214f008b2880600800a4928a7f8800a082136b0001a480120b8350001a334dcc002ecc7c20000c08010f10062288006444f0c0002080662900a9d88028080061f00430880720800fbb00138c8308180a9c00caa4bda001704004c0017e01effc002a080a82900687080320800eb102548c8046080059917f580803c0808ef70001c880080833fad0004e880700805e13029d188092,
  0x800137050f3c805e61245000360804f81023a0c800e1de4c8013e4e406c00040803d3f00498c803c08000430bf5bc806e08011690d5290803a080048b02837480620800301025648800c08007d390d5e0802a08013450486a4804c080058171a4bc80e0080124714de2c800a08001910c606080629c7b940058019974001e08370d50000f0805008412db000410800c08007790a3f78800cd0e92000a6113a3c005c080262700f6c4805a02bee800ca080085d0069cc8018080001392f15480560b94b800c610182400fc080040900472480a60800095080011b017fe9006eac2f4c00a2c539c800524d16fc001a080038f1d0c908208080099b0a42e0806c08060cd0105d882480800853129f88806608801370000c4801c04a9640060c1bd74006e080529302c9f880045acdb0008aa4199c000808078e501603c80226613f800a20800a9f00299480140ccb7bd00000480280801a931ab854800e,
  0x3995001b4080003508002ef118ff90062ce7e2400f0730d54002e0270a8011008027af0009388028db5538008c0800c6d4787e0803c08068bd003c28800a0e5434003c0803209001f2c8020080561700bb048010080753b001074805401c3bc000c08027b3013314800608000c7013fb0800e0865c4700020c804257fe90000a273e0400260802e97009490808e080cec90001a4803e0801feb00092882261da69c0006068e8002ac08002a1012168809e08020110008fc80480f973c006008022db01b8d480ca9e7f78001e0800139014dfc838c072f2c003c86686400460800a4900f570801e0800fd1017ae4800e080503500ff6880340869935000090803804e98000040800fe900193880f001f0080014081f65b0006d0800408002f50054a88014084036f0002c08042080245f0316cc8024080239500ad84801e03dfb8003c080013d8587c083d6056334001408024df0039d48030,
  0x80025715940c80060804d3300929880600800c070b2c8880880800a3d41df48800c0801f91158760803808079ab002a5080400cbe5000380802263004580809084c6e00082080187d02ffac805c0f9814040201e6e0001c0803bad00d0c8805008043ed00e578805a0803fad0014fc800408024dd00243c821e4d4bf00058064fe0001225ba5c001808952c00120800ab52410c880aa97b5fc00423dd11000100558f0002c0712e8000c0801655102ac08028081910b00195080320800e4b0030348118080430f000f3c8066629130001e08033c1001b0c808c08012fd00166480acc941c4047a080046312f1b08014080a59d0001b880122bdecc004608000d35f2308800208000df080015b18f31d0016c03d68002621e40400b4d4371c001c080325900078c80680808699003cac80420413f800420808bfd00ed5c80780808b210003a4803039b17c01180801b9d0b3e14810a,
  0x20da080078080078d0800923001e490428080215f0f31a8832805845800a408004a30037c080289854d00012084995b00039c80268df680001e4f26bc003a090210001a08002ab0738bc80c408171e50000b48072024ff0001808012711bc90080149fe1f8007e08211df00103c800a279ca800060d7dfc002c0800dc9138ed48060911f54000a1412700044285c68009a080011b00f4bc80aa0829e33000380817808a48bb000030810e73ff74023a40aa00014a4ed3a4002008001b7080020b070a45002229f118000e0805171020584803c080183501b21480240812cdf000bb480644b06b4001a08299c9000230803058657000fc0974fef0000288022088db7d00002480302255ac003802cffc001e0803d21002ac880360b72a6300000480ee080076d0050a080320800b9b0044d4805a0801a030073288096080425300215c8048080055744a074801c02772c0020,
  0x800a9391f968801e6358a4003e080074f005fe0802e08012b32421248068080015b179e6480120801c99014a7080160800e4b085fa480140800c6d0017ec802239bb98014413581001be1c639c00100800551025ac4801a0cce2000ca08005119b0d3c814c11d8b400883d67c4004e181c6800c00823de90009d8805a4dad1400303b5644010e2cd8b80392080035509bd6480120891123000050801e0807e2900341c802208916fd00009080260800b7b00430c8034893844007208180e500262880020803571001324801e08001b108001cf0458f9000a033dec00322d3e800018080062f00269080421ff324015608005d50045a0801c080027702c6288110080325d00059880243d2880009c082ef030005f880400801567002028802a080020905015480c008021fb10620c80020817d4900059080280883e0004a163994001e67d050005208001df052bfc80500839667000104803a,
  0x66e0e8005c0800a9900e0f080760800509015f3c80e40803e63009b64815602757002dc08006d300358882e809d8d800180801f67004a288020080103903a478804c080022d14604080260800bb700155c803c01ee2c001608013d900195081224c7f0c000c01e4cc001209137000649b4d08000e1796e4003001fed400060803145014800803c080018501bec881ba08000e508001190a21d5400e32add80030080005308001fd0309e900760801d4102603480025d6c2800123a294c00fa0800ae500249080c0d86f900066080556f000ffc802c5b0f3c00361a288001500802c3500326080e212222c00c60800241072db0811608004814651f480a2080715d00b420817e0281c4008c08390050002fc806401fb3c00421e3fc00026a36a8c005e08005c938b5488146a183dc006a08004eb0030a8801450e610007608000b508001f7023b8d00322244200064,
  0x8014331f7430c014586fd800300802cff000aa8804091396800b40802f7501bd20803e4a4bd40012080013901ab00800c08007270079a8807608d424f000024802604ee30000c080019107b42880a60806b9f0002ac803c0e63dc001a09093fd000020801002aa80004a080e3ff0042ac80061d6e6000b2567ef4003612f030006c0800d3f1de098809ebb62ec011808059170118ec820c1f454c033608009493d1e48819e088584100001c80060800641067100801c05ab88003220e474004654a4b80014252d10002e04476c000e0818809000db880a008001330384488078d48878004208038e3008a54802a852e100012080010d1547c4803808019ed07a27c803a06b478000685953c000e0fa300000a6d5564001e080281f0c1ef0806c080074f06fd38802c08000a3364a80800630334c00280817cb700245480c0080004708002770925d5001e,
  0x833ac9000534802408009e30e4bc4801e08001fd21921080c008b99e1000030801a08de00500001c869c1f94240162080cb29005e40801808008410dba3080ca374934003e0800373008900802e4104cc000e08001250742b88034a5d32000186862b0007a0800e1d0366648034078d8c000808002f97089c4804608001e73a0ea880200f5f38002e65f55c00180800c0b8c50a480481e002400060800287009ab08018080510b00126080420801ad70ed6fc802c1bf08c007c08601d30000cc80b6586f600076080115f00b97c80360802969000dc8801244091c0002081763b000220801c082153f000528816208003f102bb6c8006193f98001e183f6c001814c3f400720800269036b88803c086237b000030801808002f90b4660802008002570a132083d008088190003c081a461ea68000208023630113d4800608038330624b8806408001c181ea60801e08002dd32e974800e0801b7f117d28801c,
  0x80040f0063a08022078dbc007a080008b08000bf5ba6a9001e080008308005ad04789d008e0800b118a72f0802a0800b15a60b3c801e6e9ac000cc080079d082d88803804dc180006080121d3194e4802208b8d8007e01a3c4002603f5e000700800a7bafadc080500810b9b0040608004471498000808411b5000188801c0eff100072c1056c004ea00b30008076e17001180c7ce000140804be9005168804e0811e15000164801e080010d062d20823a0802bf90ab4f482eebdb950024019c0700040ca8f90000602ee9c00247be2ec010e0802a4f00d7a0805008006c5010f40802a08036bb00e6e4802e019fb000420801d530265ec8006080004708000b5885181005a2dff3c006e08013af0016d0807602eee4005608018a713d768801c08021dd000a208032080023b05c84c8016ce091000120800125520fd4807452ae940036080444b000b78804e0800cb5001aa48004,
  0x3195800282800003c369b8c06c080f01d0001b080a8080002fd210e0804aa21fc40010081116700477c8080040a6c002a03c48800d20800e5909ff4c804811569400ca8960d002ba0b90883000004800a08013d50407e8800837c058000c227d20000c080221b0011d8808829cd1803ea08050a1009e7c803e16f7a800ae8cee7c00100800c2f001e848018a81dac00f60801993008310803808020b10051e08018d1621000060800fef00440c80120804297010c40803c08000ad026918813608006ad080079f0035c501863ea57001aa0805f630006fc8030080247d0216b4800829edfc002213207800800800c41009878800c0806da5001c90801208011a70010fc801e08275870000d0803a080373f0044ac800e08004d50524c0803008003e5a71220808e212b8c006208003050062008030abcb6001620800b3f0785e4814a80d0880342094255f00002c8052080be790001e080e0,
  0x5ffdc020610ba88004c0cb1f00044080006b11f66881b0093e3800100bcb3800085330380024021cb0001e02770c0018080549d002aa4805208000fb549840811a081db1f00011480b40ba8f401320855d290000c0803e080388f009f4c802208002e706d68080140f3d8800462350ec005008023d50007648010082aca300083480980800d7900dc4c800c080298f02f5b4801c08002391a865c80780438cc003ebb14e000060439f4009a1cdbe000e009176000e219031402e20800481171828804825f1880044082746f000380800a35151c0002192bc8003008005ad049648804808000e90153c88006742b74001207f0e8006008177e9001d18801e0804465010eac80c4080075508988c8224021fa400360815f0000c03c4e8000a08560b900006c805402868c00380808da7003efc8004080015b2efe0c8056,
  0x186d6800200801a05001168805403ec0000dc0800cb90cc22880d20800139319ac4820a081fa330000f0803e12a47401840801c2700344482b40800cc70b92fc8010080082984944480ba0544b0003894b5600046080024100acbc8108144bf4001a08009a30280f080042dd1e8002605f3b4002808037610036fc805a0800b15024ee880020850c2700005c80123283f0001e055e44006009e11c001e5537680040d548180008080047f00eb2880703b0a18009610f35c00e666c17002b23e97bc00666a3480003c080338003a081723300152482c656cc08002a01b9dc0064080286700342c801e03c1b0001210a64c005c14ef0c000406b25c001a0802e1f00132880369dccac000a080019108005ab014ef900480d84c8000c3c48f00050022f3000b408ea6890000588076029d240294,
  0x8afa00028080f0cb000e7080620656cc003408024f70e2764806c049284003c08004a300a194801e09cd033000018801273d46c000804777c008809e8f2300000c8026036e08000a080dde9000f248092a03a50009ac9ebec00da01b8780004047be000f6080219701ece4800e080230b0104d88030080151f000f38802808075eb00718880300801da50007f880c008046250062b8807a0b50dc00f008062530142fc8036953408004c1a3fd0002c08001395b4548800c0d7f00007808006bb005f5084560814b4900017c800a080049d0125708008083fbb3000040804215290c00103fad04006c563fdc005a07ae500018080032900b3a080d208191dd0000e4806c081352b000f3c802c080305505b0c4800608008ad02260080300961a0002808007bb284a90801e02571c004825f56c00a8080051b256704802a1e8160009897ce700064,
  0x8748c00140249c40054080048b0299bc8064036594002c472c7c002e080091d08362880180e25a8005a0818d3100258c802a4492200012080050b01b8f480260800409023a50801203f3ec0040857ae4004e0849ef10000f0803e0582c400160800b3f0562688006080065300f03c804a04833803ba0806845003b8c856e089745d000018800c1683c0001896ba30004a01d234002808149a700057c802c0800df30013f480242701fc0090082307500038c806a1c3b18002a086a12700003c8018186aa400060800acf019cf8804404f000002202e58400020264880022ca7724002a0587a00014ab53d8001253eff4006602988800ee051bdc0014082ae6b0001e481380809d9f000884802a08063170004c0804e08336050003d480b20803b5f04bfc080200808cab002300805e08133f700168c84ca0270100108,
  0x2beb9c00580f288c0270081686d00024c810808015f711f424800208000c701aef0802a02347c004822061c001801b50c000c0801d4b048b84801602dee800301dad08009e0cb8dc007c08126710006fc801a49de300066040c5400c03bbf8402da08057d1000ed08218080028101b400803c0802867025c188004ca7b800048080010d6ef5b080360693b400560802b4b062e2880300811e6f00023881020f7db40016081d4d1000c18806e5c323c005204df88001e06c09c00240806f65000a14803e2cd77800fa833c640002112d90003c48fcc8004c0801085031740800c40f068008c080204d0022f0804e1a2a0c007c0801cb7008d9c83440800dfd0095ec80f0081a6810013248324054acc00880800b5d00c594800c08174fb001b3c8002305060001003ed0000300819e7d0021608002487b64007c,
  0x972300002080353300a7448022080fadf001e1880d8080010d00dcc88044cd9f90004808052ff000c8081240829af5000dc880601e77b8018c0800e6b05f5e081200800b51030c608032134f740024080051100cd34800c08008271165fc805835a7a4000e08002e304765080a6d3e264016e080018d0183d8800e021f7c005a080067f01fa38806a08007c90eefa480920eea20027066f4c00046165ad4009e08025310077f8804c08033c10064e08038080094d052cd081684d9d200028080d51f007ef080300801d5305049080243fe088001806b56800aab42e6c008265e92000ba1523dc003808049370019848094080103901d1e480060801c2b0041e880020800373004a9c804819269400060a7818000c091113700005082aa23ab64028a08137d50003f8800c080035f080046900c13100400ba570009c4c8078005a0a4ab5900000c801a06a4f000de,
  0x8871b40372326ec80228080e76b006c7880140682d000be9071ac00085354bc002a0815f97002150801206016c003408000ad0178bc803e041ba80058066ca80024080565f00279081ce0909fc000e05475800060804b5900367480180801d350993bc8072174848001e0850a0100004c800c02e61c00ca03ea900024082bd0f0000a8801401f4c00024080031d00504880427531f4001e08004250e1c58806608001f700845c802e08022f707833080200393500048199b40003c09a2e8001e7d0f9c00b227ab78004a042cdc04c0057e7c001e0800a81005028800e1dcca4001e08035dd032380802208046f900200480020801d63009e98802a090840900001c80d20805077032a40819c08001a509424880ce38aacc0036080008b080013d077e01001c0800283309b28800c1ae8f0002c19e7d800060292cc005e,
  0x8005bf0062a880ac08013910d377082060802947000b9c8252051bc002460807589019d2c80180805d5b02ba24800408050e3009cfc80020825877000928806c08006cd005660801008007cf009c008014ade4980126080d4f50033dc8010063ec4005a081fff30000d8802c092c60008a0802ff500067c801c080095f00513c8072080026b009630803c080398b000c48804808106510006488060136fc8007208019a901d27480d208036350028e085001738a0001c0806c2b000a3881f408001e72c0b40800c0802405002ca8806443c9e000260800b471d5abc80420805f95006a108052069474000cb2b8f4002a0804c93000300802608096ef00028c803007df8c007808decaf00001480280800151038acc805c33bf8c001e048c20001c0710e800440c8260001e1b0fac002808024bb0010d4800608260ef000228800e3dcd0c0082020ef80060080023b01f188805615edac0148,
  0x1a289c002c08024f702de3c80122119e80040027e5800240801e2500e1f0803c0801f9102c9e88002068df400a214e870000a37e2ac004ecd4e80003008008f5a6b120805c082f5510008a880dc0f2010000c0807b5500df688006080046300acbc80260801421014d40800abd61ec00182ef7f4011606275005700815ea7000430808e1041e40018ccc24c001a025010001008003010feb5080481db2c0002ab8a2ec00320c59a8006402c7c0007808025f700a530802602f2ac0028415a1c007e08021e50013088054080091d11d630803804dd200034080e7d70056b8804e04bccc003e080134f000e60800a2c2b6c0044080026900dacc8034080042501746c80c008001d3040e3c807a0336680046d7ce8c0096054f90000e084aa5f0001b4806a08032f904aa00802c0819a3b0014d880a01672380050,
  0x45016800062311140048080003526db1c801808005cf002fdc80bc0516a4002a0920149000010802e084c09d000294801245e9700078198d20000e0812e410000f4814abef39001fc080174113eb88805c08002770095808142080c839006894804208106d90027d8800c08162ef000120803e08001f700b44480460803653028c98805408038570049b0804808001a3008ca08066219d2c0098785ad401aa08fc451000050813e082ee0d0006948036be32080066083da03000434802808015c506a3a480180803c3500294c802a0800af3046668800c1ab6b000c85dd1e000820800493008454810a08201b300012881b0080457700f93881267b8fe40010081b14f00021c801e167880002a088e84002404f2e40006d7d1f80108080363700c498805a04d874002a08127a30003c0801e23247c00080289840004082d6b500075c80120802ce10024188030080ce510002b8805a,
  0x80298f05fb188034080660100129080201c8eb0003a4170cc007a0805cbf02430880220804b310003b4801402815c00103e8f74018e02c54000600804ed700e8008214087ba0d000078800c0806253000840807434a45801740357500180081e6110003d080cc0800bb77dd0f880100800abd54253880180805b0f0005b880481dbfc8006e080011b02cd948028081619b0003fc80200804f19003c448030080037100ac9480522feae8000c15b8b0006c0975a8001ec141b4003c080a6e70003e4800824f784002a08018a700f200811e0303e400600a1ed0b00000c80ce080f847000a28817e49f554015208739800b408000470704e0821c08007db035d6880781e926800b808199cf001188804208002e7005f6480f001ca34003e0841c750001d8802a080026b18809c800a0801f0d01a28080bc154a68003c08050fb014f3080340812fb300022880c802f1880058,
  0x242b08003604749c00a228cf0800320800e271bc074800a080114701617080e012c53000124508ec000c0bb1e4003a3973e000840cee0800240800dd52573d080e4c35bc8008c083f50001e080ada500043c82e092fdb400140805363000584807662af600044080028d02573880460801069350dcc80320ac148000a22e87c0012366f9000180800607336f00811a2d0ef40032d72a6802a60c2743900000480ee02ea400050080337f0116208028080063d55cad0800238034400c605b5400052638ed4005c043e4c000a4455f000080800161080071300a7c1001208001018cf01480460806751004830805a08007452558dc8030088cac100009c80fc0801afb001eb483b608eabf900002880e4080004f080013340ac51002e54e2d4008a024c6000080808d9b0003708070102bd000263e2484007808002efb13604801e,
  0x229380026045ed4000464fdf4001a2701a0004008eaa9f00006081da080bb97004adc80420800e1708d7688054080002908001911e8401005406616800020fcb8c00420908bc5000050807614c0f4000608866770001088086589a9c00dc080002575018c82e8086a7bd00015c826a08003730be230801407f28800180602f8002408003b96cd63080180fe4e0001c080637f0003188006080f455003c2480200236a400300810ca9000ff48028100020b51d0d48038030184002e0682e000a402d3c800120800683983024800a02d06000c0080142f127860801217e28400e6080c07d0005908132039acc0118080064901766480680800c3101c5c481fe120550005802bb60019e96be440176067d380052c14cc400680fe1ac005a0801b371093f0810c2456b8002667a3a400720816a95000788801c08012bf0b73f0800c,
  0x5548000cc39cf28010296b14400e806f87c0024082c98300015c80c008d09c300003c800e033730001218c6ec006a2959f8001e21c9cc02b821d83c00721ce5e8027608011ab0097ec802a08002ab08002e7041d49003e0802dd300187c80240800ef9001ebc80421a2460003c080102b134738801e0a7b3c006a080051b220218803c08000530a6860806c2e2d980006080329f011ab4802408005150fe574807a0cc4000012080010d01be54805a087935d000028810e01fdec019c0800d03002964803803cde4001e08086c500210880a008000a70e8938802a0863b7500003c80140815719000154851408d05e500003c803c205b84001e037f50001209b55c014a0807d63004cc8801408040b703af90801608004b1004d1c800e080d481001bc880ae025f54000402cacc00240ee2cc006e10e2e00024080029317f1e8804e080e7550047b4800a,
  0x158d1c0018080032b00694c80360800751006bd880a608005fb00b9948036258cf0007408017c90016888082080035f080044f0169d500180800815003abc800c16989c005c044dc40028b5104c01c21c8990000602760c00720804e53001f8080bc0800713007148819c093e75b00003081340940e80082209ff40066020dd8002a101034008c2316d4002445e0d400120861dd500004080100801231009960808a0aa37c001a078e9800be08019811ee52c81f80800b8d002304835c453f5c003a08004630c42c08036b478cc0032080008b08002a5040fd1006c036a4800127a44dc00405b416c0036080715d0197e88020605248024cd08dd0000aba5bec002a08001b732db88802698005c010e0824dcd00016080040800acf021f18802a080007f0800133032275002408005a7009204800208002c50a92e8801665583c003208092150096088054,
  0x84f54d00007080b4024718002270b8ac0222090960006e97c5ec03a60802dc702098880600808fef002a48804a0895d2900001c805a426f5000220b1dbc00300330cc0018c8d63c0114080128f00119480e008003731325b4807e080800b004588803c08001990dfac0800a0805c4b01cfd48030041934000e4d009000660800f590093f481b653d18800100801a2d2055d8800e0830203000074810c08023c5021f0c80140806be100033480760800b035c343080240747d80018ac9b18001e06fe04002a02fd78001e0822ccf0000b4800e0801b55002c5080280800a6108c2208036038cdc000e080065b76d218806a08001b708001c900e425005a1440f00038645ce00054031918028c7d4ba0002c0212f803061e88640046084db000602978d0000608000471dc34c8032021e800096080102502425c801e08006c50874d8814a,
  0x8034f100059080180800065080046304f1e100a0904aa00078080236b0ae4b0803c08390a900022880380806f790012b8804808078d9000208832808028310026b881fe08008db5326d481c80803c65033d2c808c6f28dc011e08001152f4d38809e0833b6900013c801e0a0cba3000010800c049868003c9b4740000408b0977000018801a0af6cc000a0ad9d000860c41c8300000480460800bcb69f5b8808a0802051004404804e0801021072b2880120879fc002c08002e34fc6fc80061e5a200034020b980014218bd0000c0814bd300036880ee12fffc02d81787ec00ca0872409000078816a080085100293c810008005092c315480323f05e0008e085599d0001a480c0409e24027e071d6800162b977c001a080118d090b38801818c358000608001a32b85748004080114700c8f4801208001330648c080a402dae800100803a4b0025f880360800a2100474c8032051968003c,
  0x80032b00aa8c807c14d5dc03e408004a9026fac803209484000120801181463394803c08000290800049056a1d00360800aab1062b8801210e58c004809f98c00302849d400c00800445010ec4801c2d3ffc022808007f7012e0480c63e2a1000a8080002b080014b39474100020800515096dfc8078080906d0021d4802a080972b000178801008a137d000048800c0d9bc000a830da10005430d3f80038080622100de88800608115a90013ac80720828ead0000888052452f04000801ca8c0054080952d001cb4801e080c7fd004b708024043708007e04a26c004c080003509aa4c805c30f8140150080acbd001f0c83ca0803b0303391880380800ed50011c88030057928001c080017f0bf40080aa04b49c00a0d307ac004a08059f5008d888022067464004206b550001a01a48c000a697f08001e08002e7080031d01cc150008080050b0487fc80600800cb3007c1c8036,
  0xdf09c00c006133c032e080030100bc58800e040da400c424146400564a9f98007001e5b8000820af080018080564b0065c880280c265800420800959001be4803c08001e700d0d48002041048001208002a524307480120800a6100ca9080821f6dc4001e0d5150006608046c902801480c0d4c964010e0804ecd00568880b027f74800460803bff00045c802a0801cb5002d7880f808122d1000268800a080046901328480660379380014080023b4d84b0815404918801e00802be700bb0882a20801e4f03c854801c1bf3fc007a6746380004057a5000380802d43051140804645ea9c000e0c08080066080042700c47c800c08013df000f5c824a0283e0006008065390007e0803008004e1010c8080083bafb0006c041518000a083b7d70000e4804a08055f3001070804e080206300a7bc8022080001d279210802403cbb80032,
  0x805135015a78852608007c302f3ac80b60800ad90062e0800a080194906d134805a080701f018828801a0800c5f1abf6c8082644e2000480800829008550808427a6f8002c0803b8100961080340800c9d4411c8805c799f30001c23f5c8007a236b4c001c08604c0044143cd4005406617c00062a1a300018080021d03b48080a0080008b0ab0c0803009876000680800bc30015d0806008000a30412d0801c0800ef907f6c88342778fa40474893cdc002008011ab0016248006044f2000e4080351703c748800c080186704fd808054032df80010973d58005c081cafb0013008058080017508001c901833100020222dc002e08000a301a73080422b3494007208013490158e8802c082356f0002b080121a0a7c000a0842d2d000078806813c55800060860827000104805a0800fef023438803001c828000a03cd74002c0462f40198104564024c,
  0x80686b004d6080de0459d40262039120013a6fa8340082061db80092080071f0397c480820806ae70099c0803c0800295092ec8807ac623bc00e24e31b001860f6b4c001804e054002405604c000e0a9a90003caa95a8002408022310057b080220800de50060e48020080134900c64c805e0863f8b0000908032aeea1c004607320000861cc3f400068a23d800a2457a2c009a536fd0002c2d56a8038e08000e3012a448006087d59f0000308392048a3c002e3c2250005606db1400360800e7d12db98804202eb1c006410e4740116080028d19b520801608073930022ec8032171b500004085493d0001c88062080285b002f5480820800161a0a580803c1731d800140833e63000520801e08067c1005264804612e4a8006006f8b8007a080817f001a2c80122576c000c0927d400054,
  0x271f80012080addb00015c80740800a970534a4801608002570800419007da1000ec75fdc00b40804bdd0034fc8004181a9400380843f070002a4800634a2d8000c082cf7d0005c080767ae554004e0329580018080628d0007c8804e080027773aeec805408007450657e480360805f33002ad8801a080892d00045480e408001cf02959c802801cf1400a20809cd9002838803608028210e3394800eb60ec000100f8be0006011ece000300b358000500806b7500cce080ca125184032a08000a708000c7327ca900504f257803c408006d9112590801e06774c002008002cf24d22c8034cd61ac00120805e69000618801e08000e3080026b0dac650002080009708001af1bb64900820809b630022d4805a048a50005608117ef0004ac80240803fcd041c748060298ccc001c12c5ac00689eb06c00a84b35fc003a386310004a051c94002402179400ea0811bc90006a08060,
  0x296980000408b1b80030080015b01c908809ed26d0c001e54de20000a087ef8300006c80560800e21152ae0809c08013df02a698801203de34016c05016c021e500110000408000e508002a10130090014080040f0056c08006082b3c300029c800a0801d1b0066608054082728d0000a8801e075a14005c080928300067c8018404c54016203ca3002a4080b6d70001f88090c922f80014082d12100010080420de8cc00dc0800e9b0132b48012064c20003c08006f700448880240a00e00036080271900c5c48104080044f080045d009a3500e4080003b08002691bdab5015408003fb011ae4805c01b494001603c3780060026958004e08005c97708ec803c0800f6b001b9c805c0616fc0018628d5c00600800c830015a480be070260011a06d7dc00380330440022b043d8005c08003e5091e8080300fe66002d021e18003e4a3c2c80010,
  0x8000b3017fd88024027b500040080015d015e7080380800d69013240804608002950404ac802008212f90001c480280806863000d14817024172400581110e401d60805117009c58808e080cd15000474800e080a1e30007f08046065a9c02c60818b59000128818a08001af080045500ce3500380800dbd00b6ec80061c9288001e082a8fb0000dc80120848ca90001e8800c0473b00058564720002a01d13c00ae0818073000750801417e56800040ae780001a08131b30000f48028082be5900033c80561887b0001803c5200028617670002408001c901f7e8800c08000c1026eb0802401db9800d8091e66d000048833c039600006c0802a8900151880200800355004988803c0a2290004e0890440046081d9c300061880ea0806a6700044482ae080305b000c088160080026500d578801217cf64000808d5f5500001c802e080153701bb88802601b254001e04b0400060,
  0xc38d0006e080059568c494803408011d1247d64806847707400221ff54804201564980108978e880012080009d08000bf0615e5000802f29400183284740016080973700cc488008080380502a3988024080315d0019c0805417d728001c100000b7890608086080709101b6ec80723169f00096040c2400e815309c02a0100001f08000831f797d000c08c726100002480421a3628000e08029210007fc8018080fc730018ac80d204bc680004742560001406bf9800602f8cb800460805b67000fe4803eda7050001601cf74000808131ed00017c8090400d54002e0800ab520bcc882a0080024b013ea881e253567c003caff9dc00280fc1a4003c04f554001a0805243008200803c06aa6800b4080055148f620822008005e703a860807e080017b08001eb0133bd0086279e780040083224f0003d8800e08002c508916480a008f8ec0002,
  0x3f404003008010790022c48732551390008a030a0c0022080094303d548807e7ce264003e167c8000602221c00090080d2a3000260800a07d28c001e086ac0f000090800c09c8e8000e133174004608055ed02b650800c080040715a068800e0613fc000408170ef000c3c800c080085100f7bc80500801c8d00bfcc80580804e0500e55c803c08002390f771c80020800ed100e8d080046ca578000608000ad08000e33457750054080134f005b748072575d90007208006fb003d1480120e5b78004857e4a8008c03f3a002140989119000018804a3b2564009c6bcd8c049810cffc00f408000e908002b301b445000608018e50018d8800c950bb0000c08013d9006df880300823b1b0001088084080004f0f71d080ce8baefc0016082069b000b28802004f138001c4a87700002081f85f00022480241000061029aa4803001e6ec003c01c93c005e,
  0x800acf04341c808c080585d001214815c0808cad009cf48570080e70d0003a4802808001c11625948030211704001e86fc40000e867de4001e0348380042080258d003b748054026be4002eb4d3e000142dc6e800040805083005850802c2e20f800463019a40036082f10d000060804205accc000e081785100094080760802527000744808409fe940060ba2b1400480823b3f0000b4809816a0b4002e0832d5500009080e0572ad002ec019ed802b208005511a8ca4815c057384018630ef1000140c0748000c9d4590001602a9b400b0024934008e70e978000c0402f0001a062d34000c2e322c000c0571e4001e08000c7012d70800c1592680024080020b02c33080043fdb18007e0ac2240062041bd8004617f13c00140800ce300196c8064080068300609c802c,
  0x8042cb040b80801608000b508000df031c15004202fc10002008072cd016d90802e0811e6f0000fc807a0802c17000640800a080a355000a14800c0800527002f6480b00b7c94000c080635f00292c804608018f5001590800218571c005a7f38b800285dffd80002154a5c004008012310cafd4802418299400540801b6b002fac800e080b95100015880ca080aa710008048054039054002a080ac3900016880660804fcf02d7a4809c08047c3005394821c0fc7d405220629b8004e0800977232404803e1ffcd0006c258a280034080266900add0800c0808ddf001c388018080050b007c98805601c12c00240b05040078080036d203bcc80228b6920000e0800d8500da9c801651f798004808021c1000fa8802093a948000a0f417c004a0802417000fe08016534e7c00200803d370031dc800c26ffbc0010080038f0139d48026080134f0110908096088b1d500004c80f4,
  0x80005908004250bcaa100240819c130002988022067af4000c04778400fe0800c5f12b8408004a9180800060803b7b0007ec8056080027720f30080580802da10a97d080963c903c006808136f90033ec800c486974008a07215800461f9d4c0276086475100003082dc080018d05d2e881620ab7ec001416a7ac008e080031d01d970806c01b1c800380c728800460f093c005008035ef00629c805429de2c002408683f500004c80405bba2c002a4f30f80002040f640060080f2b90002d4800c080026900a21c804e070ac0003408005db9ed888800e08006f1060aac803c08004c706b1c48040368d6c002a08003fd00bc7080140806e77007648800a080a7950001a480540db0b4002c638324003c08002f901fe2c803c08063eb0122e4817408002cf03776c84680800ed51a0aac82b20804aef0004788004083647900066080140803e05012968801e083e9c001e,
  0x132f6c002007951c002e2b4fd000181969e0004e080c0f1000a2c800658d02800181ea728009c08032150005d080380931bab00002080b8080f60b004890807e08000f1b46d4481700f4a140066025a38010c08002c5119eb0810e080013db4b22c814a08009e302fe80808420740800440806661007d30801e080995300068c80f60803ab7000ab881b4517620000e66667c002a08054fd0014508012af394c00c00800cb3028ec480161f3da00048069b70005408392cb00037880328fc38c005a8002d0000c9a2e78001609e6bab00000c8024023004002a184890006e0bbea4002222e9f000fe06a21400f0ccf38c00c4080092f01017c8164080bedb00042480be023a7802e408004fd0aea6081ec184dd8007e03ca04000a0964abb000018801e139644001808020b100078c8048515ebc000e,
  0x72887400360800281007e008014080132d006c58806c0828ccd000500800408018c7002ce8803008000590800071131b39008c05e280001c0aae38005c08009f70155508024080135d027328810628000056ef154803ca260840048080059f01d5a480320b3b3000c0080026500797080ba080052f04f81c81d408008210824b483300803f410058e4809005f5fc005e0801b73006e58803c15fd800024080151f00112880380804c1500078880a68a98dc0026080195b002ef0805a0a0774002232f29800060800b990019a4803c116fdc004a021260000a6e712c009e029450000a6bc754005a0809995003c7880365ce26c00082c9d4c008e229ef0008a04d31c0048082c93300006c8042b807b8002a080aa81007e24801eceb548002a080006d1117d4802408000130ef4848032052dc800580f6e5800200801f1b0095d88034080069d00dc20805a,
  0x229b000420819dab000aa4800ea9ba70002437a038000a4b366c003c080219500504c804e0800269008640807a0853640058083f22f0003cc820608001151f47d0844202556c010e0f3b1000303bcd90005a036a440038080e525004784801e969530004603f294003208718ab0001c080062efe6400700821c5300053480a2080230b08799080a45fb8b8000601c0cc004008195df0021e4802c55f504004e67e788001c7bd4100006080b22d001f8c800e2b4cc80046080021d080059300eebd000e085fb0300004080e40800b6f898898807c0816c2d001500800e1028e4002a195eb0000a083fa2700003c8030080040f01b57c801a08000d3080010d37a76904240803c1102ece0811c082169d0002d883a208057af0015dc800c0801231002134801c08013670c41c4802408017ff0235bc804e08006790086d08006080f8e7001cbc80200802e790011bc8016081609f0001388006,
  0x8025430010bc808a0810e470005d0806605a6fc00180800115056de4803861ee440028a18dac00381c244c001846b17c001c0805b0f01d07c8038080177b001a14834e0800cb300887084b6080065b14477c80040800175701eec800617ff70002a027ffc006608004e19cb9d080060803ed7000654806608018b30033a880b0429ef800060848dab0000bc800a7d59080018021ca8005609c334004208012c10042b88064080aa3b004290803c08001fd1324c880620809b6f005a4c802208fffe5000030802004cb70001219b724002e0376b00024cada1800365e1f040066080008901bb70803e0803533009f7c83dc080050300e39480180801db7003f24836c01ffa4002c080118304db6480600811a250000dc80463ab6f000140800eed007918803c0801a9300f19080d2080a3790029a4800c080040f0805948016080e8a5001038804a0802d1d000c7480280a41fc005a,
  0x52e27400644a1d4401fa080658f0148d0824a079dac027e08d49fb000020804c0954b0b000018803ebd1d0c0054055ff400228d2b20002a080003b085f5c800808000b50194a4800a0801c81000fd88006080055700f2dc801a2a2a8800040800c8300bfa080c84139f000b808004a30154e080600806221005e20806e656fcc0096080016109ca4881c00809e53001668809820ca280042080985100062c80d089d5f4000c0802149002814804e170c7000021fd86c00caaab6c8000808fbcbd00002880a00809de70017e88062080a59d0014ec800608024cd08f168801c080045500996080e408066c5001d88806c1cb6c00014397ac80174080050b0057d081680800c3105eba083003c962000ae4d3e0c0030080008b030e4480dc08003710f6d74800c080833500a20c803208058f1013e50801c08035ef028de880540818ccd001d708032080f6790020cc80220804b650144788042,
  0x1478c000180298d0002e0806ef3008f7c8144082b2f7000504810e08080470046b0847008019fd005d50820e01cfec009c080bfb90001a4804808028bd00e46c8012139458001424bf80003008011390a77a0800a0816f6f001e84800208001af08cac8804e631684002a0cc9e800040800277025a70802c08174eb0001d8802e0808f99002b2c801208033eb000948803e080930b004dd4801c1ad24c008c0d597c001608002a105a6c0803808231a30003708018240260008a5b8bd400960800397004de08226081b8ed0016ec839863399401360744a801920e9d3c0054080032902478c805c038cd4001208042e30016f08004037e7800020800bc305836c801e0804c790391a8802408002818a8cc08022080688700edb480060800a1f0bb530800e0801a0502a1e48022080127d235950802a0f53ac000e0cf32000820803347000edc80741a1d64001c0354fc0068,
  0x8000c705b538800a33d6ec001a081d449000fb0804211951c0076087c7650000c0800c08033670021188030084b83f00028880da080051181525480460b0bf8003202d44c0072520640000609ed7c00963c4f88009a0800d3d6f9a4480960452580056080030515307483b4080fd31000224837208002653ce830804608350f90000b48030080c51d008664802c0802225000904802a08006551f8c98806c0277c0003c02d6f8000a0520d4001408156d700167c802808000fb080019907a2bd00421c73b80054080078d55593080381f1d20005e0830c40050080023908005ad0069d500164bd5d800420802ab90074f48012053970001e8e92b4001e221928001a390004000a0a3ef00054020fb8005a0f3ce400c00800281028b54802a080000b1ce000800608007ed00f0e4805a07d940000c0800d690620e88014232d000082a982c4009e,
  0x807dad005c8481a4080384700474481c80801d09038524813208003df030cc88036101d7c0006080080500f140800a08020ab0016bc80aa08029c3004da88064080013700e1f0800c10dd78001e080efdb000354801e080042d0045008024061908001e080a03900c7d4800608002f500a350800608127f700353480480824f530004448012080067f03471080ea08006fd00b37c83c82590dc0016159660001808000950226b0801a0806791014984809608012bf017c30800a884f9400060814f4d0000f0806c080e1f70001c880540532b00008080512300faa0808a08d47c50000448042080d5ef002098802808f028000867ccd800e40831dc90000a0800a019cbc00120801a9300970880745000002a6a61ac05405fcc80276080287503e8e483a8179da40004080102b03e514801808046e5001b9c803c08018df01bda4808a080a0f300034881e8ac2418001008004a3107c588018027258006608001cd0328d4807a,
  0x818d6d0023dc804a08182ed0000d0800a074394005a08dea1b0000188062100006d1ac09c80760807669008a4880c80802add00a988807018d908002613045c005893e9f400f208140110020a880ca080160916d01c84700800a75841a7480a2080015b0203f0800a088ea4500003c802c4e457c0046080a53b0010f880bc0806bbd010a8080340800fa7012f7880260815fd3002aa48024080013d0795dc807e0a0d259000008801226bf54001008016750de00c802a0800883002670800c0805815007428802a078f9c00140879d5f000074804c0802fe7000a14817c08001df025c4c800c08005cf0ffe6c83fc0802d4d000af480702a6bac0024046bcc004808054c50055bc804e0800371013e488054ac68c0001a01a4dc002a0d5418002e08000c104e234801e1e20a0007a0840c0f00008c8076349bc002a80800acf03bdb0804208282a1000764801e0aea3000a01139d00006080125309737480f8,
  0x80982f00e0ac80020801c4f1beb5880c008005d1029bd88034411d20001e08002b33c8694805408199a500042c803e080d9ff000dc0801608002090b9874803c080024b00785480020805ebb000308801c0801e25020220801a8d847c007c4716cc001a0198800004cf99d8001e080020b30d41c803008035710024cc806204f6a800d6a7bcbc002a080d48d0001f8804486f39000600acc30045615dc6400460838f330007388006100005911861480f60802dc7000d208030bb2b40002406472800120b3d3c00060800223092538800608018fd02e8e4801e880f8000360800685159f54802c065e9c00103a0a04000c2b481400aa0f32500022080da3f000dec807864df940014537acc00066302180094080033b4c1ca08002098f44003adad7c8000210ec940142085d3f7000060801402b94800069d54ac0034,
  0x8c1f1500007480189acf1c00a02c5ee400380820c7d0001948240afc774001608000492e1370801e0808c470008648012022bf000260800ae5001f9480460669780024074970005a3269340008084584100025c803008009a905fd348162c0a38803d0086d47b000078801e08081af0030848002080007f2d50a8802e02f16c000e0804a6b027a90801e08004eb22006c808e53926800a80645d8002a09936c01440803ba5004b0c8132025728005a85c8e4004a08078bf00c3e080240ab6013000008806c0800ed51b3880801008144670010208018080346d00aef08024080280d00a128801a16d4a4004e034dd8000c0836643000100801c084c111000318801203dd4c0014080005908002b303c2e500180816ef1002174808a08004c70053c880060800de5007f6480ea080083300236880940800d3d0757b083f208016db00ebdc81da0810187001898819e01e7f4001008016d302dccc8018,
  0x1dbe00014085a0f100009880160806139007a94802a080d6af00010880080758c8001c0800cc711007080fc0811339000d98802c08000c508004e102bd610030080abbb0004008052080139331b51c802c0262ac002410607c001205d30800782315c8005a2158dc001e0a29c800240825bfb0008f0804c6bfad80060afc2d8008c469600000a08016ed0caa1c804e08001c10cd290806e0ca7bc0016040d5800a4080135d00130080360800565d39d548052081544f000c308054080048103169880321b1f6400780800b5100cca4807e08027b901128880c697c42401420899c7100007881e8945b98019c1b1b6000200826b57000ce0810c08000ef12004882c008052b10002c880282f7e58001208004c196b58c804273281000200837ce1000190801cd4aa9800500800067303e6880ac0800773d3f4a0800c080050908c0b8806608005bf386e74803820a7c40018,
  0x29ea5c0016b5b0480024080602f0013b08014080065500a028801c2ca090001a080181d00b83c800a080025708002dd012fd900a40841cc9000040807008002d7bf18a0802006e8600006080298f0246d480040800e090a0d1c81a41313dc003808614e9000044832201b7b0005004ff100228033a6000280218d000560800503739f548034381774006e08019ed007760810602cc3400321257b0006c1161380046416cac002608035bf003a4080a064800000026a8d94007c073fa4003808032ed00364c801e1b965800283b09e8002c01d810001808011e702038080165b557c002a08000c5029100803008004c15c3fa080ae6a3e54001a1e0910001c045d98007e080108507b1148054080007154468c813805948400b608003371dac58804208273c700021480280269f4003616e378060008006ad062538803c,
  0x92645b00000c807e0ff6c0001e081de8d00018c802c08002093e4e84804c084b7730001bc800e0803ea101b448802e080468b02cacc803c59e80c003658c6c8001408001a30ba8f0800403f348001208001a50382d48014764c74000408006ad03204c805a0a24800012080397d004314801e08085a9004860803809e1d00066328bec000c2aab64000c0800bb7007d0c804029b764003e19e178005408024f502dcb0802816e24000140848f6d00032880280787680062082ba8f00047c801e082d8b7000098801e080568d012b54800c08026c30008748126080074f01caa88048702b780324086d1000042815c80552a96bcc001e161688004e086926b000054802a0807bef002aa880200800ec30c1f18800c086ef65000020804673f2fc001208040f903c030800808056710015e080464fa40c0048213bdc001e08009ad32bea8801a0801ec1002adc8018,
  0xb44cf80044080451300f880800619a35400b40800943088984803408001c10277a480300997a4001a08133bd000110806c080cfb30057b8808228254c002402afcc001a080a3510007e8813c08045bb012fc0817c0802a010366c8801c042ab000680800b9391d6c0801e080085d010c4c808e080011b050e08805404f5c002301077e000181e8a5000ac315dc80122c32c2c02cac57e8000400804f19005100805a0907bc003c080e767001314802a1207800036110e5c000204ea70000c080022d096d78802a21d00c00a608003130c2ad8802c0800745c2710080600802ba90c5bc0801e02420c004808034370120448016080023905350880421d013c003e048b080028080122904fd2880a21a316c001a0801169010b8080de288fbc00062f5168000a08068710177cc801e0800a8b00c22880243bd1e002ca330e1c0528,
  0x9243c00200b0fd4001c027aec00140801c99007cc480a008005032d891c803201d060000c923608001006f9d800200817e570003e880be6dceb400180861f390000fc80920843c801720760d400c8080363b030214800a0800dfd0e21d08002080157f0196fc80ee0c5490040808008f5006d20809e0860c0b00008c801c03d80c00500dfb6400aecc7850000a08019db1c5f2480489e598c0044081779d00168480161fea9800060c6cb400c6020280006008167350000c0800e080adc3004f1c8060267d64006402b8e4009003fb94004a062a8800240802b550072a08042095534005a3b3cc801964543a4009e96ae8000ca08000710d3eb4804808364fd000054815208002330cb7c8816c08004cf00a620819e04847402ca45f390002408001cd023c288002071354004e02b0d80010,
  0xe0d6c001402c024005e0800185368a60801e0800fb50011f4803208000df080033d08da01001c08011692054588020080070900f688805a4d58ac001201ee30006a0a68c0300000c80360852015000270840e0815edd000474815e0b45c800721054ac001c080234500456c800608000616128108020225f10004808cbc09000020808808003590151508084080c9af00025880a4080a76b007ac080400801d8900084080060807beb0003e4808001e704007008001c108002dd03a35d008a0800cbb114fc080800800cb5002440804e0c6704001e034138005408051a70254c080a801d65000523ce49c005a053658067a0288ac00be08000670a1fb880300801a89002a18801e08021fb0008c4805408625c0008082a6d100053c803608001a302976880100801091001158804a24454400060802ac50098f88018080199702f218801044b6c8001803da8801b808001cf026d38803cc4f0c0002e,
  0x817d00058823980000c1e5bc8001a08bb98500005c801e0a768e1000008800c0801087007b20800a48c5c40020452d5c002e08001af03bf70810a08004e11b9134803c08150fd000194804c08004450cf4a4806c08000c104362c801a281500006a0800f43001c5c80360801f9d1695c080265cb57400120705d000a0033bd00140080274d000af08084080c6b3000e78810e080179f0bcabc810c08091d90008ac80e601e39801200800527080078b002ac9023204c64400c0080025909ad64802a080016108001cf0646b10030080003b08000893d5f3100240805aa300028880060813c0d002fc48056c4f8b0005409da78003a02f85c00080800b2d048d64801e9f3788000c0800277009d108006080040700976c80f603fe3800460f39cc011c9a78cc01c84864c4002401c714045608002cf1ed57080340816f37000138802008019b5027ab880640800bcb0358808006080020b0163148078,
  0x33db8000c0629200012280b8c008e080006515b6a0806e080179b00172c80ba445cf000a2080011900cdf480060801b59010240804008006df03eac0801208019450218048072080adf9001f088014080006758fc108024096f129000028805e02c37c003c9c18cc00502f0aec006036165400fa08000470783c08036080782500114c803805a3ac00400804d0f00036c803008000fb08004eb0253a5002409e25c007a0a25a80624080201104c78080280801b23016590800c060c18005009ce001000008801c08006830042c0805604df8c001626527800443540a00006028a24000408009070855cc801e080018530bc1080320967b4005a08018d910d42880e20800727002f0480f608003f108006a30062e9003e100007112ae5c80ee0737d00014080599f017a98801620b254009608024af001e30828a04e8e402e6d75b30010233f8dc0012081aa29000528805c,
  0xc5745c01100800a8b1598bc805209db78001e0801639007df4802c53e2dc002eb28828000e04597400e20511980036081d8a9000504809045f41400f2081e6b90000f8807c080007f08fdc080a2080336700d50c80860802e07005b30801c024c1800260805f5d000c9480360c7e8000b42544b800185ee74801da3cd15c00a0080830b0091ec82301f3c3400fc0806b8700057480e40800301803f6c800a88bb40002a0a38e5b00000c80081d8c64003a080f709000168801255fddc0050080049d012ca4806a08000fb08002810a7eb100e0080047f05e5d080a668e0440012090ea000800802bcd01a720806408029ed089c888084080010d11f790802401f188000654af14000e081eadb000520800c042928009686ae5c00466ea4b000181162e0009c100017b0da3b8822e21e5d402dc08005d10544d4812008020470ddb5c800e,
  0x2219000900812f490017b0805e080682d00b0dc801e08992800de08003f500fda4801a921b48001601ff4400380800161080038f00c9c500460803091077e8080060800eb900726c801e080134f007ab8804208005cb00efc480180804e850006fc80248f6b8c00aa08001390800287092249000c9eb7f0001c08003df02bae8806e790f0400283a5da4008c080408700baf480ac10b5c401e8086f74004e056d7000c00800cf7012f708048080049d024c80822e08009550021ac80640812d870004748030080008308001cf02229d002a08001d3080026504d0590012080fbb70029ac801e5635f800ea074f94014008078dd00084481c80803d030287548022080806500132080202268a000100a62c00008084add30003d0804649a2ec00420806c910004e080060800773013a4c80662d6a38006603dd1c0014080759d002344801e080143b003608802208033790226d4806804f2ec01021f29800262,
  0x10ab1800ee050db4001e08012790d320080320801511008b54800a161da80026080b1a90005b480040800c910a75a480780458640032080068500bda08010080035f0056408030c8f9a0003e8d75d4000c07d5f400460423c0005c436078018a1b5eec0374106fc4001008faa9500002480201e869c0066046b2000340804165000648801a1cdcfc001e0859f7b000028802808b8a8000e080992900a4b4801814a394008e2a3ff000180804207013c20807808009050ca23080140800f4d000f0881a812bbf8006007f6f8008c080474d001b208006428a7400122ba2100016082d00d0000b48014236a04010e1ba6c0002802931000360bd00c001279ede0001e080082900687c800cc7dd8400bc080055d00455c80d8a32b44014a080283100095081da51481c02bc31449c007a,
  0x1a32b800840804db300199080340803571001008803202c38c003608011590835d880c408012291f3710800eca280c007e080663b0012c8802208053ef00294c80b40e0424004208008e9c3d5a8807874ae58050408840eb000090800e26ef4c003a078f00001411b68800be035fac00260947300084025378000c4b1df0007811f50000060603d4013208020b9002750801c0244f8006685734c003212ab0801cc08168ad00021080740800ac100417880120801fff00074c80341a8c2c000e141800001808005770031d08036070bdc007612a188008087212800a00dada8003c0a704000fe22623400106789e4019201d880026008066890065c0802a0c97fc003c0800455059434804e176a280016080a46900021c8044020824003c0801efd108e9c822852484c0162,
  0x92e36b00003881180f4548004a08047dd00eb4c8112080024b0513008092181124001001fb24006008036ad000a8c804844fb8c00268f11a0002a080051501bf14806a1f2708000608ca5400da080524500410880c40800a93006d50821e09cb45d000014807c0801349002cac81d00ee8740096080089b09607081240801d7d003138801e0802c770008ac800e077cf0008a5578cc00c0ac1b940154080033d0bde1c808a03c6c00014023f48000608006230036bc802e982c5000060490d400320801dc5006040801c080136d035c58800e0800d2102d3bc80a6080010708002e70250e1029ada8a1c000803fa9c00d2b29298001c020d00040808003590049b080140801ecb006e38800c08002d700e3f08022080715100027c805a0cd2d8000204ad1c0046146478000c0ee3500044080004708003350715e9005a0800b4751e97480122e41b0000c,
  0x6f30c8001c1a6a3000622a3cc400041ca1840014048a0c00127243b801f8080016708001bb020e29000408096a70013e081222e1854004007cd04003002574c0048cba3b400424a8098000c0629d00044080044996dc488070080064d029bf8807a8bbcd400a8080283f001dec80280259a4009608004b1033e2880440800c5f0b6fe080a0080af4f0004e080e60800aa9007f7c80549ca27402f8693f54002601d0b0011a126154002a0330380024080e8a9001d60835a080a80b000f7c802e0802cb3049e90801847a1e000660801d4b01f7ac800c08033a1008ba4800222cd08001008002ab1e72d8805036dd78002208014e30bb62c8018080313900078c8050080015d04b6348016117df80078080094d18f7688012080f067001adc801e153378000609f7ec001e08007eb1b9ba0804e08014cb004824805aa1a8d000d4,
  0x184c6c00e20800305005e80800e0803127009afc8052080eab90011408008084721f000110801608028bd00342c80c6080025f01fb18802008029a7002948807818ddd800a808019db022238802e02ff340032080011508001b1117ff9007c1d4b4001ca0814db5002a94810807cd8c0474080654d00d6fc800a08000f10faf2080184eced000900802527044af0801408060cd0009c8804c01989000486b5f80007808001254357b0803008c610004239c084000870a21c00dc0ceb8c00500500fc0034080260500321c805a0e8368000e1d6a4400100800e590033248032080019108006530096b900100801639036678806e08011ab1e6af48004aed4c4038a0803d0300e5b080260801df904b52c800402340c001402900c009414733c0410080002f0800125069015012408052ff00213c800c08029ab0008dc805401ff8c003e080a6df0016a88034080cea5000240807a08479350000748012,
  0x80266908c1fc802cc8f9b40642041998004ec3ea44004c02904c0032080267b04156080220206dc001e0ff660003e08005b302bbdc801c646fd4000202b378006c08024a1001b10803c081d8610006c8801c08018ad00f960800c08131e7000a68800607c5cc004208054550015a880601f006800540814b01000f30802408069c10012488054080018d044a60800e55af740036458f380052080082704227c80321fbe5000e408150a7000188800c0263b0001008000490beb90812c08000c70800185208759019209a19400380552dc020e296dd8013aa7cad4007e0a3b4a7000008813c08156c70001e0825202eb9c009e4ba4c0003c1d8348000608058f100088c80520972480030152b6800380800dd5004b98804c07125000120705fc001808002d73696b4800262d6280054029cf0002a0800377178f7c800c,
  0xf52ec002c080ba25004b4c823e0800647032fe8816a98a2e4019e072ae800ba081794b000b9c801808051a10277248024080114502ec64805a08011810972c880402a4308000e0808d7900133481320d1248007c08033c102aed080020802d7105a2148006080018500b180806408039010155b8802c0c47e0002808008330050d08006080049313ba8c8078191ff4001e0800eed202218800e7174dc0022020ad800240801693002370803c080013753008880a408104bf0005b084240ded080410080035b21744880100807589003ac8804208009f5a0c7c4805cbf8d54007003b0dc00240803a31000ec48014670b740028029d240032080c9bf0003e880127b883400480833d490000dc801e6981880054080115f0017f0800a10c7f4002c165574001632f3e80012080b5af00048c80360800233011838801a0348d4011e080130702fcb880b0c785f801a2,
  0x619a0000c122e8800040207c0001208060f5000f0c80602a08f400500800515035c5c81a409047c0036080013308002690d16190010080800b004848800601d28c000608005fb0060908066c8e40400ce0808119001cb8801009aeedf00001880060e2e3c00180804ec1000444805665b4e000d030d44004260800d2d001284803c08001eb31499480b408000653e59a48014250cc40090081919b00046c802406208400ae027688000a0fda64001a0800655015220802a02517400640800dcd601e0c8012304da0001208000e9020424800208029ab021868801e0800abd00797c809608000fb03e350800c172a6800600a5a867000008804008003df24eb9880a80802ba3008958808408000c108001371450e100d40a39311000008801206712c002e08005ab038778802008007e159bb688016290c04007e080099b0116d080500c7b10001010000ef055710804231c6440180,
  0x800053080011b0d0421007c073c68006e08100c300190c8060080067f08006850027a5001c6c78540032086950000c0801fb5009b68800ab053d4000e0804bb301232880420800a970021dc81680800fb300253c81540220bc00c8c8a5e4000a0811f2d00019880240800083080014b0b70c1000e0802e0d0008b480063b05d8004608006d3075b34801408003b300d7b4809a408ed000260806a6700482c804c08009ad753f8480060800329032ac0802608002c500d4fc80120801ebb0c8e1082282ec180002e0802db506b64c80240455640014035abc004208007610095b080360198bc001008901c009802053c015408005cb66758480960b352000aa1c041402e2080206307f9b881801cfa680076080040900a0a4803e08005570542208028085e3af00015080ce57029c0064080005308000970d302d00140826b99000244802808059b3000474805008002e303424c803a4331a000d40800cfb18c608806c,
  0x8001d34703b0802208d1740060080166f00155480020802653011428801c1b7a10003c0803199001158802a04b0fc004e0800d8500e268806208051df00124480f4080103f02b7ac804e08002ab065b808242310994001608023c5000a50826c0801949000b6880b407da50002a080246703943c80a608c8bf3000030801a1fb94400120d1078017e080109d00ad048014083deef0004548088317acc0020031c3c0010144f6c007203c8a000600801e2f01146080201216a000280814f5d0006908062079dd40042080c307000538812a0800035184074802661a3c8004008045c7001e48827c080001f07d55080e4252468000e1aeb64002a6b7478001808029470973e8802a028c1c00220805ea5000330809e01e0a402f8080006b08000a7142af501200d3a04002a09da70003208007d306c4dc80841b6ae4004208000b5080015d2a6ac1005a080028d0763cc8036,
  0x80392300906c80364273f8002a08035d502c6648048b6e764032c08022db02f69c8018080b07d0019f4805a51348800960801993003e3c800c0ae22c001225897000183c4f40006008044a100bf8080344c92a80044095e300024080092307f6a880540b27600010055f80007e080042d6e670c80c2080015b5db200812008004630546408024067588008e0800a9705283c80a8059034003c080340f033d8c80b45588940006087503700006080ba08000d3899d24802a080027700cac8801a0bfc54000c1a91f4000a080268107bf48802630a1840042080113913e9e8803a0802501043a7c802a08000350800059270961006e01f9c4029a080147500415080ea08002779caa448004080008b0222b480602e6734013a403ac00216080010700da5480f00bda6400e21b093000720804dd70013d480086168a4003c08e48bf00001480e808016751eaf5c8062,
  0x53c3ac002a0800b512415f08030082ce630000f080900fb190019a080017f011084800a080040700a36880e008030a300a1388034337f20007a01a1a4004cb7615c002040144c00340801d3f0066848078079074018c63c654013803e724002008c60c003003d39c001601d77800800593f8013e3269cc00e802637c008408227dd000114805c07a35c00221f2288005c081ceb50000a0802a16255400e40805d550206fc801229b2e000600802263006b60800a08106eb00081c810e082ca910008d08032ae962c004c08003e5a378d480b60594c80034080002b1034a08030081663f0017408062033b44005439581c001c08000c508b74c80249cebec04622b31d0002c026b280042030c8c0012080098502b21080100814413001fb0801e0b291400360802c93008c5880682ec71800ca,
  0x803a510012ac8034084e46300006c803c08027e30010ec80c86ae4dc004203f6b8000405ee90000c01d838003c113a6000421ce86401521471280390036718002a01c8d4001008277c0024080b62f004fd48008080150505ec4c804608000bf78a80080120800db712431480c6211230000208008ef0061e480820800d3f50c5f8805a080359b003174804a08013f3001c008060080103d003ac0809a092848900000c801208027a7007d88800c080026536a5f0800608002690800293032dfd0020083632f00004c804e08000ad080022d026d69004e1d39fc016e08001af747b90808205f40c028a082ad5d0009588420080028d12b038801c041d6000022b9f1c003a08012b908ab58802a28260c00140803dc1005794806403ac1400023df7e0000a359c1c004801bf3c00960695d0005a0867a6f00018c802c085b25f00002c80180813c1500190c80425b28300016,
  0xe61c8009a156d44003608001c101d89881200809e5f0091c8837a1807cc00c02fea44015408006070097ec81320242b8000c08004c7319200802a0801ac90077dc8008048f44004e0806b89010100804c0800abd0cd21880060bb0bc004a080015d033f0880f011d47800940802c7700e040802002b18000460800e5d04869c80ce373e0800e80800c77017478803008019db085548804a08145cf00040c802208000a308001af03a6510068080041b00b480812077bdc002980801e89003ff080e63cda14003a0864b2900003080e4080b6ef0002588032080fe1d0001f4801e029f68000c2f543000341605d8006e08317dd00023c804008002e70062dc8068ca8494000619abf0000a08aa1fb00005480660801d5d13605080142c89b8001c963e10005408008dd004b4880c00803983000d08809202cbb4034208b8aef000020806a0812f79000834800208017b902d628804e,
  0x800b2900c23c807608002b307e7208068aa74f0000a291654001a069988002a08007c900b2248046c35a480084080043f02532080c80766d00072084a8810000ec800a527a480006080030528a214800e095590004c0966ef1000018802408004c100a9b08018080024124c7e0808c08006a3b5b2c8808808003b902b27881e026707800c008059e901d1188020020fd8001e0820aa900018480046c057c000e02840800f6080a7d7001864806406c2ac006011db1c01be080003d0da9a882ee08024df00170c80a802baec004c08019cf0df34480120800d874af58080449c36c800220805afd00077480600801051001c5c8026080215b011c988046080018507311c801a080c0290040b880900805c3302a02881e0084b949000158809003ec18001c227c7000143774680012086aa030001e4804029c88c001208094e70003c0806c080002514f62880180945780020,
  0x802275002f748024c5257c000408a27c00501872bc001808045ef000a4c800a08055b10263d080620807af900035c801e08001b108003f501991103a608026cb000c9c804a080022d009d10802808001a508001eb00d2c1001a0810bf50033ac804e397cf000640db01800d2849a140096084883f00004880aa088512700002c81ba080025900aa7080b00800dcd2d3430807634698c001a08082c7000490800408001a30634c880c808035d500323880161bebbc002a1bb0b8001e03dfec00022e479800180806ac1017f38800c08002ef007b70800a0c47ac0054022464007e47e7580008043b08005a08018a70030648016084a44100034881b20801fe7002fcc839c08012c1003a4c80880826875000324804e08013690c0000805c083b32f000058801005a07800f808015c50077f8809a080016f40b26480023f7c000022210c6c000e0804b1f01eb20802a08047710003ec801008003a90eaccc8110,
  0x80033d5fc7b4802408078070011ac8020085c3c001c0b4c840024096f84000e1e24f8001801ded800281a332800a8080009d130c68800c72b1c00012080300106c624801e5fc7600018470670001a65a98c03e252b4c800a8080cff7003858801e080536300f00c802408e4959000024803c4e720c01f8080a5e90002c4814c0820a41000c8c80461a959801202c66e8001a08007730c842c800c98a65c0066080008b0f1100800c589d48000608031db0018748034080b21f000d74801e60b1a800380802383000718804208101ff0009dc800408231d7000c84804a2187380030488d98003a0a5edc01a606ad380118080004708000491878d9002a0803103049a7c812802f5240160d9e5f4027608033a10038b881700c06580082c5c55c00c218a520000c080095935c6d8801c02e4d0004e08089630010a48008,
  0xc3473401403cd3fc00ee1786f8002606578c0018080089b09abf480420b6381d00000880040800ae70a3800800808004eb004f1080d60803a6304c83c803008065a10203c480082f5864005a08009716212e0804008009776c1620803001df4003321cfbec0022117fa800a408020510027d08048a803400028080124101833080ea080657101f4f48050a8ffdc006a0944580152080625f0035bc8052080038f328020800201a59c00100a3bf5500000c80181da534006c056f04005a665d00006e0800133024be4807c08001c11ae2848038081421f000b2c801e0b24800066080017f0ec88480160803d3f008718801a0801a69008b4c809007166c0006077fd80004080074558b9608024080083f0d77a8803208019a900413c80160802531103368800676ae5c0032059f78011202172c003e0801229003428801c0f7200005007cae0000a,
  0x80146f0010908018080071f017000804e6ca04c001208017ff082b40810e3d2ee401600800ae5008d9c80f20801ec700298080101924e0008a080059900423c80544c1afc001408055e70049cc80480800b5109583c80a690c72000a808002bd08002c5029d3100320823d71000094820e34569000e008036310008f080100800bcf001890807e08049e101d5ec804e6469f800980800db701cd68805a0800bcb00399482e8080f0c5002e6c80d20807d5300e20080ae025b94002a0801763001270801c04b0a8005c6a5d6000307877000016074694008a080179f209ac080540820a8900046880600808e0100f6d880020801a2300526c81c60803dbb024288801819fcc80018080cdd90019688056088ccdb0000348262081489f000768801e08183cd0000fc802008000c101507c800a080024b6d99f8802c080116300f170801c7026180066193404009e0d8e3000300817d970007d08064080759700070880a2,
  0x806695020edc810e0b209b1000008809c080263f0019c080cc03b9f8011e080062b00d46480260887925000020810c02b9f8001809112800ea5be3e400f60900f0f000018801e080a3c70001ec804aa0cb080018561538006633bce40076397c200096c2b74c00200e5b4c006c021a94001e0802e3f025220803008001f783db00821a05aaec016a0801db30014788016058f2c007a0b19580060080166f003db880a00856fa500007880f8080013901ba18802208025ab0174fc811403d6a4005c08fe95d0000148004276ccc001808007db3bfd0c8068080cd570009048024080b10700046c807e080696b0086c8801c080ef2f001bc0804e12c1a4003e20c4b800be081fac5000894824e0800ceb005830823808000fb036f608050181f0000226da874002c0803e29000ed4803401bfe40036c5d5d0001e0801a35024714804408003b9005624804e,
  0x990f005367ea28c03a02428a4002a0803d910032d080141d6be8001c080009708000a70397b1000c40cc080044044570004e4f1ee4004008020ff002afc800c0334440054080191b01335c800e4713f8001c0e4840003c08864790000788026082d775000694805a08033790008d8802a01b3640018080227f0216148036080452b000538802209e4840038080316100d61c80604afec4003c080360700074c80400800f2901173c805adabf9800e61ee0e40208024da403c6080050b0573308320081cdcb000dd080100801d950040b08008320c60003c133978003408002d701fe008032cda884003008008510028048004080107900606c80080801ca500832c803404b1740026127c3000040801fff020928804a0858ec00048f6d840062087488003c0800e871829f0803a080606b002de4800601ef30004495add800ba,
  0x800115076fdc816e08024c5027c2083c4080003d080015b12a3f90110080ecb90028488270080bdcd003d48802259cfdc0008080086901133c800408006c55b0e9c80120801f91000cd8800c080027701adc0804404584800424625ec009c0800bb701fdcc803a080e3570004f8801a082dc01000b44804c0800515005cac80380b011c004608d540000c08046c90411488008092740300002880040801ea10262b0801808005ab004e6080020800cc709bd348028080999b002544800208012cd001f4885dc08056ad00b6f0800c3f5518001c08001a3649c808026517b4c0072160bd000f4081f891000108801e0aea8c0024080052f002eec80140c36b07000004804c01c50c0090184f2c00121c48e000060816f1300018c8098415c6c000a022a10000808008ad00b980804c08004250343f880380802c7703c988808454b530000603d3dc001e0b16283000008802e08021f1003024804a01c6580064,
  0x800443339c1c81722fa8280116067d5c00fc080a89700597481a25d19b0000e09d1af100001c8052080033d0800355008b51000e0800a1301e2d4805405a7c400522829480030080035f0059b880780281580056080703900034c80060801885000e20804c02041800180801c7300556880180a7d48004a1757bc00940802e6f00189c8066083a42300042080140a6ba77000008804c1c866005e808005db009510801208009d90dcf2c800c08006178d2e44800e3cf6c800100800577004e48804416e4d00018080018d03df60803c132b7800528fdbac00aa08025cf013870804e0800acf00217c80ca03300000141f43a800880800d3d008b38805c0800b11034250808808401dd000300803208067e50046ac808e080568300078080120a7a6c900000c809008007d3001d34801401a4f40042493870000c02b2280030080017f023e48802408005510d00f08004c0a0c80086,
  0x811be70001dc803c028264005a0800a9f33e4b881fe030154015a75bfe8000208000df02a2bc8034034fec001829283c00420801bd9002f28801201a5140030080121d003084803e335578000c069a4000780915aff000010806c5c75a80078080571f0017d8803a09d404000c098cdc0056255c500054080328d00191880942c8f8000780abf90004e624cb40174d826c4009005ecd4002c0808f710005448090155dd401e6080184300816880b40808d850002c081bcccf42802e60538ec000608001bb01239080140800c2f0034a8803408000ef08004250118e10006cc413400180800c9d0c4e248002080079d0a786080063d73a4003046694c003408007f73c5b2c800208001b704cee88058afaa78005a28d55c005a1e177000c608000fb38bb9c8054082ae110002048098d1585c0184b024dc0134,
  0x6713f80040064ae8001e0269ac00600801faf0041dc8078081140b00012c801e0210c000b408013c30ec83880020802867001e94806651d3780006b992cc004e0807159001060801008005cf00a740805a08002bd24c09c806889b97c004c0810189001d94801272eb8000e40800b8d0063d8828a081ca400de155d6801720812fa30008948246a378680096080156500bf94802401cc14000c0810f7b00456c800c080013d00ba0c804208039290037508008080092b03134080104a74e0006e0800eb9001ad48042081058f0008c080ae1fc1540030081330100070c80580f13740018033d5c0014092f6c00cc3df204006009e4dc000a08008cb00a590800e36e024000c394d7400b80805a4d0072cc803608028df047580803e210cdc005a080e1f70063b080361029c400a808015b52477448250080085d4146e480060800239007878804a,
  0x802c9308e8c88016b5be64009c0800c9100168c80b0304e440010031f74008044c09c004809e3dbb00001480285ccfc4000c08005817ece4c80020800617009c2880189d0d98009a080147100732c801a082cd9b000680802e089239300002480320801a890081408360857b0000be081316f00414c811406a08c003008004c107d03480e40801e490c993c805c08005090045ac8010051a8c007e08004450e6b2080800d102000f0409b80004e080014b01b83c8058087f49900009c80323d5010002801ff8000180cc27000920c8584001e08000ef0290b0800408001a31a11c88056b3355400040808ab3000264803c0800f7f01ff8c803e0221c001aa0801f99001c0c82280804445049e348048080137b002e4c845a080cf5f0001f8800e0464440046080002b0acd70800208003050cd0ac80be471ed0000e080058105b064803405508c00e40800d0f00f96c803e,
  0x4b48e4017c080062f02ffbc80a80800b1b3886f48024080b81300a4d48042,
]

theorem S0 : RSFrame.seg 52065314000000 52065314997514 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114110005105001150411541104404154100144115155150415105501551105541144515555544144555541155145555545554555555155555555145155545155015555154145515555555554155555511545555555555115145155554555555555555555545515555155155555555555555555555555555155555554555555555555555555555555555555555555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065313991808 0x0 D0 7992 = true := by decide +kernel

theorem F : RSFrame.finOK 52065314000000 52065315000000 52065314997514 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114110005105001150411541104404154100144115155150415105501551105541144515555544144555541155145555545554555555155555555145155545155015555154145515555555554155555511545555555555115145155554555555555555555545515555155155555555555555555555555555155555554555555555555555555555555555555555555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065314 * 1000000 ≤ n → n < 52065315 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065314000000 52065313991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065314 <= b) (hhi : b < 52065315) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065314 52065315 RSData.cov b hb hlo hhi
