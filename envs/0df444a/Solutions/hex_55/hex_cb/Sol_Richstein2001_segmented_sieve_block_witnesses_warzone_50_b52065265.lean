-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065265
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:46:53.515081+00:00
-- url     : https://prove2.me/submissions/87ca6982-8854-4822-92e2-1aada7889807

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065265. Every even n in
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
  0x800371039b7c8086080b1f50014e0800c0d3808000608082bd0022c4803cd1374c001c321624000608000df0800119036301000e0802b990005ec807c08014e311984480c008031ed016f2c800e08078970011f08028080002f080006b08280140725e8984001282e1c8002c080144d1c226080420f4934003c05f8fc006c0504dc001008a4f090000848006080085d005fa080144196c80106080038fcae08483d408060e900902c82a60800d0f0ba15881c00eda9801d0080341900aa38800a0809167000fe4800201f840001e220624002466c7cc00220802831041ce880080800c91003ec8801e0842c310002b4805207bd38003808021d70b0b58801edaf804001c08000df08001b701104d0024aeba0c002423eca40018080421f008cc480060800d2d001338804a78344c00060800373075148804608001b10202ec8018614454000e080187d00c9208016d6b99c003034347c162e,
  0x8000a708000e5063d450210080064d00374480e00804b31001f94803c0424c4001c08005f30a2c2481a40822f5d00074480c0094f44001208003df02c53880020ba9d7100000480120fc940000c01a3c8000c1665500036039cbc002a6bf990005e0259440044358de40064080102100f6fc80b008000e908003a1064fcd0004aea92c000608012d11aa570812e0800d81009fec8040108d8c003c73884c03920804ed1006ef8827c1e902000b40415a8002403c4100046a17d2c00a408008dd4f3e1c80ae0800a63011680814a080006708003cb08896d002208160970003d88012080277f0239c4807201c32000120804eb3009924801e08061570150c0804e080026b0125348014080005315674c803a454ff80020086ad930000288004080008924474080420829a290000b4824208003e55b280884200831631000068809a0e65740042084817b000240807e31dbd4005c08550030000d48010,
  0x81267d0044ac810e39684000500800e210082a080b40800649031808810e080027705ba2c825203a6280202083005b0000e482a80801d7d00f734800403d2cc003c08065ff00531c801e6779b8000808037f706a4c8802808000a7080034705bf69000e0802077029bac801290af18002e8a7404000c08bfec000e085bc8004c078d20004809b610000608003d145bc6480141ce34c0046080011b08007e100dcb100e60270bc03060800fef05c4888190080b269002fe8831401fe500112104dcc000608002b31329008008809f5000a0080047f05fc70800e08077e9008204800a0800aa900b28080aa02fd44001e080033d5758d080300839edd000190800a7cf8e40012037ab8007a0637cc00ac08024cd0028bc802408030b900bcf480060803be3001e48801e0b0d540056080b91d00acd08022381cb400380807b7100079480c008de7a500002c820a0801a9300125881d2,
  0x8003fd009b288078bec87800540803e57003ab080ba0384b400540803f8b0017f4800e5907c80100080042703d6c8801a06cd7c000ccc460c004c036fe400541825d400125e279800080804f91000fb8800a08024b5000d74801808028f704b6b4805608001e7028a18801001a4a800120356f400780800a39013f8c8030615bac0008080661d0037c4803c16d684005209a038012208472eb0000648162255e60061e0801c3300463c80400800a81001b548042080064d006720804820f430005ad18b6c001208001390c514880ae080015d00b304800e0800355009b80805e9553ec006c08004a313f16480120803833016f98800c08094970020d08080024bb000281378e0001e65dce4000208000a71898e08036080a88f00052c8018080029516569480360800ce50053a8803c08236000a8080006708001cf093cb1009008000f10f88f0804c044778001e,
  0x2bcbb40068029c6c0046080467f02b8a88078080163d024228802c4b2150000a0800025080045d17d5ad000208a91f90000388022080aaef00015c80200802e97013d6c80a0080023bb71524806604ecd8001408004b18b19c0803c043b58006008007271288e880d80802c59003148800608061ff001964809a2c9ec8002402ad5000b46da17800ea0d5384039c0801dc50abb64831a3a0df8004e08017d52987a4801808188330007c4803a08000a308001d3033a0900240852583000120801e08019ab14de6480a20beaa0002008007577e0aa0801e2514640046080009516c45880840813a03000b10804e11ac3c003e03a8980006080003d08001f714fdad0012080189b019a9882be080326b003034801e080614b0005f0801e0800c610074cc810601987800082099c800400800f07008658805a080cb63006e7c8074080005907970c823a080015b014398805a9236140028080025900882c800e08282f70003b88010,
  0x2f3730000808003a10045e080a00a88a00042080e35700036c8032b2ae2801180df158012606cabc006016af04003608003590fa2f08126068b4400504f9dbc008a080049d00b2708016026cf400145ec09c007608014e3007e90802c08011f51eec98806a09eb7400620801247023020804c0800c410d9d8880d201e72c00a80800be102526c805c0807f3901318482ac088679d00007c80161bbb3800d40806f9d005b708042084c8c000620696000400801615004aa0800608000ad093c5480080805bfd00e644801e080103f00281880de5350dc02ee08259870001d080ea08746c0088083cef900011480548094fc001e574e18002a1b63cc00140e38b4002808039cd00a794800808028d9007d9c807008143630016bc80e40801349051a448036080059f38ddc8801e025c140006a561b00036080392903f92483d41b88540034,
  0x8020510d34d0801208004eb169b9c800808000bf0706ac807210d9780010119748006803107800300800977001a38808e119c7c006003e45400080802c77002024801008008e1007a04802c08026cb010744808e081bbd7001ba8804e0804c01006c6c801401b784006a52299000800982165000010803a1e6c0c002c084967b0000a4814a081a56100013080e408058bd00042885b60220a4008a0800bfb3155b8802408016bd0011408036037fbc00960287280084080f277001da080ba0800d8700e84480f8022784000c080062f1a912c80400989b4100000c806e0a776800240800e09013100801620991c00260803c6b00336880040801b8316a2808006080044f0039e4802a0801a930019e08078544530000c0802d65046698804e133d4c008008039fb0075448012080157d000aa880420836f8b0001e4802e03856800080802f27004228818c0803f5901681083a80800277006e008028,
  0x1e1b680064080015d08ee00806e0802f7d00f3f480ee080082300880881e2020d74001c08009f5126a1480a2327318004a08024cd0029e480c408005ad148adc848621432000aa31cd0c00101037c400500830fa10002cc801608004cf08004ff00492100020a4a04002402c62c000c08118a9000974801208003014ca46880a608029ed01731c804406ae74003a080032b00b130801e08088670133bc8012080003d08001150b3c7100863bcfbc01de0808803000258836602c84400500816d270002bc8066080017b0105b0802a3495ac006c50266c002a08070c300f1108018080006707fc40802a0a3cdc0030085377700004c80660802a5f09f4c0804e08004ff0800641003155001049e39c003269a2200004080008368b878800611d93c008a31a298012c080c857008be0817c08075fb006998806408001cf680be0802a020574063290008800460805aef02c0c4801e0801471039c608018,
  0x80a70f001254802601c270003a08037010009248054dafacc02a8086748300004c80a808005ad00911c801606e8c8001a080009703f37c800a846de000203ddde000344672680018080180700c7f88006080d3430002348024086d9ab00003c802008040f900158c800a06b5200066742e3c0030080f40d001a4c80147bfe2400160359a0008a095d3c00f8084105d0002bc85760800061211d9080ba08289670001c4804e080015b080045500aea10058080089f36fc9080120800c6d02da44802a0801edd0034f880aa08027b900079480a8080073755f754800c2b8c340064084776500003c8012080aa15000210802a08b4d6700003c806c04b8dc00e60801aff001528804ca60c8000140854c8005808020ef00a218801e080f0ad001314806608000bf0760e080240800aed9d3b18800c022a40003008062e90187e080720800065080028d08fab5000608345e30002d0809008015b500cc308056334eec00ae,
  0x80c5ef0002c8803c0801d7d07e20080120806cc7009b24801c0801d53000ce4805c081b1810003bc800608ad21f0000208078082d0cb0004708016080183518eb74803c03d284001e08000b5581970805a053cdc0002080015d08006a300bd590024080011b011570800401fc6800260dc0b400040873d0b00011480aa139360001008002d7004ec080680811d3b0010d0806008f6cd7000050801e08095cf00067c8012084816d00011080162cc5a40072080157d00a5c0802408057e5000348800e9e3f8400601782ac01a20804e9b0006a882c08decd800520a629d500000c8006560568001408003c702008080b20804945003d44800c32f2bc0080050bb4004208002bd0051808150421b20033c08003d700b85880700801b6500b5688036089078d00006c800e08269d10001008018080db25000bb08016035c940012ba0d80003008020fb070260807876b15000620a80ec007008012fd2fe8248018,
  0x13f3d80060101498001cac4970003c0800067136f08800c5bb3c0006e08003fb0053cc80a0025494002623fa58004c080017b02e8c080969b379c003c08006fb0be04480a22d53e80090080095903ae4882720858f4043c082791f000b94801808011c5016d34804a09d03db000008800602ae5c002407ee2c00060363f8000a0806fcd00030c802011534c004c080028106dee4800e08003b9071e90802808018770080a0800c080005908001c10e32090032a39a3c00900c374c00aec4ba88001c027e70003c0800f5900f708806e643fac00220919b63000018800804c3480006080b4b5000584801801c6dc001208005e702f0f8811a0800115080033504756d001c080008b149f4c802a537fd8002a15558c001208002dd2fa69084a408001f300dbd88054080078d06e4008018517290043e03d8fc002c45fc8c0036021310000c,
  0x998a5100001c800c081ec31000d0c805a022c18012c5e3ee0017e0800251265f14802a08780c700015080368cb314000e037dd8001008000a310c9c880c8080067f022b98800a43aab4008c0825f33000d0482281bf9f4007cbdb1e400180405fc00ae08011690bb9c8804e08025f7016a948002207e180052086c36b0000fc800e0801073001e68803615758c002a0fb39800e2743c0400b408010af00dd0480e4082ab8f0000848002080001f0e60008028221910003c0490980020145bc802dc100003509b6c081140808699002a08800408022e503dc50803c01dfe8008008003cb08004cd00f959004c100003d91e3008072085869f0000fc805a08009710846a8808a07f1ac00186337d401160a79c6100000881c208111290001dc8184080064d007ddc8014096fdc00363a1828001e0801a7b00121c802808003011f0104c0500906321000044804c087332d00003c8026,
  0x80008908001c10bdab1008c080002908000952046090036085b3d500009480be080dd1500525082e83d104000ec5c89e800ea4de8640186098848002a08006a10166fc800a06d1a0002008026b300c0a082d60811509000944802a62b420000a0801b4f01926c801408001e70387ac803a0802d490007b0805c080049317e55880041cb6300042080138b009f24801408700910000dc80280803eef0543e480500800305017c14802a2f0f00002e1e9b1c000608036230009a880f008045310004c880240a8ed001b204643c03ca08017b300c5b88018036b580018b3c95800084557b8003a48fffc00660800709009678802a08007db0043d480660782e8006008028670e053881260800a630b9d54802c369eec00a648bf280092080018d00e894800a03084000bc58760800160801d410d5a5c808c2036a4001808828c00d0acdf340002080179f0011b08036,
  0x80037700ac98803e3f8ee40036050210001657321c001e33e5c8006e08001bb7c81fc80365f6f200010080001708000a74a1f01002c080015d0864c8801e08012bf002ad48082055728001208000831076ac818e0e1b680004508aa00060080834d0001e0800e08011a500a4bc804e0800b2d0106d880120800f5300d37c80040807f6300072c800604fbf00030080025900fb70801e0e664c0036080bbcf002da8819208000492c7e348006023b68004a080199700ce5c86ac08058ff008eec803208004cf005858801e08722c004e01f090003408174f700028880260ea574001cccc7ec004a08009a900305080be08000e50800119033b7d00c6080ba0d000258802601eb0c00dc0265140068087d6c000608005ad102f388054080028100590080162e1004005408012470010448068083fe9b000434800608093970002908060572b9000100801253020490803c080491f008e0880b4,
  0x807ef10143a080080803925003470807608062db009d44806e0802e3f034508803c08043eb000f50822e05298400a045a49404440950c4000e086d10001c019d28000c0801b25000e40806e08bbaef00001c80120e06c0004c08003730f568880d40801cc9000a00802802b6b00018152880001208018df02c8ec803e08008530045e08096a5253c009429c13c01dc0abca400ae7431b80010080043f012be88006082577100008480180377c40002080006d08000a7882cc9000c73e50000340d9e78003c08001cf042de0804a08095b700043c804c08056ff0003b4801a1bea40004e027d84000a0800529003090808c080125f1a8558804612903c0042082746d0000d88042084246700003c802a080031d064170821c08008bd17d52880126ed80404c408f684d000014812a08037f1017ce8804a0db584000a080033b150c308014081260d0003888016029b740012,
  0x800a3100aa1c80384542ec00060a9ad800340801639000ab0802a080bf870005ac803c18c00c00380803383019924804e0820a29000cc8800a0803215041afc800e83b3b8000a08026ef0009fc80ba080003b080024b076741000e081caff000914806440548c00120800dd5003318812008004a3093b2880982cf4e800a0080118d00124880801150d801868a557c0016ba0270017c080635f004088816808a2af100002880180812dcf000ef88076080a0b5002034800223e1180244143be000620800a81001a0c80e8080009d08001a50334a500a41b0dcc003c0800f0d00b3b481781a4eac001e08024bb002220801a01ca0c003608028ed02b5408004c5d3780066021714000c080069d013884800c0b10b4005008000e5011174804002ef740054155c7c006c08000a308000c5063f9d008a080c8ef001938803883fed8001008007c900a0c880e0028978003c01e4400190,
  0x44808005a0801cc90036b4800c20aaec000608009d90d2f00800803faf0000411ed58000808f05dd0000288090080016700c8f88024080e73d001450802a080590300073c803009e6ec001e080df13002f8080300801efd0959e080240814549000608801c08000ad15876080604a9a600036083e38900024c81ce08183110001f88014080e5930063d0818403dde8058a2dc56c0148194cac0038080232901f894800620a5a8000a0907a400020801afb033dd0807e0800bcb53ed248036091dd800480a753c30000088028080e94b0005e8803608001f301dfac802408d8ead00002480060805cbd0032288032084b7f900010480a008ae94003c7b2c940026080004f0bba008016080b3cb002ea4802008051df0205c4802402e9cc0034021bc4003ea2332800820802443000f0c814aab375000da14eb140396371750027006ba7000280802291004d408006,
  0x55e610009c088e94b00005880660c58b400300871f83000034806a080036d09160881080805fc500d8d8800c08004fd9451b0802608002f500a2748006056e48005a0802da10006dc80b8034bcc001e0800f0b0015a8803c0800ae731a5808002080a6ff00076c800a080009d056388800cc1cdd000c608006bb047004809601f8d8003e085ff4060010799c000413d19c0042020910027208252f70002cc800608000ef08002870a5e6100160800397006bdc8006293658002a487bb4000e0808a4f000ec8805408003350a661080407a895001140803ec9001758800c0800b47006450804e080082101ce3c802c38cf440052060348001a08065e300134c8022080031d03df80801a08013d5011abc805e085d7000182d0420007829ba70000c08000df05782880201cab58002e03641400360800281005f1080c00800685017b5082e8080032b00ea00840a03e174000a,
  0x800ce5439834809c0809299000b6c8024080c3b500953c80303cc77c000641144800100836bab0000d88014096e0b900001080220be14c00200801e250085fc800c08063ef0009d48010080360700bab4800e01c498000a05e02c005c081321f000904802860120c004e080059f0765008078080443b0014d0802a9ea3e40054080071f009774805c4af25401480803fe900816c8050080f9cd00297484ba080049309460880320800709080074f003c45009c0803a510019f480f60800da303ed50805808bc80000c1afec8000278ef5c0046080009d0946f88006083201500041480780800dbd002cf4804a0801bd7080d38801005218800240800101080040700fea1009208007b500779c802a080346d008248801608000c1012b94803c17cbec0006080001d080006b1eff790018298098001a41ea2402aa080215f001500816a086d0401960800e9b1cc50080900a8720001a11c68c0130058cec009e,
  0x8889990000a8808a08001c90094ec803e08379f30004e8804c08013df0ce7c08008293a70005481cc380064177240000c08168d100031880443f1fa00160087c00f00006083d401b068045c080059950de80801e2f191c001e516e180018100030100b558803608001df02d9ac8024080022303fd4c80f4a9f194002034d21c00160801d7d001050800840bdc00028080006108001371684b10048080621701eea0800c0867a80018195be8000c029b8000120807f8d003384801e034ce0003c75ac080018035a78005605935c000608000350f28c08004080b0cb0005e8802a08006ad700e5480b6080024155e6b8808e06c684024894a1dc0040ab7e0c005a22ae08005cc5996001f008000350cbe8081ce0a371c02e45b6b7c001002abc4000c080021d0106bc8030082d7bd00006c806e1cdfc8000c1e2e900066,
  0x800aed06f0b0804257038c00c0c9b30c00e840b0cc004208010f30fe71880500803533001a188078082af410005788064080051b0dea80800e1b29e4001c1c623c0062080032b0686c880ea02af7c0010d2120c00020800e3b009f70801c08002e7100ba8800e0800c2502ac7c80460801051006210800e05183c00100808f830068f4803626f6b8025a0800097080016f03910d014208058550033f0848808012c1033e6080964a174c003a0800e59018600801408184e70000c880160800aab12b85c800c08003cb0802448008d3e5cc009408008510107348048080090702efbc804822b45c001e08001e70b490080240247980068080051100cb788006885f7c001c08018850a5e64805408023330045b4805c38ef9c0018062b0c00220800be10dcfb080080350c00004080fad90002b8801855e648003e6bee64009472b63400420800409004fe080240800b11239cb88018,
  0x80090700380c802a030e30001856d6800040080fceb003f00802a07d67c002608008f931c2e080340801acf077bc88014063830001e8d2f84004610000078e7718801e08002930e18ac8012083e25d000228801a01ad7c00240808eab0007e4800c056f84003450cd0c00143b67ec001e080045d005e48803608000e9052b9480b8063864002a080083390b5f8805a0636e4022a080013900d7b081965af4bc00ce08000ad016be8802a08006df0090dc810008000df0800301097bcd0056075568000a20b83c000641bc9800360800751002ed480322317180042a241bc000a08001df009240802c057cb800180f28d800841af09000181e43000064cf39a8000e0ad4dc0016080004f08000591b30f1005c08008cb4b1178803c03b0c00070080009703fae080e4592e48035c3d25e00052083d6f700009c828e08006790095a08038,
  0x80280307b6fc8060080028100e994802c0266cc002802e1ac00060805a0d004b18801808150f7001848802a0803599074424802c507efc006a08091c1000798801e08002b3007e9c803c08116dd004284801a08008530115d0800a1556940090430e84003008001b7008154803c4d7cfc005a0802669069390807808414250000c08012080033b00468c81221699280622080059500b1e4800803040c00226456c000620251840040080adff000204804416b95c0024088ccf500002c802860b22c001e0806fe300a7a0803231bd9c004034fc5c00120800641004038806c080035908007ed005941008c1e8ba800724d672c007e08013d5001fe8806608024430a2274805a080023b0fe03880b8080062300e3b8808a080144d000e348024080051513ded48014069fac00600b90ccd000004800a1b0900072037a7c000f2080228701cf348012556bb8004893b2280012,
  0xa61a94007c08001cd080096b0093fd00300808dc5000aec8156080151f116298802408073bd01581080360c4d34004268be600002080008b0f0e2c800a2523d800560826a3d000754800c08000bf01e3ac801e080084142ccc88046080b21f0025bc8002c91798000c0802b7b0009a0800621f5d4007002388c000808006fb0385cc805a08007cf0a3f70800abe9efc004408003d7006334804206f11000100813bd10000f0808a08000e501032c814608006ad015d90866c080095900cc58800c08001fd3eeea0825208001010106c4c012084c9750002d8802e08031f7000d44800c1e97a400440800c0703a2048028084a3bf00015c8054080242900096c8006086a9430001c880060802e0d053964804e0800d8b052950802ad829dc000e64a980002a08097c300062c8016080130d395400804809af50001ac395ec00040243e4008608967f10000b8800408004fdd4a7e0800c25c9f8009c0802af1000690802a,
  0x80094f009bdc837408016e5000a54801008009fd03690c802a0842fad0002888030080813b00a848802a08002ab2f9a248120080009d080010d12e09502640800329080046900a65d00ce0803a2b004d50806608029e90d61148004080025f67052480300809f6d00c504802608001bb03b6f08016b46a8c00020567800064163968005042b0c80030c2f368000c0808a49000560806c080007f05171880124e7244007c30c1ec00f8b7d54401a208121b700052880aa080319f002fe481ce08002d7014be8826a19bc3400120801c3302fbf080062a76c4000a080071f850bf0800851bf60003408010fd009b58800e0cb8f5900000480220831d6900055880d40892d0015a080e44004481727c00360802ff500092880100830341000138802021d6a800520a56fc011a081b1f30009f080120a5967f00000c803001a9dc002c31d8e40058080179500b214830208001df00e98083c602dfd4000c,
  0x83ce8008036b678000c08005fb3db0d0801e0808af100042480520806ebd0002708038031ac0001008032cf069a208078082209f0009908090080048b0b23508050021770004c080c49d008bf8801a234fc40016b7b838001a0800869006ca48018080283f000f74802e080046914a0a8806e12782c000c0808a41005f8c802a030790004608bb21700008480e40803d330044ac8284a4ab24051a0804297015ea080e40813379000138801402c5f0000c0802ccb003368805a08010af090c7c8040069f6c006c0bc5a40026080007f10b580805203b034000cb12e2c0032143360007808003b900d090815002c510002203b6c4002608003df012bc080ac0801fd305c118809201defc0028080008b080015123d175000e0800c11002c6880600859afd0002a880280804553001ba8802a0802fdb08c694803002e824000299c7f0003408003cb0a31e880bc080238f0008308166,
  0x813e8f0029608196175b9c030e08019ed0f14188006081a47900160c802e0801343003990803c0c57480038b3ca68008e080385f00768c803c0e997c001a080006d06c800800c08016690011f88012022c94001e033a78004008069c5001ff8801423ff20022808161a1002470806a0800949124b0c81d008031c30010c4814801ce0c00080801d09018b8c80520800cf101acb880a208007270964bc80120e3af00278080d069000b80802220127c000e08019a90011e0807091ac40002c08073810018c880220800d870edf0c80600de75c0002080020008402dbc80012083f86900008c800401f92c001864145400200834fed0002e4807608004cd089070801808014e32462a0819a0805c8700b444805ac0791800fa1b780c023009673c0034bd48e40056080bc3b0005f0805808007cf673da0804203b61c03c60809af3004dd0805c860d980058,
  0x8018f50009c080180803b810185d08050080045d2a2050801c080553d014d488032080042d009754803a66366001da0805435001d9482e4080013d030ac480120a7440001c0835e8700067880545c2da000fc29e5a8027e16aca4001e3c7af0000a076fbc001a080035f00fef8805a082de03000194801008007db141bac81dc0800ceb1fc0fc8018080b1f100816480100808db50022ec808a080006708000b52013a900020800527007ae48018078d64003a164eb00026095164000a0800107129d5081f41b50a80058032fe80296485fe400a0081f6ed000ce482160802c8700234080f63727740080081989100040c8042074990004608005031bdbfc802c7dae6c00165cea4000085237b0001808029f3001480801e0809ab7004e04801e08003b3004ef8805208a8d2b00006c8014080191b0064fc80780252f4001c30d9740006080017f026f5881c804b378008c,
  0x8001f31c54088050080033b01dfd8811819408800e0081266700017880783ed088064008021f100472880300976383000018802a2f3e2c0008080dca90002d48006080abc5000a58803c031700000627a8c4002258095000240795a8009e11b06c00ee053f70004a77701c00e40800fad014a7c804637c998002401aca0000e0802c7704ad1480947eab6c004a887cd801309ee7b800240805cdd0085e080302e25400020080eed5001f0080120806cb30175f4806008003970800593005d2d000c08003e502dd0c8094080026501305c80ea1219c8012808024f50cbc48827a081101d00090c8210080539f0005dc80f20809feb000740807e4736a400ea1b42d0006c08b28710000288028576318000e084b9e90000748024365d94000a0800815006f9081383857a0000808002c5280730805a0986313000014804008552a700018c808c2ee7dc0022,
  0x80296f009a2c802612f9680010080062f0b46d880b66e972c001c08003373bc424803c080143b01323c80324a7758002e080098905cdcc802619c60000460468b4001406b234002a09dcb8010c3a716000ce134e2400e846b23401220a447000ee08000e901488c8474080835d00057c802401d1e4005ab5ccb0001e30df14009676ce18005a08030790014f480740d6e5c003688fa00001e082a90b00011c804c3137c4001407caec0046080175d0138a880800a5a480054080008b02179080422e7594002405095c002e075198001e0800c5f018bdc800e1aa490009009324d500001080c408425800680803a5b000838800c1654400046080137b0913d4810233681000740a90951000008800604bd34000c27890c00960801159017ac880240803121000cb0800a0800b2d006ce4802a,
  0x374c4005c0816c430011d480121eae88000a080093507cfec801408006fd002bac803056d0a400108378c4002c2381fc00780802d49000acc805a1ef0d0000c080006d14e58880ac080071f8301c0807a026d5c0072c9392801ae081b1b70016d4801a080006708000bf4bfaa9000402e83004582b4c60002208051b900642c800e080215902f9c0803c20e2b8004009145800a80ed19800c808075d101407880d0080048109f9188132397f2c00300800e710ab5c4801a080276b00077080ac5dcbb800680405e8005a080077302f03c80040582e4001a08004930042288094c79ad000026742f40144080028d15feec80a2a733c00076084bcbb00015c8038080016f05258c8424080004f1f6ee4801a080025100d408802208118130045cc80362f8b78008408000f108008410159f1009026c9d0019a08021fb0010848030258db4002e18e7600006,
  0x6df30001c08001eb080040702fc89001e0a8cb40020033a4c001c27a61400540801885000c8480060801f5100d110804a081663f000b8c80120d84a800b40beb5000d0048f3000da049724025c39327c02a8045a94003008493f1000064808208222830000f0806643ae440110084344b000094822208000f10d160080220818a5d00093c80080800cf1045784803a08038ff059358800e080078d002434800408036b904be0480380805f63002b7c80104c359c0066081a4fd0003d8803c390840000c080015d00ce588198080045d08005e70069a9006c9025e000140800e4b005e88801c0814ad3000240800c080a4f30037c8801408077e9002080803408512802c61bd5ec001602586000e4080110b1a03b88056080175d00a5348010024a5c0050038264001808008ad00b4048016080079d0020d0802a08006d900e364801202ed8800fe2a536c0406081be8f0001508006,
  0x55ced000580801f670396c0800e082bc510001348028051744000e01fee800280800af3004db8807e080009d02294480a4760a4400ca42153000320800737002c2485824e324802105df4880004080249b0d2300801a0197a4004203b5e8004c0808f4500087080788c6f40001e080007133b094801e080017f9cec588026082904000406f02400b4b82ccc00560802345084f2080460803fcd0051b4803c05b5e400b0404f2c0076085cf290000308008080046306428080761a4c84002a080ac000f805db50008415b198003c0800d3f007030805a03d2d4011208002b38a187883f802a0f8000a0803637076d7c801e08000c704fd5880780420180144080033704e540812608018b9001b54801e080098981e62880cea5022c00a80807dd5000a54801608001df085860800e3a25ec0024080854b0146d480940c3eac0032,
  0x800565c3b4608078025950002a12ef1c001e08005e700b9a0802a08009fd02250c803886173400100db3fc0054080000d658e54810802febc01ac18f4fc00ac0807169000264859408030d10043bc80ae36dbf0004a0259240022080010701ba68801a080016108002a1069a3500be086bb2700004880183b00e800260d55d4004e2711f0000a0802c39005e2c803608374210005708002080275f0273ec80120806251001b2880760899d330000b480260d53500022080b50f000d1480920800a75001858801e0800a9f0af07c805208004250b7d6880360696fc00380800c91033914800a036948000c08009850d080080200800107051ec082400801edd1741c08504080013d19c5e8804c0800c25001c2081ec0cd248001a01a68c000c0e7e3c00460485d000020a41a4000a18000073455e880123162e40030080138101328480181452b400b008003b300bbcc80ea,
  0x800eb900783c802a408708003c043830001e056a3c002a0823e43000300800ed899ac000a080124705abd0800201f004005a16ae1802f80803f370192a88428020338016c8b0500007a383f74005a17d8d8000408000c70800251059cd1004a1b1b1c00780800293d563ac8028080a00d009ffc805a56cda80014130fa0002e080006b080016f034c45008a08016130bb1108006021864000208000e348f76080186a5e300018c49ac000044f08780024043290002407d328004e0ba59401640bdd375000004800c07c98401c208005031002e886ba0829c45000b5c801e21e078002406827000040800905004c98801e08019cf015a4480247fe00c002c3a7d2c00160800cfb4af520800608064850003fc8054090774002c080299b0009348016599d18002c021a90004652233c006e032d580004,
  0x31bd8017c08000bf08006530265d1003c4ee2e800b8080005908000ad04efd9018c080097772d2f0800e08008050023cc800410404c006e08019db000c50803001bad0007812296000b81ba3b00054080403f03142880189fe178003203229c009442444c005c0949fc0094080018d00b96480660aaa6000240800d032e00c881b807142801c274f1ac029e8641f800020810ccd00053c800a080049d00a7d0808609a6cc0012b101a0002a08062a500b68c804601f800004a67e71c01c849bc34001e02522000040802a2f00a548808c080129700b080805e08009ad121eb4802a0f489000140a29ba3000008804008001b7156078801408000c1069f20800a090b12700002480ec2033b400b208016cf102b70801405af9800160800161dc2e3480140804e8b00902c800a08004bd268140807e281784002a01a370002a125fdc0060,
  0x806ae10099d480364499f0001e05beac001e0832b0300081880060954ac00166287a00060080a56d0008a080200911e0000a08003a9080041b005e75001e080008308000ef2c03d1006e06043c00282ccbbc001201d34000200800851017c00802201ca1c003008031a900315c808a0854f37000348806208030a301b59c8018083be0d0003dc805a0800779007ca080a21aec64002e080002508000d3089d01004a0495040018081ee230000c48034d190ac03ce0d3b38001e131ee400824442b8000e08002c5091a2c802e04a28001080851e4500033082966cca64010c0c8544002c04a93c008ab0a2c000280802f8300429080a808003c72b3e60800e0800529002e94801e08008efa8ffc8802a0c91f4004c3f71f400721db0380008101f1800340800ffb0826808008080076d00205080346e899800e61dba54016ec13360007c,
  0x23923800500800287166858800c222d30009a0801feb017b14801815fa5c000608016af00b1c0800608223a50001ec80300801f9d001fec805c0888640058021fcc001250da98001807d568003808001517f4b5880f0360808008e08003ad171b048008aaa71c001c342a5c004a0802275000970805a31a83c0316080177b013e30801208495af00012c80120801d210160c8803c080021d025a70801e38f8bc001a07984000dc0874e4300010884e82db88800580800133055e78805c07e4f0004608001bb2a18cc808a0f6cf0002c08003b9c159e8806008000a307b148802e8be7ec000e04906000181a1af0000c41135800120803b590003ec802408044530183048048034abc0004d131cc0120081363f00084c801e08005bf0d25e8809c080028d3302a0802a080013d08002f502f5bd076e01a010029408000496745c88008080028d1b5738801e,
  0x20ec9401c26a78f00004255d38000603909c002a08003df085ae8802a0800f1702cf34801a906e00005e04a46c0026199f88018008001cf00ea28843808004e1003608801036058800c06c808800120800d130cb6c4800e080bb430001a8804004f608003c080002f080033b0987f1003608001f70084b4800608037f70613988050080033708003fb008849000c0800517011a8080de1016a4011e08011830148f881620806f170017c4801a93dd90001008011ef1c38f0800e08013ff00111480340800745022524801804d7cc000608008db7af0d0805a0801c2700b5a4800e0800b65014ea080e408309890003b882e28d6e54003a086c8bf000060809c08c268000e0816b49000674803449131c000e197c180510080099b0025a880ca0a3008300000c80bc08524570000dc802ac2add80028348b280020084ee330000688024050e10003a08007b54bfedc80ae70d160003c,
  0x80034700da9080040800463003d98800608058b5000e9480122699e80066080161b1dd414805a42f1680006d99734000808064c1000ac480460807925004cb0806628a1cc001e0800089062e08804408a0e00040374ee001a6080349700046481da08000831a4520800408579df0000a880c8026498001608001fd01bd7480240800f950cd53c80300804a4501553480fed72898000a08051890031a48012080015d058980806e0802af100a8ac80460d3608004e080397902300480680864cdb0000348228330fdc007203e528007e0a77bc0184080630d007c4480120813e910000f0800e0698cc000a18f72000120bf7cc004202f5c804b008001a50646f88014080253d006df080106016500008037e4001480246300014c69b98000c8b5b900066c66c4400224a48a00140757220007e0815d401183aacc400e0,
  0x4ad2980034080033502ad8080244568e8004a96f91c001e08152f3000da88010085ea8000e080015b01c594804c0801d9902a864807a080082301bc20808a0805d410003d4808e08006c5021990802a0800dab056f3480506cf904001008001b10156e480120fd788006e18a12c01da0800b5102f2e8844408007bb27f760803a03a7c4001e08007db0c13b080480800a7f1d00a0809e0810d270031cc801c088995f00012c800e083d33f0001f08094080565d000768802a08032cb03104480603720e40032038270000a08001c11038e48018049734006c03911400060801dc5006dc88056367c9400780800ddb004c3c800a13bbe800120ddc04000208001a3da26f080720cd32400520800175906528800808011f50049a8806a04032c00245addf400660802c41000b1082a808cadab00002080d80a29a1d00001080820804787011ab4808c15e95c0040080062f01b36c8002,
  0x2dc9c00180253a4005c295d0c005e01a11800422e6374001e232db80006082bb59000744800c08f9c400840c76440042040b78005c081022900070080de022fdc019608000c504b618819e51e0ac02ee0800013080006d0c8d01017a0800455380d3c82b2080316707f548803e0802581103c6c807608012230951c080380806553004ed08018080e5a3003be08082085071f00006c8026080036d080044300e4710048083b4af0001c0801e1f735c000cbdfd34000a08005813f88f8800808b3b330000b8801008a87b700001880200e02b8002206c0b4001e01b408001a080028103f3a480780819115000794823a082b0c7000730805293ea3c003e080a4cb00119080100800167080018d04641100680800a63053240806008005d500eb00805e080756b00023482cc080165501769c8372080a075007118800608024d70154fc800a0800cbb008808801e081638b0001d4803847120c00880800209da6a248002,
  0x9cd98900000880160801d1b008094806cbffc7c000c3ce28c00060800f3100a6e0801801b630002408006fb035868800e08025cd018af480121cfaa8000a08053810021248006080021d145f08801a08db14005a0802d650077208004231228003c086b6c9000060800c0860eb7000078803c4a6cd0006e223f1c00340800c2f003b64800c101dfc0054a8cc840036080070910e120802408000650351a88128b4fb3800d00902805000048804e080a31f0094d4800e137f3000060782bc007c024d44004447b52c02a001d55405a60337e800280801fe1130b78801e0800c3105472c801804926c00aec1a040001409baf800520800761004524803217cf5000160801b5503f2048038089324002a078aa0001c081d2d9000cd880360823f0b000b9480320812cf1000358800a080d01300728480482e0a1c0044b8ce7c0010,
  0x2a2d20007c08196b7000d38806c2ea8b000020800a8b2d10fc8010080125301682480ec089c1ff00001c81aa07558001cc080132d02abe8803608185ef0001ec80180801b47004f5c800e0800833d56a308012758f8c00185fcb54009a080125f3c6d6880ba0807993000864823a2511c001f208039fb0162cc80980800d2d0021f480787201c4003a03d90800020800f470172548094080003d055a4c80380398240048d8ad7401e41b9e4c0042023cd0002c08011c5003c588042080a93100094c800a080017f08ade0800222a2c4002a0801f7b001b98803c080172305fef080c4080003d08000bf03b9e9002a08011fb025c8c801a080004712d0008004069d08002622cd24005a0807027000d48801682bfb400385b1474000a048df8005417f2e0007e10c74c0002080326f003b60801c08007130463088074080059500338081da2dcf1404440aeb1402be,
  0xd12e5400120379c800e6080855d002104803a080a0d9000258805a034e54015e08010af017e588228080215f02637880cac07314008cd5b5e4004604da600086bad1cc001608004b10082c8802c09c850005a0296d4027c080049d7ef5a4821a080062fab8c7080cc2be0d800b019f1380004151890004e031344001208000430370b0806004c11000122b034400020801df9002308801802985800360ff61c00483d6354018608064f900061081a808003fd046b00802407c848003205b88c0028080016702dbc480780800199ab825c801808001eb018414806008000c5205bb48006080009d4d0aa880140aad70005409dab950000088046192aec00e00cb90c0064081681300015c81b008033f100263480d41615dc023202aa3800080800d03008068801e064fe40066080da230001f0804008001670281d080c8,
  0x8006a14acd70805e3924cc00de3e02c803e40b0c70003e080013308001b10dea3500c020999c014e0803f7d001848804a08be1c9000094800a1c707001d40800269080039701993901340800c95003fa0804c0417780068080187f00a35880180800125064fe8803a080033b0207248008082afb50000bc805eb3ea88002a0806cb30055bc804a734d200004033cd800622325bc000c0800779002be4802e0800a390184e0800e0803857000b24801201afe000a89afa30008203846c00020801625002a5880362e1cb40090080086906c3bc8070052f44007a0835989000058833408005e70ca2c084b68fa21c014c10000294ff5ec800a0ebed8002c08002e70ca9708010022fb0000e0802a13002654801808671e100004480169a4598000802fc18008e176a9c001808225eb0004a480088de36c00580800a13006f54804aabd6d8003648653c0010,
  0x800c1102b674800e081844900053880400800251035c58807a0bda4c00900807907001b04800414d2f40038032c5c004e0466d0004c080011503fb5880c2a6e40c023a08058a90004a085340800083080011b0c5ca90004a6ff50002a0800101239b8c802c024afc0042080d2fd006680801c0851d91000228801e08026c304335c8092075fe8004698f52c00420861307000078800e0831a4000a13a2c8005408127c9003000806602277c00620d489000d208076db0003148034080040702027480360819a470000a8801808011a70114d880500345c800060819afb001834806008000e32d98e480046086c4005408005150800647004495003e081d8eb000d70805e0801795158dcc80421f63500008090b20009611f3540016080154903d158803c71a3900002086f6b90000a4804619d580000c2b3278001408000a323b6408004100003d760e78807408015050017308090,
  0x80c64f0063f08156080105100792c803c03b13c00da080006d233fa8800608051c100680c805803f0b4003e0800b931376c080181474d00228966040000a08004fd002c4c80a4080100f24757c800a0570f0010a1c2c94005208005ad01003882e208000430800257038e8d011a3f432000200549e00036080316d00356c800c080752500baf48012080180700135880421376840046598f980018080079f12808880324ce364006608006230eac68804e0800aab02ad4c80060800bcb1281a0800608007db8a974c800a0802d7102490081a6080002908000833315a5044e7bb148006822ea78000a080227f05d5948002080001d080016107fd5100ae080f1400a608000292fe7e880cc080980900297080da080a42100363480c00f72f400280a6764001a09b8e8002203c9cc00720801ebb01e9f080180800065080049305b6e100f0080103d004500801a08200b100013c80660803d0d000a00800a080094f39d80c803c,
  0xcb584000d2235eec004e081ec4f00010080180800209015f50801c04a08800c808018b301ef288118080008b08001cd0270d900020334f400300801ab1012fd4801e0805c39000578800a0800371012a5c806245dba000100800ffd00b9408024621c18004a0800a9f388dcc8096123418002215bb44003c080741b00216c803630993000026f8444008a909608011808001010800167087cd9018c0cddd002223215c4024e2a3cb00018088d307000020801008001c1080051101a281002c1db228000608004bd05a01c801008003ad02b2b4802a7349880038086ca800e209de74700000c825e1ff338004a65b58c001208000c10b0c00805206e34c000ed1f840001e58624c00c024e6a400904e9494000a080a10b000db0802c0801edd09ce3880220802615006714807a0800d21009f4081a232690401c2261348006e080e58b005e8480a6,
  0x20d724001c57d1f4001e0802ac50016f88062080010d024b3c803408004bd0d32fc801208001cf010098802c08034a5003770800c08007c901668880b21b8a9c0026080020908003730151590016080022300732c8012080cf9d00232880186f2ce8004a08005fb00ba1c80281276ec007842cbf400fe080413f0297b8804c0803f8b003b40842e059474034c801c6c0014c7a14c000a0b88f0001a03f1dc0064080394102f55c800e0801b05003f08801614ff94003c17edc4008a080023b08005510117c100142f50b8006008053810003f8808e080417b000384800e22d8600010080038f867180806869d81000043dcb1800020807d3900033481d8418e9c008c09ad3c0046080009d080019903399100aa24839c04ae08000831eee208176295fdc00240800107181604801c08150430000fc8002031010000a08007f708e2248012051fa8002c080db730059208030,
  0xc7614c0024070a9400360800bf53f5f40803008005bf0035a0809208009891c7bac800c0804d9502806480fc080392900112c822612ada0013e09117c006c58b39c002c080018d21e414802463c6a40078080116f00293c803c10c7a40016080121d12d8d880121758b400426997b00078080001f0b6340845c08022bd000e88807a0800257037ebc802abccfc000542a2ea80046080ff2f003aa4801a080468d042d58805e18d1c40060080161300180c801a0a205800587a5428003e09130b3000014801205d118009611db74002e01d4f00090124a70000608486dd00006c80b031df6c00180800a7b1cd78c80181cb91c00b4086499300002c80fc08015830d9a448360035c840082082ad9f0000c0810434034801f2a3720c003a4dac60002a0800da327b10c801e0800043253290801a080015b08002e702e03500d80800c310034c48030,
  0x80064d43b4e0805a0877bd500018c80180800eb1051f24806008008830036cc801e0800727359700800808072cd0175f080785e4000005208166e100258c802c080040f862864807808008ad088fac8142080148d3167d080e40287e8005c3b33f000180805ca700bda08006131a8c006608002a5005a68801e029bcc008a08007bba07af880280800191030318808c080001f176330800c080352d000dd882460809acf00028c81800b70e59000004822202e268000608017b9005e4c800a080092f00bb08801e0800d8d063984803c0e14ec002a0800425cb3940801a28d8b4007008003b302754c800c08001b1138e9480480c7bcc001803c3b4002a080000d1cb60080020895ee100002c800a1f0f380014083b9bd000040803a080022d0296948054080028d080029502d33d001408038a700338c803a0800b7b024228802608016d919030c8306028a90003a1f35fc01a40811791001a4c80621bc010004e080803f0004fc8010,
  0x8c224008e08004c100d9508036094185700000c805408037c900045c800c08036cd041cc4801a08003471ae8708070080095f1b71d0800c0804f6702428880080802b27001a48812041502800340801da706daa08030080060d2cf4c08036080d4050002f480120800c770503108110080240500df30805a08003f101cab4816e0801273038180801c21bfb80018080dbad007ea880060800b6f00372c807e235a700024031038007a080c88100013c8046908e38002408001a312cc00801e73638c001a0800be9069a7080280aac40004a08b474002408147a10005248022080013d0a94a0800c080006b08001f705eb7900b608214ff0003c480160bd270015008001f30152708098080044f185f2080be0347dc0276081c1cf000138830c080061f01bba0802a037ecc00920b0e28002a08619010000a48024084e8dd0001dc80840800527065b6c80040804cf300455480382eb6ac001208dd180066080048b09586c805e,
  0x8002a1008474804c0801e7101191c80360800c953f024080780800a97127290800208000e901a9cc806c039fac001666ad5800ce0800db707484c808a05288800ca042b940002080082722fa0080a2021b8c01961860f0006ec6686c00ac37889400b066b32402524ca498024c0808a0b00ab4080360ad6bc002808002690473f480060807187000ac8805a08002cf2909dc803c080004f08002c51cdbbd00ae081ec59000d50800808003970a6a20802e0800823a7af3c800208021b50055008004db0918001e08006cd662a3c804e080028114ca60804e080045d08bc2c803680a798003c08126a70035a0805408012c10196c880240800cb501fa10807208001a50dbcb480363d93e0006c08005ad026fe8803e02630c01ce0806e290031f0805808280070000c0800c08014bd00b1d880920804dfb003994801c09aa9400b408003770ed114801e08000291657988104080038b08005c9004fa1040208097d300106480a8,
  0x650d70015402fcb8003808004eb551e1881f0080aa39000e88808014b70802640806b930073f083ca08007ed00f30c801e803220007808002dd02625080140802275000d48801c08073e70014708038080856d001120801c0802911009ac88020af7618005802f9e800aa0800b51019bec802808007c90254dc808a08002b3170ac08012080486b01c83c800e2c180000161c81ec0006080e81b0008e8802a08246b5000f548024a95264003c080253d08310c803c0804b59000324803808010f100bbb480ae376070002a071e1c01bc080048b014f84827a0a9cb00092080489b002b94806c082170d0000bc810c0800469055014800c13fecc00240800bf51f15a4802a0809053000258802a01a9f400300802ea5002bd4800208008ad0313f08028080010d02fe20802a506a0c00122fbe78000202009c00b20800097078c00803e4b55cc002208ff4000486913b000b6,
  0x87101c00108d897c0078080062b024f0c803e5f24e0000429b3080054041970004206a05c00aa0801795001a7880180801a8912d028801e746fec02520800abd0dd75883362dec9c000408011a10112d4806060b30400241173e40012114e58003e4fde540022080954b0067c88014074d8000401902000020026fc0000a080205f0273e48062390f280048093508000c08003f108004a900aac100520812ed100036c805a080078b210f7883ba0a77f7f00000c80c008006a1648f0c80b608093a70002d8827644cc8c019c08acfcf0000cc812008016090021cc800650ecf8005a080095f002cac803e080018d080037704aa89005a08cc18b000014805408013811c44ec80120801307401fa8808808006cd0038288014096a90003423002800540800e35002520807e0d59e4002a2de130003008011a712f39080080800a3d006b60802a0800191009ca4804e,
  0x35a6f00002080388f00067480281ce66c001e080013908001bb11d241009e037784004208012b53237808142146ff403c8161ca4005444b30c03d20294a000de3a27dc00240b60b4007008bdab700003c802a6f94c800060800dff008334800e623ec0002e0800c7300150c800208002810134208018080019900ebd080045a9ca800420801835001b3c801813cbb4002c08009f721f004808e080102b002a0080920870a05000104807c87bc7c002c08003f10707b4801608000c7051360801408176cb0000c8803c08027b902c740804608003770918fc80783d4334001e91cd28006606153c0198080094d003d2c835608f2e3f00002080120880893000034801201b5a8004605f49c01b0080003d1000097110cf5007a08006bb8bbe9880040808ab300a59080360ccffc001ac96fb000c0022f1001ea18e55c0152068578000c02d280002a,
  0x81fadd0007ac82f408001fd0c0df48144099bbc002a080ca550001c0800a0a4ea400300b8f2c004202cec80006080003d06971480260804bdf0004d080100810f7b0001b0800c080067f2e975880140a72100012093d0b300002c80dc08040bd007d4c8078058734000608014b702bff8800604b3fc00320800fa300c328800a08002b316a2ec801e0b3ad800540b5cb0004223b734001408012d1001edc801802bd8c000a080041b01542080d225e72c005a0800517727d288042080001f08000d311f9f502c008006a10066f4829a0854cdf00005084180801d3f000ba080020854c610000dc802a10ee98004c01e5700050080b2130051d080040906d1b000018804208608b900024c800603e5c8000802d6e8002808002e30cb448800c080002b08003a9264001003808001a5d2f37080048cbb7800063b16cc00260803445002690802e081d47900008480620900d0005808009070023a08048,
  0x80952d001498802820d948001a08004a9006c2c8022080a7bf00024080440800959093c8880b40800f0b02d1908094080009748b44880ea080a597004e548138665154000808261df000aac8048080013708002ef015b8d00540b37d4000a05c958007e08003df08ebe480320800a8505a7d880540809851003b0080060af81c005413e1840004058ecc008ca39f340168084a10100020c80dc0801ec50065dc80020893600010080048130a980800808020110707f0827001aa7000be942c240044080080f4922bc8180080b91b000f5c8028080277f0269dc807e0802831015540802c08036f7078cb880ba080982f0001f48052080042d0041d0800c080010f080022d0441a900a40245f000a04f6d10000c0803143006d3880f0080b53f004038800e06da540088080279d002274801203e1180084080819d0014a0803c08000ad0651a8800e08016f71e275c805eb90b50019a022e9401da08000490800083932ab900d2,
  0x9567450000188056080480b002edc802808023dd054d148002080008903da68801608008cb06a01480f2960e180028049698004207ecfc00de08068e1001d28805c042e8004e008001df619240809408005c9068628801e04dea40054072f0c001a08022850011808064080297500d278801e65241c008608002410141708010080145904e57080e40811da7000fd8802c070010004c08191ff00175880020806f7d0024a4803c0809521001d748046026430005c0800df3001fa880166702e4005001e4fc001208097b1003118803c4b6430006a0800e090092c480140801f4b0013b48018081a69f000a1c804277774000040816655000108805c0800751309e0081180800053080018d071c7100b43395e800f64c791c021ecc26c000b410985801f64bb5ec001208018ad00f5888008d3376800180abe8b10000088018080013700bee88024080068503493081b40803c65003a988110,
  0x2184800961159b4001608843670000f080187cbd80001227a1c4003c72156c00200b711c004095858400900807901000d2c812e0810327002d38803001c32800fc08003b902261080585d5d600008080723b002530807c080861701444880aa0800e3524c08c80b808004c700ca8c82d2083ddf90003708016080006d1574f4801a0336b0000a08006f7c3fc0c80a20818427000f7880e0020ed8006a08000ef066a4480180800eed02604c803c03d17c0054081f8fd00135c804a08000f10c340080107fb1e0006864ea70001e0817071000d0480ba080c29f0018a0821c1d3368004808085a9002878801c0836a00018080136d2e8e10853c0590c8004e080340f007f6c800a080018d23b428802a7ceccc002608653bd0001b8801c080051705679080780c9240001808017d502c2b081644ae6b80028030708000c0800ed100b220802a08058150004d4805a,
  0x3b6ba8000608011a7000f6480520800829009438802a0429fc0056461ab8000c02b940001c0a5bb800260803995000f34802a0805d5b0021e8803408030e500a08081c42fdbf800c62d4d840136080107319f200801a08015372a5b7c801e08287510001708024080668900024880e2069ec4016a59ef3001ba56c0f4011c080004905509c81d80802a6b059a2480c8235514003a08006df03e730800c0800337b4fd98808408005ad0042308002080008b0788cc809608000e5d4d100802e0808f5300030c80320840847000140801c080090712f3d88072073a4c005003ad3c01f250d8e0003a2e7d2400060822b590001208014080f3410004e8804008021f10cd4e8808c080240b00c52080be0801df501389c81e048cbf40018080157f20e3a480600829eb100036c81048b242400904537dc006408013ed000f84803e5922b8002e0a251c031a0800c61024a888018,
  0x3e023800442ab1a0002e199fbc008c0808af500a5bc804c081b07700021c80a208004a99027f0800208ba3a7000034802e2cfb50008451ef5800c643bd2c008c0802fdd014b54800a082482f000690801e08067bd000384800c080069d885a448026080006b07c510800a0803ffd000a148050080028301aa7c8154082ee2500056482640802543003e7c838a08005a70094c8800c0800edb000f0080021fa9540052080b45b0002b8800e0816a5100257c80240bec340096ad966800061772bc002a59f1f800280803661003468801a050c140010d45e84002c08021fb0043dc8016d24ec0002002c5000048129770001808107e7001ac080fa02022c029029915c0028443544000e5a81400010083d97b00006081463b04d404060802113001518813842ecb800500802a73004228801008002c500f888808c0804445001940802a41896c0072,
  0x819cc300038080841ec06800460809ebd0012e4801209ac98008408204370006c080120640bc007805c8d400060800a9724b9a0805c062c7805e6031164006238b4d8002e02e1dc004408000f1c4fcc4808208010af302bb0806e3581ec00420541700052080dcdf00279c80084228940174080040f5a94848058080517902cd3c8122024e80002208004930ca01480620430a8001608003470ab7bc804e080080509afb0806c4493880020186a78007c2191e00044d2dfa8002808005990105d880bc01c4300028080001346e600802c080045d7ab388800a082076100048c803223509000100803eff03e2b08030080013340f2f081223a89940126022120029e2cf4b40078080431f00159c8026093c58300002880280878e800200a11ecd000008810605e11c0026a54ac0017e080085d02412c8140080044305497c802e,
  0xcdca4002002ff8c003a0f9f78001e0802aeb01fd1c8042087fd8900004880b602b87c000c080084105bd3c80581bbc64008c03a5ac004e77fd20020a082ec4010808004b11ba714802e080048b02bf20802c0801271008c08801c08001f702fb508006023ae4000208002e71aef00801cdc2f48006e084ca1b00029c8040123f0c003e080187100e2d0801e029c2c049c0800d8d3b0c1c801809a32c0020080202d15980c801e04b5f0001c47bb780024080b249000930801a13897c003a08011ef000c78801a08014d505f09c81a408001f300c8e4801c08003ad01aa6c807e080009d096b58805c092a40017e0801fe703bafc800811bf3400220804a0f000b108042bb8e4c001211c0b8005013aff8004c3f4ef0006067809000c00642f0006e05db8c008a08019ab16b3e0814a0fb2840034793cd40032,
  0x9528a300000c8198081ee57000984801a078e4800f6080241706e024802eb6625000780970e000260800f430d029480049b1bdc001e43335000661c506c000e08000e3030de8804c161a9000f0081013b000270801a0800c4145e44480040802f110015248092080048100b810846e0d9d8400c60800c9d018598800a08001250a00a4801208084a90013b080480800cb508df6080020859ea50000748046080103f4a39d0808a0802e7f01320c80b008099af001a0c823446a50c006008000651c600c80165679a800960801c1300c0e480180807a9300825c80720805bd5000888808407f8000032080016f01237c8004081066100321c801808001cf089dfc801e078af8000e0800c5b356c6c8046623880000c0804625002178802c0803cbf00719080a60803a51001ddc81b2081300f003aa0800c0923f790000288046121efc008c0808e510051a480a00801567008a84805a080550d002a3080d208039a700738c8048,
  0x1fd4c00180801acf02694c8024108a7400029eb0280028164b68002a69a464001a08005b30053c08058080011b014df08036082ebdd00063c800206eba00028205890001e9c3da400541133dc002a0893121000078801208008599f738c803221bcb0003606d43c005805fb2c00660801fff008508809eaa5e4c0030080064701177c8070569f64008c08285c01380800b57111be4815c0804d410010cc815633db4000ac080157f0014588044051ce0002e0829957000144809609025800240ef550004e101cdc001208017e9042bd08048080242901d9408024081395d0026b8800266eaf40426080ba25008378801e08045110003c48034771d740056080004304a2b8801c08012531e5220803608f094001208000c50388b080020801df5007aa4804c5b4934003208000b308001cf219371000a2b75bc000208012b5010dd8805e,
  0x850075000178801c083ac000065448b4001801b9240032060260001c080540d00052880260534c400340800529087ce4805408000a70486e48006080079d4dd000809615ec940012080069d006870800e0c748c0010533034005a3ac2c0005a0800a9f2434448036481ce000800800cbb002120867659a7bc014a0b8e600012031bfc00300842c770003fc803e1583600028080005908002d704f7d1000c0800e9b0392b8801a02e4b4002a930b9000f0039050001c038bf80084080564b0007b08038080adc30072e08028080006b0231f0801a669cec0108164c7400360803259004c6080120afec40028081dc21000e4c802a2c74f800060802d490a326c802c0cc37c00a2080107300f49080c6a72184003a0cb7f000020800b11022ba48138080a0b5002b4c800609781006cc1e2738000408001a308002410271b1007e,
  0xbf07ec0072243800001008000bf0ed960801416b5d800520804f49002e2c8018087805b00006c804e08002a50970f8806c08020e705a4b080860800fa7516824807c080c437001e6c80a20800b9b156eb8804e080139d0fedb484080818a430001a4834a080850d001c58802402f0e0002e08038e100174c801e08006fd0028f8804408000a3080022d01e6810010be6920001a080c01900016c801c01db7400660800d8b00cdf88030080121d004d88801e080023b2432c4806e0822a890001f08042cf6274000608746b10001a0806a080091d7d436c802a0807baf0078d8801a07670c002408139910021bc816c0805435025074808c08018eb00f4f4854c080015d02b4d480ea0951e00022346ecc002408072d90005c4803844864c0024867b6c00ee080008327750080020941317000014826a088b4810000588028080011506bf28800e0802969002e6c804e08009ef009e20800a5033040012080fe4b000138802408000670297608014,
  0x2de10001815804000e09a180000dcbbf758017c08114bb00097080e808000c112b880808421f588001a0806ca900128c8010462bc400560800cfb0185d88034082dfd1000570808008050a1006310824603070c001e063ed8006097bf68012c0800eb900263081440474b8002808003fd022cf8802a0213b40006080048100b928803c0811645003480802a52c0bc001e0423f0008a08009f743cc2c806e24e00000a208014b70c15c483de9b210000d25c7ddc0028080b413004f14803008018c103e88c80120816c6700067880060821b5f00105c8018d9ef3c006e080020bd5d7b0801e080215f000be4804c080138b01488c80f840a8b4002e5a77d0001808145490002a0802a493044000e08240ad000070802208007db0029dc807808002dd0b91fc80420800aab0030d88066080085f0663b480900800dc90fe94c81220800511002db88054177520001e,
  0x4fa9c001c08179f50008c4801801c73400020800287011480810c080069d003be882300806dcf0182788408222088007602607c006e121b70001c3e5968000c6a0e60001e0ec46c009e10d588004e08006550231dc80047a4bac0026080016108001c900b24900b816b0d8003808ac28003608006f1273f1480d6080088302a48080ae0800061114c54804e0800b15001e78803e0829ff500010c802e0800115080013d00fd51000c2009b80044080127300a5b08196136a4c03140815e47000de481b020f20c0060094f8400e4080486d01d5fc8006093178003ccbc6b0005808000d304d460801e0826c1b000084814a080007f0800139073a1100060a0cf5300000c800c01faf400120826a19000288808c0948b0016001e4b00050080298f0016d08012080013d08002230147ad003c066c34004608003e5080040f00514900840938a000080805cd70009d0802e0800de50af9148042,
  0xa17f9c00120800397008160801208def4003808000670ff50c80a808001eb02c00c80120800f070e0998804e0819f03000694804810000c71811a480044bd17c0080090ef1f000034801c080005908002dd192fe5008a32c358014c0800ce5002bc08076151e6c003690cb28000c080059901143080a802ce80003209ba04001e0510a00028080285d000ab08114080017b0f0be8800c080827b0159f0803e0800445198cc4819208015c103f35080362e3d0c005e08002812df7388192081c85b00183c80320804d51034a00804c7ddb8804580b08a800461bfb04010e0808fd5001cb080242089c800d80803635034ed880f60800949011f1c80360815f850015c08014080322900aa088036080195b0072448036141ac0000608004070037c4c0163bc47800021b403c000a100004f57b310803e371c240060059e0c004e0654e8011a0800779003ebc802a473cb00012,
  0x80014b01529480060818c9d001950803c08002093b36e880c8080035f0087c881629562dc0144080254f01252c802808115eb00231c800e0800779020d70806c080035b007cd88048133a38006a01d03400840b6b5c006608002abac56008012080052f044c648026080d2e9002f908040220a7000140b411a70000088052dc2f9c0012081b9c1000f6080140814413000218807608009fd05c6ac81b08c6c64002a081a63900088882c62bbff4019618000050800089ab80a10002083f9830004ac8058087fc5700003c802008012b943339c800c132e5c003a0801da5012c60804e0801cc9006414809003eb8c004409e5c4006c080024bb302cc802ac35dd001c801c0600024080092f08b468803a093a237000024800c0c5f64003c31fe2400060801bf70029b8804e080319906a7c48054095e2c000208020650d55808024069118002a1974ac035408016e10753ec83b2271a28002a,
  0x8000290875a081020801327000cb4801a08047b10048c8804009c078001a0800641044c84801808062650030f48004080628d012aa48008080038f00634c8046187c2000300ae480002a08005ad00576c801e56b350004a0800301016d5480d208012410e4758827429835001dc085eb49000038820408229e10000d08036080260b006d8480220801b910020a0801244091c000e03fbe0002e0725c400ea080030500a2f0810e1465ec0026148168001208027c10261748066081f37300096880060972a400167661a0000c6c7c3800120842a9700003c809608001b7008fe8804e598c8c00240816ba10000fc807e08001198a0138801e3681fc006e09b500005a5ce43c01ae022830001801adc00012096cfc004808001cf068b44801e08030fd001fb08290087ea49000050825208244930006c480120800c0b005908802a0919cc00b80a9b6c0024,
  0x82e26c000a081279f0000c08006080f6ad000414802a028aa000180802c77083fd0801401b668000a0804553002f4c804a53aaa0000c4c88f800340800083227be0801208006410e1d5c805c080999100136480940800a61005e74804e1b75c0000c0ceb08001e080013397acac802608001cf010120804801c1b0019c0d6d2804d008000ef0307d8803a08004c70c16d480080800fd938476c800a080154100186080200802f270abe20800649ef14000a080062f00714080c225fbc40150026d940286088aba70000308024232788005a0800aed0014dc80360800025436ab88014080016714b880800a096b76d00000c804e297210002608c955f000014801c080592100588c807a30cd480034080db1d0001b0815208016f9001324805e0b0df000087db780004e71788401c60803fdd00136882de07a6bc0046080055700f8d080140f9028010808cdc8001c,
  0x800481276e4080200800cfb10ab00800a147e1c00243d46f4002008065b900031c801604b2b8005a36abcc004a0aa53001240800065080017f04369901e0081b059001f68832c08004192493b08046080daf5001e5480080213a40058081b2db0006e480022399c00040d7d6c000680803c5b005030806021bbd0024409727800f6082d7330001a4802011a7e400782318bc00243ec48c000a028290003608c694100005480441127cc002204c638002c08006fb0199a0800a0807c73000bc4802a0ee638005c080179b07e2808012080a7d1001784807207d678000a080402100ce34804a0800d010014b08060080015b339970802e07a5bc04b2097f483000010803c08006d3008ba8800a08017b30807e48002080aac9002d40806a0801a05006edc8008080122b004174802a714058002a4f7c6c008408015652ab4dc8198080062f002ac480a03444fc01f4,
  0x1a8c0004631a2bc00da080011bb33900807e0800d3d00bbb48052080003508000c108b561000c08025ab000b5880f67d3d3c0020080007f03091c8048025dbc013e080153d0188308276080538700c4cc80160800049080008929d799007e080268f001704802008006d3a350d48064080004703591c82f6080013706fe0880040800eef207900812808000e311aeb080de66fcec001636d6c8000c0800611025dd08012801684002a3b9298003c080006b0b6dc080b4080015100b80880260c56967000004803a1143d8000c22de8000c826fb70001c01a9280026088a64300011c80163fbc40004a2a892c000411b70401a6032d9803a06677e8005408005d1d22eb08008080c839005320800c089818001602c7240014080048b08004b1007965006a4d7420004eb2a66400e61ddad8035408007db08e5d08064b1dfc80014071b60003070a3c00040,
  0x80adff003c64800a0800509007ff88036d4751c0024080111500102c8026035ac80024080230900593080a008004931c1c10805408009890044b88132067f44006c75f5c400500b8821700000480460f63c003e65bd90c01480817140050030ca40082082a6770000c08038080514900a8d080420b773c000c08047e10055ac80100820c710002dc801a07316000b208002d71853dc805008000fba1d8b48048039adc000a0801945007818801808d579300001880a2150414000e080ce0b00131880220800407010d9480860f45f8000a272dcc010a0820eb70004d0809ac4ab2c003c07af64002403453c01b22276c8031c0800a31002be08222102f240008082b67f00005c80283eceec007e080121d03498080505879e0000c0800d870ca328800a5d069c0008080281b001bac80280f5184001408023f901b46c80ae08041650004308048,
  0x67c5b400625bb09800182dda08006603a43c005808000fb022ecc80b6ab7820008a038d5c00d860efd401241536b40044159434000a080060d011c58800e080161300442c82560dfc50031e0800e2f65219480d808029a70007d4800608001fd080031d03487900140dc69000300800e1d2057f080180800f9506a840804ea0dc14000c0660d4008e080f1001b6020124003c420bf4007a08018c71c0448801e0c123400b4080121d0fbfd480ae080359901da58802e0805d550002ac800608006fd019410804402e7680024080044300ec6080060808dad00049c801c0c552c00922244b8017a141d64018432f6f4001e080009d06414080140803b39001a6880a2cf9a84024a08080030006c080aa082393900055c81560475400040041f40010a080049d01ff5480ea03f988001e08139130001e4800498bd1c00d4,
  0x1f959800160803fe9003a2c801a080ae6b0011a8802208001c102d06c809c080975d005424802608187c300038082e638502c04dc07b284001c0801b41008544802002a9ec002408000890821a480ea0359c8002208017c9007f5c803c2c8944000c04e3cc00025818f0001c080043f00dcc8800c0c144000061c0f8c004a0e872000960829f9300014c8030080472f030ebc8046080114727b2f88020080013d080052901d6d9008208004bd16aff48038058ae4003c0806e290004948066080566b00b5908066080d28300316481a42a359c000a07ccf8003c08094b5000510853c080630d000428810208011f5025864800c024f1c00c60800b150b4eb0800a0f71ac000e0801a0301b560806a044b74002a08000df029898803c080025901500080020e560c001e08005cf006ec080b8347e5000840806d4f00679880140800a670055a0807608000b508000c5076b0d00660801c550009d88096,
  0x803d75049944805a0800097080085d022b0100120a51ab900000c80de0806023000d20802c0801085547cd88568056028000608000fb011c1c805a0278e800082568280006d3cb6400789beec400ac080147100e574808412fccc01320802513052668801e0813c9100020480420d97580014019880001c0f6cd80030080371b0008e8803e0803d9d000584802404713400183a6bbc0084185c8400820802c230223c88008060968006a04a34c0068022afc000608011050074f8800402b56000920800407004ba48048080006108000d334592d03e8080009706237c80140318bc01125d9ab0023008020890a6b1081c6d9869c002c090df9500001c80300800fe902fc74801208143c90006e880160a54740030d648740056037b50003a1466c4001a081533b0001a880640800551002ca080181aa690003208c93c006c0800a9701ab1c8066,
  0x83fd800106a9548003608015cd0145ec801e0892fff000090800c0ecad8000604428c00980802b3309a6ac802a08002cf115ef881c205888c010c0803cdf04dd6c801446183c00be080008b02afd880440ef240006408482800188325180006064b5400500803f3b000adc805216f758003e080029359435c80060801da5067430801c080457d0006a8802a0800151668b2c81040800425009de48408081dc41000cc4830008000972913dc80460819993001a408066080091d074ebc80380217e4000a082313d0001508018811ec000020801c5509823480107c248c001e3c5fa0000e08156950001e480100804831001af480300bb5b40020080033508adf4805a08468d300005080769d095c0164080002908000b33c05cd001e041620000608001914cc78c802808b9e8b00003c80722f27a0001e1425cc00621eaee0002a080071300461c801e08811330000d0802e,
  0x80010d34d1b4804259c970005c0f4bc8000a0a0adc001808000530fb7b480120803cd10003f0802008003050b87f080246ecb48007008178f10000d880120b9eec002c08040a30088b480a62e482000540800241159048801e0fbe74000e0813559001fa080400802fc3022da0800c9ed378001e08005bf0800871002e15001a03419801186076380336095837d00000c829a16699803bc080013908003cb00daf100400599d0000c080015d08001af00c28900140800af1003890800c080817f003218801008001fd03c1f8800e01b80c00b40804205014e948042dc301000180800b65093320805a04a22400120801f49003ae88034080e200008080005908001018a1ab10004080264b00bd1880120809e2d00bf4c801a0804e1703c850801608024d7097c5c80a4080328d00416c804e08002a101d8a0810e49d33c03ac08041110014f480da0803acd002a0880e434f150004c080166f050bc88164bee970000c,
  0xc575fb0000048006166930001e1296d4001608023b1009408802a10e0fc009cd9f0bc00129cbd48000c01e1e000fc3d99c80002081c2e50000a480420806295001ea084a4603ba8034cce5bc0006206106c0012080cfcd00014880040800dab011370803033d470001e08003290d2ce4807a08002a50055c0805208013f300d014801429d85c00a00925a0100000c80cea6367800a208171df0018d4804c08010c908d7ec801a0dc7d8000a080084100b4248018039a74004a03fa10000c046fd8000408ea5b70000308024591dc800060801a891b3384802a37e408003c0594f000121fdf4c003008075d9001df480240800b512d8cc480aa0c0070055e02e45c01aa080017b0130c08022080044f0bced4803604509000200801e2b0a8f508004081ac690006a880500800139064e28801e1c78e4000c08051230006048070,
  0x738840020080125300a2d480e808047c3000ffc800e574910007e2f2474001c0801dd703ca74800808001913a9bd4801c08dabc001a08028bd04e6e0803c0809b95002bb880220801d2300306c80920fdd8000420894e8900008c8058080ecc90002dc80b00800c890019cc844276e7c8018c28f050002c38c1e8003c0800e71020480805408003a1052da880340800233013830804808682001320306fc000208002bd00840880180802f110563a8802232cc3400240800db704719c8026080cf190001f0802a0824d69000c348018351554005e08005c90045f08048080002b07722080e008008dd06fb6080240d8cf8001c08018d7001f2080560869b1b0001dc807e4fe39800fa93aaac00080801b9102d344838a2981e003100803c5304ae808008910eb00064111e58001e080002558ebac803e28aad00034066bb800aa019abc00f40802911006dbc8038,
  0x2bcc80036095c3400060800c3103804080121d4f3c0018084281b00018c80301ab38c000e0806f7d00dd3080b8c2ac00001ad23d4c00100800e5d0c63cc80b6207640002408ccd2500005880284563d80074080032b7bd1c080c4061008020c08798bb000020805e0c780c00860a9018008808a7b7b00004880fc08000672a927082482e4fc0018c080a331002d28811203b73c00746bf60c00180837ee50002148030da7a9c0016080f7e70012608056080134901f07c800c030c2c006c0801c4500b5cc806408020c300c4a4801e080004713fec08066b7812400f0084cb1900006c801a1bdd60002a0462940052117888001e0377c4001434f574010608018a7062448821c0800b9b0ad94082760c8ea402ea21a7000112223df4003292c4e8000401f05000320800359008dec8034080069d00dd7c80b4,
  0x3efc4005a0d7178003208057e50003c48150080bc77001bd480780800b1500aa44807ccf8e8c005c080063d71d2d480a00313bc009008b71a900005485004cebe401120e34f000fe3f3634001202d7d0007003891000200225d0001008048f70130b08014080821f0001b8803a0c42e40020084bfc001608042070013f88002080107300167c80ee083ec4b00010880240800233cfde00800c0800095049908805a080007f08000b31202650062af729000480e34e000128fa3ac00227bc198002a0801d0901146c8036080115f04cfc8800608105bb00018c80546852b40042080080520dd8083624add3c01d41df66c000cb05cfc0016127950002409fbd310000188086080b2c300016c804c0311ac02f008032090369d480ea081a9150000b080cc3b9c6800222f9fc4000c02cb4400120814fe7000b28800c08002e30057008024,
  0x8d68f500003c801e081ad05000f7880123273240002044980004008032b305b800801a119b6c0162086f4930001888090080753b00b128801613f704003208002f5013fd8833601f1a401964f29c00140056840002e1923cc00084ef7840052080114701bff0801204ce24001a0800f29072ae88028080091d0030a8801e0e259c002c080023b00fd6c800a0805e21000f6080c606afa4012e080260503a858826ec10bb40024080049300b8ec802a08002391f27808026081c5a300035c804e325ef80004080b6870003f0800208794fb00005c80c60800d010c250080c601d3bc00e80800083080082102205d036e080072700507880e408000a717c30080480ecd100004080089f047718809608001d3008e2c81040bf9df3000004803c08002e3017204801c327744003008001bb030ffc80260e6b8800243ce590004674399400721f0ce000240800ffd000df88036,
  0x80ed370001f080464c9b3c000608001bb4a71f88020c0dd180028082e16b0002b8800c0835e4b000210826a05c16c017c0801b230186f48042be5100001e080b893000484802250fb8000200df3c0001008008530295e0803601cefc003626d73800de055794013a0800905065f0883de0814f8f0000f4807e0c472000b821c030000e08002f5018854800a0817645001440804201bd2c006c08aa44100009c80023b41a000d0080037700dbc0802a10a97c0062169f58004e0802a8900292c803c0800dc70bdde4821408040bd0009848098081f1f900007c802801d85c0042080d1bd0007f880b4839a00008008001af080042502b1010106b41284001e07e4c800f0083016100007884640924c55000010801808008bd79456080040aacb800500802fb3004748805a040964004608018d902650880080800065449e18803408013f31c5a80803cb845080012,
  0xc729c003008043a9027bac80060801e71005718800c080006d0ca35080020348a400480800923016d448046080a7ab0014108042274764001268ad38002c043ab0006608001f70316c480d6143bc80296025e2c008a0800641186bc880400801693001008806c080f1550010e08318039570014c08021e5020ab8802e080005908001cd380b45002c0803a03010a3c80460801ea100a6f88026082724001e08a010017ea725e4007208009e32b743080860bd7fc0048081184001008003f1080056500972d003201b710001608002f508004eb011f050012080001708004bd0b9a01003e080050b02bfdc813e08004cd07c1c880e8b30838003e080b8c700409480c64d299003d206ea140162153278003c02e490004602123400380800dd300655480460d1088000e6f26bc005e085ea0300003080600800af100f03080060801eef0017ac800c26a36c000c551d540032,
  0x801aad02d5288014080595d004330841208018351936bc802408010bb001e24800c22fd94000c080650b000264800208004fdcce1d08030c65d5000101904d00066081d5e50002948002080007108000c528db4100840529580076080230b0e6c04801e08001cd0b475081e20a5004014a080062f0246b8816e0829c0f0006f481240803b110032948038082053900082c804c398784000e080276d025a9080043bea88007e02148c00aa0a5d26f000008803c70a4a00042083bb7b0003dc804663be5000600800a3d002df080840800b9b0016388020149bd8021c22c2d00196084d83100003c800820d0bc00408a624c000808007550d2604803a08007eb02c670802c023e18001604dfac005a086421d00010884040801327371ab0807e035b7c005e65c7d8000608044bf003204803e0c7d30004608053ab03125480620800371005740811a026f840022154338005a,
  0x3b3f0003607bf94003c02bc1c0082022068009c08001b1053130801408060d9000ae8804e4c86f4000c1a74b4013018075c0054080187d00d25480380803e410018d4800a09611890000188014080028308002b3007e81009a080131913c6ec802a0597a80144080694f0019b083cc080427d003d68804e257ba402b82191ec004485d99c001e020f68002a13519c002808017e102cfac80125225400020bcd70000d8080118306db508028080003d080008b1bd501005c0859bb50000e880c008000171691688006075b0c003c080667d00044c805a102d900028080002f0675c08036080012526b71c8024dbdb0c00a4080d23b004f0482e2100009701c880808e08005994729d4800e0804ecd0003b88084080183b009ec080124fb59c00ac0801ab10f074480bc060e74000c08004250ae574803a046740002a03bb14001408097cd00d00c80b408106730005148082,
  0x80089f005c7c80f2080005303502080d69aa964004208274f90004b08008078d6000222c3b8c003c26de4c001276d040007a0b74eb500000481560800cb9147820803a48681c005a080086916207880382869a800780802807011de88006080b04b0002ec800a08045c70003a8801e0800b2d156a5c80361a181001a00800b650b9350841acb599c0058113b44001eb3fc70000c091d12b000018801e0802ccb01dfac800613173000782743e0006209b7a4004809981130000148066080448f001700803008009e3003f20804e236a94008208001cd05d300818047e2000210080002b6b1de0802606ddec00220806d99000ab080060800305080041900dac5003e3fa3b8004e0850ce70000d4803c172c9c0390394f54033408001f708004a30106bd000801b02c00400800e59470574802a08028f702dc188032c6e3240012941fc0002e08f004001a,
  0x72e9d000aa1b7f240048080152b01cc94819803190c00960800d0f0171108028080001f0800139219e41009040a160005408002b300a9f8821808034570007b8827c0d309001180800dc7071520801808039e5002af080d808046cf0003c0802c11ad48003a2a5dcc00080800925009c048090037db4006008023f9003d7c8030030f14000ab34e10005008191690006508046080de4002c0808b13001b2c802845609c011408078610006fc801a08024df0125e0803a08156d70007ec8030063ccc001e08005ad8a4cb0801e08002230d09448012028dd0001408031b10082d8800408001b10defc0816807dd9000ec0800f4f0601e880720805945002264802808315400d808027350025a4804896af14005c09a97c0462096ec8011408002a54cce808012080080500334c80280805c3300e85c8036a5dfe0011a209d5400060800a6f3faf20802c080009d08000b50685a90022,
  0x8003f5010dc0800a51af8c005c0f35fc0066086ae3b00003880a804b208001e0a26819000014801e033c200028080008908000ad104eb10054064e1800e41e3c600038094c947000010802e4b19ec002c0817789001cdc801e0803edb02eb408054082a6fb0006c8800628267c000c0d8d9c0072029a70000633bc24002808001c194db4480020d71100024080101f02aba880240443200018717c500196080037100bb7480e4080035f006c9c80d4080571f02a2b480fa08013d5016ce0835c080037723c3a88022022c74008c080ef2f002d7c805a0323380016da8dc400120807ce50013688096081a7f50005ac80c84d20fc001608002512c7720801851a4d000260603f4002a0801b7f019570804e0800f0d237304800a0766e000740807e670006f880be0801e17013a7c8014080860f00028c8048c539ec00760801d690049688068c78368001c,
  0x8004cf0fb2e88016080254f00066c803c0802e03029b14801e16c878006c0800b9b008bb080de14ea3400da328a20001c156498000208003df244ab480780800c25064744801e0e14d8001850e2f803d8080dd39000178841402b370006403bdd8001a0cee1c00160ed648002c080e17f003310800a08008bd004a1c800e08a4917000040802e047514002486658c00de0837e5f0004e0804e54962400120800d01001e60802a083fe59000294817403200400263d592800300cfde8008408011ab1798f0801e13ea840052080417701fb908008082c68300014080400802e330251408018080039758ff50806802a740000a076dac000648cc60000634fa7c00560c31b800460804087001d4c803207f19800fa4d466c04082c7d8c0348429864000c08004e10035c4805663236000220a39daf00000c800e,
  0x8000972c89b0806c6c2fe80066d3c914013a080108719cef8800608015c1000b9c802e080006508000c744aed1008c081e44500093880345231d00030080006709867080180800029080003d0a60810042080009703d644819e0803e41052d4080e00800a9f14cc008078098b48f00001080c4080a0b7003b5880360808e630020c482966cfd9000044735c8001407144000e49ddc180172080059901e06c80200a20c40022162690000c08000bf08653880200930c8000a0a8054008a0803635000c3080300803f7903cbd081a008187370021b080880800b150140a0803c0efbc80110846e78019c01f110015ec2ecac00127f2e30006608007c97dcec4802208003df0cace0802c08008db267628811408001f34ea5a0805408010f31120188064080103f3cdd10800c080ab0100be688056057e54002a04c95800105c6a7801aa01e714002408027af008b7480020803cdd00824880a8,
  0x839fc5000510801a043814003a0804c01016db880200f2828000c41761000067c0bc4002e08056b101606880a405afe0003c08001611f6748803c01fa500010217110004208ce8ed00003c805c01fc040006810368000c0801f0101fdb080d008278770001b0800c32f7a8002608000c505adcc80060f38200024b0a8d8000408e10bb000030803c0802285036978804402e070001008032ad0018f080380800e17006c80802e08098fb004b3c805076c49c002208004eb00324081be08024b501ac5c828008056ff00ea9c806e08001cd08003d70276c901240812c95000360805c0391a80072835154004208239e9000980807e0f55dc020a0802f4b005ad081ea08136c90002c480120802ec10162d880964e8ff4003c080064703267c800e08000c507cbe8801c0b2c80003208067cd00b90c80480302ec0040082a7c001a125d38001e08008bf00740c8046,
  0xa229c4000e1359b8000a08000e95ae8a4800c080044519f974801e080296f02ee0080023ebd4400a605823000ec10e32800460805cc30055a481da2e414801b205ff0c00160806b41000768802601e29c00e48398840016078228019808042610035e8833c0805bb1010b60800e16530400428c0380008208e610500002480020616e800183a57a8002408001cf02d500800a0801d23002544808a08010e71ed99880ec06020000240222b8000408012b50233108044c198e801cc080062b01e09080d4083944b000358801e080008916c054804608245510002a0806806ce500022080016f080027701187500080809539000cbc8004276a4400060b9a78007a0803eff0048ec805a01ccc00030080138b00316080760816f39001f44803608002e337c8a885e802c028013e01da540024504174000c431bec00c2c1fbf80064,
  0x346b8050e0816a1500048c8354a136940042078a5000020c571c0016c771c000381dbcd0000c03c6e800a809a44800300801fbb00b008800a08003970a566c8006425e380038086a6c90002088022048ce400240800e95002e2c805c08011ab001b3480b40805a01002a4c806a080188f1657f88002080025700fc1c801e08012370657e880045915d000bc0b5aebf000008801c3174000014080144507064880b40811b3700203080d20803bb9000adc8582080009527f30881e0187928003a097368700000c801e0873cc300004880240802d49000bd0801808001a30397e0800e0806a75000274806a02d510000c0a21980002080090709d6dc801c81d92c0036ba39300024080063d003318801e08003fb00b4b4800c09c39e700000c801436465400520e5a58003c0817a4f000450815e4eac8400720806f53000b30802237dfc4006e1a9b300106,
  0xcb51900010084db00024080006b124ba8810e0832ec100006c801a6b997800180801bef0007e8801e01eb6c005a4f78a800062f7574001c2eec84000208000d3080016f04f6f100a808051a7001960802a088945f00008c803646472000b4193358004c01ed200008080ed1f001a50808808007e17095c080f6080143305535c8026052298010e0809ab7004ff4802a08006d300494881020855c3900013c83e20800095021270802008002f503157080beb67684000801c0dc002a186cb0002208004cd08247c81f8506724008c0bc7a4003a355c50001874544000420802e010892748048080cce50002f4802608011f5006c208030050380001e0800191008dc4803408000e913d904802a086e6800fc0800a8500fd5080742f5288005e08453d100039c8012080187f093c1880d4080f60003c0801e8f011db880e246b48c000e052ce80108,
  0xa7652800884dee18009208001c105525c8064081411f003204801a0b1698003a08013930064d480241ec5f400601a043c005c148a2c02f403be6c0006080067f072aa08006029144000a080058f0e40c080360a596c000e01b928008e28c0bc002006ebe4008a0802a6d0022d880520806343001014801229478000366b7cfc018c082b019000b0480540804d5100161483ec094d0c004008008cb0b0f4c8024080da5100017480381324940010080045505696480c20888af30000208274080836f00082880aa08007bb5a969480600800bf5011354800a0800fe900bf70805c0800125080015b0d2a790084080166901c0f0803c2d4d380046b6cacc003208087b300027880302bfd6800280801079002aa8800c0802a4f00dce08098035f50004c08004fd1a9d4886840801b650033f0802a08000710ce3c4801808004a30640ec80142aa72c001807c49c0072,
  0x811527000870807296741c004208000ad4a7b588014031a60007024a500004e658bb4000e0807a65001a788010085477b000078801e086aaf30000b4801808003fb44e1c4801808016f900132c802a0800017379e4880c608001df030edc81740818da50006cc81e01cf8cc020c080207d060f14815408008710032f4807408010f1005ec4803c089614900008c80644dd4ec00c608224830005d080020863bc00220e2218002c08022b70026f0800608008bd00245c800a0800049bd0f3080c208002c516def480540b074c0006020608002e0808945005d9c807e080683b0099c0808408001df8d91f8800c080249b019c20802c08013c300d298803c08005d5003df0801803a1200078495e90009608020510166948052069ae000ea7e08dc008449ec2400840801ca51b4074800808337490006f4800c08007eb05632c8078080ac45000ca4802808006ad1bd56c80080800269b68c6c82e86becc4013e,
  0x27e260009a080cea50030e4802608017e900b0e080044aa168000e0325fc000a60463800145393c0013808060bf0045b081dadc315400f008003290045d480fa08040bd000c1880420801b59006414802019f214000c09fb0c00280800dc70171cc800e08066b5005b00801003dce000083088f0003a09ca2c00302f1744001a1c3e0804ae6bb1dc00300809bb1008bec806608197270011408024703c98000c095e20005a08000a75604b4800e08026830bed3080360811401001b2c8004c61b8400420801025256c38804a08a43404de080c85700487880209cb878003c164270000a22fe840008085079b00004480460801169007320800e17e39c004c0800ad9002dcc8068494f24001608062830008d080e40800e950015a88110080cca30003088102082beef0002fc804e08001df03a9a8804e0802225005d4c800cbe5c440082,
  0x23afc00060941880012080056506d734800e08006fb0184b8804601fa4c00a80800bcf04d3648030064554003c01ad5400029f047000521cd2ec0056080391d00c0a080100803d1b0005408054080f5470001f8802c40a6c000160412ec00621c9c90002e08005d50adf7c8098a1046404800826ac70009ac804608006d9010ed88002081474100034480ea080259f09c760802e080327503630c8026080041925fdd8804608006d301428c83fe83e4f00006080368f001004801208000b51a290080102aae60006201f5c4006014686c00220806779010218800c8c070000120804fcf0035dc800c080019100ae0c801215936000780803bb9009450802a080008908000c701c71d00ba0800a21d159988120080015d080028d00d8d9034a083b6bf0002bc80280800209d012a4808a080078d013e90803808000e30e1d4080300827fcd000160801c08007cf0152e880182d58f8000e97793c001e,
  0x8228bb000080802803baf000060800ffd0052a48248139e1401a8037824029a19935001560800a6f78972c800808016b5004b348060080408705aeb4802857a974000608001b701b288807a080a987001dd4811805267400f603442800140812e2f000100804202341c004e0810e2b0030e0800c246cb8003003a268004c080013d08c0d0808c0800f4d09335880100800b030087a8800608006df30fa5c80120795d8007e08004d500acec80140800cb300845c809496d614002008004490b5fc4808a19d30800f60800e7d071eac815608015b5004010806420000054b59b8802c094aeb300001081da08004c11cb23c800a03da58035c6e3f3000c0aebb900046d22544001208032d100e0a08036080a85f000864809c0803b53000b6480366365d0004804e9c0006e0807f3d001294800a08000950eb2f08054230a4800720805aa3002d0c8012080177b001fe08036,
  0x800aab05903480c0082552f000b7c805a080c3e9003c0081080801e4f001a70808a46d42400320803f790013188006235c7c000443f014005c019b94000a0802875006ca88092080004308000f10c8cbd008a0b6d20007eb49a0402ce08150df000a388488080491f00f8188048a68c28005e024f9c000608265fd00006080300801d4b02ac00802a0810bbf0017dc800608008ad6115208002080018d0d12dc801c0803d3700f9248032145f0000480805d5b0002f0803c080089f00350880460216e400240800bb711e1ac803e1fd1c800464ea14c0050a4bfdc001c080044301ce9c802c0c4994008e08002cf00c45080060800de70337d4802a080854b010e30803c0800d81007e48802403069001100805c89000550807c0800c77001998803c69f7e0008008019cf1c90a0801208002d70424dc80160803feb000570805c080107337a918802204a094005604ef88001c06c5100038,
  0x28aa8001c1b1560005633637400ac08004259ec1cc8032085a7810000c8808a06ad0c00a601fde8002c080081529d80080400cc78000c80844053000070816016b810001208010a500afd48062080bc8f0002a880fc7eaf1003d2239eac003a08013f902a9a8810a02e69c006a08023bf0055508012080771b005f1c80245d9384003c0801733004404804208005ad922cc88012080064100483c80200207c4000a08057b50103b08018085334b000240806e02e21c001c289824008003760400580d1d3c000264a078001e08001a3135f4c800a0800fa30cc58880120b619c004a053710002e08003cb00a7ac802c083d9b500005c800c08058a300032c81fe081406f0001e8822c260610009e0895cb7000094801687d9f800440f2e60020e0da7cc00261383880048057848003608019ab000cec804608008e1186f90801e,
  0x8003fb133404802a08000170800043b63401008475fdf803966a20e4010a542f9800ba099720f00001c8004080006707068c80968210d0002008f3b89000050801e156fbc008a08000ef02158080160800a1f97746c80022d00b0000c2c7358001c6e850000200846fb100004080820c9b64003c0814c39001e6c805414f9ac00240857cd900009c8014032c14002208bb32b00001880541e27c0008c0802ec3000a8881cc01a2b006d8080036d01002080084fa1100006081246d000184803c0916b9100002c80340800653066abc8002081320b00052080602f6720002408039a1005b788004080152903735080740816123000128801002b09800c233916400240811d0d000244809a0816723001128804408006cd07d5c08010dc31a0000208000d3080017b27804500529153a80060727548000e082142d000c048030cac5c40018080023b52e4e4805808af8470000848002,
  0x33cde0001e080051700af1480bc08176b300010c8018056b34005808028d90302dc802a4905d8002608005ad0f922c801e1e77b0001c080d5b5000228801e2d423c007a0802291016e688054080250100b6e0805e0819bdd00009c802a042f9000307d2ef0006012cf9000b408004c101618882f45deee00002176f54004801ddf40060080013900ba7c83f0080358f00d60c800a08008690024488020286e28001e08002cf052a448096100009501d33080ae13b5840072080008b0420b0804201e6ec00244b92a400160d570800420c519c0054080006107c56c8060053ab400140803373000a8480060800e3b025a9880120802d61013a3c800a032ee00084080008b080071f01bd090018a85178000c0d6dd0003c080016f1443a8805405319001940ade7802700781d8000a083a93d0000cc807e0807b19013f08803c0b62200066,
  0xedc6c00680a5db400480cc13c00be188ee0003c08002411fe348811a0421d4003e3dcbf800720800b3f085b7c8006027fc8000608190d3000cbc8078c1db94002208067910002b88014080050908a4a0806066bb6000d608000b311a8ac808ca5e2c4001c081b8330007a4865603f478003a08005f3092a84800c1de8840008085fc4001680e9500044080245f002038801e02f4dc002a1b98c8003c0801fb50018a080580a4a30011a34f7dc000e08001070db0a080163a947c004a080134f00196080180819f4f000e30806a0f5a540006080246b005af0804a0802e2502ece4810008fa51700003c803e08005b341bc40804c019f38001adc31cc00540804b310035b4815401a36400680b79f2b000004824008435c0138bf656c00fa0b33d000a417402800640802531009360804a0801d3900178c8016,
  0x4a1eb80008019c48005825e018003e4b72640006092e35d000020802a0800509005ce480120ae4ced00000880cc83233000ba2f1b5c01d80810b6100021c809e0800bcf00953080340801271008ef8800e08000e308002dd011d7d00400808ed30002ac8036081d75f00024081a005248001b4080210d1426c88038080025f016a08801c08066010003f0802008343790007d0802808010af0a15e0800c0445f80066080041b027a2c818e118760017220d62400d40f9214006008174bb000154802a083a13b0000408046080220904736480aa7a30e000169eedc4006e1c9168006a08046a901944c801e0801df50115f8804a0802c39000af4800408396530000fc806e080e52100035080060818215000994803a3bfc7000ba0815e39000414805c0a65f4003a04e3f002d0080352d037650832401c3f801041b37c00052d2ba24009e08000a30800443047961004853e5b0000a,
  0xabe070006c0807cdb00a87880b40373b00228080007f080085d02b4410074037b680102080121d0cb74c821c01d324004814b8740342080078ddc32088006080b1dd009c04803639cf5000189a19200042028a6c0004080229f000aa48024109e840044059c3c001e11f488000a098f7c00480818613000204809c081003f0007bc801e08061cd006090800c02f5380014199af0003a3fc0b401100f1b7c00c465c1b401da080016708003b300efa10138080c28f00039082e20806fb500606c801a080038b0049b881c60800e4b00339c814608c5bb50000208016bc4bac0030415e3c002c08054c5000a048024020dbc00541910e4001629d360003c0800115119988801a057904002a5f9de0004e02815400465d40f8002008fa05b000038803a0506f4002c080ff1d0000ec833a08002d700f8e880300800905079d2880d8,
  0x197dc000e01f138002e0801f4b04e63c806208173750027f880c0144f08004c0800053322da08140080033b0f37a08180080028113eb208058080130d01e1b08020081afcf0015b0804008011d13041d0805a037fbc000602a4b0003008012fd006990823c16526803f60864673000044800c027b8c004e0803e570013b8800408002bd0c47d0800c0801741003fa8800608023c5002db4803c16f5e4002a08001eba2b4c0801e16320c00480816669001014800e08000c5512a6880ac4182000032080188f007abc801c080170f00315c801a080018d0600708328cdff20003c080038b0042d880bc043df0002a10000890cee3480880800a93064734807e080534702ea7081a408044c902473880142dec60004c08000f1a363f8802c08008bd10b0b0802e0815c40050080006b06ea64801e08002e700fed8807008172030005e8801425e3700094080002f08000df98f9b900d408a760004e929fb4009a,
  0x840a350004788058080006708003f1063f79000213e5bc02400800065039cc4802a0838d610000e0805a027d0c002e080017514ecb080245529a80014089a2000127b7394001c01c32c0030080038f015654820a59c130000208000b5080033d02333d002e0d05f0001808015410be800818c080d463001278803c0389d000360377ac0212423da000e8080fa5b00507081d0096779b000010807003b3d0002a0805bc9008bd4803e08007bb8e2dc0803004e82000120800a8b024acc80040820bbd00051c800e08007cd0490b880420abfc402560399d801a03afe68019209b5539000014802808002230204cc801e0869c5900007880120801f51015e7c805c0b6c240046080e4eb005550803c3eef6800180803e630594a88072080035905f2ec802008071830008d4803608006550c90c880a8080049d01274881deb4f3840084c9df2c00082f7754001c08290230001148024,
  0x228a54009c4eada40012080178d005e90801e276004000608c1d6f00006880b803fac8001e1b5b2c002c025264003c01d4ec000a091cc800120800cf103d55482963683a800fc061f1004fed89de40006080371b00170880ac080031d11a5d0804808024a100fc6080020893d0300001c80580476ac000601bd2000680802a130565708016081f00d0006fc800e5ac458000a081e07900033c80141d0a5c0046080055d0423c080540800b8d317958800c08001c124840080423b09ac00080babcc001e280df0002802f6a0001a080214100236c80643eb2e40030080099b0124ec804e0801b4700dbd8806cbac4b00006125d6c011408a9d090000b4803cc6807c04e208016cf0521208016080017f3f92ac8066080703900040880180c6798006ec94e2c009c0809fa300151c80ae0800d8d0018e8811ec96bc40032,
  0x812d25000f60810208016cf21a404800208000b50a84e8805a080dfb700028c8064296424005a08002876a97e88086080108752972c801008000ef025fa480383ab52400780801da5026e6c83a608063e900f09081080800841018cc081fe2b07c4000e048218001e1abf7c002a0732b8001099f318003c08000e308004eb033181001408007cf021bd880300c4be800900a48171000008802408024f501d8f0802a08006df4bbc5c80180e0b6c00420800191124af8800cd19c90001001b6f0004a436414013c15501c001808000ef080014b01f075013e08008cb0088688026080023b080038b01099d4028080529701ea44806e080bbc9000260805408000e504370880f60804a8900a3c481f00a96f6300000c804208002ef005b68849e0800fd102478c800808006490064dc8012080017b009e388010080015d05bb48802408019a90818d08008080035f05a440800c10db280048048088000608b88190000a480520802cdb00acf8800e,
  0x71520800220813991000354835001ab9403e20801aa7001b6080420b250c007a08023e3001af88010046548002006bd280004080023bc20940803008009fd774ae08024080af7f002538800e77914400660920f35000010802e0c73bc00261067480064255fc0002acdf794000204d9d8002808001af04fd288056024b74002808007cd008694806008007bb0456e4802c083266f0005a4800c080085d0cbdf48012082b807000b98802a030a34003a0813405003600803608018370378e4800c1e8e74004a06dc4800b801ebe800300800257059808803c0801f85042720801202cacc000c0801b2f08e7c480780800d0107acc485b4087d16100008c80300c8abc003c08e4240006080079d00bde8800a08000b304e6b48036098e7c10000188020080008b0369e8807c080010d07a730800e0804c9903f74c80de01b2d8008e02276401b67bc0f00018,
  0xa05c7802c606de740066c40a0002d0080ddcf0003a08010025bc00054080005308001990501a9001221d7c4000c08005f30080c48008080010d03b954801c080215b00279c80a201a37000e60d79fc009c34d4dc00b408004bd26ddac80fc07d80c00041f680c00300802867047064800608006f7007e78803c080015b00be80801e080214900507c800208408d30001408028080029503309083ce1687dc011eb62f3801160397b400665993e0001c096621f000018800c080425b00f4b08048080019108004d500bac10032caf28c001c0c428400840a92b1900000c80301548fc000e080097120462082b0080fc4300594080ec081fca300021880168c97cc00500800977005f3c80161cf350000603597c004a04bf10001c0801db701beb8800c02d90000260803217004574800c12603400065408f00040080de590051308066082a74900017480fe,
  0x321cf8008208013df013d7c800608000a3080035905a3a902b8100001d080006d0de0a900083491180028080103f004c98801a0800455274e4c801e3304880022b29e6c000e0803b4500f628805a080042d080065b006225003c080120d00395c800c0802cdb0afb1c807c160734001a080124704ee68802808003ad08006490053b90036ce96c4002c080028700b59c80602891d4000a9f2dc002dc0800a570124f8804e08002bd35a39c8050080cc8b005a04800a08028d9047358803e08005dbcdb374800c080002b06d3b4801008000bf08001195276c5003808067ab0074bc80a8383044001208000b5515c2080de01b2bc00300800f4f06e8348082080006b0d5480805027c5e003282ad9500018082faef000060805608bd9c004208005ad00bd7080360800c770021ec80d20801a89004760804c0838fbf0001388032083d8ef0000bc8004080eaeb00420c80900833e630003b4801a03141800287472e80036080108500b184803863d3cc0022,
  0x940ed5000034800c0951c090000148066080023305a89080100800ae5001fb0801a08003c7003a4c80180801ac9002914803408071f5016044806c07bf3c0036ae3c00002a3db0fc003808000e91dd97c803a1e325800d4a0d02000843d31d8003a080b9930003848002081436f0000e0801008003f1008b808074080566b009bd8800408024bb0183f080740cc5a801d241ab04023c06475c00b40863f2f00013483220800329852ea0808a4601ac0032080e3770003c8802e08001390b8f5c80ce1deeb000c6080457d00135480fc0505340004087bc1f00006c801e08ac7c3000018803e0819ad5000104801e0803b2100ff50801c0bee4800028385740034d93494004208058bd0002888024097980000608001b74e161480089c7f4c001002186400783b8f2c02181c8be4002808000e9ac766482a84b274c00e86e217c01b02a6edc0086,
  0x1000011180000804e378e9400180a4cdc004e498eb8009607b45c00de0800a750015f0801404c868001008009777d3778801251b4240002455ec0000c081301900023880f608d9b5f00002c80060801433006470877408066f500026881ec08002690216d0803a0800407009e4c8006080035f0bf190801405d9e800280800281dc3338802003b128000a08000fb3c66e48020081cc5b000644803a718ef0005c0801b2301cf8880060800509131c84804c0804229034884804e080187d020688801215c2640018889674000e0d3c5800ac997d700048080004308000613a32610024082e84f0000d88036080007f084eac8032080128f001f8880100804e53025b18802a0808bd9000ec480506cdb4402440c795c00182ef9440038080d20d00053c804e08027c5004ff084f001d2b000e46510a8022e08005990954b4801406ffdc0016080385f000bb88020081b0b90009e88042,
  0xa28d000b43940f80164080a65d000a6080782924b0005a2493f402e6077010003204c7fc004608001c99a3080801e08001d31756ec80c005b224021012c924006e5d7028001207b8bc000a08005b3050e5080d408000d3011be8800c049b7000120800685015fa4815c40c03c005210000172436f081ec0801115029868816e369b1c0006869cd00038414e200058021870001e08d4fb100002480561428f8003c08053e9001b708018080077900e2a0801808030850067d0800a0803ec900f6e480300e09ac000c080f8ef00017480b00800d2b002984803608026290503f880c6126fec009408008ef00de84809c2e2eac00360cea0001e208016a901147c805a080028d17dd88812a08055e700098483b60806faf005458805406b1e000f667331c00280800241080033700644500060802947000588800e061e1c003c0800eb903251c8022,
  0x80003b080010d22c61900187f56380096080cc2b0005e4806c047d4c007c080606b00480c8090080474b01b4bc80423669180144080153d002340818c08002811f072880080800083089d888010081069f0004f8806e0800cb31ad67c837c02628c00443dfbd4003608022670597d0802a080055d01f1b48040a04ebc00021f69b800660803e0900103c80120805921015ec8802808001eb06e7a8812e08020630367e48028b5cecc010456dfdc01500801dc5001604800c19256c003a0fda28001a0853a7700007c80641a2434008005890c00d20800f0b0033388174d73b300012081c5bf000a4c806408001cd09ca1480967bbbf8002a08003df0049bc8018dc33ec003849bf0400103446940012101fa000180803ff1000930806008001af00ad10805401dbf8002a08003f5014de4804e0801cb505143880380810bb3002c48805e080041b0251c4806c0800abdb15a6c80a2,
  0x2019c001e080009707ae20801808859c700003080265a56a4000a063c9000540a7ad800ce7866bc00520805a1f00f198804208322f70001bc8032321100009a08035e70012b4806e08055b100095080240b1998003c0978d000240825b9b000c9880185313880072080654b006244811a6d8be0029e0526ec00363de2880050347b88001008000d3025f68801e0731c4006eb4142000244f45480030080276b039fe8806a88d604000ed9dab8006a01fb9c003c2afd440030080a5c1000174827e8ae8a000a8080010108001f3039471013219afd4009a08187570001c8800c0801499017ca0803607d5ec001401a92c003a080586d01c158804e080003b08001b713ab15001208035a100067881d609a96c026e080013758a430804e0806ac90029c48006063fa800183c00d8002a0800017080047f1f0cd5001e08000a301f9c88008,
  0x259e400101873ec00180801fe10054e48024090a70100003c804408001b11ab2d48024566efc005a08012bf000f408028080aa3500669080560fc4540324db299c003c02570c005a31ebf000540801139000da88028080258d00fd68800c1bef40003c06ac980084080013d0800167018b4100020e847402ca1c4638031c0bc2b000900a3350005c020a58001e08003b900409c808208005b312c438800c0801df5002f4080060803bff002874800c08000a708bb3c806e080020bda8cc080042407c800260817cf300013c805809a70401260963d47000030805a13760400560801ebb0cf67080ea080013708002cf014e35010206b398005808004fd158e98805c08010031f5050800a3c09fc001ea11f000060082bd6b00084080d408042550003e8801caf4ca0003201e0a4001866a16c0232878a1803c6ca9af40110090bf5500004c8010,
  0x89a5130000388018080476f01491880341d7360003008001150c32408002091064001c0800ed12d13d4803808004a363620c81180800a1313dd9c833e0803f3b000c38824a080010708001191af9dd001e4ff6c8000c2070000026080184d1118cc801e08020890014c8801e01fedc003c172ba4001683b578001e08016e50057fc804e08017ff1557c08066825fe40080080b4c10002448036026c980072210d84004808003cb043b3481da1df3e0001e08018490228dc80b8080009d080016f02fa9d0074080028d1d032c80642d5bd4001a1bf8500084080006116e5488024080e4f5000b8080d6538c2c014c08030ef05ff54803a08d4707000018800cce0fd000420800f4d00ec04800c08027770f447c8080087ad610000dc80280803085002634805a08069890004b080e408114df003bb881a608009350242848052088b45f0000a8834808000b338806880120803daf0061bc800208002570283a080242b36d8007e,
  0x80747b00430480fa08692802720a708c00060803eef01370880108cff280002080078b00db7c80240e163400183aae4c000644a3d000ea133324018614ea3000c408004930313988158081e87d00029880522b9a0401d0081387f0001b4804c08046d30412a4800608002510195f0801e0800259070404800c080cee3000264803805b3dc007008005ad0ad37c809e0802e970362508066199754037c0801a870cf4bc8024080158f0d03748018b2c70400060800599005538804209da42b00000c80627e8cc0003a06af2c008c0800edb035f8480300860ab700002c8004d6f9bc00481aaf6c0038080036d043bac80a20ae1ba900000882bc2c2bf00078626d60000c09623ef000018800e08036e902c0e480a2080153d3078e88046080003d04bce4800e0800bf500160080b40817edb000448804036b2c8006803ef780070089928038c080317f025190800c,
  0x80229f00195c800210652800b27b684c005a0476a0001e6adb2c00060800985004ed88078083c0170002e8808601efa4002803198c0078080039703ecdc81ca0800bfb05e4488052041b5c00240800745064ee4830e4800002abf554c19e28c4140012082ca430003a080165ce56c005a18f0c0002c08035090036c88022b7f954017c0803067000634802a2b0978001008005d10a7f5880a404f03000220800095225e7c800c13d5bc008c02f684000a94ac28001e08000a708005a701584d0002019ef8004c0823a7100075081e6755b4401c80a23b400da020f00006a8920d4032a080286705a2b880267b0934000c4a7bb4001001a964003e07227800120800f6b011d1480540e908c00120857d570000b88012080065352303c803a02055000148c74d800181f94c80010a1eb48000e,
  0x80022d457f0c81aa0800c95038db08036034ff4002208005a70b1480804208151750004148014080113900fc748022245190002c080244d002a8880700800aab0bc658803c0802011000ea0801e08001250800175045e050030100001d780a2c800c080303702d72c806c382a7c000853e3b4001802476400880807f610005dc808a08026590253b082f009b4b00004080009708003010223990012082da810000fc808a08438c10004b080088e7540003c023fd800248d56000204080016708153881b0080009708000ef0ade49013e08017bf0012348162080242905d028809008013f3001708800a0800a75031284800c1f20fc00442cc834001608150430007f8804e080c0190003cc803c21b2d40048080026908005bf00828d008a08035c3002be08018082203100021080120a440c00620ac57e10000088024088636900004081260bac88b000004815403204c001808008bd3019748042aaf2380078043f68000e5725540028,
  0x2716ec00200804f6d001e94802215da28003c0800503021a80801e0a55f40014081efcb000824801e0c92e000b87125900038080035500b60080ca01fa7c006e0801549006590801e0800d8101f66c8168080771d00c404801e0279e8020808200ef000168803208006654664148072019cf0002808011d10022208018cdb210002c080059f72ca78804608045a301a6dc83800806f790032bc81ea44a288003808005f304edd8802227be5c001a65cc300004081a34b0015488138080035510033881b296dc0c0040ccbb740018080ace70002f4804408025310450c48076080010f02b290800e080ae8f005edc80fa0801fb50045c08012080059f013d1c808608e83070000708064432c780038082ad6700075880c608158350003a4802252f9f8002408066470006c08036039fb4009e080009d140708823a080b53f00017c806c05c2e4034002de4c009608000613f85e0800e,
  0x80142108fc7c805009655400fc81c6ac00e2080f01d0016808008082942f0000b08016080060d030804802607c468002a08001c9101d64805e34b43800080802abb024e68802a08003b3004edc805e08000b53ae04881ec08007b500b8b080020d1a3405c8b068bc003c973b24006c08b68c0030080051b2b3efc802008584a50002e4804001ec840054080359b00246c801a0805a9d003b90803c96cfe80024083770001e02ab840070080268f01d0ac805c0800335080033b004785007808006170743b4807601a820001208028c100ff3c800208236ad000598803008001a511b2c88052083226f00008480200800ffd00d924800608006f1007828804808076db0158188058080001da2a4b88008aef248003c080010d04a3e0802454803800f01a26a8008a0bc72c00ee0801c4b015a68821e5a362c029e3a965002f00800d7900b210800a080501d00315c8024080079d04aa9c800c,
  0x800199009660801a034cb40018091b94001293ba9800340806be1001050802408005fb003a3880a4a7a0a000fa3a215c0530080027701852480cc080392901ea9c81fe080122901a218814a08004fd162f2c801808000c505fb948028622464007208006a1221040805008035a1053aa0801e0807bd30015d4801c080045523dffc803c080205f001c5c802a08000c5014520802a08056e7005f948008166a14003c41ff4400c4086ebc000c07f6d40002080402b00062080340205680054084e229000030805406ac080030a82b68000c080026b0800287015151001410f348006a0800107242cac803808007b5010274803608001af06a67880f445a23000aa08081c05ca08029e3003f08802208055b7009d748018a25eec002a08004ff423b40813e0800b9b00197480480824b8700057c8008080006d025d5c80100840be9000054800608008156362e8801808036d1005da880205f60180016,
  0x1c298001001c7e800620820cbd0002a48016080006d080009509ec590026164494001c0613140014021034002a036bd800de47efcc00300808065001f9480a017d69c00620836f8003a080b99900140480840801cf300bacc8582022e4801d008000b5080024b0b4509001e15730c00d008007b5d9d4fc800c9b5a1c001a260f200048019b10000c07ec08003630913c008e080162523f730806c68b8d8002408854ef00003080ae33d56c000e08209ff000088802a080089b012e5c80180823f0b00007c8016080001d080010d547ab900180893307000018804eadb02c00bc02464404144ee524019e08002235c920081ea080326301865480020800aa9002cd8805e086ff2f000174803205d20800ea17e2d4002e0ea708002608c380f00001c8028022dc40014043fb400760341e800185de0280024080007fd8b0d08048,
  0xd14a38008c0232a0001214ac4401200800829004c948084024ff4003619c868001c080332b01f350806e0d27fc00d008039bb006a2c805a080067f013560806208014b1024844804c098e14003c02b20c001e0800a1f00f990836008048a1002430825e080151702eb84805602b3b80034055a40006611658c00f80884c8f0001348034080016768fc9480e4046efc0066064428002c08019db072ad0802a0809ce900067c802a080027708005e70092a90006082fa550004f4804008000bf2fc5a48008080033572ffec8030080038f00ecfc8006024100010808003052f7350800ac0c7d400a40800101020b6480241c823c000a0a94b804d00807e43000de8810205d18400221dc2b000145c4c08001e03f70c0060080229101167480241d54a400a662ba880018020178004a1568a400160c37f80002045df40006,
  0x55571401020800259a069c88026022244005e0801f9700a3808050080394100a7e0804e0802501000bcc80120675a0001008038e105250080bc24b1f8002a0809a2500665c80420800e871dc77080480687a00012080156500382c803408016f90024e48024080b56700150c8066080055d003480811008001250291e08012082386900049c8076080142f0ac290814c0800a573d2548815688cacc00c4080db670001ec807a080001709a15080341cbca8005a03684c00aa0ce260000a08009f70043ec8002298ac8003c0800b8d0498b081960800d3d00210c821202a94002a008000432398008046049b0c0050202234001c08021e9000834800c49dc6400120800bb900582080861dd734001e05b8980028080e2ab00010880d8080132d04a8f8802c01e7400054080013906c06880108a9b880032080aceb0050d48054ae69d400044c7f64007807ce6c001e,
  0x833c830000688024080b37d000230800c0857d490002c8804e08000b508002591499fd00960800dd50a5f5080360dd9d4001004a484001808009adbedae480aa1b7cc00216d68de400460469c800a20801a0500f294805c19537c03c67a750000c0080004f08001754a2b810082080ccd10005648002031e28001c081dec10003c0806202169401320800883006118803a509424002a08066b501a190807404c7480016080015d080022d01ad0d0008076ffc0052080058f013878801208000b3080063d01ac35000c0a09bf100000c801e08009a90018f080261335bc004608010a30030488020080bcd1002a38801208008210456148046080009505f2f88048080152b003fd8803c12dd400006085f30f00009c803c08001a303e9ac8018140bbc006c2e638c001208032b3000d50801e080e76b0019bc803609808802b843db3802ee0392940020080017b06007c801e05c8a0005a0daa340070,
  0x8021dd0011c480ba370458008c06d25006001b4a3000304fc07000a837e1a0005210fe0c009e03020000340310f800960803c5b00519c804e08000a30183308014278288000a065b44002612fb08004608016151d70e480020800377004718801e0f0d0c00820803f59002148800e0800e6b045ebc80040993dc900000c80060812e870001c8801e08002e3017ae48006080018d01590080320888ec00840802027007a7480160800ed1015eb8804e2954ac00300810e1d000384800e0800cfb006290801e04c03c005e08a2e930000188054080033b20bb3080500809031004450831608043bd02fd548042950fa0000208175f300053c800408002a50d13f480140308fc00280f1ac400cc080114500228c8504180000720766cc03808018f51728748004026424001e26c17800840800bb7870d8080561c69fc0090026b040010080279b0841d4800e,
  0x161f10003808002ef3260208010080002b08000595be001000e080283d0028cc80ae08054fd0115e8803c61f750001e3f394401aa08039cd000880824a0c2a2400c608005bf04cda0800c0800a63001c988002304acc001e093b7800ac0800a99004e3080c607391400f00800f4f001b3c81220800259080065300650100a80800dd30158b080e4580e68003408000a7205f80803e08099af001f34801c1336d400440800065072e44805e0626e80012080085300747c8030080422f0063fc80a2080024b084e40801408431330000c8814208000f10114e480ec0804b07001a8c83c00842ec900012481600800d030dc8fc801e08000470a9ec0800c080735b000498800208c90c006408012c100dc5c806c080033502cba480ba0800a21002e508002487c54003c03a4bc00461155a8004a1986640028ca4364001a0800e170f4c9080c0080562f0008b08078080035b1e0d00802a073dcc011e08001d301e0f0802a,
  0x11ac48024e0866a4002e3d66500030d401900006148344002018095c003c53ff5c001ca72aac002c0804d41013354808e06ba00000608016971286948054080999b000234815e0818b29000170812a0800065151e3c823008001610457348010080d745000e04803e08000950bc0c08030080c803001c6080ccb261f80024081d2cf000b00806602df64003408002933a392c807e080a6ab00039080320800059d5fbd48016080071f0ea9c0807208211d5000414813e84d4a0006e08243cd000fd480841ab19c001219d768019608014a1000c9c8156460500001403216800780805df1000de8803a080227500510c807e080204711fe38831a27ffdc0096080bd17000e788070080064d7d0e38803ca9e0c0003c08029210093a880120806f61004944803210594000729201ec001e235ae0001008002dd15fa80803e08030fd068984800408000a727ea248036,
  0x80044303e2e880120801877001c0c802808005ad7d1aa4806c02e2b400d83eb3ec01043b617400a00809ff500186c80f60801afb0bdee880da100eac004c080109d008d248128111e6c010c081ac35001b3c802c039c04000a04db3800240803e33014e80800e080575f0003f4806a080d28b0001508036057474005c09c4ac01300ef424005060fe24014408076b50005248172549900007a101cd4001e1a3030000a04b87c00f008073210050ac833e0800a630057a080240800ffb006a18801209830c002208003590800419006ab1001e17372400c6080002905d4f880f20802135000fac80a04212fc0024029a3c0006cf8c10001e1204d40146aaee98037e0802eb10210648022132408004a08043b50007ac8046080050900409880320808d37001754807009540ed00000c801404ca4400403d866c0098080050b005dac80b2,
  0x22ea080060081178b0000d8802a0801d350f70bc801815197400540a0544d00000c8060080064900f6e4801e8ad71000680801a930043a0800c29916800400800455003828804e07d73c00784db3bc004e08000e300f96080e00801d63003aa080a61a4d5c0008c16c4c006008038c9000934804e08172b70000b8802e663954005402b86c010e0802ee7005628804e577f74005408004a908ad148050080263f0039048012080035f4ee840804c0827343000228800c080045d0581108048080005908005fb0283810104082b8490002d88192dab154003a16cda0022406e66801d40800c89006f10822805ef60003a080475d00174c80e60270e0001806e3f0001c080098900d728806e03fd04000c080017f0800373013cc50052080a3c7006c60806c4897c800124cf5cc00300800bfb001ecc80367a88180006037824000c080187f0c25ec80960802527088c988098,
  0x804633010ed0800a0801297007bcc800e0808baf002aa08024080676f0150c88102b6d5ec029205a87001ca08246bf000724811451bdec0046b3488800445bc4e000280fe1900084b2ae38000608001f3126114805c083da2900039481ce01f498001808042f1003ec880285043780060022788001e09ec65500000c8014080118d0332cc809c08110c300010480460800ae70029408014080016702537880fa080067f068c7c83060803cf1000b2883c8080122327320880640800b6f2ed340800261f66c0022405fa8001e080013d08001850236ad00560a2370f000010801c0803ebf00040880b60806283000cac808a0bcc48004c2adbc00018080538100e2b0801a0cfdc401421dedb800b6023c5c001234fe68001c0800b0326bc5080320803ec900a3b4802e0802bf90102f08008086297500004080d8080109d051f1081ce03064c03de0805d3d00089880044851f0006c,
  0x80363104345480367256f8001c8ca93000300801c4f08df9080180808065010b00808c5ddb8800642930a0024c08033ad0013088264085ae410000c080081515b0002405a6f8005a08495c00700800bcb02ed4c8026080016f017c688036080122b316eac80280316ec0026080143b000c808004243d9800620804cf102627c80100800ddb00669c800208139b50002308102035fcc006005dd1c00c4085836f0000b4814c080017500c17c809c2ccffc00c008004c1026f0c80282e377c00082da454006408072a300afec804250b3f8004473d24002c8057ed0013403ed68011808008ad007368807e511d040006080007f08005cf040711006e063df400280800989020034810a080e4d3001c7080acd74b5801a403f510011408013df07f84880c20ad8dc002807bc54003e037418002408001eb5bccf0805e08033f103d29c8032,
  0x8032630006f080aa20374c000408023dd026a3c801829f1cc00020c6f4000580802627006b10805c26c038004e0800e5d36d834805a5d3358001002f9e8000608040910046a4800e082b1690005c080043729a8003008020ed09d968811c0806f3d00e4a0807e081c0d5000884804688ab08005c0fc0e00006167dac003424c624017a0b2b7800566eb5ec00dc082292d0000fc828408002e3019a4482d0050d2c0070080293f01efb4800c03c864006008b400700006c800208009050284b080340807db70005e8802004fd380006d987e40022080a6d5000c1880d20818f9d001e6c80ce0801dc50468e8806654388401381d8a3c000a235c6800327c0324002eb212680014081227100014080a00bdd800036080125f01e8f480c6080020b04ccc88030d6bca801f2302f1c010e08021b5031b48801a080068505711c8060,
  0xd1fd8009a0a38e2300000c805a08016c307b45081220806bbf00171481da080a46900bdf8811265673c01920802ccb016ef08042080052701d934800c7824b4002614fde8001c0805dad00633080140803bc300063880840800eb70b64e0802a29f894000a080024b010878802a08658db0000fc801e042708008c080052f93f370804607304402ac080003d12066c81bc0800e17002fac80200222c4000408025070070148002080074f0098f8803c08006854ceaf0802a08018a703a75480701224b4004a100001f6c539880460d022404080800b8d005fdc80200f7eec001c0800eed009f24804a781b40007c09374e30000188020d3c22800120a54e40078022e4c001e083c6a7000058805208000bf08000f105b55500140e83b400120821187000188806008005ab19a4f88058053f2801ac08000ad19d480800422a3e8006008029e30399188054080003b080062b042931037408007b50bfc68822c,
  0x80015d013a00804c0800fa1002238803c15fbd0000804ece0001e864a040016080c91f002c88803e0806bbd002d5c801c0db63c0026274e380022080195b010fec807a0800b65006740801e08003e50302e4808a08002cf08003cb008ab10030080002f080006509b5f1010807258000b808004090053d082b80477600024080011b080035b046849000808000fb077e58805ac46ebc00040800f17012ce480c60805975022b00800e080b9ad0031ac801e080130d0046d880060663dc00be08064750050a0804e294e04003808001bb00998c80360800fa3006cc88112a048a4010401ccc40382080e9e70016f8809613e1ec000e0803feb01705080120806ccb000b4480120427e8001c084bc29000330805a08035bf00042c80480800cf12d074480024165280030080071300363880182a842800b8080145901057880d408000fb037dc081f202adac00b808419ed00008480a2080319f0005b880861a3be400a2,
  0x8024c5015d90800c0f18c80004606690000e21b1c4002408087770056b4802a0800c2f3cb9c88226080619d004d1c80c2136928000409cb4000aa080e7dd0030948024637c04004608156fb0000d880620800b5d020e9480102c8374002a03f2a0003e08014e70035148012080007f03c8c0803c080df55001298820a45f19401ec081230d0001c4800409e90401820945aef000010800a0ef43c0012398e680050075898001e05f5540016080038f04f17080320ab41c003a080636d000cd880841c6c500008081ddd7000860800c5d69680042080016708002f503477501720803e2f03b6a083f6037f2c0074080098f007bd4800a0803bb700b748800c0813b1d0022e08024035aa8002408069b3014250801408153e30000e8811812cfa80158080e3270022b8804c08b827900009080d2081e22f0000848006080056500bf4080184cd43000ba08000bf11e5cc800e,
  0x805d2c001e032a2800ac950250038008000539cb2f0804c0822c150001c881da688764000e0f1498003003c938002a08033a1004b7c831c080037102b014801a08002870184d880b8080044522417880564a11dc00180fbccc000c08018f500157c80043e5e3c003808013eb027574800c08024cd00641c8012081159d0046f080163780b400800576ac00280592a4005001a4dc000a080009506ca20801e08136fd00012c8018080007f03147c800e14a53800a05107c800200807a9b000848801e02db5400f00800251a7c4d4800a08000d3018858800205816c007634c6c8002c080090701b220806c06b818020451da8000480800be1626ab0806401abf801020807be9009b048066071688014001ae780016080e6ad001764832a0801ef700ba4880a8080061f01cdb880bc09d070002e033a8c00440457b4001e,
  0x286d400260801169277bc880e408001cfc2ff6080fa08098c300047481260c156000568405bc00300d9c64009c05836c0028090af6f000024816e08293ef0000f0803e082f3e90000f4800a0803d3700fea0807408003e50a8248804c0800025375ba0809208004d542976c82c808430e500044480b6096b8000181adcd00034057198003e080044f0800851005075001c1568dc00540800dff00341480d84d592c01101a4ecc0016087d981000090801808005b3153c608050080377500044080480800409004d3080540ffe6800f60802ff501ebcc80540519bc01800800eb702a52c80243941a401a208062fb020cb8800c082e5a30001b0801e25bd44005a0868e000cc08578bf0000d88222c98bd4002c0624040036bd7840000a0805d3d00e6ac801e0fb790008a08000c102817c800e8d404000360611a4000408008f900f6fc80240824a73000dbc8020,
  0x63e3400440802b69003af480283dcc2c004a3dcb8000240808ebd0028488006025a74003a6b4e58003808053f301e598809c0836b0004c080ada5004c6883e032ec88001665d21c00c6022e00000c08037610005b880560ae704004e0806571008420802208009f51bf1a4804e08000a7036240801408005ab00548880d0153b58002404fcb000143fee78004e08003a90045dc800c08032590036d48040080ac93001e24801a0800cb30927e0801e11088400d2080058104544080600813d8d000280817e0f420c0288090416100003c806c083f1df0004d4802a0dd6580120080019923d858830e4140c4001c080765500744c808c074a8c0040080083f0315fc812c0a54bc002022a3a400128207e0002a2cf5f40036019a200060080fb7d0001a0801c08002334d36888008080214f04bd48802a09485830000348066080290501f6e88082,
  0x8002f91d5ed880322b8ac400102795940018080b8bd0029648024a9ae7400420811aa100337880380847a410000c88030d74db8000684f77c000a08011a1030708800e38cd1400220cba780042080156b007cbc802a0800b1105145081ce06dc8c04a40801d410104dc8002651d18002e080040f003894801a0a2b3d1000008801808001a505a238800a17b38c000204e890001ea6b7c4000a0800ae50758a0800e09eef4001ca5582c005c0803fad002fa480dc0801e170fa764810a234088000408006d301e600802608007137b353c802e0800469006918800c797340003205260c001c08048cd00a404800e080c95f0003c8804c08aafcf000030817c0803bf500092881ba08007e101208481a608001eb0c878881680805f2701c92881420800c73100bfc80860260f800220802543003e4c8024040cd4005a08055f3007db880381b34a800f4435240002a,
  0xbcc8140074b6da0401e64f58f000cc080296500279880dc080026b017dc0801808000bfc702f0801a04a21c00348b7c3400200807489013ec480f0086a72300019480820240f0012059b7d0016a034874006a0800f0d079c0880c8080165502a268804235a0c4002211a33000aa0299bc00fc080055708fd7c800a0800a390489908014081d771000b1880464c1c4c0018081aa1100062480ce08036cd035b1082b6080046904ed5c80c814188c00122073b0005a0bd197b000004804e08015cd010f408028025710006617b6d4010e08008db011bf880a208050a101e00c803010bf0c003c0800b991b4efc8008310c7c002a08008290ef548804e1363ac0066a539a000e80800d21011970807408000590cb5e8801c27693000740af11b100000880300802af100bb4880f00804f750069f882a00800df3001ef882d6080007f061d1480640814ac10000b480de,
  0x21748001c0850321000150805a63c2dc0050080051112a334802444b4240042080094300d9f0804608001b7009174812208000a708003d701e5c101f8082fb550001f0829e080323500063c800608005951e2d18801a080f52900053c803608142750000b880369f70ac007e100001342b480800484c4f8001e0809521003564809208000f106c8f882e844d8780006080266900538c801c0801e0102757c804e597a68006c08001a300879081d0080156b09dc70800c080026504f8b8800425101000200800a850045b080280800f7f0012c080360315cc00141c475c000408d0c9f00002480a20805e75008160806c080055d0083e880f2080025f45833c812608000530b798882d407467000020804c9901246c80640801d5d001914803042bd0c004a029890000a022b9c0006486990009c0800eb1156d38801a0800de51003c480c03bceac002e080013708001cf012e29008c0806f17000f708024083c5a100005880b2,
  0x715c04006010edcc002a080011504d8f0809608016eb000f6480460807f15000528812c0800b7b0ddd60811a83b884006c0800d8b07fcec82a0025c4400087a8a8c001808005270030f480245a11e4001802d19c00220574f8000e0800167031084801e92618001020801ee302c36c813e0800dbd083f0080ae0800e2f141a84804e02f00800460804e5f002634800801dbac004608002e70b9e20802a05535c00c2080016f06c658810298863c006a05d9f0002c080b1dd00018882ce06ac5c00a20b1c18000c0801625001e6080120800b112a54fc80627755880046070b0c00ae019fb000260812be300133481360810aa5000108806c0800043080016104b78101bcd0d7a800e40812d91000540800c10fed8008608004490355c4803c10d05c00f0080a8290001c4802285b480000808001390a2df080040801693001ea88086080050b1273f480ba,
  0x85c9fb0002d08140c215500058936e40009c080004708000ef03823900320805a1300124c8054080215b0132bc8004080139f147bc4802a776d60005a04eb3400540ba6cc001a0977bad00001080429f10dc003c08088a50018ec804802a884005a08ee30300001080a60815e990002dc8126cb0988018c080010f04956081b20812bd1000134803c,
]

theorem S0 : RSFrame.seg 52065265000000 52065265997884 0x410400000110500114000114100000414410014410104104000000110004010004104000504004004104510001505405150111555500004154510554105555150100515514054510555144515554154504155554145414555555510155554445504555555154115555515514555555114551555515505555555515555555555515555554554555555545555555555554555555555555555555555555555545555555555555555555554555555555555555445555515515555555555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555515555555155555555555555555555545555555555555555555555155555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065264991808 0x0 D0 7615 = true := by decide +kernel

theorem F : RSFrame.finOK 52065265000000 52065266000000 52065265997884 0x410400000110500114000114100000414410014410104104000000110004010004104000504004004104510001505405150111555500004154510554105555150100515514054510555144515554154504155554145414555555510155554445504555555154115555515514555555114551555515505555555515555555555515555554554555555545555555555554555555555555555555555555555545555555555555555555554555555555555555445555515515555555555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555515555555155555555555555555555545555555555555555555555155555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065265 * 1000000 ≤ n → n < 52065266 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065265000000 52065264991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065265 <= b) (hhi : b < 52065266) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065265 52065266 RSData.cov b hb hlo hhi
