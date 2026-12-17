-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065317
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:23.196605+00:00
-- url     : https://prove2.me/submissions/900c2497-173e-402f-b6d2-78a371068856

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065317. Every even n in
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
  0x800b4708ef20800208025f902e0f4802226a2b800aa4d189c0018647a7401a81a22240294080017b308c04800202d998005e08066eb001ddc802c27c6d4003c0806f1700ad44803c0803ad5009fa480100604bc004a080f88d000f20805208069470002f4801e27e1c000cc080098518235880500800419719f18800444a78000f808000470497f08046080110b01dfc4800e22fcd800c40800335019aa080c204ec04022e2f3d8003a80b279000fc080ab0500129881240800d4f02f5b0806008007ed2a35708066080004f08008cb03f0fd000c081e4eb00167480660800cbb00a08080089bf150007e5a370c0016080c29f002b9880080a0bde30000088072096fc40012042770007619fd4c009608006df58ea98800c1e4b00001e0800cc73771fc8014080154100454c802a080080f001da88016022cec00140bed8c004626c298006808378ef0003c89610,
  0x80007f152a3080060808cdd00a02c803008125cb0000e480a2080595d000c00800809154a1000010802e0f65ac000e0d94c8000a186c0c00386e20b4002ab9596000040801edd001398801e08013f300b06480440800cb993c964806608009890056d8803a0beb24019202e47000080827600778423ed0000e0805e49001da480ca080080f0102c080080811a3d0011f0803c0ad2da9000008800a01cefc001e0a23a800320808bd500191c800a0801aa705dbd0800e5b2e8c000c03d04c000618e930005a13996c0054048a7c004e080014b0144988058080008305098880263fadec001e0a9000004c08227c90000d880500801a870224d8802265b08c003c01be1c00240800397012c6c808616b5180028bd42d8012e01bcec0018089537500001c8004080201100b04c800e5cba38003a0801393002b5c81a42e0374022e,
  0x80028702b5fc8044080061100412c8016747480001286a39c000e08005c92f9440801c08005cb0215e8804e1df6c4003e0800eb71aec3080a0080032b005190809e17dddc0082081a5f70000908038063200006a080551b026cdc812608114bb001b6086480801a3f15ad70809c31fb4800140801567004ed080100cd1d0006e03173c009c304bd40072434668000a0800e1d23cf348012080006d02dc6080140caa78004212b834000a080019150af60803e0800a7f035854801608000bf01e1388066039e1c001a08406bd00011880360d1fbc009c0d3acc00188d830c004e0819f750000f8804c5af33000484a1960003c046398000e2d51ac00360801357000ee0825809bd58f000010816e080008908001253ad0e5047408038990055ac812a892d880066080107300381c80065019000020155b4000243e07e8000a080009702b6a4805a,
  0x80acbd004208802e0df3a40002094288003c385d8000240800125304fe8816c2054a00224020af8052c35de400054080139f001f98802a585c3c005c08002810b9f2c809cb43ba400a608015f70cf318804446f100003c1c5f38004c0820345000db080540c56b80006386064000c080114523085c806e054268000c08012710025908028428be000204e236000105be780004a0800c2f0044a4805e080010f0588f0807426c0a801da0630d402440820ad3000e3484c80822c5b00006c800c0800095080017f2d204d00060800623018df880860ff9dc008a039fc80016080286709cd8c803208070ff0006588088080008b0407b880320800f0d0029548084080119b15f074804818ed8c0024051e14005e09080550000488008080031308006b9007e59003008d7d59000028800c08000bf19057080305a2030002808037450187e08008080246b0562d0808e,
  0x8512990000b48020050ac4000a0a0920001a01e7b4005208013450986e8803208d90ff000014802a24f7f0000c25b2a8001008010390bc2c880300d15c800020a7954001e032488003409670c3000030800c080035f1919b880cc2452e000d20802b3f00d43481b008009ef3e405481ec16b7ec02fa086d90002c05fa880084080102132965080dc0802e370072d88072029754008c0754b40054094aa40018262b8c000608008690a4468801808050d5005a58804c08031450927308038ad95a0006c0818955000098803c093250003001fc70001e080250100094c800a08000e90cfc6080026ab39400300f7a440028258dd40032080166f022f8880120e20b400180802cdb003acc80fc0803eb900397c800a085578d0002e880141c48c0001e0800b89054134800a799a7000141c3868002e0800af300765c804a,
  0x2981c00884a4894003208174fb0002e0803010ef40000c0eed0800180800c0b753608801808011150495388124681900003c080026b01c2a88380080006107da28808a08008ad00199c8462081b9a7000370815c0800bdd1028388034052ad0002a0fa284001a10700800460800089219054802a08003e5101b98802c08007ed0614508010080006d6c4e908030080069d0e6130802a080057700369c800c08021c1119754801e0800eb731f548805c083db910003108012080039701c114804208004c7003d788004080134f001d40806008161d7000180801a08002ab11ee9481c612c840009008008bd006f60809e088fdbb00008c80040800a133572ac80689dc73c0006080614b00158080b82bdbb0000c0800e21081a38808c0d4620001c0800b8900784880aa10fb040046081dc8005c08006f7935e9082ca08159130005a480f0067ed401180803df3001164800e01b190007e0800a99005bc48010,
  0x41da98008009af18003c08002692a2210802208a0a3f000024802408e82f5000024801e080267b00b6e8807a10e794007001ad3c003208000711934f0802e08000c108000e51824e5001a08008f500f7008006080043f0b8b14803a080044500a680803c0800815008f58804224da64042e082fcc5000358819e0ff97c0046080037700ace08038100730000a080085101aebc804e285840003c01ac880026028f64001c08004cd00912c802008007bb018fc4805a0804d410109f08022083c6400440801639000b9c802e08000d3019cc880020828fdb0002448016080138b0023e88050206a08008a0809c67000424800c0802965000f1c81a208002951ffab881bc0abc9000a4163b88011e0829a40330081c50b00056482dc083f3470001ec804e0800281005f28800c333720003204185400307f18040028080a0c000e080040700373080580fc54000260d7a8c0030,
  0x24f6f8000a86480400e005432c0030080778100027480461f8b58006c08000c508002410708f10246045d8c017a08000471790d080783f3ae0001e0b0bbc00b61246b800c408008f9018e108386100006d1a3a4c80702194ec0056d2a678001e084a9c000a0819cb50018188002080263b012d54800a27afb00048278fa0000c147e2801340800d3f0ce920803a16f2240002080085d004168800c08069bb0035f080224291ec00360800e6b2eede0801a0d400c000cbfc0d40066be5068004814ff18003a080026574529c802608007d3008c78803408000fb0720308060484830026403b9e802a808013d9082c588034080020b00f9308008a861000018053a500010080018508003f50150910026c7180402581a33d401e40813d51001bfc81aa274698003808079f70001e880060805213000424800408037f3001ca48006,
  0xd6fc400de08041bd0518e08030080139306b44081b003392000f008003fbb6858080341a6c580060083b71f00007880900800097a05d088042740bbc00fc0819fc10020c480e6086405d0000d0830408035ef038e9880da081d1c5000b2480ee4cc188000c080014b07bcc0802008013df007700804c089d78008608071e10053e4801802747c000648196000040800cf701a118805c080085306f4a081f6043a6400120202b0000e081387300013c802801b21c000608004091d82d88020081331f0002988232080010700e5bc8068086e2e700003480ca08182930022b080aa080d171003ebc8162080033d00821880ee08008a5001efc80080806601014a648022453048007437cee0009008040f902d88080a00803ec5005f4080f60815e5100021c8072082ecbd000330801401aee8001031ef480068041a580024cc7c70002a0804255000724806c080ed8b00125c800402922c001a,
  0x804bbf011fa8801c08029bf005d30802008006536268308064081230d003f48802008024d90099288046062a5400260442f000a00800377a0ee70813446c6b800404d59c8001a08091ed0006ec800608019fd000bf8801c7a091000485c0ac0008a21947400120416b8002c0800d870462b081200ca390004e08cd34007801df740066029de8004e0832cb100010480c003db14000a080008908000d3040249003c7a6eb0007e0800fad02910c801802ddbc00a203c1800086b3abec01d8c161dc01d097f0dc00b808039cd0006fc834408017e1010e448010080890901368c800208294670008d8803a09315c00b60800827059428807e806eb4000c080165500341c802208000c1084b10807e080078d01827c801808003a90cc5f480063f1a8800720800335020a0c801a080ab71002a80805408028db023cd88022039e64001e0800be900fc78803e,
  0x816cb4001e14c3580054059580000608010251557b480140803a5103386c80281b5ff400360801b9d051c9080720811f750020ac80420832a950008588048080c8e300106880500802fed00165881803a4b88002808004eb002e98801808038e103352880060c758400240beadc00200800119023054800a08021e9030c90803c0606d8008a4be31c003c08002c57d42f484dc0802f0900055c81d208001b719f4108134164f78007c1985100012080299b00263480140e48a4003008492b50000ec8070065874007a0800d2d001ff0808808002f500948080184cd490004480ee68000c0a8950001e0805b0f00061c80481eeabc000a11efb0001e2cccdc00aa084f201000040802208016db00404480f2080011b015518813808184c7001ad881920805035000874801008009d900d23c800c0590dc00320a6ba81000008809408039ef0012c0808a0d8a7404b2,
  0x8010af201b5c8004082817100054c8006080dd80008077ae8012401b9c000c60808587007cd480122f98b0000e08c72c1000074801808e5d4000c0801a350045c4802208009a3ae367880a8080077959b998805a85eb94006208005db9c50e08028070cb0006e7687ac00281888140012080c34f000a80803609336cd00000c8038082d9f500082481ba080040f010770822a0804dcf00032c834c042c54002a94b6f0003e04ddec00e20df9b0010408007b5002278803c080134f006ad0800606d0940018080095f02ba148036080dbad000308801c08044c9016710802a08009fd00a52480240800647004644807e10ba380026080a309006a6c80de08044bf0088d0801008008dd1288b08036080006d02c7fc803008068ff00afbc806e5d47c800ba08033cb002c8c8690080eabb00199480ae026558001e080136900499c807601d3d0001210000711fd9648002c3eee80022,
  0x802501002780802e252ce4000e019738001c84585000141649c80048060c8801ec7480c00042134b4c00660804c0f001430801610cc5c010e0880b930000a8802c01f990002a0bb864004008008cb01095c805a0801549024678804a081209500010c800c03f304004e077980004c09f83d90000188312493734010e080074b063c1880fc080146b06eb50807408017950086f8802a0805f9901d5c4805e080052f0442f8800e965624004208035bd00cbf8801804842800345caa8000140c3028005209ee2c009e08bf8800ca01a7e400126a8240002608003e506ce8c800c080044f92d40c803092aa8400640801c4b033fb481800e23a4017c0800c7301b71c81d41d0a7400c60802531058cb88004080124119a10080202edfc0004c080025907b228805a52b534006208000df3b5690809c1b57580366,
  0x938980052080538101d4b4800e14ff08005e0c9f24006e08801890000d0808471aec8001c11c070004e083cf4d00003c809e080017f00d85880ae3cff44027607da10037c02a79800ba084a92100003c8026250388000a0806809003b94801e298938001a0cc8a4001ccbb26c001e08018d90e9a00816e0cbd8401bc06e55c0020082776900013c80100db09c0044376f0c00160800443080050b003d69001e080045501631480120800665004de88032083248500028c802a08002ab598a8080043d300800380800e9b240bf88058055038000e080358d000f04801e080031d070c00806008cdb0100004080160801639001374800e0800175118bc8801e01da9400c62349b00060046310003c4c27d8028cad93a002d2080317300074c802808c5d29000024802a0820a4d0001c880802152e801661e3ad4019208828770001088014,
  0x7d0b000060961b270000148046100005949c6688026080b22d000a4c801008002e700b6dc8014080028d01cbac80b2080072733f420803e02866400060b8268006c080fc970001c0805a031c3401aa08019ed000c38807c080005902ed4080e0080254f01010081fc028cf802600a838800fa0803fad001fbc807a08021c70da7a08058080180707b030802408001a501030880ba0801a4d0382d481200423fc0032080cf610012b08022022884000208038470187d8804c0802263079950801403a3b800842d6c40002e063dd4000608128110001c880440588100088080214f001d40806e51bf3c00b80800251013c5c80300220ec004a03670000d611181c01100800b290ec89c82ac080fd2b00037482029208c80194080094300f130801609cf81900000c8006080215f0008e88078080044f0a4268803003c3d80024080f8b300036080360802717007ac4805cd77814002a,
  0x800edb0011288012080145900c42c808c080006b08000c1029f2d001802b36c0040080031d01077c8006026c7000c80807a2d007820802202eecc0018b338d4001a5f6cc800702d6c48002a0809271000abc80560800d870044d8801082936800ba0808f2d001af4800e081fb7d0000e8860c03cdf001780800f0b009c608006080387d00066c80600800071030804803c08001e700eb8c802608056ad00571080280800cb502dcc0801e080118d0016a48042080b8190058808018080002f1b4e308014754718007815c02800343ff750003c0d6e48009e67205c002a081f5dd0000c88004080017f01fd40803c8bb9480080083c73d000478805a0853aa30001ac800c08092b9001f34800a08c3935000048802650a9dc003414d5c404aa0803d19010560833663c0cc010e768f18000c0ca740001e6e9fac005c0609c4001c73e65400da080e7550065e08018,
  0x800139078320805e149c94000608078d9000f788018080016f0260b88026681434001c06999c000806bec4001608002e74288f8806c080422300b1f080a213cdc4004e080253d0030f0801a021d0c00820801529294b888092088b71b0000dc808208050d50019508296080144d003fc4843620014800d4022ed00042080fe8f00054480480801871009ac4803475705c00c82bc9f400420898c9b000040801008685f9000060801208003cb018a5c801224e3e8002a0816df3000264801a08242ef000130802a90e7dc002a0800599022688808e0800cb3040f1480b40ba0e4005a080f7090001b0804208074b7000e4c801408032b7001b1c8094387474002008004a3004fc4808e039b40066e0ee8ac0090086ff730000448010145b6c00b608007730f0c08801208023030022548004095c22100000c801461d95c00640811407003234800608000130cac50802a028014002a,
  0x800493021054803814da3c00060801e250082c08088024630003e5f039c00fc080ede300022c80180802d710a606480064f3100005452ca1800540800a6f0092f080d0080040907a85080080800833128800800c22274801362037e400140fc6340028081088b00012c80660800d3f043fc880bc6e7bc0002844b290001e04fd1c011a0800107bbb000801e08000fb080033b0328bd00500253e40060be414c001e2c37f80024ab916000420803f3d006284800c08d00b500001c80280805f3b0097bc801408194e3000a6c80f6080268f003e608046080006108000b3034f2d01ecc28c7401800e082c01d60838fbf000070803c08020ff001178801e0231140028080166d003bac8114081fc270004ec803e01cec800c00a66b802740800d2b0656408030027420004a08020b906eeac801e06b0f00030080218502d01080960801669003f8c80060803f91013c48800c,
  0x8003a918e230804e0429340150080a5f700016c802e1a8728004e0650c400601285d400fc08025bd0b6a6c800203152000480800059cff8b0806c0801c8b012e488070c44dd8005a602a540050496f6c005a5d5150004e0800df308d5e4806403f6e4008a061c3802e8080089b03a33881e60800cb5025a9480b603cd3000343a7e08005a7817dc003008020e300fd2c800208000c7017590807e11ca74008a0b3cc00054a56f38000a044e2c005603e8b80054080655f00233080248ca24800e808002950117d880a4144df000180801ca5004ca0805e086738d0001bc800c0a1f4f900000c852e099cf000180801e8f000840839e05bdec000c0802da1039c94801025058400021680c8001c080009d3a2f908036b18094001a0802327001070802e080177706c384804a0803b7b000880800c08028030595d88016,
  0x800029102660801208003d1009c3c8132080014b08944880560805c470083548340080010d03b16c800208009c70773688022ae5064000e0800a810d9228803473cc200036087869b0000cc82b40f619401ba0c2298005a3721740008080b5ab00463c803007384400340659dc00d282b978010e053afc00320ed878000c08000fb05b99080460800af300159c8014080a4ad00070c801252f6e8000a08003fdc71514805008e59d50000148016379158005a08002ef03ebec8030031d1c00320800511004f60800439aea8004a05f3540088081295b00035480f608449ed000168814c02cd5000941ebfb8006c0412b0051e0801bbf17ed5c80a2222c70001c08006fb07b348801487e3f0004603e84400481ca4e400c83096d4002a08059f5002270801208001a300a15480300801499001b7c802808001910800293021f550006119af00050,
  0x3797540048080263f022d24806008044f9000b44802a08001cf13e25080522c6184026ab74008000c19e360003c0800515002e08870408130ff001f6080220f024c00020bde3800060861dc003008030850016648010080413500ba0c8014021ecc0022056460001460b758002813ef18007e02e74c004a080582d000778800a08420650001448036080017f080052900b7190026080222101e104801e08000b5c94cd080160934f77000024802ad0d9700014080031300c4488010080080f09ad588090080b2a90001c8802c08000ad08000c501f7310042082dae70000ec81f208006170086c881c808001a32c7a5880d81672880004099ba0005008001b10490008054080246b0535788030041ca8003c08004ff02af80803408046270030d8800c08000c593d200801a126fc40028080049d003d2c8032080393d0052a8804010edf8000e0802ed3005ffc800c080e3770009ec80644ae0d4001e,
  0x24127402ca08001cf16904880e43d99f00028bd2340001406db58004c08000c75ff580803c54a7e8000c0564f000480801d7b17be60806c0800b1100a48880080956f800be08011690bd4148002080035f0101a8801c8e3d400036d256ac00966fd398000c082229100021080600803fbf008f70802a0d71e4001208010e7012408802a0800b93003d5c80f202066000fa08002e30070a4815808016bd00f59c850208001990800581008ef900300801e17000af8803808011450e6c3880120800f070842fc804c080309500885c818208018c1008308801c08001af109b3080389e9d4000ac080079f0225d8800e08001c101ca74803a080061f00b2088042082ebd9000114800e0476380070081735f0003d8810401f3f000240387e80036080028d01972480600824f3d0002bc8034080017501080c80020800ae51b9e9080641d7a380018094835b0000188020080003b08001017ce59900640800b7b02ad50806e,
  0x8007f7044b20803c080024b7c5ac8801205db4c006208009430176c081603b7180000c0d099800aa1d032c0064080065b007524803808011ab076bbc8006081d55d000470809408004a37cd56881fa08021c704d02c831801ba94000a088c9770000f0804e0827f4d00039c804808056ad018ccc802011cc44008208009e3408000812242f974006008017cb0019e48040080080f3d08cc8080080029300701c800402a09c00080502fc021c08256b500091c804c0800f31217f4480241e0e64004e0801675000bd0801209c66c001e3e3eb0003641fe14001a080139d118870802808000df03be208014059a88002220febc001e080025f08e9c8801208000c532db7c800636613800060805d05000b34803c16bdbc004e0d8d98009837a51801fe080585d00bda4802208017d5000a6880540807895004cb08048080078b0087c080ec080112d02703880965f5a8c0168,
  0x1d5ca0000641912c0016081d387000708804808000bf08002e30ae5b90026ba5be400960800cb3066da080a808260ad00043080ac6ccf78000808002c50800445008ee9005e0c0a14000608292a900072080a4223208001008007b5023c88807a030a34006403dcd400980807e9d00047c80288b7afc005c081f2b5000f948022219000000c08005cf0d879880080817c630002c8801619422c001e089670000e05635400c408002cf0800397023fdd0002080467f00032880161b1ca4005a08068870005b880180800161080017f0229f90098080008908004c702609901ba0800f4f000edc844c4acabc001621f330001a07e8ec002209c0480026081bb690000ec802a0ac2a510000088004102b70001404fce8000a0800be905afcc807488834c0054090d78500004c8088032454006e0a1c365000008801e03001c009c080485500e1dc822004ed8c000e0810efb0038488004,
  0x82306b00036c8078627e34021203d1c001f83bf590000a08002dd00f7148006080019102cfd080680802bf3004960803a08001e7026dcc803608000a7a4610080300a1a6000621580ec001c01bf540036255d0800501ff5c800480802ce10491a880640261c0001a1c078c008e08024c50b913081ac96f84800b80ed5e8004e080067961bce48648943554006808007c9010e74800a08001d3cc559880b008009ef77f30880580800851005da88002080933d0070948018080594502b6b480a60817d29000348801201fd1c001a0800f430062f0801208007b5002114802a08197590015f880a822ab48004205fda400400843c9900006c80bc034c4c000c04a84c008e081a25d00067880ea080017b03846c809807b7b4002a416620003008005fb00fa0081f60830031000594829c0750bc023a080146f000b18801608005f300a7ac8050091adbb000034801e,
  0x3ff7f000128aa24c000608a12d500008080941f0ff8005608022f70241c480404d5e0c008c0800c0b0019ac803c08001f7031edc808408000b501409c802e0a7418000842483801080cdb28027c093385300002081da173d34002e08042730025508018762060004222e42c002c080277301c594800608018b9001718800464c890000609c0aa500000c805c0803ffd0067848012108ba8000402be00006204e46c00540321bc00a00805e57018834806822c94c002808016e100207c803c080122313fe24802a080228500a39880aa5235dc005a0800c11031e20821aab555c00ae0802aeb00297084d607a8dc000c02f2cc001e0802135054430806008d039d00007080c090ea7000180800a8163c3208042081231f00418c8004b6043c0006080300d0226c8803c0bed70000cb63c28001408130190006b0800a08000c101e39c8114,
  0x975f210000208006080ba25002a5c80227202d0004accee9c00880800191025d1c802068efac001608004ff4e3240805008591b3000260802a08001c9252904800408019b10ad4fc80c2080436900e5c0800c070388001c0800337035c1080242644c800020812dcd0001cc80906fa894004e028bf800dc080020b04941080c6047cac00200802717006ba48034090b7c00421fbeb800200815bb10007b880104ca0880078577e18014a08055c90032ac827001dacc009cc4da840020080086910a02c804049a9040014588e2400ae149e1800160285b400a4021a5400121ff060003c03cf5800340804a5d0086408068a898900100690ab002160472bc019208006a30682e08044080d4150001d880105d6bb8007e080004f080037103d02d0002080015b09a828808230fc240032080043f0b4c5080100802fab0018908020,
  0x871173000108801206060c001e1ef1f80030b30da80008808c7800600b54f1d0000088184080010f319dd0802a10c3ec00080800617003af4803401bbc40080084815b000094800675fe48001e3fa52c00fa08002873fad288264080003b080005903f2a1002a080cc41000ccc819204939801f4330c800006080026b00a0dc801208006df0036508028080149928710080200801597069dc0800c13b0b800645b85a0026008000a3016c6080ee1c7db4000603e98800180a1778001a0803cf70020748012a7a7300096080f50b0001e4820e51a30800025c4ff400302ef4bc002208012730084c0800c080061f0024a880440d4e6000100800209009c008038082e0d90001f080780804bb50246e0816c351a080092044adc0088080018500be8c80900800527033564820408000357e8d6c81700800e6b0158d4824a080b9e70004f8801a0802681041cbc8012,
  0x8072070006a4800c082ebb500010c801008028df017e148084081e3a9000294803c1c0674008c8314cc00340353ac00080803ad5046b04803a08001a5035508805c3ce420031008001d30eee0080f0080ecf30019e0802608740c004c0803e29014cac8086080045d003590801c9fa7b8000e080629f00efcc801c08214ff0003e4803e4fbf08001e05b6b40004075da4000608005ab002868815208007bb127f94822802bdbc010c0d7c0400060374400014082924f00015880400800f2509b658801a0abbb401189b56d400a40b155c00580df23c0036080144d007f508012082274b000174800608048a1004b60803208056890002cc80240900bc016e3f4be801ea080013301881c800201b140006008000a70800115023e01001008000a30c61e0808008002bd080051b007de101c808029a101baf0824008017c9015850802e080446f00bd9c804e080011908001cd11c029007236bd3c0156,
  0x8005a702411c803420c3dc001e8354d000600800059a85fd08050080004905141080180807721000e20801c0d2e880020085390900014880062b03ac00180800d0101bac480be5af990004e01af7c01620804bdd0032d0871a06cce4007408325c1000394803408003010800515010af500020b06a2d000008801e06724c00660700400018060b500018217a60001601bf0c00080499f400101e7a640032080b1d300292080180993ef70000108012080004f037d0c803c047464007608cbced000018800615009c0026924250001e080403100c17c8010adb4c40038284d7c001803923c00520800241214350800208daac002e08166bd000630834408004b100501882a40805fc5000b4080860809883007714800401ad84005423be6c01c207cf8002b20809fdf000d8c80242bbdec000e2f4b980006080141b011674800c,
  0x800d0f0062dc80322047a8006a023e440086184e8800242310b0007e080019107493c80580807bfd003474808c9cc1fc00b808014b700153c804e15ac200348096a50021c08017bf0009d8802a080085d046c5c804406034c00720825e85000428800a08020ff0fcf9c8008080014b00c69480a80811953004bdc8084256ccc004c083889300027c80cc04317c002608012b9055460803011f600002e0800d79006684808c0804e5f0139f480dc0802ccb01650c8008489134004e0801b37000e38809a6792cc006c080027700ec4c807e0801bbf015660803e0802cb70038cc8018019cdc001c647a9c0488630b5401b60800c2510a540800a0800c89514a64802c8cd3bc006408005c90bfc4c801a0801273009218800408d7593000030812208017b302271480f0080014b259bf4809aa48ea8000c080003d0800065275e210014080166d05a758807608006ad058ac4800208016971bf418805a,
  0x59790001803b7000008082cc210005b0800a080071f13d2a4809e0801e07044a20800408969130000188042080146f03186c8098325aec010e0b2cb8b000008836618305c003a0801d3f011508806e0804e3d0095ec83b4a1d9c4004608153fd0000a880060801cb702703c80060811aa100366080620803fd30024ec801e486aa000343923580062080826100031c802e6f3b58005a08004cf9033848030080107b082824800c13cca4000608008c3caeae0800805fdb000480800ffb0053c0802212909c0108b75ba4000e217d30004e08031ed01138c805808034e10090b48066229bd800fc080050302a2408222046764019208001cf8b70b8800208000e9296c8c802e08787910000d8801a85fab4004e080074b002858802a08004092eba648064089c2530000548044080a8c100109480ee08007510ae0d880081bd13800160800c910208148036080051701da00815e02a76c0004,
  0xbc5f00034551568031a080038f00fc14801847c3e4000a075bd0000c08009eb0624a8801e05c79c00020824780058080116f002f58807a080233300086c801c080800300882c8036335af000f608eaeff00003c82b425742c01b408045d902928c807a954f20003a08155d70017c4802408005032b57bc802408000d306d344805019585c003a1d56f8002a08000c7040fec800e080024b517978801e080022301e434802e080289f00168080f80801e130555708330a35fd0002808035bf004aa0801a0804eaf0054c48036081940003c08040f7000bc8801c03f210001eaf03a400420802813000bd080540806415003bb8809e080dfa300015481fe0800c5b0064f081480803703005b2080860801ebb00128c801e08205ff000c88801c08092470001e080b40808245000ac8802c0822acf000a6080043ea5e800383b2d08000a0801bef00315c801e0945a800261e54f400ee,
  0x38626c0042855b3800346314a0003c222c78008c0c3b3000063f36f4003608003e5b8b098804c08006f717c1c08014080d12d00294880a66ed2040056080008b02f260800c4b243800d8040bb800a00813a17000468816e08000e5013bfc801a0629a800640800ce5004ec0806208000fb0c0ee4800c253dd40054837374003c0804d3302ff9c8024083f1f700049c800a0aa4d8000e88373c013c4331f4005a082df1d0005a080a40802afb07e35880d008030e501dfb8820a080269b00638480560802275000a7880046893d00038080d96d00050080220801ec100ab0c8032542458006c08001b103f280804e080016730550c81e0098db9500001481f2086492100004080400801a2303cfc0814c08717d9000088801e02a14c001c08271510000848026d72198001e0d9684003476fe0c003c086c2b30000cc80fc08008330128c480080803d210003f480ba,
  0x17ac0c001a0801c99002648803a080026503198c80180800bcb0a3e24802a08003296cd44080366be9bc0156355098001e08014cb09b33480144e8374001e08000c708001e70d84290022080279b03200480180841657000594801806d64400120cd140001208000df0bde9480fc080ba5f00047480360a5cd801a0080285109a3a8801c170c40003e0800bf507671482740800607074ed482f408043eb001044800808a74f50000ac807e3bff48001e03e53c004c086a5cd00002480080804165002854803a080175d00be5080500806da50052d0801211e9fc002801c11c003608005650062d08014052e28000a403e3c003008df5400c037e53401a6081ebc90001e8808206e34c00860803923001148805a27722c005a481a30003c01c62800247a72b00040156c9000b60805c6f00042480285b613400a82046b402b81e88d40014,
  0x24bf800401e2688004e06ab54003208004cf005198801c08000c1025bc0804a084467b00004c8042080c18d0007a88004a07d60001e08007cf00c7448006059da8000c08001d300c3c080120802dc70004ec80120803079000b88802403771000380801de1006a408036080191b000a54858c77dc8401520803229013778800c08046cf00ef0080cc0800ac10a2d5880064bb744002e08001910800265064501009e2183d4003403087c00120849b670002b88056080079f006164804008bfc5d00008480ae08008ad306ed08030080035b01e0f0806c080008b85be88801808006bb00709880328e3fe4004c02bb8400140801efd04582c803c0802573000f1c803408160a90017ac809e2b1ab800b40816e430003e084620f8c8c019e04c660010208004690824e480420999b800161000035080008b11ed4d000804c58c001608000bf080025f0e907100d208228c7000474803c0800949022d1c800806b20c004c,
  0x80299b002f548010080be150004ec802c07490c0028080729b00ab9c8074080e05300062c804608032b709489080080aa90000700848dbb0001e0809008018b30ced008042080016f08b68c805a08001fd497f28801408034ff05b5e080220804d8d02c304801208149f3000a088030023f2800680800c41004ac88018080b27b0003b8807008000490b29f880e6080e7dd001c0c817208010fd002f5881082b492801b803947801000816d3900124883240800fd909138080140800bb900d52880220800409003d8c80200534bc00a82f4de400660801fd304995880ae05f914001824c61c00047ebe14007408000d304f744800a080bea900181880780801ad50010388054085231b0001b08042aa6dcc0132ce86080008080043f02c6d8800642817c00840247fc00ea237af001b60809d5500043481f20802fdd0428608012080138b00efbc809a50bc6800380af28800de0817639000fdc82b2,
  0x265e8000c2116600150080092b1b3bc0800a080226700248480540807e5500b10c801a080475d027ef0800604263400601461bc0022080003d1542c080960800b5d593c0480fe0449380022080022d0c2a8480300804dfb01aacc800cc704f4001e0826659000060802408088370015d88002080074528f384803a08000492237a0804201fa9400541a30dc00840745a4003c08206d10003fc8050080dcb500017c800a029b80003602127c008c0aed8400460861181000030827274df4c024402ff94011a031f50000201e0bc006c08010690026a480a6080110b1402c8830234de7c00220802c69017fa0801a13e65c0066121ba0000a080001d080003d236875000c084255700027c802408003b35d6cfc80061c85a000320800d810083d4800a0384d8002608004b1d16ecc80d803392c007c0806e9500450c81e60800281027c7882a808001253c6a888006,
  0xa4d64002408039dd00086c802e0e2ba8003e53c36c002e11fd90001a3b7f5c00e225b2280216540f3c013ebd93f00002088bacb00001c801e08003f1004d90801e08003ad13562c800a14db40007e4a9dcc01e0080009d0d866c80260dc288022c0dd76002420803e090042d4800a115218003212847c001002070c0036080589701fc38801a80594c00240bd2e400a8080187d000bd4803c080082700334c801c0818c9d0001a48050080085388160c802a264268001202176400300800d130032e4805405e1cc00060b0fb0035808002a5100980800613cfa4006674dca8006c6a635000500891700052080326300453c80e6049b4001e00800829057200806a08e494003608005db0354c0801e029184006c080033b0511bc8050c664fc0016080016752da60807a0808ddf00d0cc80ba,
  0x8000c75a0dd4820c08014e700276483e824e934005608121eb00014080580809ff5000f30805c0800d850010b880a20802e8500310480f6080014b00b8e880180800b99015878800c8fb1e0000408991130000d8806822b4a8001e0807a05003914805a080ac450014d8800a080016703db548042053280009008119890002a0801a02cffc00822be348000c08000470a3a70800c4df1a8007e029f940056080008b026090804603990c0012080024b19ede080960801bd90019ec80380a943c022c04c4ac03141000013835f9c80ca080015b161850803c080cc0d000318801e080037101431c800e080473900f620806007d7e0005a038b34004601afa000c20801c27001a5c804c080009708004c7023ea500140814099001f4c80c415f39c00780800d03003264800c0ca82401021969c8017a43ef0c003eb12f3800f008885070000c8807c7590000044aa46880006,
  0x80007f023a4880023a1efc00900800a49a462ac8042080d0210079908078081f1090000a0803a0807b3b000aec802408023c5004bfc81f4080051501c10c820211fd1800680801c55017348802408000ef0333a08022081a21900144c808408001eb05ab3480684e34040052080008b05b0e080624452ec00641bd86c0002180010002208f7241000024800608026cb0012c0804808000530800061042a51006e143c24008e08215210005b88026080015b0a679c824c8c7d3c020a084d5e700004084a40bf1f800340801feb00129080300f6090003603ab54003c080467900080480080804b430128bc802e081cfb5000a20803808011a500727080240800a810016588078442d48000a08003f50800407004c2d000c0e297400120df818004408006d9860fe0805212249c00720800df3068c2880084f1858009c0809e47000250808206461400240806b1101a2a48026023d0800dc080011900ef4081b6,
  0x8011d7001a80806a0802d1d00077480c20802615001778819c080014b08002230ea691002c03ac18000c02468000181da430007203d06400044b975c000208000b3080064701ac61003c080f9b9000178803c03dd30005e0801d7500a5e4805408029230243b48026051f40002a544a8c0118080179b000c0c853cdaa6dc002e1243f8005a1530cc00020800833348af0800a06e154006608004d505bf50800210f6dc004608002d70090c08012c9adac003e0aeb60004c0803ba7046b188266020eac008a251cf800120804831034454802a020290006408004e1199cc8807e0802fe70081cc805a87fa98008c080aed1001be080400334e000300801fb501e3c0803209796770000148004922a7c00264ed9a8005a06df6c001e5a97a801500823f3f0003b882868c6a3c009e08009a301fc9080a00398d0005a080003d080033b03ccfd0042,
  0x800355004c8880480973963000028801c219ed0001e08001fd039b94804a080100f0112a080300800dd3013100802a12a234001225f148004e080098f145f54808e09beb000200a20127000010804e02006c00d6024e580032d580440198081da4d001a248384793dcc017a0800337007058828e08000470f173c801003cb7c00265619d000361ccfcc00160ede280018080038b020ef8804808000e50219a8800c01a940000c0805d6500ca68802c0805bb1004130803c0c158800400802987003ac880a2080013d08002810561b5009008018c7000b6480320800805182dd08016080136d007f44804e08629dd0001c8800e080170f00278c8028167b2c00240800a3d01ebac801e01a35801da05ebe402ae08028f7054a28816c08a7dc7000030806687621c001a08071150002308018a8eec0001041e560009004e780004208010e7013f748002080b449001688803c,
  0x6b265000123ac59c003608000a3025680803e18c214002445ce3c00040acd93700000c805457819c00de085e3000f246309401a40bdf12f000004800c01ffdc000a08003a1010f0880420800a6f7bf534802a08060bb0008a0845801cfd000c4080051b0a43588018080246b002f28800e080a60d003a7c80280800a9906768c8006080043f0435c0806c08096ef001128802408008ad02c1608020084764b0000a0803a08043bd02fa0c801a478778002e0804945000ec480800383b400a61362900122b589bc004c080006d0800419038c3500f8080074b033cc48006080094d00221880421699640036080709100045880d65a94bc05780802c5904b3f4808e0806839008430800e351724000608001fd00e99880040808f1d0002a080b403d9680126080244105a7d4802a03c8e8000208023ef002434800a0802acd045b40806c058188005008014cb002ff8807c08004fd02c0d0802c,
  0x80164f000db8800608014450018948054a49ccc010808014b100122c808801c014008c080042508a9ec805235e3c8002c8e6ff000d608211c100138c800e080062f04e05880583bad0801104c377804e4080ae670012f0800602b58400140806157001b94801e056900004008052ff000d808006299dfc001408026ef00067c8078091341d00001480160bd4500008036560000c3147080210084f5801d4080f0430002c080040532980002080013708002b3049575003a08004270c924080127c787400020801bd70aca18801c0801159037e60808a0806539004a34800c08f8a3500003c80c00812323001bb481ac0abf2c014285a71800c808023c90021c8802a089420100004480420800e59004b5081540f4e4800c8080016f011fa8810c17712000961819a401580806c7d00098c818c08254f50002b480103dc0a4003c08024bb074244802608012cd3bfd98801c,
  0x80025f1c9bc0806208002391f74f4807208d0c8010c0801a4d00a500849408ba625000038804c08001cf023040801a080511700040480b20800b5d005dd8802608007370035848022080598900454880f6259a7c005c0800edb041a04806a030060013a022fdc00e80fd824002403cfb400120800517003ab0801e04ab2c002408fc7030000248006080d44b006720802c03d35800067f2ca4003c4c3664001820e9540042080258d001db0802805f280006e08024cb00571c80786a8efc00ac4853f400b608a35000d81fb440003a0800199080063d0104ad001816bdec012c32a90c03c208a64000fa08005a7009dd4801a080961f0002088040023c28001a274afc00761615c801a40807415015b10802a6616ec002001abfc001c08013af0628a4804a0800b990508f08054080684d004a18801608474fd00030c803caf33a40026,
  0x8000970983c8808203942c000eb07118008808002bd09d4b880fc08267670002a0804404b2f80046131a3c00301580ac001e3593d000360803c89026a6c805604208800460800ffd03765c802008c7bc0004080015105d744800608f0e800180414a8004208186e5000294803008001c10e9334801a1c9e50005830b040000c0818707001cf880360816b83001dac8024085923f00018c809201e730004e1bb7ac008e04d7d800e008e8e8300006880040800175017970807e3f7ddc00f0037efc013e0801343118ea8821008321fb000078803c0805f330041a0829c530d980004020fa000480800107068df0802c01de58000c08000610d3220800402ae280054063bd00020083a5310000508012122b6400060805da300608081960fc51c007a08002c501a6e08046083efbd0000e4801a0c47e0000c0801b230213688064,
  0x8154fd00055880540800a75001f5080724f39ec001a080632f009f98800c0800611066b20803a0a12c6f00000c8048d51ca4000875e9a4004608010a5319140803c02ec6800320801505000fec8214329b8c003e19dec00006080ec7b00027480421d19d0004e03df0c006c1e9c0400160814791000270802a08008231b288c80da080bb91003a188010081479d00049887288d8c680016b7f7a40006027960001a0801951005444803001e19c001007521c000c080064700b7fc80121b3cf000980229c0003a27eea40018080300100b364800c56ed1c001208007c90062a0800c08009a900d2188012091464001249a700001208018371ceb7c800c05cb5c001e08100730016f8802c080452b0023b0800a07e5dc002c0793540066ccd50800f01f8e4800ea1d4374031c0800a576a2f8481c4028eac013e,
  0x1b558007208001cd080026b05c21500361b829800660bbf4400b6080016f18aed0819212b1ac0046081364300066083500deec0003a6276cc008c034274001608000bf0a762881a00818b57000d88800a0801e4f0007d4805a080085d2f7c00807e080258d0032f480141150ac006008000c1027bb481b0080010d23104c810001b5340002810bc80022885984004e08142e1002e08805c0690e00028080065509b0d080600800067080008b686731000220843c001c38cb74001208023e3007410800e7ab36c0082080319f04e3f080206150500054020f18004c495e10007808003a90284a0801208125ad000ad480120b3e98008c5515400040080082900fcc080aa0805d31000b0c820808fdfc023082596400fa0801693000b2880140901a7f00002080ee080022d16ad6c811008008a52280f482ec1bad7c00147fb704000a0809f95000ed0800c,
  0x80550d016510804008036f7016ef080441e8098000a08000bf03fad4802a1060200030080004f32fa0080260804ad503e0fc80780d0d7400ba08021b501bb30807c8d7578013a08014e705311c8006083c1390001e880541fca3001503df9d000240801a7d0066c8801e08032cf02ef9480960800ad9078760802e08a2b4500003c803e080240b004c7881ba08702a300017480b40dffbc00bc04e2d4001c494454003c074964002a08121cd00015080060830c770000cc801a081a459001070806408093b30096d8800e01d3fc00900800f95092834805808009fd005a3c812c08003b316dd84806806e27c00f414b0d401c8085795b000234819a08039fb0029d8806a080485b00288c814a06e280005c080138702e7388060080018d58ae7880ba01fc7c002e17bc6800180827eef0000a881460804c1b002e04809608071ad000230804808002e30800623009dc1004854661000460800dc90026048006,
  0x200ca0001e080005318498c800e08001010800239013509000652fa240072082d92f000368800c03230000040cbe38002c080cd3d0022a0807e080d433000394800c035e6c0012080f2bd0026388034080002b0800059213901000c01a8c800560800fa10046c4802863437400fe08008dd00af70810e2386f40396080015b0ead58802808004a911bf9880aa08001e7398a8c80525977e00006080457701833c80860801ac902afc8802e0816b4900063c800c08002237ece94812c08025e10048e48050080028d008a5c801e8fff20007c080079f05f3288018080007f0a4a7880380800b6f09a70880060801327000bcc811203bce8006208007c90a36f48148080007f77694c8126201888005008018d1040e88801c0808f2d00c1e08020437aa0000a29d624011c59143c00600800e3527265c803a0802cff00216080b60198c400400811d6700018c832c28657c0040b7c1d4008051d4140006,
  0x1a61b801020a05def000014801c082b9f9000354801e08006c58279d08036089f68300002480080800e1d04fa9c8052073c500006080100f17274c8042273780001a09ee467000014802290c2280006093045f00003c806208003f10118888010080351d00b3b880060800089080013901caad001208367030000a880681cdcc80088807a68001e20ddec005c080094301acfc8082081ffc30004b080da06f5b4028c0811471004f74830208002c50053c0800a08002f900bcac802a080170f04d3b8808a08027170006cc8048080801d001d34801e1468c8010e08056f300849c803e08180a9000260801008001b7080035f00b7c1001216287c003652b03000021f7524003002258c001221a0e800180aa828000a08000ef78d44c8062080af7f0009e0821008001f33bfb0080640802ec10505c88018066a9800e60800f670232cc806a055ed800d2080015b6afe3c836e08042f100063881d808000e5080057701e529006c,
  0xb61880004080014b11568080148d23480010080a6c90077e8803c1473c000081cd570001e08049ab002bb4804e080ef63003d18807003e2f80006080010700dd34801419b53c00400d9b3c00e60800e090051e881de0800a7b5dbfc481ca0803b9b00ed28801e6b4d1c002a19bd8800520a6b3c00da082a41f000140826a082aca30003c480f602d0800166080102b01ef2480c801a83400160802395006438802408002b300ed3080140801979002b4880120b9bdc000c9a667c000404493400360802f830171a8801eb71554000c088712100003c801852e6b4001a080a5a3000820803a08054550005048006080150b047ee080b40bf4d800aa6c725c007208006cd04c100800c196108071a08044a50510ac800a0801d41001560800e082308f00010c805a091413d00001080160523d40024492a8c003e148460001e08028ed01e31c81fe,
  0x83203900016c802e03f5a000088b91f0001c5b71d8000e0809ef50073348010080075527996c803e18a460002e026d0c00ba1821f0002c258cc8006408006ad011af0800c08005e701bbe8801e08016db035f34800c8bf5fc000c0b77bc0056c6bec00064080efc5001ab88050156f580004081a85d0002108042080023b00c68480c60806d73000840801a1e9c64085208005510bb2688054032e40000c02a508000a31e9e400020844f0002808070870036c08006993d44000e40a45800160800ae700243c8030080020b00c444800c0801e95003a1480420cd5f0002a0801edd126f3c801202bae80002089d691000044803a080157d10ab80805aab2124000806d1e4003608009eb015550804202746c0048087ba4013802738c026e0800bb709c75080542fe99804bc081761d0000f080782ef4a0002c,
  0x8073bd00029c808808010c901ddfc8006081c5a3001b18801e0800e4b11db94801807df1c000e08062170028608010046980005a13dd2400780829dfd000174805c05ec540190080050999df2c84b805289400040801e4d0c837c800c0868807000024803c080275301394480560802f7d0129d080540aa8c330000088028411bb800860800133080015d0d349d019c01f5cc01921f0ad00150067170000208030b9000dac807008008c3010c14801a0d77c80022054a5c00060817825000cd88038080050319f9288010080a331003a98800208030910064f4809c12e434002e0800eb7009cc08018080538f0196b0802c434498007e01f04c002a3e05a800b80ae5280050067df8018c08004a9069140801801e97000d20801bef0041cc818a533178000215bd14000c1d41540006067c7000820801369136f5c8138080021d19c9a481d008044f9003b848270,
  0x8000613b3898801e082c93b00032480800801d71059e0c800c08001bb080022306c0bd0274080a8fd0007bc80da080dc610007d881b4080374500423080ba080609d000fb4801208012310104e88020080153d006dd8804e2c097400480801aab003e6c80401ba7f4001a021868000c03388000165b862400180804705000ad48036080100f0012d8803c6e904000207cbb00002e080050b8bcfa4801442276400180804faf000644803a0800923557568812808020e706f5c8807208031a9000a7c86600825d39000274801208124870002c0803c0c4c88000ac65ae40078080177b000bc4801208021af057c608020080092b003320800c144c280036080069d02b8d480040800d3d00c504801e23b038000c080009702f7008042080001f08003770d52dd001208028ed0662e880240801d1b186570801e5c9d5400ea08005110e3a0080ba0800cb50080f480f045131400560800259080026901ae01003408002230105d88002080114700271c80a8,
  0x80049302c900800c080d567004948806c01f6700006080348b005a4c803c7ea984004c08002cf0140dc80620bdeb0002816806000180e69d0018c46c60801040286d001bc0800c730045c8814885e5580318080049d00d2a88048080315d007f68806208619ed000034804e16e83800181e3e1800400800dc7061fc8807a0801acf09318480227678800012081ae990002c4803208001190113d8800608092cb00048480880807a6900d4c4802c080253101312480b80802bcd003bf48006080060d0a7da88056c1dad4005a0803c530235d886b20855eaf00006c800609ef28000608001bb0a59248014080714008a0c4070002e083765b0003cc804e080163d0050e8801e08011e7377f7c80c808055630003c4801c08004a900b004806806eb9c0030080a37b0002548276080a0210003c8800a03f99c000808041bd03794c80281065e400500801a2302f9cc8018080c86b0002cc8076,
  0x802e85000678800c40a9a0000e0800ef9007dcc8118080305b0044c48188084113500053c811808c2fcb00003c82245637ec00de0807dbd0007308022082acad0001d4807e080160901d5b0804e0801ea1025a64800e4bb8e80070044b080032453c0400c4080489700065480547e87e40032bf56000078080161900103080360808c8f00098c801008000537c4604803c5fe49400ae0818c97000630810e080185509d8fc809c8c02d40024080015b00acbc812e0239f8001c08000c7371b8080502e05e0001c080023b08ca48804a04f8d4006a4656c00324080144d00f49882d0d66ba80008256ef800300801537001af880180b47d8002a09b1bc0058d3083c000208003550045708006080013704aefc801602713800440806193007670805808000a701ddc0809c0805683001c0881da02b89c0014737d740036700dc0002408014210026d8803c,
  0x80051703393c803c08003f503e184808a1bdd4000200806929000500801808011d703c79080c60801613000cec834e080037715f878814422f520006a28a5bc002a08037ab000708803ed04794000608004a9005210801608036ad0357b4801e08045f502d528803008001b708001df009d69000601ed14004e38490000120800065d4f1fc809008033eb000ad4804408018070025b4805a08002870d748080f008017e9018fa080580d9170020c24ac58002e0803cdd0030fc80360846f3f00027080320c87789000004801c0f00e400da2bbec0036008017b3287c00807c08008bf01bee8802a021534011c08232bd000544811e0800bc30021c080620832ec10000ec802e0800ffd01e06080147985480018068b88002e089834d000024801a084e6800220800d2b00152480620805d0b0022f080244df58800063e7d34000a080094da6b4f8801808074e70013f880320486940010030b94004e,
  0x801d530b11c0804008005d50180c080500800d1330b1e081aa551b940046080001f08000b51a96410008080d45f000890817278186c03a208011a5001218801e8d2c1c002a2fc9e8003609f15c00060bc700000e080055199d5d4800604328800364c482400360811b6300040080540801e1713d9d88526080009512d284806e083832d000370804805c420001203dc84002a039838001008025e1026c5880b001f918000a19566c00560862d650000c8801606e5ec002a080013701e5b880303158b8008408009d9001b008062080163901544c8118081e9670003cc803e03c9d00006098c9c004e0682d80154080066504fbc0806608001072c496c801408007cf0269e4801e08167ef0018b0804008002f9045b708026b3c5c40120027164016c080b281001c748006082bd5d0001e0804aa07eb400d8149eac009a0812271001a8880ec080046900f2308082,
  0x5df5a802e83acc8800062889ec00b8080f941000204804208000c7024c1880602554f8000e080061132c71c8010150ce4002c080fa5b000374800a0800089b85300803c080028172ec88801479d320004c0802abb006288803c02fb5000322743ac001008832c100003c80666f0000002a1d691c0032039bc8004202105c0016031518008c0801d09025b8081c008049df005a00807a29c0e4000a08000a308000d302a019001e8427b4008035931400344d02a4009c0805a1701aab48090035fc401400818fdf000bec83ae5f99600144032b880006080139300fc04801008000c75089bc80ae080434f00cc9080141c0d9800940844965000240800cb925480024080028708002c5006361001e0277a400260814c750000f880480834c990001b8803a0234b4000c0807b5f00a35c81e870956400c440695c003c08018d10838448056,
  0x800aab0cd5cc8114081d80100122480060800233080064d00a2f1002c02cf7800040361b000980eb6c00024080027700b158803a4a7e7c000e5303a8002808000e9013398807a0800eb1001a1480b2064740028234babc00fe025cc0008e08002ddc07e84804e1c37280002023834003a602df0007a04b9ec002a02c93800a6544eb4014407ba2c00740800191072a6483ba082562d000f98800ab0b6ec000c39ad1c0008084acbf00004480300d459400120803b81000db88004026910003e02f36c00a004557c004477ae9c00600857aff0000c48028080649f00168c800c0804a4100300c803ca0f79400200817ec30010dc802a080993d000628804e08024cd00237480de01e20003100800a6f015de0805a0290dc000c08000251031dc80021ce730001c48d938000c08000bf032340805a08037a9000f0c82ea,
  0x809de700e5bc808436be5c0050423bcc009c03f21400764468680024080006708c5b080060842bab00003c80500800b5d03e7c481ec05f16403160803bc3057b4081c280d7a4001a0808f5900054880660d898c002808c371900003c80ae08128390008d08036083f4cd0003b4800c080cd3f0004ec800e03a370002e082afb500030c80020803b9f0003d08028081adf50000c08120124f80018808055d9001cf080940245b8003231b1f400360801a1700bc38801e0851637000134805a080141b005db8803c08052ab035510807808104450001a08102081b1ff001c048066080037108004450090d100040800bb97293a88038019c88001c086527b00012080f808006ad01cd90847e025e54002a4f82a000020803d2100649c80067b1ab0003409bd67b000018801aaaaa1c002808824a7000024806008000c101c13480540805dfd000ad4803c1665cc001a09cca93000010806008009c705fd708106,
  0x80028704214c802e0623b800c2080042d00ae1c809c080698900e63c803c080f8c90003ac803408003d1494b2c801408007cd00511c80060803d1900a808800c051310005a47e6f402c467a0ec027a100000708000438e0e01006e0803871010aec819c083850700015c805608001af0754408018d39f10001c10d3880062474f8c000a2850000078080028d00ef108014080572300039880160805d19000b4c802a37cd58001a54248c009a080154900270080ae5a5784000ed2f41801c0080653f001518802a0817ff900243c802408075e5016e6c800e080464301ed30801c080010d0146b8807a08009f51e57ec806c082a839000064810209ab6802805efde801fa03de2c003608160a9000bc880167bb93400300a19e3500000c803c0887c0500009c810a07de90001c0a159800080803680096080817d0002e480340810033004a04804407231c000a08001eb080025f0117d9002a,
  0xa0804c013e9141880052080e419002a9c800e0260f8007e0801af30016b4819e080535d002900800401c128000608001d395bee4801a08005771d0878801008007bb0208c88012615f3c000cb556e4000c0800c1101ca94809c079764001808012b90433ec803e029ce0001803abd000280800a1f3404a080b4080df1300661880aa0801bd100be34802e822a380018080e76b001ae880e608028bd002e2480540820e190000f484ae909138007205ca84006208004813d9b20805858b15000260897d2f00002c804208008710300a0800608001fd0197bc800a08004c11e8e8080aa0813b1d003d54801208055b70033288028026bf803ba08017a502a5c4801208017e12a4fe0803049a940007a025544000403588c001a0806449009b50801233af9400be08001a501c950803e3ed71c000ca588c4000c0336640022080911300180080ceb06a340078,
  0xb0b50000540800191038a7880600801c8d00145880444a8c9000160570cc00062bb948004e0252b4007e0801a210018c080141a879800400803e1d0004f880540945b6700003080968435f4001e35a828001e08002dd00543c80265b3600001c0800be90136f88074080098511ef6080044073e8005a060a8c004208017c900b2e082c008009d9005b60804632dce4007888b36c01920800a63cefb80806208006b92b4c5480c0219e5400720803a6d00a76882202aa488006001cab80068080c83f004b6880242500c0005408098410002d880188bc8980016947bec0018080d4a500063c800e084820500007080341dbb7800720634bc003810b5b400944118f4004e0800b2d00627080b6c94ad404da0958dbb000010800408007e101b9a880185b9b480014094dd57000010801c01bfa8001808009e3615858828a,
  0xa76958004a088ca9700002c800a08021d7002af080300800a7f004890801e320484005a6266400012080a0b500990c80080837bcd00028c80220809f2f0003a8801a080009508000b354fc1d008808006b90030cc80300807901012a7480c6097d88003620955c000817416c0006080eea30007f08016072c54002c1cf004008a080091d1e4ac8802a0cb6e11000004804e08021e5000da883000801fb500147880ee06d824002c67b2b4001070ae5c0024080006702e5e480181b4d34000639e2500012054f84009e08007e1002030805801f02000061768a4000807fe14006c72c4b4058e0802bf9018770802887bac0000c10d838000e08003fd029b84800612ce000028080562f0065d08042084fe4003c080005308003df0f1a7d006808311470002a4801003771c0014ae1eec002808006490f191480540f6e7c00440800a8b11695c808e,
  0x80ece9001f5080600c0090002008328b50000508016068424003808602cb00010c80162c66b80030448098002408070190037e08006080a4d500e1b480020800be9036ef0801e085599d00005c807808297d100095c811408008ad176d0480c008ea89b0000648004080260b0a24448044080108700e974800a08161830005e88006483144007456323c00220800d8503de60804a080101f0b2f6480c40800283a630bc8074cc961404b608040eb014230826a2b35340010080d04b000174801e036fc0004e0385bc0012080006b06cc008044090338d000038800a080664d00932480200805fc50002bc800a4baf50002a08044fb00228c803c1e156c002a037dd00018b844c0006608000c108002e301f11d01940840a2300019480b808416b700005480aa0d7998002e038dcc0038080092502704c801271ee08001009e9e80032361c7c034805131403a80800167011fe480be,
  0x8543b3000040811e09c81c004408000431ac9b4806003a3340174080f4750037dc807008f3e750000248060080015d03ee14805420d93c00800802a250209cc80ee08009230036f080320801327111a9c802a7cf2b8006408000c708002ab0883b1000c08457870000a880a8075828001e080f2b900099c80026ece58001e0807b19000c6480240ec9cc00820804a8700030082121af0ec041408009ad01c43c80580804b070004ec803008025f7009ffc80cc08011c317582480020ebd68002e0ce43c00905dbc4c003008006472c550c80503a1b94001c08000e908000ef07d85d00440800125011fd4801008013ff08b7dc8036081f909000240802c1556c8002a0801433041ccc80f00c62e40028080955f00051c80720e1180001486d18800160800f250ac92c8044080386f001e048022064020001e080006b086ff48026099908005827727800fc08007eb0c03f086180800139080041901c2010138,
  0x2bbb10003208000fb017114800608099cd00b2608520080020926b5608048046d10002408017cb0017b880205b5ba80030248d98007e081e8ff000224803c04181c00580800dfd00212481500455640050080dccf000a24805404817c001e6751a0001008003c70063c0802008002dd00cd00806c08004250e8bc8800a05b0740042080009d080051102db71022e16905c002a0623a0005404ce18002a080676f0219e480080210bc0072080337f003a3082bc03f0a8004808019b50d9e48803c0801d5302c43080e0080505300c3d0805a1ebb340040080507100033c830e0800151089d208040080452b033f6080b008005c905f680806c096a1800a6080413b01a844800608005ab0d521080080800ce3018d408048080358f001070800415b2f8002008046cf001838800a080064110f20c801408001fd00e36c819c080328d0130a4801408013670bef9480480801a4d134344813608009070057f08248,
  0x95ca00018424a70002a06bcc4000201c648007637026c00324d5be801ec080089f010c308010080f51700147080f628d33400c6298518016a201d1c005e080100f000f4880f6080020b028a0481680478a402e839096c005c0ab5cc000a56a810007a73e70c004608120d30001b0803208407c500031480300803aa5000e7480161182c0002a6ec52c00d20503b800240803dc90241808020861c40005208017632ac8dc8038094e6e700001480720803d3f001b88801801fbb8005a0c160c031808000e5012a0c810614b5a8000801cd18018a0265bc01344a78b400a20319d8003650fc0c00705fbb6c00d20802089054df882665a68cc00582cb20c001208005c9008778802a1628ac00060800d4f005b08803803de38001c081a44f000240802408022910113e88054,
  0x5d620005a01a40400240a110400fa03333000d4c9d53800ee0800b110944dc801a0825ca300008880600801f67001838801e0804bdd0191a4801831b92c00464406400080698240000c243f98001e0801091001ae480fa4c9d58009e1bd01c02740808c9900198c804ab581c00004080156b0213a88114201ab00030080074b96711080206e3ef000dc32bc080032262ccc01bc080055d050c5c80460800e3500291080180822ac30004e080200e2ee000720801a690013fc801603561001ce0874a970000cc806e3d7a080024318cd00022080fd19000bdc80560807f630005e08046080035900f4448002023230001c1505e8007e08cd8910000548056250030018606474400a0084a0b30000b48200089ab3100001c80d80801bc5003734800687909800104b9588000e08118c70045ac802e08016550d42b08018,
  0x80010f0a9284802c08001390255f4801c080c6eb002904800c08029f3000c8480240822da500033c8032142888004c08000b30336608044147bf8005208007cfa9e054803208011d100b890803cb69f08000a080ed9500138c8054081c4a7000abc803c19d7fc0020082e52500062c816c0800bfb00393c822e080026900beb080440803bb9001fb880220820357000084809613ad7800180800b15831228805a194dcc016e08006fb002b3880240801105046f50844a080385f003fe48014537de4005a0802b5500218080460bfab400143d544c003c08002a12bd7f4801e0800b9b00ca18802407feb0003002f93000640800517004de88024052e6000560800f29004dfc804c0800c9504860c801408015650066bc80580800067028a1c801e08001bb2e2b2880d871cad800503d07f8001c0800815021d8080440804b590005c8802a3c14540076081e5b30008e8809008022210022c88062106a14005a,
  0xcf26d4001e086f98900003880288f1af800320809cd900084480041c7a54008408025b10ae3e48008778d4400be0cb6e800500803b45000508802826920800f008000e50963d8800e049234003028544c00b4080062308beac8034131c0400060446700020276d70002a27785c013c0d232401d63ff8a800481bae6800b4081be15000280832e08301090000548114021f84011c080629501c16c803c03a97c003a08000df0800161034a8900080801a3f08351880281335a800320801b5900489480be08005ad0c5e6880260c954330000048034069e4c001808003370065dc802c0ff03400220800623006198803008059d10005288066080358f0013a4801a2051f800b4080038b08006c5008fb1014a6cd46c023a090f980040024df800441606c000525ddf7400e608017b900917082e2029fcc004e634c900172,
  0xcd2d400c47d835c00d4080346900141480a8080083f00bf5c80e81db80c01888415c4012c08009fd3fc754801c08005a7010734800c04f374007e080125f1f1b50801882464000740e25c80010082820500013880e0036728030605f90c000c085f851000134802802e41c0006052ff800025ff9fc000a080606b00dda080960800419034bb4801e6bac78004808046430426d8804a080042501d5cc81062e56a8009601c2b40078080085d985b8480320800089129b4880fa08009ad087474808c08006d3050adc80703f4e3c005a08035710468788006081f83b00009c802c19176400120802ba9024fe080360800a7b031e8c804c13950c03840835d3500030c82be050f88000c081813d0028808012485eec007e752be0000231da1c00cc08018f5052bdc801c080065500474c800808006416f39348036080267b006710807c024768001a,
  0x800c8937511c801e08015b50f43d880282de0e8003e02710c011208001a508003e50105d9009c063cc000500806a9300cfa0803a46755c00840801d89015534804408026c900640c80480804f8100199c802408002330231a480360f90280072081f6270013cc801e0690b8001e08007450674ec800633ccd0002e299604004a1f0e80001008007d316b2a08090080eedf0018c08012150f6c009208797fb0000b880660335a4004e0800265007910828206d04c01e40803fad003144819e050958000c080871f004470805c3e7098005808001f71e70f8809808020a10183b88066a11c2c00c608001b7013180800a06a0140006085011f000060805c200a08014801e6a8008408000c1013dd08098068260000a139f8c003e08004a30800827003d1100820fdfbc0038042a54002a98e0d800520598ec00440800b9b025cb4808a04bc58002a,
  0x806ceb000e88803e085fe6900007c80f6080612d01dcb0813c0800049056da8801a080860f00035c80be080009709f85880c076ae6800200800c83002de8807807958800542dd730004c4c3188005a453a8c0054a4c94c019e08026ad002b808102080006b03807c805008005cf1148ec80dc02108400080800eb70025b4802a1b6ac000160809cbb006ffc804e08011a52a532881c2080009d0484a48026d44d48004608019a31a32d4806808714c000a08000c5012078820608271f300049c804601bc6000f00800061080006d05a3c1004809f090004e080f6df00012c804a37af80003c7f376800300802911001198802eccf2dc0014086a2010000ec806005683c008a0800355057730800a080098f0101c48002074558006408004cd1e8c108498080b0bf000b4081200800c77360000800e08039bf000e44806608000c5030e78805401a0f00042062ca4000a08023a700d1b880da,
  0x7e3a000220819f3300051c822e080003508000533366c1002a051bac000601b1e0002ac9aa040086085195b000200804e0b927070000048006081cc4900047880be0808fef0003e4800c07f38c026408020ff00e67c80020843d81000188809c109b4000b2080151705e134803e1996a0006c080061f035fd881c20ccf940352022c20002a08560cb000294804404dfcc001001eef400300801e4f167f0480b418c9fc00440931340046080cff700034880ae07bdec002608000f1012820806619741400060e3a0800045b0c80000e39238c0060080146f005a7480280803b2301b2ac805a08001b1466560805017bc00006408025f700484880126bfebc023c05cca4033ca36dd401b004084c000a287250000e1d69b40022080bde300a710803c080cf19000138806608004a30112a4803608027c50657608002080017500ab2c8082,
  0x3b2124028c080035b080042500585d006e0800b510158b080720556fc000a0800277380c58801e0b822400560824d2b00037080460800611096c6c80bc080040f7d3c9c80a6d519e000ce09558eb00001483960800d8103302880ae1e35740156aded9000222b40c4000e4aedf0000614babc004001c3ec000c01a1cc00383887a40016080175d1d83b080e40331080048a063f8029006ea5800222e67f4000c0818ead00096c80420800257057288813e7a83a400a2080139f0c12788026080abd300021480282358e402160a3fb0007a6fb1a4022608005c90353d0808c0432b8002208802930000cc80140dba34005a0b10ee90000088036d030fc001e0800071020390800c024ea802e287f9a401ba0803749000de0803631f194000c0800c6d0257c4802c0801279034034800a087990000e08c63c005a,
  0x591e100084080020b00a638806207d9ec005a13b5f0001e38188c002a07fe20009c08024d9012248800c08000950800133027fb100120477a400606c7c64001c0887cdd000054806e02214802ee169ed400ee08077050009608008137e900082038eec002a7c13e800360800ad9006084804a0826d110000f88042080041902428c8010545d6c00480800bdd0624fc806e080937300086883a208001b106f4e4803c01be24000608002ef09abe0800a0a3dbcf00000c80b004d6cc02220b5fb8003008014b103e4e8801e4fbb2400100801a03008d3c802424ad4c001829a4a4004e854658000c080259301f380803608012bf164094802a077c4000840801cb70f163880a8080040f00e53880de08003b30065c4803e02cc500090093310007c0800fa108d648801202d12c000e08a24800b4080490d02767080101711500026,
  0x817789000b9c80281703c400ae2df2880030842178008c08007270106d083600aa3b0005a2550a4000a495558004208002e3cec214807208001d3034e60800608597af0000b480da080c911000220800c082c2250000c88016080166f004a1c8050080132d01c7fc801212e7880028085a4e5000078801e048abc001e029a9000840800859048e8880149a382000640803581004c38806c080015d02b9808044080048b03c63880180805a0d002138806a08002a102d06c802a5267a00078056a90000821f2600004022b1800500ae57b500000880a8080363500791880d008037c900d21882b8080201b013668812608000e308a5dc83a804053c003002f40c006e0803c0006a04a7e4018c187254002c9bd16c00042f172c0026080187f015e7880187337f800060802f2900904c802808352c00500801f970924dc80300800e270023448016,
  0x26d24001e1892400008047b70004808005bf42eda080101b1200002008020511285c0808401daf80114ccc9500316080554f03285c803008028d9018b04800608013eb001f088068080803f0172d880400802ccf0b2998803e343d8c004023433c000e086ad0f0000d080120841b210002bc800c40c9e4001608000d328fea8801808ce215000018802c3835a0008e080006508000c518ee8d0042080021d145500800e0806cc700cdfc801e081097f0014a8806c042410016008012230068d081b6298f8c01f208003fd7ea2c0806e08008ef1e1d2480b80801625010ac4824e035c08001208070a5001f6c802a1210a00012080513500db2c8012481d68005408031c30101b080b40c7ac8002e83e014002007a674004c09561c000c1cd8ec001865c79c00540463740032080035f6c2180808408003b9135e9882340801c5519879080ee148fec01a0,
  0xb00b8800540800f474c2e00802e577fa4027272b6c000300802795002de0848408215530001f8804a85fb2c006c080aed1004114801e080038f009970804608548c500003c80020800c9d3b822080160802d1f006f84808a0827a0003c08011a102d678803c0862df7000030803e2a545c002e080003d834348802c0c2bc0001e0790c4001c01b14400800318940004080399b02eb84801808004a903ecdc80ea08009591a3dc0829008025cf058a6080a60a6f2cf00000c8006047dd8001808002a100da88801e081d1c5001b84804208000fb8a022883c0080004746f0c880300cd008002008a1ff30000c8801e08008050034e4801e035fc00022080708d01baec8086080194500137080040392e80008c5aaa8001e0800ed5001fcc808a08019ab007d488010080019100ac3880088a1a98002e019cec000c3fd194008c080446f00058c800c080181d011a4c8156080006b08000a30739590406,
  0x800257080059300ae610518080566b004f30803a080551b000a5c80440800241194fec803067af8c005aaf1e6000640b0688000e55c40c00285e7c4c001e0800d0f06771080482c0b2000ea080074b0024e4805a0ba678007a2534ec009008054c500de4c8006097f9d70000288040084618002c0804a45000c2080285ba2b00018080011b08003b3025e61002a0800b2301173c801e080022d0076b0801e0800869005d9c80320804d29000a308112080045522001481100825c4b0010cc808a080360703122884e43f615001d008022ed00667080300e54b0012092c39000160801c450008f480a82cc9dc00361699080018080a099000198800e3d745c0052080040f01b4f8800e0800ad9174e248022080033b08003e500ec29005002fbd8002e099c2a700000c801e6b1ba0002a13fd94003e0930e1f000010801e0813a690003a480a60804f670006a8800e080026900b43480340801aff013f44800e,
  0x3fd38004e08008710057cc803e08001df08004b101e6a1001c0c04380012080ecf300030c802a080588d0128108044085aeed0000c880180800a61001d1880180800313037268802a6e6fa4025008007eb0164ac800c761a3c0014111b3c00280800c910088bc806e0801e6d00f928812c080420501bfb080fa0823c6b00006c800608005092e63508216042354000808010f1004b1c80240802ba9002dd4802e081b66d000090808a4fb8f4000205dcf800940c87f000a84ff1a0011008404290001008132080453101c93482dc08002d7c9610c805e9e15b80018080013d01189880788b91e800060823e550001bc803232627800281cdd18002608092f300476c802e083a351000420801a6753ac0042088662f000028807c0885d9300003080800d8a70007e01979c001e35d6c800660800133106db4818422d6c4003c04fee400020836f800e8020718015c,
  0x8016eb03dd7c847cbe28a401fc0b96040084080ae6700a0bc80144534fc009408001010322bc81087df37c00120cfb4000420800c5f0035c48002080312102a238802a0800241080035b01b8fd009c23c37400040808fb9001d648002080254f0035e0802e080005308000830382d500bc08001eb026be4806608006f108b60080e8129b1000201e821000224472f4009c453144026a090de004d61a7124003471e4c4001e043b300008027c40003c08af93f0000c8803601c8dc001c108fb4007e0809da9003528806608025cf000fb48002142798000614752c001619b720013e094b8eb00002480662a64f8000c0800f29001bc0805604537c00ba8690e0001208026530021948006080015d00bff0800608002570715cc8028066a8c000e2baaf801e40802c0f01827081160808d5f01066c82e2082f87b000440829e02e47c0006,
  0x1d85c015e0536c0023e76aab4000608013af000f48805a41f75400060803f7d000f788026081de6700019c803418a95c00263bd21800d81812980018080ad5f006a88800c080cdd3000a00805408001f7077288809a080632f0005048048080035b0060cc802689a0b800ac08001cd06b0d0802004585000a808017270308e0802808002338dba3080022bbd9c001c0801a2d009e34800c080014b080038b01da3d00da77a1280120049c58062e11a33c00360ad10000b40455b8009002d018002c0894b8b0000208006d79ce400a2035e30004064155000361ef9fc0084553d04000e08004270074c080b4081b3ef0001a880180fdc18001608013eb0da91c802a344b380030081d96500007880029b17040030080025f00cb0c80400802e93013a048042080095f5b7160806627249c002008bd743000034810c081e0a900026480c0,
  0x11ba7800280571c8000804b398001201c4b4003408001af276d5c8012080047f523bd880980809ac300101880161017fc0060155d540024100d7c007208004a9016b9080180262800048081930005476507800b408000a7170220801829c8b000ba0897840020590d94002a1e7fd800a0080184301bca8804e15a4640260030e2c004c0803f670037a480bc5c734c01a20801d8702122880c008002c50e3fe88048080020b07e348819a0806c5f005d9481aa9f236000b20801343029364803c2a4efc00320dd920000a041afc00360379200020080035f0078208004080036d01d2f88014080422f00179080100804fa900b670806c0801cf90007c88002a22c140022037e300006254a0c00300801a87006264800202c2c00060026980000a36e46c00662efce0047c0802d430006b880d6,
  0x2894c005e0800eb7044808806008374800a808377270000a8805a08000c10800679021385003820f9fc00880faf1400200800af3c7cf3c800a0803103002550803208029d5001ab482e208043a9002c3885580804f0900f4188016080006d080048b07487500680871ab3000044806a080064d086178801e08005e700837c80360804273043020800e080011b01a2e48004080b8390008dc80020800dd320f278801c08007090d65c080200800923003b00800674c5ac00220680d000540800265032e08803208e630500002c8084080128f45d594801603897000620800557005bcc801c0808675000684801a32d440000408004558146088056188f5c001008ad2c01220ec2e80630508a08003cdaaa3001bc38dfb8000a080049d18ad34801e08000bf08000c1025db9003c1622d0002408050710099a880680803df3004148804224c7c40010045bdc00502d9434000c26071c011408038d70004ac8036,
  0x8002dd007dc88004031440002608388fd000134807608957a300007880140281e0000452f09800383d58380016329e2c002a082d3cb0006a880060339b400480807e73000c54802a0801a89001908804408000c10625d080d23b551c02c408db41300001480580804d29028df483b008000f1025dec80949b3cdc0044080399500194c8060701194000a0800061028d1080240344b800181d1c18002408001515ddd1080b46685c8002cadc710005a038e4c005a080f9a90041188046080030108766c80081141b4001608000b56c5880806c08051f70061c8800672c7a400062117d000360802b55063654803808219a700037c80100800b7b05f7e4801206741000f603cb1c005419f5e400240800b3f570234802414dbc4003e035db0001608010852b3d94800806086c000a080006b08000a70df081000808010733ffc508076077a540020,
  0x88ab63000054803c08011d104e68480060800cbb00b598800819f4a800280ae2580020298598004e080e4d300481480d801a5b40036080141b00b1e080240868d4d000098802e081036d00015c8012480d680078242c5800069f8b2c003608082df00123080aaa5db8c004c046d1c01da01fb9000300269d0000e080438d01e694804008001e701349486f80805c7500af7c801059d53400060831ff7000318800e1ce22c009008186430000c480421c66d800ba0800c2f391774802e08120f5000d98803608000d3080026501ee65001a072e98000a1684740048081ee350018fc8032089af5d0001008012080019908003d101c5d500460835a290002d0804a0800ce3215554801008023510499bc806c08002951d538c80660e28d80002d05614013c0808641001a1c808c38b444016008000ef0b949c83e009bb1c00a209472a700002082d00805689000b008006080a2c500332c8096,
  0x802795002384826a9ae008002809000cf00001881f21a47bc000c086e30300006c802408045130005c480f223e15000f4080306702daf882ac036990003608ecba9000024806c0524f400662aa8c00020d5cb800018501290002e093bce500000c802601adf8002404a1200024080065b227c3880d008000d308004250678490044081790001208214cf00010c80c4082f36500015c831a080187f0495d0803603fae4000608005cf005228802801afe80020080009701c86881e00800d8156abf880300800edb00465880180a90a8003a080033b6a60bc817a07953001a677987c000a08009590078f0806604b24c001a0249d0005e28e8f4001e374e68003e101e3c001c447954004803fa440260080499700054484540802c77001554801e04f4700044080f1150044788006086a8c00180db2fc000c0804603001e14801c,
  0x81117100036c806050b19400621f0570038814a48003024ee7bc005a0800239015058803408001eb069ae080120204840006081ce19000270800c1b433800620818101001c1c804608001250c9d688048081a0e70007f8803c24c0c0004a08e2e17000074801c0801f49001764802609e188005e0801d6901b6248038a8a034003463357c011606d67800300809b93000568802a08041e7001504801819c37c004e19e95800580828ac5000528805c08007bb007100824a84210c00b4135bac01680800af3199c8c8066080002b080015155dd1900b60802eb701643c81ec080384100054480cc8e214c017e08d810005a10ca3400c808022f70daee48034aa4b4c0020083ca250000ac803a08003e5014130800c0800ef9002ce8801408054df0155f080100863d0001408000950262288012080c64f0041bc805464d07400a80802f4d000fdc80120709a80006,
  0x2b516c000a08003b3009870802a080021d02f904801e35a84000b64a66fc007e08dcc19000058801e0802cb700fa248036200450001e07bab4001c0800cbb01b60c80481e231c000808031450029a48096031c90004e0801655001ef4802a040880002808f070004801d5e0006c08028ed0026e880f8122c38001611385c00683f75c4001c5702dc00300800313008e448078484a7c016803c0b4001e08010210390a880840800067216b40809619fc2c018e087e20f0000c8832e4ea56c002c04df24000c01f57c002a080022d0130488096233f74016e01cf300022b7aa1c001e080283f016830805c080142f000ea8800a0a9fbc001408035b70005e48114023ce4003a08006470303c0800e0808acd003c44808269b820006e0274e40192058d2000045c2188002a0801a5109fbdc8018,
  0x36aadc00920965f41000010804207369c00c608000f10ad8a081740c755800a0d1c8080018c22f98002a08006fd1b795c800c08024f7015cb4806e08a8131000080810e08ec8401540585cc00260800761045970807c08022670065288006080010f02630480540ba08400180800fb5003c0c81ec08030550096b480c802af94005808001fd02b1f4803e08012b306f400806672758c00be081b16700199880800ae6c8000c0565a0005a0e1b8c00161e15c0001a642a1c002208018070189a8801808a71b90000a8808c0803805006200805a380fe4008852581c002660c950001090c7b000360801af30031a480140c2462100000480a6080055102efb080420806d990019bc81800231e4002a0607980032080269f0007e4820a0802a65002d2085140825bcd0000a8801a0818cfb0000bc80841851640022080141b073c38803801ad880012,
  0x124eec012411912400864ac5d8002e131ea4005609c5900028100002fcb97608026083e1e500004c8106080a03f0029b880a8115608005ca04d80000408007611d965880240803551046d70802c08007130106b8801002848800020801a0500834480060e354800b808b67eb000048805c08069a3000e80827c5074b80036080059500c7cc80100822b9d000294800e08020ff0018a0806ab4c6fc01b6055620003e0a26e2f00001484bc0c5f1b5000004800a0802b6f05dfa8800c080048137cc808044080cfd1001be8807e0ca6dc005e08003052415c080242af858002a080544900ef4c8084080032b058f8c802a080cf9d00064880320802a4f0037c48024082341900008c80580800a21006d8c81ec0803feb00300c804acf6580000a080015b05dc54801a080335b000988804e081a5df0004e480d20329f800ac08001c103246081d65cad3c022806f3f4000a08b5195000030801e,
  0x800065080015d588f2d000a08027b9003138803e0809635010d0c8060080137b073e1c80340813f5500120c802a1d649000960a3fdc100000c800617eea8002a08030a30050dc809841f3e400960b0782b00000880ba080dc5100055c81b010840c049e6f62780052080035f75063c8024080526100030c803e080118104a710800a6748ec001ed812000146283a240024081efcb0007ac807605e44000020baaf29000004802208001bb1162f8803656e914005008020fb01127c80820804be5001a88805a0810d27004ddc8012080017f00f0f080540801afb00e6e88026080107b081374806a2f7eb800200803b71004fd8803a503364001a025060004c080050900fd9880182cd2b8014a2f663400e6080110b5200e880a805b178004e0806e29005ec4808e2230b0002abf58e4003608008a524e3d080481c8ae000a201faac04445943e4003c0807eb90157448008,
  0x80356f0132b0802e08035ef013efc81a60800d8b0013a8804e08011830024a4807008002cf02706c800608422db000180801808254290001b0805601de64014e081091b002b688050080037701352884d83f4158004e3001ec00440800829038f0c80282362a4000208014450044c0801c082187b0014b880a208000df0748ec80201676bc003a638850022825ca400008080015106c4308028436f2000cc080fd6d0006a880082b2bf80024080085907cd9080340828dab0008e880081d8ef8004208002810a5c8c80061036780030080029300f4b8806008024f503792880580800277080039700928903bc0801bd100d420835836a9b0003c080017f080020b00dde900440801c8d0034f08006080155f000e848016080006d08005c9032a79001e2b5264002008002dd48249480960800d85001df08082081e31d000f2480201417dc001008000291d750480b4080006b080007f050fdd00728875e00038080e2ab005c30804005abd0001a,
  0xae0900020091379d000050812601d99c000403f6e4003808ed9c00281c24d4002c0904cc04240802fdb00626480200814ccf0002bc804808436cd0000d480641df9c40006080003508000fb6277694018d5bb68003208003970769fc81840800c7303f3cc81f408001a50604b48034080d2c70007ec80081f2124005e69f54000146f660800d208020270b1ed48006080003b5c1cc8800c08199e50001d08094836058006c0800acf0234f0802408001999468488006080a64900288c805c021d84017208027770038a0809e49325c01420801223038be0827e080373f00085c8298058284016433926c00b815e81400080800ceb00342480100800fd1037c2c803608033a10004e0800cb23ea8002cc74450004808004a96e01e0802208041590007d48014083db2900037480580800b8d0294e4801a02791000541a9ba800580267780030080534b014da88074,
  0x45c09c000e1513600060c85360005208001a5020ea4802a0840a7b0000a8800c0800cb511b0b08006080091d03fffc8072564a20004e1a4e1c0038081cc1b00016c807009e37c00180800b4701d0dc80126c25e00030081a8d90003c083d20818e9b00125480b0ba435400540800a931466b4809c080562f031ec481c00802a6b01f1c480a846f6a4025207f518006226725c002e0801949006b28805a1e5f4c004a08220ed000080803c0800ffb00900880060800445083f5c800a08006834b11b880200803413006b08803a08135e50002048018081f5b500024c808c0755a4000c14c7dc002e4aaee8009e5557cc00d2083cc37000248836a08001a56f73ec80060800d853c7e78809c0809bc50022808008272b10000601daac002835c6dc00cc05d27c00242eb5c40024b626d40006af1220000e086b0c0022081ae510004808078,
  0x8018ad0028f0803a312ffc001e08001d30292e08108080163303bd90814608003470054bc808208000e503360080e009784000580802543086790801808329e10000608182080064d33cf5c82e6d7af9002821288bc017a08245e1000138804e872544001404f81c000c79cabc006608024fb0008508006080158f026ad4800c6a0b64004208c4980010080011bbfd31880b008468530001b8801e110ddc001608149e1001920803e0b7644500000480900803ae500e734807803cb0c0022193bf0003c08012c124205880a201cfa400901b1a04002a023fa0002c08018770421788030071d9803e4080107b0025a083e4422ba8006008009a3004948802a07fa5c001008073c9008bbc802c06d3cc00760800119080011b04092100c60822e9100027c8024983b74001401b58c0022080132d2869e0800c11dd98005008003f1032488803608129310026b48040,
  0x8001e70571c080040800a752ee8b8809c068100009e080d5c70001fc802808002570a380c80060800d0f002bc8804a0800449035ce48028080033d0c89f48006085e0030000488038042e7800480808c390065a881c008004070036d8806608005570052a4832072c2a40376080014b6ca80081d608050b7001834802e1ebd180056080264b0b9474801808093e500179c801c0577d400386fa5740004089431f000024801a080834d000268803408004930bb170801208036bb00429c801a0802b970076288012d5de5c003a08001070b45a080545c6e9800060800e352e4b2c801e0811ff9001590800c09bfa0f000018800808351770003e8805e089c0400f8080d8e900082482ce08013872d5280814c0552c8003008000a7080010d22b5c900ee0903ab9000024801e027ed0003e1ca00c001e0800139037528804608136c000e08060d900025080240806217000fc8800a08022db134fac80260805b4b000ae8800408010210838208008,
  0x80448300372480c408000430724d480360e3c2800260eedbc00240805f990055c4808e39ece8000c080147106783083b408099d7000348819405d9e00082080116f0188348012dc2138006608014210391bc8056080075502a94080de46e6d4005a2dcf70013e08012bf11ceac811808002a1080032900864d0008626864002208052a5002f70800208001014e2c748028080010d027a2c801a0803bcb008548801c5a3990007e04dcdc0090186a74007e08022b701d7d880380803e65002648800408005ad067800801408036cd001918801849308800a208010b1007c2480460c163800decfdb6c00fc01fddc02a8021adc01b655eef801aa080122b00101c802a0812e2f00014080120803029012a64803c08033a100059c8046080003d039d08802a08003e5005154803026739c002a0804e1700717081f40801b91169388805a0800907007f1c8016080009d018be880020802f290028948042,
  0x3b4dc00640d6a0400504617f40004c3441c00020903c8001802b5b802bc080074f047fa080320329840066080058100a87080040c72d80026041354007608018490465f0803604956c002457f3b400020caee80012083f7ab0001f480180ba1840012081e461000080800608011e7015664804008025f7001224810204911002a2086ef3300007c82260352e0011c0812fd70000e881e408000ad080015d04d461003808002930109908028080001d080002f1df461005614a404008206ee5000381088800028060bd000b4080006b080008b02c179007aadbebc003001f0cc00580822f9f00060c80cc05de7c002608001991a35608012081ac47000efc802e0801b37002520802608000b30c796c807e080004708002951a8329008408022e508def080d20800641d39064819c12d23c0002080006d080035f02a4d1005808000bf01b48080ce42982c007077b53c002c,
  0x397ec0072080955700387080562cd044006608100ab0000f880ac75aaa000540801d2300517880cc025aa0001408003130ac0d880102db77800140809a550091d0800a570bf4003e0744a0006c08006b900501880041897800032080d28900028480481f06cc00b20801acf024eb8801a0806439005aec818c82c9c4003008021b30fa2dc804c08002f500e43c803e08011810037288496025e6c002c08006550127fc805e080f563000498801e4c69ec001e2794b0000608001af00ae8480060801d21014928812810e6b8014218dbe400e60823fb10002c880840c45d0003627556400340801ead0056048014080e08f000514806408000bf08002ef04ebc50072082d5d50001988014080025708003290108e1004e6d4eb4000c0802987000df481ae0801d750011108006081fd030000b4801208020e302da2080ea096a2c028208006f102aa38813e04dfdc009201f1c80096,
  0x5561a801120801cb51c7d5480540a446c01d6080fb3f000fe080900c6d00000a026484000808206fb00008c80120792f80088100002523305880a801b708008c08004c10e284080a80800083093cb0808a08008718c8f24804008009fd001efc801216f69800722a978c00140815aab0025dc80880800fa305ea4c803e05612000be0819f21000a2c80de08c6f4f00001884b81ddcf8000c08040db01aa20802e08015650947dc800e080a331000388805e0e87f4005003b17c004c08001070432b4806e037c48001008006831107d880a80213d8001a08001cd2d10c4802e08000d30360d88026080017500fe148162080035b0d0d08809c08005d14603d0804008001bb0800301011791005a08025cd007d4c82420800737023438803c0800859003020809a080025700cdbc801e0804d650059d0807808005c90054c080143ccce8003a08006d9002484804e0800a6f153b2880721398b4014620bfe80262,
  0x800d0f0018dc80060bb7d8002a171ddc0042094810002e09327c0054080069d080083f00351d003608002c51d4cc0805c0284f80006080391d000d84803c032b7c000a3e58f0003c0e56c800140800e3502f170807208000d304043c809c294604001c378b04002c0802c2306850c802408016cf0062ec808e080015b0bcac0800c01f968003e080531d0002cc801004527c003e0804e85000830805208d46ef00008481c2082ab800daa8a5c4012008002a100f58c822008015250039548006080009506f88882e4081e4450000a0804805ec30000a10611c001a080ca9f000478802a08003550e42b4808a0339e0005a08007f70100dc806008061c70007c4804c09d7c4002a0800269200040802408028f70cb268801a21e20c007c08026c30039b4802a0802d9d05c2388192036da400de2793a8009c080a8550005a08062574fb4000c08d01270000148276,
  0xd9668003e3af354001c0f11ac004a086c0d10001a08046080a283000f8480121a4870000804d2a0000a320ff4002409d001b00000c805a0805077002310803c08046a903ecb8803001aef800140bb51000ca01df0400f63cc03001e80837c5b0000408318b03150000a22ef0c000e0800095025220800427f5e80018080166d069c788056081e1af0003ec802e080438b00066080061111ec002c08003cb02aefc80308850c4006a08061cd017028800697302c001a080038f00c2d880ca099154300002483aa080560f01afe0801e080026b08ccbc804833d73c004804ca4400468f0748000806db68009c08016690022f0807c024a98001e02c2d4003027d9a400180859c2300005480120800abd0021a880021f910c00280807cdb013014809c08007730039e482ac080063d012fb4822a7e1f90000c08003ad0059388072,
  0x80152912530c80ba027b0000dc0804f63000ac8800c0800bf5069c90800608062170019a4803c080817f00075c80c0080017b0800445010c5d02a81afc840072080028d0155f880d2ac4dac003c080044355bc1c8082080227f0352988006080006d81bc1c800cda9d24002a0801b55001e608030082341700030080a20a0c1400320224a80064080263f0984308090275310000654051c0018080091d0069848090080e32300144c800c0844c0900024c80360800833b822d080483def0000260802a890be1b482dc08022bd0010f4805a23b1f8006c023990002e1774a402ba0805ca7000f20822eb3d04400940801f8508ebcc803cbbff140002080416b0416e0801c09bcfd10000188018037518003c0800ac11baec0801e347b2c00060800305007f38804808001eb00d90880080800139087188802808021b50c964880180801915114d08805001f648002408005ab050b3080520c82440012,
  0x80010f012a4880580809151000468806688c9bc003208185690004d8807c0800265006e7081e602664c008a0804ffd006ab080d80801a03108c6081e808007cd1b41b0806601e91c001e2d2d0800880823df50008e88008ba6928019002536801a620a9a4006c2b489c007e080dc850007b8800477d42000321a209c000a4944d8001808051df002988806601c8e4006c0805a1f000f9c800c081b9c1000edc80bc3ee15c002a080a7fb004b7080460800f7f0018cc80080c2376f000004806a081a42b00018080060800175080023b04b985000825b8e400600803bb7069574809636eba805b02bbcd800060800907031c2c801e0800869023af0800201bacc01d8064ddc020609c757900001080605af1d0000401b1c8000675daf400200806b0501f39c805408000e508003970160c5003c0800b7b2593dc8006086dd00094080011b0d70b8800c0800b150c2970800e,
  0xd777640106081e6a1000ff0803e08586cf00004c830a08004eb19230080e011534000121b24bc0016080074f007dd0803c08000b508000e37c58b9004407771000de08026cb0ce984804008026150089c4808c3b6fbc018a0804327000378812e080041b01253c80426e6ba80004080002b217fe0808c38057800580800d8d080658801421ce500016084714001808002930605dc80de0803a2702e9c881584313c8001219016c0010082eb6d00066c809c236c640074080296908aa0c83e208000290800313068341000608044d70003fc801e07df280098144cf800300265e8002a4b77b4002a11b0400072805ec400d83ff88c009402721c02301007ec00109947f4001803a95c00080802b690863e480123c176000100800a3100d380800801ee50001c08037030039a8800e602f3c002e080001f080022d132cc10098092bac700001080e4,
  0x8107650001d88024863b00010207f8ac01060239d000900ef4f000ec08000c50d53e8806a08031d5014c9480146c7b7c005a03b308000a51e154002a79ae20006c08008592045b881080802b13025db880c20807fcd00383c802e404b98001a0800d2b31a18c8232084abd500018080b09ff8e000d8080dcc7000970802e0800f1718d92c802009dbec002408031c7006034805e08005ab00b91083e408006bb002ce8824808eff3b000058802408000e9081d108016080753b000ec4800c08388af000204803e08000ad0393108028080013930ac2080080a01b2f0000108016080adf3000264802c01afbc002204e55800a80af7580242079e5c00ba03d000004008000a3032880800e08001b106fadc80600812ccb00023c80160802c3901a1a8805c024dc000c6080768501480c8058080285d000d148024080da77003c0c801801a6c4002a04d5f80018c258d80176,
  0x2353e400760800425517b608068443c5000ae4db9cc03a60800115010878801208618c500003c8002417400004c0803143000828805c07517000120638840046280000308000e9534601001e70c89c0002080ce650008c0808e0800b5d2ddd64809e080364f02271880660801271001b4c8046224e50004808006f71ff0808044080fcc50027e8804ec6d4b400480800a39002614806a0800577017808815e5e0fac02be08034d30229c080340390780002080154301150c80100801459004efc804e0803a670467e8800e05104c001e0905b47000040806a08003131bd164800e080a4f3003b30800611df740028080b0b1003834803c080008303dca480c00e0ed40020080619d00b5e481688b768c012a08213cb00034881c4035470004809ab80004208009fd24a1e4801c1576a4007808214b50000e48018244164002a047010003668063401320801381028680811c,
  0x8019c70b1ac4803408bc83f00006c80e45dc2ac00c808008cb03ee6c80ee0801f0d021a9883de01a25c000c20f4b4001208001754d88c0802006d580004c08003f5014e988024080013d00f36080120373ec009e1000007bccb408030213320000c08001df08002b303ecd9004808000e5080022d06fc8900060800aab4447648066b0b7600034029958005643265c00189c3d84008408000df0534a480ea08082fd000ec08138024ef000a808003730090808036a7ea3c00ba080092f00b960807eb8bfbc028e08004a9048488806429f340004208002830a91048036382830007208fcc4000810000ad094bc48058089d00f0000e481b20801afb1fddc8806603529c004c08747a300003c800c0803095001a4c801ecc2070007a08014b100712480dc0800fa33a170c8038080399100be3c82080800c0b00882c827608000ef12649880020800a3d006ebc80340284ac0030c84dd40050,
  0x83744d00009c804a0a56d0015462bd8801761aa7c4004e080139d1f5c20802a08c4cdb00001c807608298490001e0805406c4980054080413300c450800e03fa6c003408021e904c524824e0839d750002f081cc080007f080009703361900e0080026b073388801002bab800240859f9b0000f0805a089c79700003c8080080100f10c2ec805a453a28001e0ac034004608033c103e040802a01af7c000c083ec7500006c809c0810d0f000594817608001df1222108084310fb80132080017b3fa624803a080005308c610805c08201b30000c8805e377334010208262510002e880fc0802a6d00576081c8578cd0008660328c012c08036d100090480280810b79000204801a086c079000028801605d42c0008080da0f00562c8034082b61b00063c809e06e1b8001608008e1d0dab4809c0804be500b22c8014080ca690038e48034080011902f3dc800e08058f10005d88054080085d005810807c04cbd80302,
  0x8007d3004e18801a08005fb5bf2d4803a080016779dcd0802a046a640018049fbc002408032750618b4801e08003e5016ff8801808005ad005448808c0800b65020000800408001510a3ed880421ef63c00740800d1f005b0480660728c0003009cd6000520800b47032394800608005a7010a1080360804ce70005c48008555d8400f40800f3100e874820c08040f90016f4842a2b8d20003008000f101758080063fa0ec0018021c840006081a459001bd880360209dc003c26664c004201deb000cc0800a9347d5b880086f9898005a08036cd0025e48018082be250001348004080321d00051c800c08003717a21dc802a7517d000120802e9700639c800c48210c0014080220f07be14806c0810d1b000104804006b07c004208000e3080020b0379b10078080a10b0032a0805c0800c73018d188016030dd4005a0801d8700373880800801697005c1880d80802da100104880dc023220007e,
  0x25c7000fa08005270121148042080031d080040700ce59010208688c30002348150098a54002a316140000e0801a2100185c805e08007c9001ff8800208021d7015914806c01a38c00a203f09800ae080083300662c806c1168ac002e0820b910000d881d66538dc00340dbf2400720801f01003e40800e0f4054004808000b507e964804e09bdc4f000008819e6de44c037c080014b08001f3025fed00b4080006b02ae1c800e08039bf007540805408bf58001208012b303ea1c8078081f4c00161b04f80006080122b04c0ec80360800065080008b0332a1000840de900040834270001a406d84001641a9f0004403e4b8003c5d7af001260c64e5100000480d09783cc051e0800709010e5883ea08017a5000b1480240827fcd00008c800409f00c000608000f108002770149890002081f64f000764801c080715f00d7dc800c15a17c000608d24fd000048802c080042d0081208034,
  0xc2c5c8007e148df40002080079d04dc4880280872b8004808aa14d000018801416a6e0009c0801327004f88803a080011b02fc34801abf8b40006008000831c340080a0080ae4d0012c08048080069d0ca290803208007cf025054810008012df01ac0480200809e5f00134c800c277d5c013c2032140090153744006c0801025009a74820a0e991003660a8267300000c815208000b5019780802208022db001704801e080095906a500800e080728f0017bc800c0bc23c000c080024100743c801003873c009208008dd0ce390807c05d2e8002a08001c900d8cc80660dd778002608003df72d3dc80c60800ce302b580803606961c00160800059131d1880321d2474007208004bd009ee0817e06ae3c003e0800b290cbc488304080187d08b020802c292fb8002e080199902589c8008080146b25f4748160087fe400e41aa7740006033fa8002036c608006c,
  0x296fc00c402603402120800be1002030842408010790138a8802a08070ff019e84800c080356f002f048026080030500e7708034102fd8002c0cb050003c0801115007598800a080063d274af480845d6894000e08da1c7000020802882ea50001e5c5f8c002c08020ff00100c800a099a1b900001880203fcc08007808490e70001188084080032b034e7080a8083e2c30000a0801c493e4800060831e47000084808001cb4404b008284400a808013f90051a4801c1c146c00420806a4b000990800e375ae4004c01ca94003608005ad009630806608008a57e34d4806e2050a80172043ecc00360a1178002603431c0046028980008008026050f3e8080281fe0f0000c0801e2b02674881520801aab08e1d4805808dabc001a0891d770000708042080477d00cfbc84ba0800e35001f68808a080010708006d901a45500e667854800240584b00064,
  0x7af7c000c0859fd500003c8068085954016c10de14002a0a0ed800200893f8000a019c14000223512000065d4abc001c080c51d000d2c803c08038c900101480540e502c00061af010004208021730df464806c12f1a4007408f27d900005c806a4093c800c808017d5000ab8803c204f50005ea6a67c00f20801a11004970812607da2c019ea4bdf8001e0223dc012608116410000e0816e0b1884006601a6a8000a0341ac001808001b70114e480c29b6530006408059b10024a880202b2848003408016cf055800803008005150673e080780802f830026708012091d7c0024080075504415480909258fc00060801d7b025458802419f7d001ee03086c0028080051b014b8c8044080084100a1fc802a0800dc90bd578803a080b11d001c2c80a8080029561d49c8012898fe0003c03dcc80056,
  0x81edeb0002d080e4c402d800381969d80018080d661000d18800408002b300fea080420800065066f248002080016700c23880045473500054080011519c6f88024081070b0020a0801801fc500020159910001c367008002a57f9cc00a220b560003008008bd3e79c0801e080159700803486d40561ac00cc03a834000608000c501d9788016080199715b5448096080285d000d20804808d00030000308056a2edbc000a080003b2da290806008001e708005930109b100b0049bb000280247200002b489b4001608000fb03c750801e0800871005e4480320694f000306eb010002808006df023ee0800c0811851000408801a0802d4900d08480a2361ed0004c0486a800180805d5b0006a880e6080ae5900016481180800ad9008e7480561890a0007e08012bf0067cc8088080082707e8c48350252a5402d4080188501a4fc801e01b69000020357ac0040,
  0x801459133be48060104f0400320800239080025100e009000a080064902a8f48038080d7cb00022c802208009ad02d42080380801ec70c2c30801c0837f850000d8828a01bdc4006a080013300f150803c08012b90dd1188036087d42b000054803e54307003d0083ad030002d08048080183b06a980801e9b5dc400140219ac000c0bab57d000004803a03501000f20800d87063a5480ee0800da30115b080780800edb004020801208003a10484a48080083fa730004fc8046c05790003608000890800469037ecd00023079c000600801f7b15e000801e0816e4300080c80360df858002808011a70045a88014080392f04a5a08006080020917f78c800a081eb290003c080860800fb3003704802837361400720e508000a40804751001c58834808013572612f88402a36c0c012c03812c00605c39fc004e0800d2b5940d080100802bf90b72d0800216aa1c00040819aef00020480783264e4002cc659140016,
  0x80043f0f700480e8080008b08d1bc80c00801237023994861e08000c7014388810808046c70003788024080058103a860809808001f7080023b086511005408238fd000e0880408f76780020187dd8003c02e8b00004c9c018001411326000120f35540030080050b327bfc80040801dc50091bc80320cd570003c08a858f0000388046460fa4003c080020939df74809c0806343006c0c81b8080005908006a304130d006408123d90001a48036080ed370001c8801a0800529024c5c80042b062c006e03c100008a0805b4b00c0048142080013d0da628821808008db0e7658830c0802e0d001d608054809528000a080271900069c8014080205f00308c801e08000a3089600801c08004430312d880800a2c8800642800003d1380080480800fa70d28d08030080014b011490802c3b13b8002808017e9001a5880b408001f7041100c15e3ee60c01bc01a47c0180024aac001c36324c00480824e83001164803c,
  0x8020ff00675c8020080363b00d1a480100807b550002c480ba0800a63089e20801e080cc4100051c804a164570000a082033300036c80540800251010d94807802a144000608002c508009070059b9001ad73ec4002e713dd8000e86b28c005a208c2802f222e7ec0036081034f0001c8811676a714006c0836adb00019c809c08007519d2034803a047bc8003c0809f6d000180805c0f7538001008000fb08005b30223f9001e3b202c0012893bc8019a3243d401c803e18c004c080aec50017ac80fc099a5b700000c8066114bb80092083730f0006f4808a026dd0007008000350aa550817c080074f79d2b88084d66ed00012a225c40046080019904c0e0802608180130009ac80a6024fa8002608012b90f46ac80460804903027db080a8c4c3e00008404b30002a08009070240f4800c080321d00cf8c806a0632700042041394005608fa20004e,
  0x4a838005c02fdb00010080008b080010d15fbd100480800c7301d0a0817a08036310004ec81400844015000154802208029d500b418800e0800b0300d12c801008003a103fef484040848bb300007c802a080c17b0032b080120811c3f004564802843b7d4007411813c00640804cf30026f4802a080214f0262c88044108e3001b024adb00198080298300fd0080340800d8500106880a8c63498000e738e5400281ce744003c0ef724001208000e5175d40805a48743400140240a402ca080191b0c8b3082e80800ae700d000800408000a702d588805603716c00160311a000080801855006890800a08003b300809480148cdeec00100800527009a1480620814507000e5080281cab2000121a3d6c000c4cc74c00300804e05002b5c8368082225f000284801008000f147c43c801e08002a505cda88050032ae8002e08018b3102b6480260d9d90007608150a700012c8078,
  0x800175be17f080b00db770007001fef000320516bc005e0fdad00086092624024673ae8801d8080015d06ac3880060810cd5004a6480660806d0f002850807a0801a1100160480fabb9ed80060080539900e0e88002080247f066ecc80220835a8b0000c080562340ec00580c065401b0080038f16452c802c08a38bf00004480c6088a6000240800481012308803c19aa20004208022630036a480060360b00064217a280020080136917f9c8804c0803607006b1080fe08000a70f2e64c0b2560130015e080044503b4d480c60c9d180376080024b01745480260be6700012080030516a04480160444000020081837700044080180800e59003bf0802a089dceb00008c800465ae94001e080159b016f9880ec03e8a00078039e90014e080259f007e9c8006084c72900007880e4079d400020080413b000c808148081ee57000b70804208007d30413dc8012,
  0x2702e0021a088c5610000248084080156b02054481020800bdd0077a081e612ee74002602fdf80096080040780eec480060d7dd0001645368400682620ac004e08063e9005138800c0815b69000260804caa2878003c25ac10005a64d19c002c08006bb9104d48042444440003008004191a01a0805e67c044001405c80c0084019d6c005408079a300043480720839a1f00014880d8080fb750038f88010080cabb000138804e04fb6c0020c84334001002045402427460d8000601c9cc00360800a6f5e9ea0803c0801bef0d7b58807c5dff3000200802e19020090800a0800dd300b67c80422715780002593e24003c08019fd01d15c801c08005cf11bc148108080fc290009cc80420d935000e01381d0003c080a1fb00b098806cc9fa0002fa08014cb001f34806404caac001a080136d080390801c49ed080054,
  0x8007eb0149fc803cd25e04001c2c658c001809398400420df72800140800fef001a9080180879c3d00002082f21e1e5402d028022400205a8674002272cb280038081cb800220801693065e2c800808023590084c4806a0802f4b0a290080380811093002c908088080051b01338080080805f650013708084019d480012090d95900002c800a10000490d93b0807401c52800a00e7948003c0383d0000e716d5c000a080002f051a20801a051c7c00880a422c00200809ff5008fbc81de2383e00320080064905f6e0809a08043f900270c80e411cc640416044cf8000a22c38c003e08020770011a8801803332800060c0b84002244eed800382445c8005408458450001d0800a138294000e0c51e0005208050ed001c5c805408001390135848030580344001408f72c005202f4a80164,
  0x80015d080026904f4a100d20800337238adc8044123914003c02c95c00783427f400040800985009414802420e8240368080046301581480d008208510004ec80b40800e5d015c0c80aa08005c9b189b080180805e13000520810c024cd800b008166801f660c78c00141719d4004e0800d2d02b5f880100804261001de8806017518800020832a8300082c8034657fb400080f476c00120800419024d88803a76e5f4001e38f8f8002401aac0005a0828a1d00054c801e080416b02499080a80c1b00002605f35c003c04bbcc00460814f950000f080866a5fdc001ca812b4014c080dc49001604804ca9aa9c02880fe87401b8cb82bc019c08006070075e48210081b7af001e84810808003f10089dc8074080c119003f04805e06c69000021b06140042037e88003c08038d70050f08018081bdf7000080800662839c000c,
  0x16fac0005e1099bc002a080035bd584f080a863ca20001a091c4f500001c803a080052f0098288050080035f08005ad0048c9000c0805dc1000580812c08688810000b8800a35484c01080802af1000f0c8032080085f06b0e0801074d480000e11afac001608010c90216d882de0800dbd00106c83a2db089801da03926c019e0d403800760809c6700065480267377700022089f97d0000248056080524b000b60802e02957400320801a350161e0801008007cf00ec40800e2ce30c00040800425027a5c802a08031ed063a38805008003470f66f88046080149916c1dc800c161fdc0008080263f0281a48076080571f02a6788090096318004ec4efb4007a02ce88000a3e23a40170080055d0047548226080079f0ab1f881629acca401140800ed103da7c80661ac0a000021c68a4009036571c003c066adc0006080005308004490a7e59001e0809df100aacc80ee,
  0x8002955dbda0802808030a303d35080a20cb70c0018080e203002ba4805608002cf043730806a1bbcdc006885711401c8087d3400dc30708c00861699480060139ef8026a051f14018008019db04673c80940811e5d0022748012341da8000c080036d266100803c08000670bbff8800c058290006c0fe808003c08018df006ae0805417ba58000608008e959fc7c8054080da71001b84804208015670099c081e290179c0024035a7400221f9830000808064c9008de0803008005e71bad8080101ff62000ba16c7f4011a08000df014b98827c0bb8c0000e080269b00130c801208006d9109780801e06a75c0078080688700a8ac80220801583010890802623660c00120d41200468107db00082080055dd7100c800e08001f7080025f083f51001608011a510f40480502ff90c000405799c00423dd0b8002408002810390308068,
  0x8043f104d444800602df68003c0801f990ea8f0802e0428c400f805d40400223f0d80060e080064728972482320804165005400813a0434e4002207f818001e78a56c002008011f501b3ec800a08005d1cbeab88006081984f0000b4803021b61c0066043080002c0800425049e2880100362b8000834c16800d20a24ac00360d2098001210e8d40096080b7550002f880f00800871059588800cbf9c60002403f9e800460bb44c00360d7a6001165acc4c004040cb2400240802327000bf48002d8140800840824073000ce080ba093ea0900001481a847913c05727845b800b408a660f0000b080060abeec00401e4adc003208008230024a0800608112cf00172c8046080c6230002e8801e0644dc0012616578004e7ecda4005a061b48000e0800bb7127e448006083d6e70000508048,
  0x36b54001c0800a99082f14801e08006df39a440806cc0bd48007e08022e5023b8c8032175988007c4cec9000ce081a9930006ac82864de7e80162080051700498c80ea0804e8b000510810a082fd2b000184825644bb90000808352ab000500800a283ee4000213d21800240747a000360802e79008e3c801e0807e2b0029d8803a0800b571f96a4804a3e6a10006008881000b208004450287ac80360800337a3eea0806c08001d31d602880a40807901000440816c23bae801d00bc528003ad02744001401bddc00780804a6b00553c805e7f9c8001760820f570013f4806a0804751000e4082d608aad400d4087978f00009480f6080077303d78080041756f80006060fe4003c3cb64c001a01ffc00004080009508001673b0dd90032092f82d000034801e083b7f50006988048080079d0948b8800a7ba854004e0801297025cf880de08009e30041dc8044,
  0x439354007e08003fd0317188046084436f0000b48014085cecd0000648126080007f0b0db880a008004090409688146080013901e10481420802c5703aa2882d81b6db8003c856b50000408011270076c88018096a36f000018808c080014b3a97008082b93eec001808001cf01e81c810402465c0010543024006e90dfd8003632fa5c006a412de8004a080038b00c95c80520a06b0007e081b11f0000b48062080028d0eced080523a24740018501a44009608008233931b0803c080bb2d00100880da15be34003a0804c9302b890805c0a52bdd000008801609cbdff00000c8068083a58f00004c806a0568f80092194e84005a023ff0003c080173300219881f2043c3c00b4bf490402d004060c009a310758003e0803fe9005e7c803008007b527e6b4805202eb7800180849439000048801e080bc4100036c801a136fb8000a08019930092c48008,
  0x849e770000bc80d2080031301b520801608000b3120534806c08016b501f314802a0665580012080073713e2ac802a08001070260708002090a82b000034808a2466e800280cc678000e08eb52500005c809008b25cd0000448018a515dc048408000c1020c6481223a01f0002408029e901a66880220a334400a408009eb00a64c808205c0b8005a0806f2f0006848002080004f0d4920805808018a700783080300800f7f06ccf080120802fa502c3c480141a2eac000408ba817000084804808119a50000cc802c081102d004f8480105db1540042080402503e85080080802fb3010c60804c0801741007ae880240802cff00a8c081340821ac70001d88132a25f8401480800f5311ae64803c08001a30a641c801a0813f2b001be880f608741f50000d481d401b1dc02ec5d8004014c29c07400c40f2ff4001808001e702eecc801e08011a50087c0800208004b12027e4800a082354f0011e8801e081f60900018c8014,
  0x8002d70326e4803652b5f0005408038e10175a8800a358d34002aa30c80006208003cb008834804208054e9006c58800c080008b08000e952bb61000a0805213008214803e09a750007e080037701076c801e0b2ffd5000008800a0800059080018d039da501280690a402860a174800620800ce500280481060aba68001e082c09b000474802ca814cc00721772200022083aea1000114808a08018d10020588002080085d0291ec8006080d96d002ea88048c7cce800540800737004c00800a3272340008080012508002f50707b500dc080359b0005ac833e0575d8001e735a9400e2023f880006326bd4000e082728d000080806a080cbb300044480440817a3700099480480804d6502419c82b0080158300d95c8078347f9400aa2f2270005a080adff0001e48030080015d04f63c804623c0d0002a0803bcb001aac8030080293f08be84800e08001b1029d80803c080675100045880b408b22000ae,
  0x80010100dcf0800a348ce400720808e630093d8810e0ac581100000c801a0802e03034fa8800c0800d0100a9f0801e022334006c049f3400460800923532d7082480b5ca00040080002b103620800c02c448001e2e575c000e179cf0003a0857a7300009c8008291c4c0030057794004673b3c0000e080d5f50004048124080028302a78c810e0800fa7086ac0815808000710bd05083540803cc700a078808e080296501653c803c53f4fc00b608003130163d8803a0366cc00480a4138100000c803201ff000006080046918c8ec801614e66800ba038664001a032a20000a08066010002ac80360a9f20003209b9140028080ff2b00096c80a4410eb4005a08123dd0001f080341800007c4102880380800577005cf88090080664700074880400800e5900c8e8816e0374f402f408082bd0004ec806c08923b7000024844628b17000060800fb30714648024,
  0x800061068970802002d7f004080800f4d009f40806c8457f800100fc168002c08005d1004210808208064010041048024080343705889c801e08001af2f05988018080152b001cc8802423487000a4080b2d30023388124080ef2f000120810a02149401f80816cf3001b2c81c814b6940004080078b64b3e4801202c2200014080109103822880280557880008080064d007d788030027aa8000a0826fd500024c80ea295470005cbaebe8007c080028d007020805601c48c000a080065500e9a08074080a5cb0004d880d2aca13401d8080048b005b8c80063c3c480024047730009e080457704932480420800239080042500a7910004033a08012e0805b2b00056c80400a619cd00000c803608014cb210240801e65a2dc00062a18d800c80800eef0188d8801e7bb35c0048092820300001480120998a80034051090018006477003b6695bac00ba,
  0x80022302c2cc800a08003b9047568801e0f3f0c00546be92c00060800af101420880b6ca198400660801433004490802e08010bb009bdc83ec0802851002fb480120824f89000188805201be64002c13ed240052080011b08002a50b506900080863fc7000088800c861370000a490d7c0012aa14f80056129674002847256c0006080003d07f530800808007131b5e00805a08001d303566c81ba0803f6501f7e8824e0954d40246020050002e080092f015bf48002ca7830005208020470174cc801a10887800f60802777002ffc803a3a09380024080804700033081041b3e680064077a00002a08003a10062ac809008015b5187c8c804e08041770595508014019d080012080010f1bea2c804e25d46800e808049370018d8801208005cb00f414800c0800977912d14800c0800b9b003d448078080a24d0060fc805a08029a7046ec080f20f2da4000408050ef02dad480a2,
  0x58975000480be000001608001b10a9f448030080107b00a44c808603e498007609042c003008001990fa08c800c72c9fc0062080015d0add4080c03236c002a0081daa3000080811238157c00920649b8001e08a9df900001c80300800a9902fd44800a0800a61323d78801a080170f006d7c805a03ac60000608008ef0a755480281cdf4c0030080074f0283bc802a6905700012640164008a0801aff0029b880860800427003a7c805804b5c4009608004451aa690835a080008b08002d7136f8d007aa339180048031e38001036bf28006e1147ac00280778bc00620808f990014a88054208a800058042bd0017a0db95403c00767340014390ab4000a08000c107de208002080052f1557d480040803be30003cc801408034e1086c9c801e08035bd002ff080120b71e43000004803c13273c0268080b2690003e4812e081458d000118801e,
  0x811c0f003a58801e0269540010080018d020ea480201b611c000a2d9f48002a084dc3b000054801a080035f13f5b08022b8bf24007e08173d5000e1080441c59c800480f61a8008a080c6cd00563c801e2be6f800a208025810013c4803c12729400460801297025800800c0802abb03bec88066022c8c0332080004304358880a848dc5800cc0803463051e90800a08000b339c594801208008a5002928802a05fc3400240844a4006823b54c00420f41c800700c3ee800020801085007534802e3938e8002a2d13a400de08000a3080033d0520c90032080d6a5000614805a0c5b40035808069bb007e908026088058100002c807c7916f40044080042502b804802249d280002408002e705aac8801e04608c005408468e90000fc80262bfbe800060daf8c00d2080cfc5008648819009bbc03000018835c08284b1000080806a080087100c114800e,
  0x1b98800040802113028a70800c08006230bed88805008009e3cba038801e0800805002a74804c3af3a400aa12caf00108686e0003e87b71d0004a080191b0080bc800a216e8800420470c4001403e0140064080c18d0055a4803c0809deb0006fc80600800d2d0510cc8008026554001629c160002a08003fb02dbc480bc27095c01ae080015b0ba3d88068080337f0018c881020918c4008a080063d0160d08382da3a0c001a08015050042e8809a08065530009e4801808033cb00060c8006080035f0044b88084410be0002606befc001601f608000e0812a87000bec80c40800067080038b02ccf50116088f67500006880400802b270021d8801a07e6340064084fee900008481220800d85005428819e080d7450034c48118080420500aa34806c080037303b66480d23d9f5001b8024b8002200824c3b0000c0801208019990d4e448048082eca9000084801e676b900014,
  0x62d9c400060ff6200024090b7800f00b7b38000a1ae1f400200803b0300077c800c1036e40006080204d06fe008004080017b08a948800e23000c00160800841004dd0805c080118300701880060803871004c6c80425e46080018030a2800100801b3103df0880a8083e05f000048802032f7e800400831d77000108803e083d60100024483b8081b2d5000dbc826c081f2ef0000f481f008010210acf748024080391d00068480262ed5f0001208042e300e3bc803c081ef77000ab48004080457d000d74805a082528b000b58801887c2b8001804e858008402e8f000a8080146f258840800808000713cd6108054080139d0702b88028082149f0000d8800e0804a41021c44811e08030d10a0da080ce04aa7400e80800cb3001adc80f20801e4d0044508150080014b0140508058080179501a9408020080b983000280801c080038b0051a8809c08002231f731080260a757c00c40800821004e9c8122,
  0x80007107d0f480a20800fa7003f48802c0a26b0002e0be53c0002080033d4f0c10801e0c8ef400120804ea100aeb0801258ee8400420809fc700c0e8805a080058f17342c82923d7130004e0814b49000f3c8012440a3000b42e8ca804460813e9100040c82a664b1d0001236997c0070559fec002a044718005c080219701cb408018083680900031080040462780024074dc0005c0804e85000488803c080023b00d930800a08006830023dc800c0807225002b14803e08b3480090069658000a0e3e5c0002080112d0014f0803a0f50c4000c0849253000474801e03103800360dd304002421dbe400500802fc30024f480b808001b7028044805a73f950082ec79fa40036080031d1175288024d0db20002a080094d42afa4800229ab18002e0800a9901595480b0080024b927724805808001c19d695c801208030d7071fe88026,
  0x817b87001ab480be830700013a0548d401f208000c10b6d2884380800a4900980880a80804d0f008308805208262c002a596fd0000615e3dc00ae0805a01000918801208004d501c32c80020264e00034a8580800123df254006608000490f7068806e0babe0f000004805e0800bb903f15080664d2d1c00082b204c00660807fc9000208800a081302700012c804a080629f000260801024f90000fe030154000a01971000120a5d39500000c801405809c00480270a4009a498d20002008000c508001a306e5a1001c080dc6f000228800c0807e7d00681080540908085000018801e0803c0d0013bc801e080022d066330824c89ce3800420800ceb0013a48168683d8402786fec6c022e080492b006b78804c080243d000720800608002b301cb248066080113901f368801e08010910048cc800c0800293020ab4801e08282eb000108800e2132e400cc04aabc004c,
  0x80013d08002dd00e2d90060496f1800100829083000348808c400000208000bf86d635403a081be7b0000e480d408e4cc009a08005651d31f08042080015d08007450108250068052c3c00180817cdb00022480280f9d8c001e0801aad000ae08042878904001440cf1c005e08194570000a8802c043ca0001e08000b37a164480161a3658001e0802be700174c808a0f2dd8004e08002232bc80c832c08000c705df0483c6080f3190033e8803408001d303444080261dc2e4002a08109030006e0801601c53c006c08001bb146784800c01b56400120800059063060802644a13c00822493f000060b127c003c080028d01b75c824002286c000e0802b130153d0801e080061709bb4c80a608013570b182880663514bc0014085f93f0001b4800cc69a3c005808007b5003abc801e373590008c08007cf041e788058080582b007788803e696314001252dde800b8023718000e,
  0xc8fad00082080004910860c8006071ac000e408005294938a88048055668002607ac44008808c5ec002608006530130c0814a080008308000c1a18e15033a080015b04b04883741889f0000a08091d90002ac808a5a76980026080058f00377c802e0f9f0000140800821197728806408001158f1210802c080057700339880840912dc900005080780332c0004008000ef08001eb0636c1001808018fd00327080420806887002304800e3202f0005208033d300d1c48032c79e58008e080067900cfb4801e0921dd7000030801e08042cb009684806e080af6d000b7880e40801c130244f081c60d797c009c080041b188364802a08004190061c880ba05412c000204af60005890c87000384529800058081452b001e30803803c1a0000cbeef38001e16222c0198657a2403d0271fbc00fe1b4840003408000656230b8802c08000ad08000c503808100ee0801c1901c3bc8056,
  0x7ffed001140803fe9000778802e2d6e0400325c9eb8001002ed88047c08006cd88a4b080160800047080008304520501b008002570096e480ec36c8fc00280800cb90465cc803e0801a2300226080a026f8e00068081e5b30000b082d034ddb0000608001c122ec14800a08004b1011df080080800aed00448080285d47d000ea08f49c0030080186700e9ac800c2340fc0024080cbd50010ec800e081f585000080800c08018370587a8800a042fe4009206329000640800d2b2c1ac88048255408001a0800c11990ae48046844f08023c08013d90a636082740833df3000048802c08008a500fc20819c0802f2700bb388342083a24d00036c801425728400060802a13002810800a08049550008648062080036d2bbf98803c08124690041e0804608016af00150c801e59d9780002080013701e904800608001cd0a2f58805218d77c00621f36a00016049a7c005c794f540096,
  0x801ca3003364814a080013701d7a085bc0403f800980800709156578804c08003ad003ea0805c0800a970c8ca880343fc300008a28fadc001e08008230110d0800c080277f00f1f88006020514002408000b30da1e4805608001150be16880d22d922c00163a79b8001a080625f003d348036253178001c080013709c630802a080013d0d6eb480060803acd007830801e080253d0009fc803e0809085002dc8804e113fa4004003c27c001402e9ac00c608005cb2fa788802a027cd400244172d4003c080f8d10027ac809a0800de5002c40808a08043b50010a480900acdb0f00000c800808006bb016d6c8066074870001c08018850262988200080015b0800241015b3901cc080023b010620829c0c4ee8004e615f1c005843887c005a029118003e080bc6f001a54803c0800e0908ddc480a2080051b16d650800a03189c00841150ec00261931a80016080040911ebcc8026,
  0x8078d9015350802e091cff500003c8002023b70001e080325d000524800a0800373080065b0092a1001e080085f0487a48002073720009a6a9fbc009c080047f00ed0c80620801da50024d081203d71b0010e0800e9500ba7c801c080011503855c803c0e949c0048080211306999c80120800095166a10809c0894a1500001880061b141c002608034190175a0805a082af5b0005a4802a0802329007eb8819c2c8920001408006fd288058800ac6e0dc00022b582002bc4ec28802660840bc5000284831c0a9093b00000c80568f4d78002808035330213188030092f88000c0cdb900002080c7400b20804ad5001068802a080430704e32480b6c49958000608001c943ea7c80c0c6445c000c92159c001008005090113648012080007f08001190237610092081b6a90008ec80400abe4c00063e4510001a080468b012b74804e080130d2587a080182971d000705f9f70018e,
  0x800cf703aac880f6080019103fa9c803638cd1000ac08116b9004e48802a45b1e40008c733640048081ab40012080096b004060805e0aafac034808b62c001411a1b4004e8d7ff0000c0bcd0800042d5e50003e08c13b1000014850e08127df0006a8802408000b3080015d1f7071004e080eb850002f480ae0808ce9000d08809608002a50744e48032080a1ab00095880300c7da8001e0800679008d2c80482894e400160de8d00050112670000608016451243dc800a08007f7021750805c0851d67000218800608044ab001064803608d718500004080060801a5100c284805e080d88f000138803008174ef0007f8802a081546f00351c802a2f019000560805689006e3c80be08002770172c8808008009850023d8800a01b894003851c9d40010080040f01e744800e0e3d080102080df850008ec82a608a68803b808049d300c2b8804802cbf8000608040df00837c800e,
  0x8004ff080062b005e41002e080034700b0c480669706f8000e0894e4300001c81000812ac1000dd4800e080026b006ca0800608021b300526c80162ba2f8000897dc180094a336500032091b74d00001c809c28cd84003a0550e00050080134300134080ee5189ac0054080033d00453c8068d793240016080033500b7c081ee081070f000b6c83c0163594005801cca40038080263b08defc8004223e3c0032072568001c08006d978bd60800c0800c7789aa38806601a0dc00261b2090007808308a10001008034382e480060589b480062144b6c01380975ec700001480ca04251001640801271000c8880be0812ed7003f9c801e03b0d0003e0800049080025939650d00364588480024080049393706080220802afb00e19c801808004cf056d3c82be080006b080015b0bc4310288625ce0007808028ed04cb9080060800c73001fec803002a03c005c01efac0072,
  0x5ec8d0003c0800d2d03c90880469a04dc004e0515d000023b39d403008d459405bc120bc400780800a9f05a30c800808060e90003a4804669a00800241e6660002c02453800820a4c64005608483470001d8801c08005a701632080300800fef054d80801265d3540020155f2c003c08017b325450480827e7b60001808956cb000090800e043d0c0010b2d67c006e0974f8007208eaec0016744528004ecb907c00560804e1d0086008018080135d000e508004080411101f7b880420800f290fbbd4806008005c90029c4809c0801183018dbc800808005cf307cf48022080e91500031880320801d710f361c800c083aef10001c480060807f3900aa50807008112cf0015f0846879be40038c0800557011c68810024dfc800325db86400300800fa305d02c800c0800f0d51295c800608015d7064dc0804e0817f51000ddc800ac404d00068,
  0xec00c016c2745e4002003a124008e083100004ec5207400b6025268035e03ac7400bc7fb53c0012a583e0008e02b08c002409fa5c000608001510800313078451001808008ddb5bf00803201fa3c00240800167016084812c08008710ad8ac80246a5e8c003a080040f0bfac080320c0b455000004801008629a500009c800608020e7004bf080f055e510005c06eba8003c0800eb9187460804208001f301c0c48006,
]

theorem S0 : RSFrame.seg 52065317000000 52065317997470 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000441444010511454111510511514500155541011555511455414114555404551551554510155555455555555410454551445451555550510415141455414455511554515051515555455555554555155551415555510554515545054151545551555455455515511445451554055415450515545515511555555055555515451550555415545514555451454515154155555441455515555155455451415154154514555455555511555515555055551555445551555455555555511454551554515554455515555515515455555455555554555551111555455555555555555555555555555555555555555515555555555555555551555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555550555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065316991808 0x0 D0 7523 = true := by decide +kernel

theorem F : RSFrame.finOK 52065317000000 52065318000000 52065317997470 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000441444010511454111510511514500155541011555511455414114555404551551554510155555455555555410454551445451555550510415141455414455511554515051515555455555554555155551415555510554515545054151545551555455455515511445451554055415450515545515511555555055555515451550555415545514555451454515154155555441455515555155455451415154154514555455555511555515555055551555445551555455555555511454551554515554455515555515515455555455555554555551111555455555555555555555555555555555555555555515555555555555555551555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555550555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065317 * 1000000 ≤ n → n < 52065318 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065317000000 52065316991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065317 <= b) (hhi : b < 52065318) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065317 52065318 RSData.cov b hb hlo hhi
