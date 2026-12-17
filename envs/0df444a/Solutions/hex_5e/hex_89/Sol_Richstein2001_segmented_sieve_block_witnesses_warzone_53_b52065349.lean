-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065349
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:11.364905+00:00
-- url     : https://prove2.me/submissions/141ad7fd-6b6e-488b-8b69-d315e461d7de

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065349. Every even n in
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
  0x80011512b124805408011f500114c80603b1504002a0b731800860556fc0082374418003c08740a1000060806897889000160cab0c003202c380005208bd5b100002480240518dc003208001a51367508028080003508000474329610006080100f001a1c800e08007db02093880cc03592008521fadbc000608a9500130080062b10bff0801a1e6e54000420afcc002030ecd400060cae68001e11f47c004611bd40000c08003e501aaa880200803c8500213880100801639118ed8802a02433c006c607ee4001208007cf93b6e8801a080214f0184cc801c031ee400240800d8182509c800208003473055c0802808007c33914d080321724ec003a8fe1b800140801a6b0041b080a260395c00be0801fe1014eb0800e080061705fe34803608002e31751a8804679d78400cc6d2da400a2c60b40004a134f8c161a,
  0x471200012083f06d000064807608024f7026d30809008006f7002d3080b6080022308004cf0171050268080136900981c8036118ff8002c022db000104ba2f000620b503c024a08004e1392ec88090080af13003018800808772730001188030080013708003d101f1d90162080dc75000f1c820e0815805001c6880980807beb010a188036026af4001008118b50007448008080671900098c8070127e24003c0a6374004a1596d000dc2a19980012080079d00a2cc80020235700040080066507c9b0801e0801aab001614800e0364d8004e25afe4021601c330019808005ab04dd2080280808617000210826008024fb0140f0800a01b60c003c080295d0013ec800ecc3ea80040041358008402e0e0005a2f1e1c00202c0264002e080cb530027308054080045508006850049f900060800ab5029214809c14f07c009208009d9640f008046287454007818d74c0030,
  0x80c01100045c802a081dfed000078802ab1bc0400021642100004816678001e0805c8900032480d40cd0b40022080040f13f200834801c830008c083923b00005881fc0800b29154f20816e08546a90000cc800202f080004801b7d0004e099503d000014800402148c008a08005cb0030d88044080010d2e7b10803c19c238005806481800aa08a0fdb00004480180825fc900031c803ac93ab0003e742ab4001c05add4001418b974000a0800199013ce080622e39940066080033d00bbd0803602a9bc00360802dc505150880ba2c4cac021c99ef7400c408483df00003c802a52a1f0019a080107b01085c80c00fb9d4003a68e1b800a808570730001688020285818001008002d708008e100649902f4080150b009930806e0245d4000a027900006202836c00300800713077074801c08008bf08606480682af154005a,
  0x804609049314805608f318002a0868abb00005c8012022d80001c0800b571ac6b880420800773008694801808021b500642c80b60800cc71864d8802a08049ab006bec806408000ad7f620c803820ba3c00060824e7b0001108022081a0c50000cc81dc0800029080013d0ddbf500240806689005a1480120801a2100150880821ffa640072254c40002617f3cc017405983c0012af5118001c08003ad01c950801e08006fb080089f002605000604a298002648574400e2632148007a08003a1280ec484544c1bbc0090080c8d50003cc8030080179f00279c801e080011512c0008002080a1ab000214801c0801e891248b4807a080164f0043708006101974000a2dce1001564f932c013481c26c00a629f610006e1b2ec4001c0800f47006c9c80260800e590299f0806ccf3c380018080075700c15880663dc07c0076082f8bd0007b080e6080b92f004abc8060085458f0000ac8064,
  0x8286b10007f880c021c918000608211ed0004bc805a115218004a13dbdc002a086e4730000e0800a08033ad00f6248096080354102e7a0801415ec48001201b524000a031680001408000e30800481038709000608021e5000fd4807e086e100130081b47300009080d81e864005540f26d8014a05eba4003608009c70063e8808208043f102a2f48014080175d0304c4802e0800fef0270f0818c080253d0248b88014026c30001c04efd800260805a110018c4800a080035b07d898803604263c007208000a3080037701a3b9000201cad4001c08004ff00564c80180801ec502bcec8008094b93f000014800a080185502c808802c080041b371f0080040429d8002008012791547088016029a0c003002be6c000e07597000300802ab902f5f080420e3f0c00cc245a1c0012082ac250003708058080037143e6c0828e1f52f401f20801f8504614081565245740138,
  0x8004690090608012080489700c024802c031a1400600801b91000a3480e80802ec304b474809808006fb10927c80c60800985047338801c01b360004a197c5c000a1991e8007e0800c2f3da6dc832001d9ec01600d410c017c080025105d0ac80400802e93038d0c801208009050028208050080004307978080e4080008b05fac880e8080e8a500022880125cd12c00020217400016080d98100257480500801d5d006fdc80460801ecb0661c881d4081bbb70006c08002080023901678480962cf7b0002e0800025080003d0a21d500aa0801e49053020803a0817d71000bc48014912ab400060801cb7086bd8801e0209bc000a080007f02f74880140816e17001ac0801851a0f000700800cb5082410838c01971800700825a0f001068803e2c2a74005a080486b000448803a874e84007a0800071088660806c05b56800ac080a9b10016b08164080014b27d2e880240800d79687ce0804263fb14000a,
  0x80f0010001dc805a08001cf025c488034be9b600158a4cab004b62a4fc401aa34b430000a022c2c009608001190800649012ed10018082a5e70000c08014916558003601e9bc0048080013309df6c80a002a864001e0d4ee0007808016f90b4e10803c080bb6d001e78803008011fb22b22880ba08034e102aec480c208005150083208010080006108001a329484100426ef334001e0331800012090e9400320d6bf8000a0800be1464b448018080121d43046480620800493030110804e15d84c000408002cf05241c800c4c3cd4004ea63578005c0810dcb0000e08226083221b00020480501ca3bc0064041de4011408005ab2befe4815e088d7cd00002882c80597d8007a0801a35007eac81960834e01000258802a0800335d8bf348044022f24003aa202e80054080007f08003d10350a1001a082e2df0002fc8040445ac4004404d6d4007208837370000808010,
  0x802e3900f1488006bab1a4002a0800b03399748801202dd9c01c854a594019e0832ea90000e880720807f610018d485f8080f3400720800d03235620805402a018001e093791700000c8024080057700dcd4806e1b06c800300bc398000a0801aad00d83c8012080cdbb0007808014aaa1b8003c080010d4566e0802201cecc001a080011500fc58801e08001b7011224800a04a5380096247a3400bc08003010049dc8018037954021a512430000c246d08001a08076b50015ec82868a92b8034e67d4b40198085e369000204801a2ab308002408198f5000eb0801e080038f00c8148004031a340080169124001e08000ef08001a501e611002808038e1016560807808019ab004cb0800808002e7118460800c08007131ee69880120800dff00c314808e01ca5801740800305005220801208008bd0048fc803c0800bc300b40c809808003a109abd480241bd58c0048,
  0x80001108001370eda8100c82b6ab0003408029c303481880022501b40036236d68004808001011faf18803c08af8b300005080540800241007c188036080120d0092e480525435580020081a8cf0000f880420a89dc00600800c9d00199c8006080020b0f75f8803a9f05f4002a080025f3822008036082374001a080024b4c34208144107f78023a04634c003a0a8e7000f0080198107ee10800808003fd4c7c008018081758d00029080ea08031f706e98c801e0804121000ac080460d92e4001408381d9000044800a08358eb00004880240806065000bd080f00800bcf03279080f0038190031e08008a50026f480420802975028470800c08023090f7b488044080092f044cb080100c65100024083fb0f000168803e0858f0f0000ec80100a02fc001e080095f01cb90800c080169f031038804a08e6540010080ff1d000744803e0800aab006d788010052128004a0606d40016ab0a080080,
  0x80316707441481a821a11c003808001015fa7e480360a9e68018008018b90cf57880226c0e7c02240803dc102964480226e2458004408010a3053e008042087c3f1000134805a04a798002e08043570407ac8074084c84100008c800a02d69000841881a8006c656df00174233568006e0800f0d00324480c469deb400020867d4b000140800a080007f07eb1c802a1da558006604c86c013a080048b798458831608015290f2ed4803e08005d197991081fe429104001e0809f61000de88040578bc8005a0da57400080d46e400484b4f6c004608431b70000a881160802a0103ed2c817e08037a30083d0801e04470c00142a5a7c001c02588400260803335015b08800a023424002005cec4009403e094000e062690003003f050006a080348b000984810810856400e408006bb97ffa483fc08088cf0001a48096,
  0x2361c000c08012bf3a97048024044a8400d217734800480376380020065308006c04c0a004564ff15c001208071fb00203080464917cc001205b92000180800d2b2ba5b0801282cf44002a7b4a2800782dd158002408000ad080011b01b5410092080b69b0001ac81800800095025d5c81420ad6880008097aa8004203617c001008721ab0000b4808a029eb0000208109b70006f4802838e3d4011a08034690006a882302f29d800588ea7d800082f1478000408207af000de0800c039c780008080078b1977c8802a081199b0007f4800408010c9012654804889e2fc006c080d31500018c813208005570053d0817008024d70639d080960804bcb00343c803a080ca9d00087080b40804409002058800e08201c002e080007f01f950801e0801b551f5a2c810808006a300270c81b60b1228002608003559b6554805ad83a88005a,
  0x8dfa800300642a8001e6abfe4009808000c7093c2c805a0825361000fe880100804c5700f6d8804a10fe7c001e0801345126e0880a608006cd015a44800624a1700060106e9000a40e5e380042949bd4000c3df4bc0070027e04001801ad84000e080048b00e6208012080e135002a9480a21d45a800780934a8005203a8e400303252cc00020944c000c42b45080224081d6e700077080220c197401ce21777000c208049e1000404801601c7a00048a9e990001408007c900f1d880160805053003eac806031f61400360bd45000f658230c01880804d0f0052c482e208010b1001810801c9759a8002c080144d002c80800c080010d080012500d4d9004603b54400427465f800144457500036080142f0229c4805a08015290ec8308028080134904e2408060080017570da0080620e0d7c00b8,
  0x8009593ac3c0800c08011810053f8805a08c5f1100005c800a16a8e000a8085dbb30000f0801456759800ae08005bf034d6c801003c1a4003c081708f00012c8018080bc990022bc801a080045500df7080120802a8b0010848072080189b000aa8801208037d50006a4800c0753a4001c0800277080047f016fbd0030080144d048d7480500802b55005d7c807809f79c01544bc14404580800209028eec8154059ed401b80805dd300274c803608155b9000158802208eb3c000e08000b3059d388058080001f080008b2a280900480800a750030d880ec0801183012590800449d598000c088b3f7000030802408b2873000078803e03359c002a08500930001a880180a51401000008803c137290001607b714005c01f1cc001e12f710000a080153d1162448060084ab81000054812205d518001e0849ec700003481d208100fd002c5882ee08035a10033e4808c3f0db4023a5a4b1000181210c00004,
  0x2cd3a0028215d5ac006601c0f0006a03636c0014200b0c00b808135af00087c804201e5a000a849a370000c0800b51002238800c0226200092c09bd4007813159c00960800e9500eae080700801d2100d980803008078d3000c60803c1478b8000e02f71c0166080c461000b40805c0e249801840800d7900d200800c083f0c100010880240832501000060809208005db0579ec807e080127d035480801c08015370056e880240805f2700990083c6a7be6c000c08033a30017048134084044004e2d617800906de1a800600800dfd2f30088084083361d00005080d01b009000961b848400660832d5f000708802c0800be1012580803008006f70035e080700249c000b008001cf04dc60805208633eb00015c808408a843100002480380801fe10008fc805408099f1000184806c8c061400244240e4003c1793840042080abc5000e008060,
  0x1737fc00120800e3b4b07e0801e029f34002408041bf00bdfc82d6021570003e029074008e08035b7000fa8803240a924004212fc50001e6a08c4002a22d720012a08217c0008080082901030c80160801727013650806208000c10d9e4c807e03fb500006080188f018754803c0800af33eef7c801862aa6c0094bfc0f401b82c687c015a325170003c0797b8027c0e7c60016205883c006666bf70000e335314002e08000430800053d84b19002c0800641002b4080100800c6d00186080020800c0700169c802a1e1498002408002f532b9008018481cd0005408065c5000b48801011c988003c08001330361b0802c080483101c3a8802401e170002e2998d4008608000e308001750112a9002e08112ed00227480503487e4000a080006b4f7838803e1aa3d4001c030a5c00f00800cbb6901a48068080986f00949c829a,
  0x204abc0068684b0c004208017bf00329880340828a110000f080e003a3f000460803ee700258c80867a8958000a080517102607c800e0804d95000698810e08002d700815c81b40801acf02843483e00809de7000e9c80ea024d9000b2069b4c00420996a800c8096b3800fa08080e100231c800e083421d000188800a08000df01eedc800808001cf14675c80160afc98002477d9f0001aa23344000a0800af14c21f8802608010b10043dc80e40800067080059f02b3cd005e219c78003008018d7004ae8806c03eb20002008001c1012e6080700800971314880804a080460900106c806a0800925037548801e08007eb01dfac807206f9d8000c0f2ee0006c6c124800140800191198ce08016083ec2d000294808a080657d000ea0801e0310bc0048080b657003cb4800c0800b9b1fdbbc80d838fcf40132080a0db00ca98805408020b9037b00800238d04c002895edf400b4,
  0x2f643c007a212de80046cb5c1400ccaa244c00e40800599003984810406bdbc00f008016db146c3c847a0402200004020448000c0800223035d008014083772900015880880800d8d1319888002b0fbfc005208018b304eba080ea0801639019854805c0959517000014803407341c001e080475d000ed0801e02e4f4005005d7e40048084bc6b00019c806c099e72d00001c80c408004a301472481a005dddc00be08091c9000c1882ca0198b400320801cf903bc50802a07ee14001e08001e709ede080340ade38000204510c00060800f67112ad8805448fa400022067344001408017090022fc800a19f44000241d40d803f0080026507cd28805c080281f005a20809a0801cf30222fc800c05409c006e0819f3f001388803488afd000380835ee70007a08078338ef0001e080106900433c800a08005ab0094e0803e08016f90fc404801c,
  0x82a3010002d080546759180072080394d00a4ac8612080006b29a300809613afac006e78b7f8002e081ae990000cc811a08000e901aa18803201bfbc00766328f80002420914000a08000a308001b10fa501002c080d0130001288018025258001e08039fb00a7b48036767ef0000608013eb35011480883e51dc00120dda300014083b66f00005880121edb4c00360800277159db88036082ccc00060812ca100016080181308700052b2a4e4000e80ecf0003608b2d5100004c813c04df7c03da0719f800460bf25c001408000671b1f84c2d40fe9c40056523eb00034031098002a4d459400146c81f400540aafbc00b83a752c0038abf3a4000c080164501857480125f4e3800242214a0000408e0c8006e082667b000124804808011630ddf54805e5f367000c67701540024,
  0x8401dd00034480280800c890158dc800c090c54001e080085126fd90802acc498c000c080018d03cfcc801aa66c10003414d468001408002ab007820801e0801807000fa480120802e970328c0800a080004720d834805007360400820835f0b00034880180824ac3000918810a10000c5029a048120b44a5402820800b65026c008028a28cd0000e08052150276c4801c02ce440012070e18000c01d460008a0800c070f2b5c80440220f40070023064003008012fd017f1c802ab27910006c71cf880036073404001208000476e0b68803208003ad80654c810e0800151014d98801e598864000a04c338001e080136701953c803e08068ef002f00809608018c1007f64802808001eb4b5b74806208006f109cf40801e04d77400b80800be102acb48014260774002e08022e50020d0802a96113400560803d6f00d7908052080061f03744c80020800c9d072458801c,
  0x11f46000f8080025100aa50801e04a4d4001e30c98800280470b800083aa608002208ce23f000024808c20386c003c03a8ac001c080028716b9e480021e2f38001608036ad00f8c4802467a19c005008030370273948168373e1c044408153a7001cf482a0080d687001d54803007d8f40046b39b50005a0802cb3026ed4808408006830128c48024080383502c0c4802c0759c4002e080009dbaff18800e282b2c0028080de2900024c802608013690929c0804809429eb000010801e1c16a4002808011d7001494803c65a594003c080138737497c804420fb04007608001cf01a7c0800e085a74f00002c80106dbec4004a50c8d000400803af3009690804239c4a4001a080594d000d4880160805cbf00744c804e0806c9b0004b0823c78bc0800340813d33001b90801808016452e0b6080420803103000bac847408a7a4024e03af780072,
  0x80e453004c38823c0802a890014608046c1377c000e080128f0f353880180800419010e88805808009350019c880a208007ed0ada2480120800d0304e57080260691e4003408002ef09621c8036177e70002651608c000608000f102e4f8800608c324002e6d2bd0000c0a4d7800808c2f5800820801bef0214448050080023b0cd03c804008009071a316c801e080016f080058100bf59001a082ca5300010480d608000e9880938801806634800d4b149a0002808010bb024db080aa0800827b302f4808e5981a001924ee19c03060800fa30052b0840808004bd2aa9e08084080012507e9a8801e0228b4003e2fdc20001205eb2c0012080132d0052a8801608498b90002ac80080805a17000d84808a80489800420c7a840060080d247001a5480c611d5180064b28a50006e080184d00499c80280802429000774801401dee4001857d4540034176b740012,
  0x8001390279c08014021958005808000e308002e704d569010a3030ec009414df3c009c06546c000e07c838001c080d45f0001e080aa08002dd06971c805e0800c8911e7d0800e080368f003adc809c08010bb274d8c806a2749f800960801c3d1de67482960800eef01d77083ee092a67f00000c806e191c08000a080f7430001d480240816f1f0024fc801a0800517b5ec08802a080091d0e4e2480a888214c022ec928d800a2d00afc004008001c108001f300fbc500145b369c0058080259f035c048002083fd030005a88072080285d003274800a03e190000c0811135001338803c4b276000360800137020a0c80420805a1f011850801208011c50064bc80540803ee1004fbc80a80810a710001a48014081181b00161c807002103c004e06b0d0002a0448ec00b6080258d0aaa7080100804609002c108048058c800078080591701eb1080140a9258000628b31c058c5739cc0216,
  0x4dae4001802c184001408042c50044b480720800a7b002450816c326a7803200cfe3800102d8f2800540c40500008080008b08000ef0eb641001e080002f08000b515f89d004608000e34e4d28800e0809cc1000bec803608000d308003470141510078084380002e080051b0078fc802c081437d00031c8036d0ebe004300802849004200800e0871f8300005c80702674ec000e59e9b800180371c800282a625800f0080531d000498800c08005cb004bf08020050c90001208008f5003ebc802804941c001e1411800054a7bc380096080bb430052a480cc6cb6f4001e08097c300a158803c0801273031fe0802003c4600052080098900489c808c0a363c004e0804a8100417881260800c4100699480600f3944067c08004e100387c800c748dac00c6080003d663d2080020800d21044014802a1a4838003c404e70001e08031730156ec804045cbf4002a,
  0x800cb512313880561ef04c0034080018500fa148020080063d25ffcc805808218b70004748012080004f2b51508098080020b02774081440808d0d0046a88072a3270c01e00737ec007808001b70cb7c4802e0803c43004578808a1294440042026310008609576ed000034801608019310b8338801e081808b00009c8036020910007e08001011ef3e4800608001cf0afde8803c09dcb0003e23d53c006ccedbb4003c080008902f6fc83340800107080013901bb35006c0800287085a4c8104080020b007e8c802a0805fa10082288052080154100eeec803c034adc004e0800a5702a7b080660803fdd010434803808243f5000754801e40fe3800280800419019e188006432bac0086924b50003608023f9005e84801032e044000e08006470034488046080024b03d41c80620857b030001188214082579b00093082061d0894000c0804561026c54805a0801b7f003b088010071e38003c3a26c0002a,
  0x809a1b00020880180800f0b0a6e98806c0297a000760800bfb035bec80aa080052f0f1ea080540800ce5002bd8804e05e8c40084081cd6f000db480d808023030015a481c612bb980230082b60f00030881da034ccc00dc03c8040024072d5c000805c5c401c025a01c004403797c0016403f800020056b40002a080136726f7f4801039cd44001202ba58001808058ff007bd8806e0bf7f13000004804208342550001488040081b90d0004988026080412100224c8012084f92100003880100ebd28004e03f84c00c0080017502fdcc828a08003050094a881020dfcac011808aecbb00009c80c6076278015681fd8c00300800823020724800808003f513369c80400d044c00260329b00040041c70001ecd338c001e080033d0388f8802c080276d0324a081862a445c006002b2d40310028b240036530a780078,
  0x80898100edac801c081556b0001a48054080005308000597f0cbd003608005f3002dd880200cc8f8002a3b4404004e080003508000c1088799006c080179b002bd0842429f08800aa29e984013c09b9dc00e6438b30007e31018c00280800b1b003714800c0802acd000ad4802a0818e6f0000a880543b52f000381ab2a000d82488d0012c51542801185f3778002c08000e908001f704e651000a0800f0701d70c801e08023830f9c0080440813607000328806a05a114003612d548007a0221d400c424569401886935a400ee080345700c990808408014e7015a0883e0297ce8000436ea000018181ef0000208585410001ac80a0063c9c001e080474d02115080da08005db01198c802a570d5800767764b400020897f80006080096b91e614800c08006fd0086fc800c07d15c000408433790001d48018081a65f000174808c0800ef902239c8012,
  0x8064f1002df0811c0a224806f40800d79001710810e080045d009b1c80a408038e30023bc800a17ce0800180801f7500175880320231ac000a080e95f000270801a08004550056bc800c080563300ec2c804e6e68a800066bf1140046080503f02c9d080aa4c81e4002207ebe80078080009508000b30197890090082101900055880483134580032040634000402a6cc003e9f0010004e183ff4000a9ae540006008000e30745808024080012500f7f88030c7e588003c122ee0014c0656f80046081de87000384820a08001850f58c8810e3f1cd400083edbcc00e40801c4f00167c80c00729ac0072d19a5001447bc68800240800ceb01d300802212cf24007e08019c701074080360801ca5003aa4809c080a59d000174810208016b50095e880d83b5338001a08a045700001c8036080099b003028803c2ec9f0000c0805c6f0007a8802a,
  0x808c17000b64801208009a90eba28800c23d06000b40803e8700085880320801727001c6480de080259d01b6f880c401b210002044a790001c080094325a23880361a13e4008002ccd40030080f787000e248052d17ca800300801d63004d5880a42a2540001008000590a4e20805408001a51c39f880123c91a4001a156ce0004208024af003e0c8072080011501c508803c01ae40000a21674400140814ab300018480e80800b51003ffc80b408080ad005514873a080048b003368801c0801a511a08e080384bce30000a0800ad94319c4801208023e3099ee8809612d17c009c0801079068afc801a080badd0039e08030080035fc47900800a0800e570054e480141c43740076080092b6f2598803e2d1fe4001008017c9002c64803807283c00100800ceb0e928c80e6080fdf3001ae0803c08066010005c88012080ae7100325c803608004431ee18880640de1b000320804a0f03255480ee,
  0x950a9900000c80620809e27000500803c0802395001108800a9a248c006c080e44700017480140f7324000a08003290335a0803c024e8800600800043080008b37f4e900120802c2f070aac800c06167400c216227800049e65e000124793ac0048080124107bc0c8006080021d080022d00eb2100027711f4005408008cb0e2c7c80180806607000554803414786401ec08c6b5300005482d004c404002a08010f100207083381c3460004208000fb01e07c808808005650a2954800208251290000b8801c080008308002330379b10002083047f000674803008000e50130c48034057b04005c148984003033f66400120800e570a32288012022bac008e08000c1080029309b1190014068f6000b808018e50015f0806008004a9301470808c8fe7d80216177214003c0810c6900043c8012252eb00010ca5ff0001e08010af43e65480c206a19004481f3620012e0cdeec0034,
  0x8004e1003498808a02169c000808000ef080011b138f65004605866800181b4398008c08044d7042ca0806abfe14c000208006fd00c6e881600819b790015d8804e0803335000bf4809808051c1000574803428a4cc00240804c2d006dec80b608004c7020c2080840ac76800a0b7c918019a6f6cd400e42e8fdc0124136df401bc0d6c740296080813b003e30801e080b9630010048004096bd6f00000c807e0260700014189fe80058080184d00b238808c08009a90059c080340801aa70a2468803c023fa0000808003d12168b0804c080052700772880120800e1d0125648056080d4e70004b880287ae1b8008627f4e40006bc65000018bbff70005a01af8c00fa080a321009978820035d538004e06246400d2c69218054608c3ec005201d4180008212ae800ac0817c650001508014080015d08004b1016359005e0256740054,
  0x87fc5700017c801e08002bd8a85908018a91ec000423a465c00ca080127305ff88800678cd5c000e5000002a504b8c07080dba000080858e6d000110801608012b309422480061af568000808002e700ecd8804c3d8270001a66a09400ca241a2802120f6b3c029208000830cc420809606aaf401f2ac893000140a98f93000008807e3a105400880802c9f05e8e4805a13b25801f207203c00b40802029057f24800213ce28000c087b6550000408034080002f07de0880060883740018cbce5c00440801bc500f5fc802a080229f0744408012080035900c2d4800c0800a61006b9c8036080092f476f4880221db9d400445c4734016c3f1af400a408c50a500001c807205f8a800700800805004458807408002934664008156080164f1669dc80f6081a0e70000b8825ec494e4016ec9cc50015635d034000a080011900ce10803c,
  0x7d100001a080058f057c1c802403538400760800653012fa881140803b5f004d7080c8080b5d50049a0801e03533c0006cc302800240800841014d708036080026916ae6c811e173ec800322824f40064080005322a5ec80440800827002dac80342f7b6402b4083d999000074802e04d4d800140801f6701b1a0806a08225c5000084806804c55c00ea0aeff800580804997031b7880ea22f8cc00560469d80012254294007c0500f4004201c06800d40801f750078508070080061108008f500261100500801993000b5080480728e000240826b800e80802ce901da7880480800083080009503628902e4167530002e065b4400440802dc7003a54800a02b158005c0800ae51aa68082580800133040150811a03e144005a083f6fd00009880465f7294003c0801619001b54807e0cc5e8003c0800af100bd30800c0804bf100052880a2023d6c0134,
  0x800be15223f480a83f10c400160801dc5000c7881ec08003f501920081700800095080028702d221021a080052901ad9c80c60800065080006b7c7e21000c0802a0103ec888012d2e904006e08016190335d8808208028db00107481886aa8c400480f59b4001cb13c6c000e8602d00022a62f24002c0805b2500628c806608009e3018ef8800627f59c00ca080115902b488801ac65434027c08b3e67000094837811a4e4003a37def8000c0577e0000608047ed03a554800208018710159508052120234002a08003472787188072080014b05583c805a0819d170003008074025448002408762ef000050801608036050012248056080008908000d3177ff90024054f50001208710170001948096080032ba8f0a080ca080260f062b8c81ac09619d100001c8010c4fd1c001a080007108002e30459e10028023a3000082711c0018408004930a7b9880a47f867001fc08011050032e8800c10e8a00030,
  0x20430009008001eb00abf083800801edd0da0308006080cf6d00025480120800e5d00c2e08066080453100958480040800abd2539a4803e08020630007d08046081d201001824803c047acc009026f15400260812e870029208082b31f0c009208033ad0005a880165d9d8c003008006d90161048038063dcc006c284a8c012c0806a6700937481983582ac0154080abaf007224806c0801bef018a14800602f37000140824f07001028808aa546ac007603d7e8005c0834100198038900039c08084650025b8802e0800d0f02f97c802608005ad08007610036a10028543f90000e48223400120800517047810806608033cb002164806a0801ab905f9d0807e6f67d40032081259f000130809409ccd80038081039f000ce880220801b230073a480063340980024080023b1e38a081080c7350006008004d500cc308072092693100000c8018080424302ca54800c08008db121fd48008,
  0x8004e17d393081026c7e04001e0800f430541d08496773a24005008247d300022c805206222000ea082818f000a2c8110105cd4013056522401e80c37cc00a808006110b273c803009ab2c000a08001676e0fe8801a0802d4903b774804c077c7c003208001cf635498801e08f7073000014801608003f1006c608002cfdf4c001c0800d5500e124802a034b90000808001b1080031d039b0100526e43fc011407119c0036080215b00acc8807e080d745004e8481e208005a7363a78826e722f4c00a811f034001208038e10237a8802c1c546000101575c0000c080136900b1188044080017500d66080ca0e862c015c1bba8400720801b2f010a10803208006d301b05c80420dc348001247230c00420807bf10002e0802408e278f00002881d820000073c037880bc08014a11c5d90806c0808e7300456880540802047006650810607f8e40162080038b010da08078,
  0xa4fa8c007003087c04b80dfb04001e081ad7100008880600c554800460f87fc00240800fad001d4c802cdc264400220800c5b2344f880020800a1f03c1f48012080035902b7908024421c580040426e28004a0bdeec005a718dc0002e080033b008cf480420cdce00018214e3000020801e17000dac802a08002dd178438806416047000660c660c027020ea9400ae0d0338002608005110055648012062518002408003291f5910803c5877e8009c02cba000164cfb840098026c2401e4027a14010427d55c004602269801680800d8b817f98807e08001eb080033d00bd85003028cee4001a0808b570034488034124620005c08c908000c0801003002d7080b40805fcf0057b8800a0800e6b0276e48008080413300131c80d80574240004080027700b6c4806608255a90006c080321bedac0006,
  0x42c3c000208016bd032e40807804b6b00028036a800068259e10002a16ae7c001c0a2234001a0800da32fecd080300800a810917508024080075100765880b8080137b007368804401a1d0007c0800cf70099a8807208018fd03e1e48068b81a7c002e08079570003188056023a340006023d70005209505f500000c802608006a12db86080121483ac008e08001af0800649009ba10030c61e0002f0bf87e0000c080f60b005fa8804e048a6c0016082a455000cc0840410000c114ad4880821fc5fc000e0804adb002638801e4a224400300817f2100068c801c3fbc7c00300824b8100072c802030e65c0022062fa000320815f79002f7480b2081520b000108808a08000c7080015104536d002c0811e73000ae4801e080d199001bb080280800fd302ece080260800d1f01f0b484180f04ec004805eeb400120814ecf0000f0808a57692400020804ed702e7988012,
  0x800a97001fc880387473b80120076dc8007e0800bfb001564801c4c0674005a08010c10137d0800208001f3080028300e5b50144034dcc01bc080594500a714806408060d900084c8024080010f00de54806e08afd7d000040802a080194510a98c80160804789041940804ed1d8dc004e051fd800202e3808046e080b3cb0007b4813008000890208bc805a08193e700100880180800b3f0063a8800c0281d000360dbe94003e0800e59607ef8800a080011b053fac80620800e7d01109080180804847004be0806c04a308000408001d30c74408008080029300a0d0801c08007bb2f1d6880b60800a1300df1c806a0800de7095778800e0807d8f00343480060a1f14b00001080182a9920001e080021d0111f480160807e7300121881b60ee13401a031117405fe08029a10241b0801a0802cef01a4ac800c793984003c083c34f0002e4803a08006ad0fa878804a0735940076938898000c08000b58f3a00801e,
  0x40d980226080b01500059480c80800fa70218748024052d2c00224a2ad0000805ae60002a088e5c0010080153701a4fc809c08029c300069c80a808202ff00015c802a081d765000210800e05e10c00de08006792ff788800cc471a0007e1b4eac008230d92000ba082d7c0024080005308000650ac92d000e936fc8003a0824c790001d4806672c49800364c7484007e082c1590000608032ab1c04009008004253e32dc8042080244d0009288004080021d0800481019bf1002a080003505df0c804a080972500ddd8825209abbc03d608003fb0a4ad880d4080075502c050811408003d1139df8802208052190032f480300ef5ec001208061cd003f008018267bd0000208004816c2d4480a0081f909000eac8014c6835c003ccb75cc001e020ed0001c20641800322c0b34013819bca400a6021f4800e408006b944d7b0801e4c78140006,
  0xc314e800240800257073d4080380800151022970802808000a701e780806eac4eb4004008002835b7c048120080157f037af4800209f860003c0801051072778804c0bb350004e0804f750284ac810a0801229009620800a01ce54002c08104e70008cc803612fc6800d8ac3808009a06993c01b008006d30d2cfc82d8080098f100f9c80840a4c9c002e08002e7019d70805a0801f91008214800e081da0003608018b90f4c3c809608109db0002d880840802e33000c80805203ebec00780eb83c024608086c5006420800608029e30b65bc803e0803dab00ab88814808136c70004388078080c4b7009d08807a10d42c00ba08188830001308018025f4000a0080007f02f880803c080008937c42880080394b8006c08000e30540e0804c8e78c802b808000956c5c28800e08014a100b2f4803c080bd170008b48024080025900e86c801807351c000a08000a3080017f03cdc90044079970012c,
  0x5f5a401f2080135d0135788014080020b15e5d081422014d4019808068030015b480123fcca80002080dcc700010c804e0fee480046503ebc000e6d5cb0004c628428000e08003ad02e2ec80240807c6900026c804e28ffb800f63184ac0010087d24f00003c802008055e7000f04804236f45800fc4d44f0009a08137e7000114847c7fddc40028d4bf2c00141b6484002a0805b87002068801c0804bcb005760800808001910f6c70801808016cf03eae08040080064d2f20208042045aa4001a0806b59000668819801a04801e05c7a7800640807f4b001d7080383f1580002208017951fab1480786f8f7c0038777fd4001c088ea9b00006c800c084acbf000114801a0ad318000a081d3950014dc8048080059f00c294808408009f72894648032080214f001ca8807e10deac002846aab40200080285d0050bc81cc20700c016e,
  0x5fb08000e1c55a4006c07772c000a08002cf0069f0800e03c56c00dcb79bdc002c06bc6c001008015c101314c80320802c3500b6e08030080238f0b2880803c3eea080016100001f6013bc8014088a240058080033b2cbf2c830e785a8801b6c9d724016e54bae0000a0b92a4000c09368400320804061000730803008a490002e0800ac1003e7c801e080e329004968804411269000de180001d15f164838a0803ad5001540800a12080400300a8290b00000c808408000670c5454800e05dff8000a0802875003abc801847414400060800463005418804e0804a5d001a34801e08009a9cabf0082902fd1a0028c0800b6f014118802c2f5bd0000608d2c2f00006480ac08001fd009414802608369bf00014080222c0b2c001e026c40000e08196d5000554801806145c003a879d80007a08fc44004608007bb0888008192,
  0x175df80018080135700312880104397b8000206384400340809da9000edc806e080049da0c250802e080072700633c80a4080269b004b5c801e0804bdf015490804e04243c00183634b4000a08022a3006330804e429d14002433bb2c002a1f6ff800680d32b8051c0710b0000a0804bb30003cc800c1587240062080b32d00052080e208001eb050394809c03be74001a0800e75023ff080227fdc64009608000ef080017f15c781013e05a9e4027208007c302906080182c26f0003a09e55c0014080194900571c805808005db165e1c80380801625001ef480120cc890004207633400040b4414007a080878f0082d080040299b8007a08000130c74d482260305e80174095b2000840801387030e88802c0802b4b001f00811e080546b0017dc8132080b1730014a0801402b3b8000c0800277276ee0804808058970067f080180806d610005208064,
  0x531e5000160802e5700189c802a05bf500002672674006c38f18c00c40342b4003c080020b00e5bc81fa0ede6001c0080115f002fa080081b57b0005403e4f8001e04043c00180810573001544801e7d594000280e19f000d808026c9085440853a080328d001344804e0800883003ed0802a08020ef00c00c8006080032944ae10805c0d8bf8001c032760004803183000146740f8001208060110060ac801e033718000a0925d4002c5c8e34000c08042cb005d4c80120800fa10080e080c0a8d66000720801ec5001264827a03391802b408000fb08001df026421006a080465d013164800e68b4300004088e48004a518e7c0010080323500afd4815e082b54f0001288376080021d051354805a0801bd10fe148801a080fef30008fc80220800f0719a2e0801a08000bf0eb654804621af20009808055b700527080100800f672788b08014,
  0x800191115fc88042080010101fbe480d45f3edc03ca0f5dd800fc0802e2d0ab1b0800e0829a6b0000bc800c0800097063c7c800a080722f000ca88002080af2700bc3c801c080020903431480de804cf0000c0bbe78004a08003df01624480280804f63004ee4801a22750000040806d7300f378801e16854c001e094c80002c080067933c4b8806c0800035050ff0841808008c3006120804a080059f0045f4801608002cf1d8920800608131cb0004748078079f2c000c094c2c008408055fd01bccc8018080094f82680c800c0900240026028210007e08011a7003a04801808002dd020aa484ce0d8548002e080205f001c7480300991bf90000248066080122300516080180801b47000ab080208fda90001802d440001e080127d00159480d8461234043011cd0c002008005811ee9cc80640803d3f01512c8042b6a288001e01d934002c29083c0010027bdc0062,
  0x11271c003e02d2a800a21c130c000a023df0001a080011902483c804c0811cdb0002dc802c08050fb0013dc804008004cd10b8ac80200800e750022548004080169f03f98480d201e84000140aa318007c08002b300b2e08120b200200288081d0f30000908036081dda70000fc8050084ad9d0001e4800608a508006608005bf004cf4832408098a700286c818c96196400c6252080006405a2b80042569f7c00240800d8114f3ac804e0800da3001f5080385a35600010080099b02b5c0804a080038b1a50e4800a09de3f3000018803604ec0c002c08006bb0e0b9c801c08016ed2410448104241bd4001208e9b090000108018022ac0008805d5d0003c08090070001f88020080d63100624880a83d6658041408009ef00238080100801d890aaca080020647e4002a3e0e88000a423a2c000c2511e400120800a81001c38800c0803bd70685e0803c,
  0x8246f70009fc803224c178000a080045d018e4c803804b08c00360805ea5006a5880400800871046db88020080254f0751e880b20801b0518e964802c18974c01ec08009fd0030ec847a04cd60023408018d7027fb880183b95a8007003310800442fdb2000402c6220003201c054004c0802a8b000e04802009f6c93000014801c080467900042c8018080163d038dfc806c0800f6701ded4800e05c638002e0801039002454804e0800b15008c70801808006a30800949002521007e34d5740014082fa1f00007c8018100033d01e3f48016043f200006037974008c08025cf00fdac801c0c7c740002080502900118080d202c77c00181046e4006a082ee850008e880182d3cd80170080078b0e56e88580054c18022a07f96c004008024f70175bc805408004931839e4803e08000b5020dd080760800c110218dc804e034f080008353a98000408984010000308006,
  0x4749000266b5e3400828dbd60001a0800b890023a48016080016f0b2200808c0864d6300002883f00800623aceb1880ac14e650002c08000a714f498801c0860c59000060802a08002b30250748054060084000c08029690510548014bd5b64001e080e161000208804608003e508004bd0065f500320800a1f022d0880de2670ec011a08002bd080035f0054e900e2d16ab40044019c4c00ae1a8d6000160642b40008278dbc006608006f1003478801008014bd26da68801e08000594603d4803e1a1ac0004e5cf9a400048a89f400cc08006bb003f24800208010511d65008084055ec803282c92c80282029094015608001c9080037701174900300800a3102998880080825d35000848801202b0c4005a0804a5d00775081f6080052f328b9c801e100017b03cf788020103a78006a6be5e400180805617001c14803c08004e101f8fc80200804eb30005d4801c092214000c,
  0xaf6f8f000008800a08235f300069c80562ce1d8001208026f5007d8480f00802b2700083c80185194ac00244510840174062944037e5ab13800420800137461374825c087c84001e080e34d0051f0805001a05000e26aa25c003c08000c5058fd4800c03303c0024085b19f00011480b608011a7000fc880340801f0d0010208066080e94b00015c80c6022098006e08021af050e1c806aa85a1800840800107070e908014046438005208089d1001164802a02ead0000e080f7eb001ebc801e08001910097488024c946d0007808184c70009e080401a2ce00036080f47f00035482ea18c1a001440802ec1000e4882f4081023d0001108196019fec003c080028703a37480b004ae34003006398c002e08aa2010000308006080010d20c39480120816235000240803608077ef00069c806c080026902a24c80e6089c8d7000050802808005770c48608002060c140016,
  0x23a724037e299bf0019203fde40046081b7bd0002a0801842a1700024d912f80030080059908008cb00334900121024bc002a08000bf10d4f080c6088fc1b00012c836e0be56800460800a6708d92480020834565000578800c3ddcc0000c118958002213e2f4007e08040f90117188056064d5c0040080074f8b31f4809e08046a9002000803a08000250bafcc80aa097ccb3000028800a080020901ad9c8012080d1e3003600800e4b69ec00820805e45002e20807a1e17bc0018080188f16bde4802812090c0072080085913dbc8851208018a71a78a4803a22b6f0002008609f7000050800c163d08001008220610001c8808c08001f708003a101852100100822b83000240802466172801f813b1f800d80800071047ce8807a08006f149a29c801045cd44006008001f7070e9c808a0816529000e70809c01a538000c0804a5700276080020804c73001a8c801e08000e3023660800c,
  0x696680004032ca00024061968000e0800a9f1611bc800a080108720afd8809008e49890000188078430c08000c08005290335408018081219f00033080600800557d786b0844008004cd2414f0814208000710735b48048080025901d27480081caa5c00124d9488001e08804b50000ec80240cd1c65000004836c091cd7900001480b208006470f6df880360a3991700000c80840801f990009b4803233f1700004080927d0027a8807a080b88500116c801c9dd22c001a0239f800120802a890013cc802e107ad80060080109333ac68800e025a14001803b6ec001c08025e104ef0c8066080010f03e74880480e07480092396f3400b208005cf0088208092022ab4022609451cf000030817601d7dc000c0800f17002b848004229b0c000e08019a30028e880704e5a480030080187f004968800e0801813003c9480b231684800200809f8f00513880520802605000f0c802c,
  0x2ab290017e08094b500fd7480183232d4007221a62001d60814ccf000c3481b4080396b00525c81b80800bcb0405bc800a1462c8001808028d5002538806e08005fb01ef34804e0b73e0005a0801ecb042a7c80d6acc20000360203f4002a082a6310003c0802a081cc8b000084809c16ea8c00f20800fd9001270808a08003d1c6d714800c0813b11001784800ca3ac2c00ac02e62c002403c0b400aa574d38002209e857900000c802c02136400184285ac00969fcbe000100800119bf80808002d1115401a408000c102eacc816008023f30503648380080657101aad480fc080091d007c4c800a0800017207df8803e52a6a4007608028310087008008087710005408d6e8002e05d48c0014675db4007c0d02cc0038080017558812481bc510afc004c8cc3f400600802cef0010bc803646026000380b8af00024,
  0x816ef10027b4804a1444b800be083511100008480020802f0b098518800414c070003808005a7015f2080a8080efe900295081d80800a8547aa2080e481c588003e087c4210000748298ae44ac01f4080003d04a53480be10d4a8000e278bc400880806f4d014c4c800e9dfb80002e08026dd07c854800c08003a901a3c4801e0800833010ef0804a08140dd001814801e080035b02b400815ca7282800062bbf44000a0801ec700799880480b85d800260800c8314d4f4812c15e81c00ac08079af00021c82d82f573c013208002770645e8818008013f90f7d3880c0a1b0a8007c091405b000030801a03f14c003407ac34001204a1f0003c080049d1ffc98801808b4b8001e18b37c007e08043cf017070803e1673b40010224394010eb84238006008004a900718880681a3828008408001e74e1ba080a00803ba7007da08086080e323002d048012,
  0x2193800520801039020c7c80bc0b8f6ef00000480420800dbd004d688010083ee670000a886fc9ce8b000302c0f100012093829300000c80c80289e400180ae064003015c19c001655ff20000608007db0380dc806816c99c002a0368b00022056e740032080085f016d388034080177b01ffe08026b6c83c000a080024b47d000801401ee18002810000439549188020080047f2a32f880280800089309648803c081019f005280807208003054c44b4801a12d6a80108080010101a908805eb895cc06e001b764012c0810b55002614802804f5e400426b92b0003c05a9180024082cf590000f08014080457d02d848807605f3dc004808003350069b48014325b0400d20802e79015b808040080254b008d00801e0835f2d00027c80060801bef0057a8805409215410000308012080015d080033704f3d540021f5fc8001c0801edd09b130803208100150028f48010,
  0xacc70007e080024b00814c8036080062f081fb8802208008e10938f4802a0800c2f27a290804e0806c91006aec802a042cc0003008161270016e080200808023000460800a036024000e0ac97001d20802f810156e480440817803000a1c803c080531d00681483720805e85010ec8819e1376ec02b826d8740052a0a1d800142a9710006a08003d7005cf4801e080035f01f620801804743000020b9434000a080002f100638801808076b5012ee881040266e001180800683567030802a0800209044d54802a080337f0257b8804e2028e4001e0800071027c90805a0800a3149e1d4803e74b000001008036070007e0803ed73f84000aadfd90003c080011b1696f8804e34aba40018a0e264001408000e30f763c801e082330b000388802a0a8c2c00100869ac00149b8bec00d008000490b219480420800a6f01b9788026080033505131c806404d70c01d6,
  0x80ac450013f880085be958004c08085b70028e0801a08c68400e208006ad007b4881800824643001128802c062f300048080f475002300807257fa4c003608003f1730510802201bbdc01140217a4003608007db15a218801a4852340054890df4002a080f293000ba880060800377d131ac80180802fdd001a5c800608bab110000a0807c080051501d748800e080177b04c49c80100800f95003b7c806e3ce3f001ea0aa6a8b00000c838a1b988800660801733004e3c843e08646000380800b99023170803603011c00220800ad9001800800239b114001e0800373028ac080541dfcc80034053250006c080096b21a9c880140cad90000a0804c0d002cf48014080112d001724802421a09400120804d2f008cf8803a08209c30000b48044080163300596c801005271c000ea7a37000040cacf800e60805fe70008bc801e0e71400042080062300a2dc8006,
  0xf125c00be0589f8006c11fe800014080078d0036f8800608012cd03a81c8010081a6e700038480120800ce30013688050064da8005a0802afb00088c806a0c29a0000645207c0062639d3000289912c0005c080a4d1000488805402e960004e1045ac00a8080eb6300026c808214cc100020d4e7f000469cf2c4009609e80802e20438b4022e080220f004c388020946df800482c412800d0094ae801ce2ede8c003808acf3300001c806008001c9132754802e01a040003608438950000fc801a08008710384a0804821d990002e9d505400920801cb501285080f6080065300678480a8080346900e3cc80a00802bbd00b7cc802402c25c0026261e000118080296504dd9083b4080015b0281b8807202381400bc0809af70037848028b47614001a080003d08001917093a900960416fc001608005cf54baf08054,
  0x80564b004ea080244d54d8000608169d300055481620dc6e8018a0800f43048ccc817402f70c0006080122b0043808018080035508005990067510008080619100a940801203280c00ae4fc3c0003a080cff1001b548096080055d0f98a08012754824000e13112000facb4cfc020605aa60034608008a579386c803e0800751663e9880460801feb016464803e0804021008b708076080022300c12c8024080297500264c806e5b48400004080002508000651cb0190044080244100d2508012080157d0017ec8018082643d00100c8094080002f080009d0da03500120800139052950800e080742d0008b4804c03792c0096081dd9700033080020800fd300143c80e4080026b08002d700e9250028081cf010006b480980cadb40030080147101bd1c81c8a526cc05760800c07005d088048080205f001ca8802823e3c800120801cf30007ec804e08000ef0800377075af9005a080d2c70034bc802a083bea30000608008080e159000190809a8f32ec0164,
  0x808803000484847e08003fb141e1080780800a1f039d8080320acb1400844dde840010080103d2f439c805408000470bc334800e084524b000070801e476264000c01cad4001808012df0017a4802e080003d08001190aff51000207975400e208000ef080045501bb290038080038f14463880062aa01c00300800fb5001c3c8016080006b04a880812006cb40000e081f98b00029c80600807b5500052c804217b8e0003ca02728001808011d1000c6880f4043650011408972c70000a880ec92d170003c080a309009118802808011a102ab28805608003a9006c5c801c5ef85400a20803d3f037aa0802a080014b00d01481ca08119cb0003e880d00810b79002598814004e6e8000c0800259006040802808007cd89283080540800529016d5882229d0f4401e208521b30000408148080f7000c05bd250003e080f121001dfc8004291a5c000e3742f000160810b5f000504804201a9a00020,
  0x292bfc009c437d2400d808bae8d00003c804a0800f6730bb8880040c8c7000183d15200062080009d3b6924801c0b1354003e0800815451ac8800408001c9080026b007f21005a080215903ed9c801a042608003009efc23000008801608003130b9154806e0c49f0005a47836c00b29f74b800200813c15000988821008135b30006588142040b3c01ee080121d0034e880066a7b24003c081d15b00008c803008001bb029b64826208025e10d6d70802c129038004e04216c005a104cf8006608003d706155c804c08020c300255c8014740d2c000608016c300c050801c080040902a94880300896d5b000078804408011f50011f080100802851001dd0801208001d30800335012ccd003802dbb400280813b2b002b8c80247c5f84007e074dd8003207531400460806571003f4882ca019aac0104156794005e08001b700a260801408002a51ec6c881120fd4dc0014,
  0x21e580050bfff1800fa08003a1005d84801e080483d01e0788026508e7c00101a31e4002609179000480800151080036d05200102ec08003d70b34a880d20803c5303fa44803008021b300c06c80d208018b9207d808458d8f670008a08001851bf72480308be71c0004080148d057414800808003fd0b33bc801cabf5c4000e083aeb5000490800c080179500b8a88046083f761000144804208000e9079f68801e0800449029bbc800e040490002208ec00500002480ec0800de5007964817808000b30215ac8122019d200028080004905d750800208014b1008204802419ac9c00825c598000480816009001d1080140800a67003958803a082372900006c801a02a3e0005e0800049080094d03b49d0060164ab4009008019a302a5ac80360801e6d00b32880d8083e41f0000488060086bf8022409082000825dc0e400b00bafdc00a65ca6f000e0081b3470007908168080007f08000bf04c8a10226,
  0x801a35014c2080600883bf9000020803a05835c001e11e350015e1a77ac001e8d7768009605c6b4024c080067f050e9c8226111d68006648639c0014c50f0c002e732588021e080064d0057bc80ee08006fb0020408014080fee90014a88016080033b012d2c803c0802ce1000654800208002efc0cfd0800a01ebdc003e08000c1080010f086621004e0445dc001e08023a70054088048190798004008000c5080044901b6d9006022e94800e62cae6c014405d9d40142053ca0003238ef64003a0806631024228802a11664c003008195bb000bdc801a033fa00064022ab80044081357d0001f0804806bfc0002808002e70083d08210080001d0d55d08264080bc3b005ad8805a080041b006c6c8038023104003612e8480042080015d0d163c806608946bd00003880480816d290000b8804e082e871000164808e179fa0000880ee10001c,
  0x80044908008db003989002e1ba7040002397f88000c080229f008410803a21fcb4002a08045110086b8801202ee3c006c66bab4006046fc7400080851637000224803c0ec11400b20802fd10010e0801408003a900aca8802a25a5b4000cbb07d400b2036dc800e60b90fb50000048016080002f499a1080c60804d81001a948002080146b0115a0809a080010f01ae4480fc24e2bc0122080010f1ef23083a002c4f002ac0800233c78c7880ba43d574001408007790e584c8016080277700a05080020d298c0006023d40002a081533b0000dc803c080854f00be6480b86ee56c000e0af5c4300000880481a2688006c193d8001301418a00030164f4000960335f4000e080239503cda8809671959c0030080007101f834803c0806e150002b4805a01ea40001c081f849000258800c080010722fd70801408003e504338880fa08028d900078c801a,
  0x8003f1006c048100059cc40036080727100117080623373f4009a08027e3008aa880306481c80150095a0f7000018807439b35000303fe89000460800eb1044274805a08001b1147c908024170dd800363f023400a8a5594c018802c47c006408000290ac07481b002607c02fc0809faf009f34801e4a44000022025a4c003c13f6ec0042313a40001a0804a6b00429480240917d1500001480b80322ec00540807bd300101480fc08000bf04fe0c80020948b0001e58ab540028080856f0002dc806e08c7380114080295d01a9e0803414be78000c087f615000060800603f8c400740803635000efc810c080013d08001eb02beb5006e0800989002338804c0efee00174080026b34f2d880682470a8043e080082100b0a48168b95d0c014423a6d400040800151080026501a55d006008018d1000d74804208008710bec08800e08070bb0006448012,
  0xa9e00002a08006830034148072083e7850002b8802408018eb00888080440802ce1026618809406bfd001020800b11001df4821210dfc80264044de000e808011390ef49082180800dd500a7e0800608003d70197d4800a080dd7d004140800808079d50137f0803c080146f001e98805230d74c0044020114004c0218ac00ba08000d3080069d025e01002608016c30029ec806c041fb400402580cc001e08001eb08001f30083a100122eca9400c6080006b787710801e3a08cc004a0b146000c408173ff002c88801e080127d007cec809e08335410004a08310020b8001c40c1b58000a08000fb0800529033265006e08008271adb18802e08ad2c005a08000bf2b82e880d476e3d00120080098f06a9f081f20802e790156748004a33494007e07ed980002279fac00040e34b4002408026590042cc802c08058bd0049cc81d2080281b062fe8800830a7a800060a136c0030,
  0x80e1e50006488092097da400100871b4f00003c8032038e000030080730d0041e08066080013708001bb07c9850046080006508000a7052699001214f91c002c081363f00016480a60806a3700dc808090370f20023a17dd5c000cc270fc003881db34001e141a180052024d8c000c022c14004a080004908001b70317a9001e1f04fc0048045074001606e3a0005c01c6a8000a0800b57001d1c80080ccb2bd00000480b28df36000f80800bcb00de1080660810f0700015481180800bf50070bc81f408083ed001f04827408002bd1005e48236080160f0634a8804e08183b300047c8052081f7800781ca8f8006c080259f008e5080606b42d0000e080151f068bf4803c9fd9b4006c3e13a400361119c8006408006a3d370d08042058df4009e01d5700004066ee8005c080d7db0039b0804e0802e370005e4803c08b2d5d00007c80a8080052908009f7002ced0016,
  0xb77384002a08004431d7238801c3ab2400026081dcb100061480420803229050b30807c08cc20b000018800e36e8dc001040d664003c21feac00540800125012dec80b406a9ec002a04026000140800a6115d3d8807e0829db900006480360807d8f0031d081f0084b70003e39ca6c047ea56a3802240804285003c50803008020b900319080060802921002f0c80b80801b830153e4800e080025108003730152c900345a57f0000808001cd2167c0802e0801f51027f84800208000c508000ef054ce10066480614001608009fd05c5388018080049306cdc880240bdf3000080329e0005862e530011a69b454013e08000e30800175010681006e08011a501c7b4810c0800ec3000f6c8074159db4029e08001e73bf958824808024c5001508800408006230090908012080007f15741c800808057a1002ac480062193b000600806011009a10803601db4c00189e600c003c01c6f4000a,
  0x89698c002a2c0ac8001208023c9000b8c80160802ae30030a880120819dc90000fc801e0552d8007408007730066e08006bb72e40064080006702264481be0800f17032e1080ac080008b449cb8847615a55c019e0800ac1001550805a47b5dc001608000c50186f08008063ee0004008039fb008a60806c040128003cab90f0003608002f503f5dc80726f24c000b00d5560005a1017140042080017f041cf8800a080f961001374800c0807af50002c4806208007090032c8807051f46800aa08002f90061cc80ac0da3dc00323b47180058020718000c08015c119188080680806b1100211080de080204d009c7c81a2065cd005d8080186727e900804c2a1548001e086b5eb00012c802a0804613021468801a0666dc002a12f43000460840b8500003c807a39347000a008007ed143850800c080128f013ab88036086887500006c80020806157000de8801e,
  0x80b4b500135481661a9310008a0802b3f00e66480e608017e10156d08012080658d00022c803c08027ef00e9a4800643e218001c080259d000ed0801a0811a790009bc8022080127d026238807a0807973000724804e2b3598001603939c002c08106d90014ec803408025190da0ac803c0fec7c006c1e35040072080181d1cf698806c080015100fff081342465380216085385500020c8066080150b002690807c08021950006a88042080a46300246c801203fab000241fe22803b0449a98035408000df08003b90151a100241544d8001811dd58002808001390337f8801ac1b0c400280404ac005427e04c00120da088001a0a8a6c001671257800300755e8002a0801445029964800c0800f6709cf248014080055d5486cc815a084f49b0000c080fe0a2a34008e0239e800189fcbb8000e03376c00d004e71400021002380096,
  0x8001370e4e80803608012bf0115cc80ae08031c70004788196080671f001c148236280000569a420c342231d84001805f5cc007c0316d4005072371c001c08053b9004d1c805a08000e508003f105b9c90018080637f0014888018100002b52f8a880564d4a0c007e0cd5a0008e0bba3400e4080055701fcd480bc08035b705da94801607834800140a6310005208001c1080030102dd150050088924002e0800161102db084e2077834009a197a78003c0806a87021060800c0351a8008a048354001a8f8ac00016c4845c005c1f70cc00de0374e000060801a0300e77c809402106c00663eb020011608169f10001dc802a0e70e0001c1a8788001808020630a0f38801e03fa7400bc0800b57001a5480b210bea00020049660000a97c05c0048071e5c013408024f70107fc80cc0803d850122cc80f408001b707464c82cc,
  0xb9d174001820955c009005eb6c000608e6eeb000048804ec139bc027e080051b00fd7080300c08b0005a08121210001ac80047c9ddc007e0de4c8000610290c00720811ea3000498802c0801cf906f710801208002a505e6dc804e0313f0008808000470800347126f01003c08003970dc608802c080a6cd0012b08048080bbed002260803a08005810149ac8060080059501f08c80f6080166d002580803c347178000c064fb00062080169f043a44801c080049d3096e48674081e9670002bc800cc4da8c001c085c90b00003c801e08000953d518080122eee6400b4081d9dd0003b4804866a0bc0030081c5130003cc80066f343800242f481000180800529625f80804a037cf400161800005abe34080143f81f8004e0805551001a74800c080046908e544803a080035f0bdff0809808023ef004c40801274c2ac00340800cf7006edc805c08034d30108ac803a42ec580104,
  0x8004b1005e80800e05f5ac003c6399dc0084382db4005e08006550125b8809828665802440824ec90004b080a815ace00162080033d42a8cc803e11cea0001c0813153000228803e2455e4006a07e978000e12e61400e40e8294001208000fb0800a6100e1510228080222b013f0080600828b550007c0800a0646d4001e5ea190002032285001fc08166a500022880420800527503d3c804207b570003c08003ad4a977880320800f2541cb3480a80800e21004ff480520801bd9006ea0800208176a70005248006080125f00cfb080be080038b00ad94801a08000430800119a7c8a101980800d8b0cc11080d2047da403f0185114005e081a1a9000ed080300800ce50570f080262e232c0040beb2f4004208086b7000f0080fe026104003a0800a3101da30800c080076d06acc8804489ad90002a085c2db00002c80c408082fd0016448048080065b625b6c802a080004308000890ea7510006,
  0xf5018007c0800133069ab0805a08001b7031464802008011453000d480e4a491a4007210b910011e850a9401aa2618a0004208000b5081eac80aa0800ce301fe288004080ec4d00204080860807271000674800c43b5fc0004080de4d00051c804a4bd400002a2a7aec00820819513000bb8802a0801bef000a74800608d4a59000048806e046f340036081f8ef000d0082c2080135d064c5c83ce04f4600070082e72900030081aa085cf7d00003c801e080011b052cb0802608008290145cc80d209b980003c453f9800340802fdb0005a0800808092410033b0800a044364003c0b724c00a42b57f4000608004d5143350804808005d5cb37208034c5a9d8000243cec4003a0c7d40003e01be6c00d20386e000220800257010b9c80920469780298081caff001638819a4fff0c00484d7d1c00fa01aa90003c080085f0071e8806c,
  0x21504000c280e24001e18000116d2630803c080141b000d98800808b7c80048614a68006608f048700005c80a6050e20007418e3d800d2080841300081480360803b2d0472a88034d4ee00005c08000e508005810144290042cc5c84000a08003fb0b4cf0806008001f304f2f080424515b4000808326a500047c804c08002a5506f1c800608003a100acf8800c081aa730016e0805c0804eaf003cf880243eed600040080149f0037e0802409ad5800ae626454001857342c00b408009e30516fc802a0802635002df083240800d8b00af98845c08001b1014730800c08022ed00b718801403dcf000120db86c0034080039712a5cc80922e0f60000c0800d55204298801241482c00ca0667b0004408038a70065d8800c08000e3016f30801eb53b1400487472cc00460864f8b000048807e08005d1043a6480960684900002080004908003550daad50052080059f117dc88020,
  0x8afa800426ea78c0072155e80002a08053db0006e480420816579001158800e080446f050bfc809608005cb004d60800408099cb000318800272e85400461f3a88002a0801915000edc80980800e7d2ea15c804e76d498000aa493940050089fb4002a08c2b97000020813c08000bf07ac8880c2080035534564c80121a618000340331c8009c0800a8b02c2e08192088422f00005483020800b110181a881f002fef8000603237c004e19df10000808000d30173e08022024e7c0062080028703a7a8807608044ab000384801e0800ac1497eb0807208000950b955c805608008590024e0804e08111fb00092c800660b438003008208e7000088801e0802db5000c2c802408458b900011c801802656c00940241bc00320801a35000898804008eaa5d00001880540c4ad0009c90dd5800300803e1d01e198807409361ff00001083720802fc303df04842c08e77cd00001c8028,
  0x83ae60000608013070bdb9c8054037d6c0058888eac000c0843e23000054801208000f1053e8080da08c64400f6080a1e300aca084f608761cb00002482421428b000b2080061f004f748012080038b007db88078168fa8001a8e4c3c003c0800c89015e5c80186f06d40064080bf8900024c803608001670c4488800801c8680004080041b11ea10807207df34000604482000b401ce480018801078001e9a8da4000c0800427008034803c03582c001209d7e8005c080015d080033b023d2100040e0d78001a080017b080026b02d2bd002a1f7170022e080315d01c55c801e0800313127898801c028ec00048081c5850002d0802a021fe4008a01c6380008069db806362133bc00b40802ab9002e2480821457a000060b52cc009c080832d00bff4804a0760d80088080001d08001375dc259003608051f500b64c80080800a7f001f84800a,
  0x801c1900ded880120800c3106f36c803c08173c90000e4806c0301740054067614000e4e39b00046080013700f51c813208584fb00012081c203e91c00ce38ef00005a08003b301b634838e0800ffd0d20f0811a080014b14e47c801e080ed2f0015c080389bd0b0003608004a902b36c801c04c3ec0030080044969cb04802aa0e948000886bda8005aacf3240090086bcdb00013480760800017080015d379e4940c2bc5d74007812031c0004080283d058a04808603bae000340363180134191d50003008004c100aff0809008062ad000d10805408247f9000128807c0835b4b000150801a18461c0028036fe4033e08044a5004e50802a02e504006c080c9e30003448162181fc0009c01c2b80040080044f004ab8801213f68c00120375c00018080011501eed08062080285b00d5d48052024cd800bab3a39c001e2c97d8002c,
  0x804d0f01c5d8803c080028108003770188710036110214007e2b561802360804c6100cbcc83ba081727500099881bc18a3100060105610009c080220f00f32880040801b23000ab0801808001cd27a500804e08026810224ac804808007617058ac800608018350013f8808c0e1a700016080010d0223bc80120800043080009d2ac121009c08017d501ec48803008003a9004a5880260801cf901dccc805417015c00580802719081fb480800800dab2478a48016d5ca0800200801253006788800a083c3310003e48042080008957e220802c2c0368004208001330800259029aa5009a0801d9900f0308012a49a6c002a080bfdd0044288168ae91f800c80800e2f00e4b880b20802c87001fd48030080080f04b8ac836808062270078bc806408003cb01e4bc82609b236400721245c800580828ead000798800608065ad0057b4806e01cee0005e4dad7400140c20bc002a0801d75009b08806cb70b900120080187f004f108004,
  0x80015b080039701109d00061607c8000c14ce900030080571f000df081d810002d70056408048080074f04fef08026080022301421c801e08012310250a8800a0800337835824802c04b8ec005e08008cb0cdf80802c7a62d800e8031b18000e02023c000418d6a4004e080042d0a4da880189d8888017c0299b0008862d360002a08005d10032ac801405569c034816bbcc022e01a8d801ae08fc14f00003c80120801db3002e3880664cb6fc001841d3fc00180803991010e5480140805eb702096c8018083f533000214800c0802dc5003bfc80780806a7b00121480e4080019101562c806608007610034488036883964000458e924001a0f9910000408073850007c880b474cf40012008001991455008050076de0004e666d3c009a60baf000b4848658001208010250050dc803608001eb198258800682aba4000808002dd04601c800a,
  0x804451020c088006c79c24000408044a100057c80060801feb0824b8801e08002a5080031300aa4d009e08a4c0f0000208016156da4004e05a0a800240849945000150805a0f73bc0078080374900323481bc5406cc0006085b463000048807225d904005c080122305a5a4836c08019fd0b5b1c846e08081df0001d8806c08001b7080026b008781000c080206301c6588006080100f00ff8c802808222d300111c801808000e32696dc800608005db002a308026473edc00422def000028080009d048cf0801264f8b400306c654c00626e4e780040080ed65000c78800605ea1c00420800b9300856880383cfed80034080c6650001808062078f8c001e080001db46680807008000ef00f420801e0814fad0027e4801e080080f002a4880300800d2b0eb1b88012080271701245c809c0807a5900ecc48060028e9c0260063c4c03d80b9a5af000004804c0802c230012e480ba080035b009cf0808a044de40014,
  0x800bb9042a98806e2b766c001c0800d870104ac806c0800dcd33e0dc800e0800f310010a0800a963aa400424a58a8007a080cbff00078480fa08000350e1ea0806c08000470541c88002157e7c006a0800481033c90803e1ac1c403b807ad0c03900b0c1c004a912770002a08083b10018c480180806e3b00ca0480460800071080025f07380100140309880004080c06d0015f0804a08051490142fc80060d8b9000be08019c700c5dc80140813c1b0016ac804c0a4d4ab00000c80248b86fc003c0800c772a6714801208010a5001650804808009f5041280806233cf74001008098510031a480425f5fc800020801a4d01344480c62029e8000c03fb9003960861eb5000064809008324fd0000c4804208001bb00f320819e01b9bc025208b95bd000040802e952a3400380800377149efc80760ce1d800180811b81001698800c0e4b40000e08184c9000bec805e1186980038,
  0x322284005a080016155657880c6080e14300039c80800801085001e64808e042c90001e0801a2300093c80380800277007aa480280d3f44002c1091b4005a19b54800284b1ff8054811d7d800104da0a8011c038ad001c00802e8500225080c6082a5e300021c80020800e6b045d608012080059f0200e4800a1d35f80002080930b00122c801208000a30800751018b010030080021d58b22080365f43c4006a080065b0106e08018b9a45000440802b9700147880049fefa0003808003971f3f10805807cc80001a081bb2d00013c815a08054c5001068803608097d90003e4810a04571801cc0caf8000f208000470800125044295006c08004cd003e6c8444d06874003410f6d4003c069abc007408010f310a6e48084080471700b2f480660afc60000a08086a700072c803605aea0000c02f238001808007bb13042880120801229007ac4800808097cd001504805e,
  0x1fc1c0010080007f0800445034d35000c080ebab000bf480480800125033b4c801e0800241123750826a080f6cb000a8c83ae0809d5b0027c0822875e070007206b70c000608024dd09198080360cb2ec001a70406000420c916c003a0b28a80018754a5800240800a850042308014082f29d00008880420819b9700176c8090081fae90000d4800a081f7e9000390803808002332502e080400800043080039706732100500802f6f0029008048055190001c1b571800200804531005398802a080062f0030f4807808003a1007414801c041c1c00aa080534b000668801e080ed41000a64802a080027700ad78802e09909c00c213b32800b20293c400124463100032080833500179c8646033b4000ba0803d750017ac811008003c70050448046083705d0006608042081669f0001bc80020804193001298803008062dd01c078802446999000284c94a000ec49d15800183a97a80046,
  0x8000c508001df0a63390012921f3c006e0adaf8002a08007370454ac800c0877fc006a1e5358000e144c8c007008025930062dc80cc17249400920df4b00114080ada500057881b60800acf005cec80e206a2a80014084845b0000b08046080326b003564800e302d38008e057774006808033a106226c802408006cd271a8c80300800c5f007b648016259158003e02e40c000a0800329004e78800c08000c7022c80807208007cf309504803608000251080f080420817daf001f8c8090080028d00d2fc803e080e9003a808069c5001cc0844a04d6140082080021d00d158805a03f3e4000e08065f3001cb8800c0801de109e24080280384900018047c40002c0820851000ce880107e80e8001e08027b90006fc803607e8a0003808001cf080020b07f911007e03474400462dab7800127a43fc005c4dde5c00063d1bc00054b742580012,
  0x8005810a6c50801202250c001409dbbc0012080009d038540800ca4f7f8003a5dad04001203549000c2080141b24a67c80280271bc001e080002f080003d09d38101041e13a8001e0800f0b04cea4835801f9a400ea08421cd0002e8803c080187f000fc080260834cfd000064823808059f300068482360805f5d00053880c40800d210024908008086838900008080100800f4d000f6080120804bf101632c8002085f7cd0000e880540800607609290801e05deb400060b76c8000a06405c00600800029bbef54806e080092b00e2b880580805cbf0003a8802c080015108001a30381b1001e08009fd01607c804e41174800f00801e2f015e788118080038f0e5f3883a40800047080007f5eafe1007608107cb0006cc80120800d4f00a8f081760755b4013639db4801fa08002d70299ec80520800101044520801808018b9013c50801803e700002c080f79d003698806a772f140018080b201001ac4804408051a300b1bc800a,
  0x80032922cc008028111c900038081a3f50002c08072080061107ed6c80fc0806d0d00fcf482f432b32404bc07ee540010081116d0001d4801e0286f800480800443080044900e9e900088e5028005a0802ea300539c8028368874000c081ab090000b4802a1cfc68003ca4c2e0003eb8918400360223e800700801e710127c8802a080415900a3ec80240c3b1c000c080029300855c80181a35bc001a0805a010139c0804e34215400220801237001920803201fb340016033b10005429e338007208000f12ffab48006080028718aab8800e080025131efbc80b2080011b00ddb88054264bd00024080009d0800125424c090008813208000a0806faf00303c818608002f9091db88270019f080188277d6800be080c0b3000c2480e608004bd0195e0818c0576980180491e78002463470000a0080fd6d005dc0800e24dd74003abfc85000c0,
  0xb3e700022081db1f00009c810e08003e502cdf080562f95f4021c140f8c0156172ca002f808002a5080032b00d59102960a16d4003c0e468c002811613c002c080010f0d3d6c800a0805b0f00a29080240800d810a1d78804408029ed002600801608017e901fb3c8012080170f000bd08020606950006a24507c00323b8c880058080a7650004f8803eb2558400460800bcf05a780802a080f65300045c8008046d0c0016080d12d001410806e6e7ed4024a0a21800290080139d0a76e0823e13a6ac00c801c0b4009a080006d0281a080500800a817df68080ca0800c070058bc801808006fb31d7cc802c0744a4001627949800140802ce1016310803c0ee378000408f9b950000308042080351d0011ac802402c31c00500863a93000244809002569c0010087edbb00003c800831c4ec002e01d3e800800a87df70000088034080096bb28c908008,
  0x2df2c0082080110508e8c0804a023e840090254d1400580800bb7110a6c80c0080067900582c800811d884001e826a90002ab67b84000c08001014dde5481da08005570128b0825e01abac012a08250f700006080800802ff5041960800415f678001a0b417c003408009e3065484801207168800020801369005b3480520bac90001e565d9400240800f5b0a9074803c08001d3163e9c80260801a110b48c880240801f0d006e60801c098250100001880ec22e8b004000e9eb000e608035dd00362c801e1483e8000608017ff018b44801008018850020dc800e666b000034ce1378004e081cdc3000084807801d2740024080029508003b902496d004a080431f00dab0805e064494009216147000de080df8500015480d208008dd004150800a06d77c004e0540c0000e08006f70057a480167ce528002c1d0c6000240396580024,
  0x8006071bba1c800a0806b230015d880540800199097530803808001b100f620809a08005f3031fbc802c076064001008001c101a10c801a0800043044380801e171d4c00a8083dac30000c4803c0ae55400060804e950157f0804208008a51e33ac802eb1d9b0002c080056506e73880104c0518000e082653300016c802e49d5e0002c1c69b8006c022390007e2ca0d4012608045bb003ce881a23649bc000c083b3b900018c801a0b02180016182f7c00543ad6f403f608117ad002fb88048b49df800989f0928001608b194000e0811c1d0039708016080337300300c801e08025f90009d880260800cbb00115c800608042b5012fd080e407bf3800d00356880014080059f152980814a0800eef00b39c8046080016750d6608026080013d08003f101157d017202ff1001760825a2f000314801c08003cb0f137480540800949004f5c801a080268f0259908034083ba9d0000488002,
  0x803335000bb8804a0801d41002554803c5c40ac00540861967000034805a08037f100053080a6336234018e080c07f0007d8823848d0c8003c080001d0800071af3b6101ca04f514000a080658f0017588050da3368000c08007b50049c0800c08001eb08004cf00a299006a08013af013884805607c95800580222d800c8082aec30000f881d81343880144065730005a0804d290044048056080009708000a303c071000608099fb002b0c80640b8074003608011d13da5b0801e080103d005a24808609174800460800f3100900c8036024e7000120b1d14007a0ad1c8002415529002f406cb78010208004e102b1cc802a0bc410003a9ee94400061170f00018080091d068b8080c60ac8b40102022590000208001d3080c8c805a080035b02ffa8800a0809ded00ede4805009cfbf7000014803c08004810a3124849608b52b9000060804a7875d4004608003df08bbc0801a,
  0x80254f00c544802a0a1ade3000008816008002cf438a988036cf750c000e080071314aa3080063a2b6c0052080010f05622080f00800139138a8081701353e000400808a6d00cf60802a0800c0b03002481a002669c0256b422e00084080094f192be880200b295d5000008804807a2e8001e3b52dc005e0b8ad0003c01bf480006107a2400320807169000308803008055510020188084d0f040001808008bd03b5d0805a03650c000408007c300d824830c0803db5023fac830008006b949c26c806e08013bb0341208048080163d014210801c0b0dd8000e080a2d7000c8c80180807f4b00bbcc802208000e30800223037ae901100800469006358810250f854004e03a7c800c60800bf500127c802a026e5800120803c6b00070c801604e4f8002c08001f70556c0800a44cc0400e60802969001820800a081a9a1001cbc80240801ca3000ce480140827cf500062c801c08e35f700006c8066,
  0x80564b01f32c805c08058a9000284800a080a9eb0076b0800808009070065608030080199912994080340295c8006e06356c003a68a1c8026c080004908d1d0806c154fa80042080037327016c8078311ffc00e208012730dfb608300080762d00162081500800035a76100806c0aace8002409efa0004a0829b090000bc80c43753540060d3d25c000808002b3163fcc800a7afca000320da86400102c39dc00021d288800a20827f950001648006082e87300014880520800d131461e4800c01973400260801eef026c00801e080055108006a100490d005a21da9000c608642d300013c805e080033b58fe78810a390cac03904d89c4009608005030056688076402a8c000602a510002408006f73304c8803202130400124320e0001649a994008c02498c007c032d3c011c1e83e4002e08512b70000308006080235100111c808c,
  0x8512b90000fc80140801a350011fc800437275c0030080023304c554801208001191c3b0080181b90f0001208591d900012c801208009250756a8809c080032b00ba3081e808001a5026d8080be0bfe5c02221ec54000e001e200019c0800cc70018a880740800c6d0015e0807008003f500bd0081920800b5700372c800608160730000f0800e0803b210026248046080da770002e880f6080094900a53c802c080111500280480540c27ec002a0800c11703c5880280840abd000078800e0276a40088058a34004a53c588002e08004bd028b54805008017cb02344c8004080189b00c87c80680810111003f2c803c081a19b0006bc811a0b63c8015408012b9000e10823008141ad0005f080fa08009a30570e48036030c3000300802a010023d0801413586800e408001915361a0810e89a9f401566c0968006a03e3ac007208002bd08002dd00d621000c08237c50001c8801e080259f03897c801208119ad0013f88096,
  0x2e1e000162d03fc00260812c6b0004a8805221620400de083d3f3000198801e08001250517a4c00c0800d1f03098480ba080007108004a9050a01004acd295c001c01d8a4003808001cf02648c81080804e17001184814a08020c5009fe086b463f4180004080443f0021f08008168820008e0800bb700d35c800805c0bc002814670c00480802c9f038f34800207d570003a08005270055ec806008002e7bf9ae4801e0844bed000120800c08009ef02a828802a08078070011dc80020800503012a30801008002f50105908054083b12b00046880240800745185a6080300faa4000841a5ab800200807db70027e8808a0803b1b04d13480e408002a50800373010abd00de08000b54e3c2084b0080000b186a0082c4080033d033578802e0acee4007e5d3720002008222910000e08010087acdb0000c080023c55dc00be080006503d2c0800c080393d01e2888038080490d0014f8803c3c8bc00018027d10002e,
  0x200b800600d6cc8000eb7e974006404935c002075790c0078b5a66c007c355134000e0802047004450802e0805f330003b48032080b69f000a9080044465680050080dabd0026388034062ac0004e08080c9007d04801a07c2500376080454900425480f20aace000767574ac00aa03cfa000b407901801200800b2d759688804667431c0212093908000c0806c5b0014f0803a080006d080025715f1a50014396cbc006a0800653c0ed00813a156c1c0022080004f157788801e0842ee300042c804208051f5000dc880200384c8000a0594fc000c080183b001974804808002d700cbc4802c0806a6900234480e2145cb0006e079684006c082155d0007848136081773500015081f4081774f00107881e00800fa7009958809c0800d2d1b065080040cf618004e0800dbd005d8480c6081e44f0006c080200801b2f012700802a080524500ccd48006,
  0x801ac91aab14803c080db2300025c804c080041b005904804208357d30007208030080005304ed80800c08000a3080036d02b429000e080f2ff001f3c802a0802327076fe8800a080052f080065300369d00265965880016a45a4c00120800be966a4e8801a08185f9001604804e0a6c6e900000880a0080b9a70037088030080bfcf000258817c0809b93000aa0828c08053830028088206080ae610002bc80de3514000150032a20000c08001d304f498800a02f5bc006c052b3c00420642180024031fb0008a8cd81c009219a5b8000456cdf000b408001b70082f8805608006470089ec801817563400480e3c74000401e41400501b99a4002e0ca5a800181d68c80036049dac00680802f110248fc81de46e8d0017c506d38015c0801183210da0809a01ab2c00800800f0d002314807008011150d41e48246080483d003f00810e080002908001333b4aed001a031010001c,
  0x207bc8013e080610f00294480720cf1b8003029bd7800282fd168006208342d10001248034080130705fba480480807f4300024c80260801981001cc0801c0801d69030528805483fca0003c0824e7b0001f880420481bc00420290a000e0083635b0001a080dc08000e508002ab013759052e084d653000324806815a3cc0010021e7c00620807f19000d2880c45587b000ae04d424004e081ede1000258803c0800841434d60804a08035a1000f348018081068d00455c8016080013900e79080840857593000048805609e9740036d60630007e080fabb0049f4802a0802e3f004880803a080008342ff3c806e147610007008004e1aa0cd08008368d40004cc68ef8007499fac000720d925c004e0819621001840804c06670800b607f9cc050408007eb01e7f483700826bc00a4082011d0005448004080127300c204804e07e2e80054028bc00026,
  0x356cc001608000b508001cd05a541003c08159ad00145881a408005d5005e8080305fa4e0003e0800f5300ab44805808199bb00026480ce04e8f80004067350009c081a20d00037880360e91fc0026081e5350000a080640800aed005898807a08043e70003748096b45288035209dd1c00c608020ef1401188068080201d00986880101e403800a8ad2ab8002c3de950005a083faf90001fc80168c88f00074080031dd7bc4880ae0524bc001e08005f300a150807c080153d002a4880f6257bec01040802b7b000c8c801035712c0026080187d07ac78800608412f1000374803608000e3080041b012281000608014b7124dec80820eb530007e25b5ac005c5f6fec002408001c903298c80040384fc001a18f658000c080016f00a96082340ca268029a0ce5cc033c080b04700014c80280804061001d7c803208047dd003e1880102867b80054026490005c,
  0x4992d800082b8f88000a0608ac002a5e6c80006e08002b3216434802a08000a3150cb0800c305b18000408010a301d910806008002f51b039080148db618000408000e505acc0803c02b6f8003608005b300abfc8002080010f36450880d611f13c00385b98a4016e0801efd02f8a080ae2511f4024c08193970004e4807608003b9230280803006a3e0000e0252d4001034365c0090089dcc003c02acb40008080004f0800251059a75002208037f1055c98801808000f1612a68836804cb08004eb5eae400180800133017234804e08e7b0001c0446b80024055dd00024080042d95b2a8800e08006d336affc81b69e3e400120080011903ac0081420fb2bc014c08888710000c480d00804c7f00113480bc18388c008a08015430714688010385938001808086a500ab4880c2080020908003cb00de4d001608304ff0002888018439a88000e,
  0x803fcd004778802e19c5fc005a0800d0378da58802c347800005ea3c6d4001e0812947000b58801a08007ed037aa482c2618d5000360859fe100006c801a0a4828d000010808213a61c005408157030001148138cd41b401880800a7f00306480460822a530003d8800202f4ec003c08018c100444480640800223029814800e068668004203add4012c0828e130004cc8042093cb4d000028803a1fec54000c76da5400480801ea103ae5480f608003970a8870801a084703f0000f480ea08012c104bda8802a08039fb002b0c8004ba7f4400060800ae5063240803c0806d0f004308803008004557a7228800e01e914001208005cb12e558802803a728009008005175f18b8836e080862f0001dc824408003a90750b480ce3ea59800180800b5d01aa38802e3f39e4009608000fb00f480807208003050c25a4801e0801bd70060608354080321500c6d8802cdaf7e000101c4dc00024,
  0x80061f0337d88042081bb5d000b6c8042019c30006408004091b13688596220f4c0004080007f08003e5062785000e080d727000ba88004080092f0067b080260801d3500100480640800cf701368c800c080139100c66c80382e4494001608053630011588072452b7400080a592c006601cad8001e02da2400782f1ab400120800115370ee880a25c55dc001008289af0004ec802002d814015009f0140022211d10008c086764900008881b4080399b0044d0829008001e7102f1080a808002e700af40838a0800e752aabec800a0800095033198800c0800065034800803c0801d5d004d58802c03149000060801231005bcc8028af0974001808c25c00b40801ebb007f148036db6030007a03ec74001c311cf4001e0800f59020ef88002055fb400b808086d10140f4805607c448004e1b9fdc00840805fe70006f482b2081109300064080162be2dc0056,
  0x80d2470002d0802c09eb231000008818008243130004a880ba08000f108001670632b5007602e7280282b25f2400080533b400780801537205c0c80880800eed08ace4802a080b963001b3080de080055d097bcc8006080357d011e988360080281b03c738802059e8f800060aafb400160800b8d00baf0801a08261670002cc80b801fd7c00140805e2100614c80241d93bc001608018c70020d0802607243c001004cac4001e08103db0001f8804408008412b0d0080700b0fa0026c0809b770004a883ac08013070cdbf0806e6c308c006a04ac40005003a16000a00807fc30178e08012080df4b003b348098145e7400040803ad5000cfc802c397da4000a0803f910509b880ec08042c5001340811e04761c0036080016f080074b00b62900141b2c500012080064900a34c8064080a4570020048074026fbc00040eb61400d80801a931ab3a480540ea66c013208284b70000a88050,
  0x8000e508001f3017971001e088dacd000054806e0480b8049e03e74c01ce0800be1002500801e095534004c080e1fd00192c803693ce40001e080760f004134800877c66c0022080181d07bb7080080a59a00024080a1fb001228802808008690028988048080b76d000348802a080206501968c800c0800053134844803cbd516c00080803079001834806c0b656c0022714108002404ede00008080008b08213080640800de70209e8808c0e8010001e0b05ac005e074088005a020b8c00621dd1c0023e0c06e4018208001f30166c0802252710c00cc0b453402040801a6b02a23482420804d0f008248800a0a0204900000c8078080448f03c204800808005a700c224800c020b54000c080144d001c24801c0815601001e0c8066227fd0007e0800017080018577e9bd40660803af3028038800c0801349000b70802c080032b06075880360807967000394801208003a100a8e880dc,
  0x7586800004082887d0002b880140803e6504cb50806a080006d1997c480260a759003700800101088f508002080157f023bc4800a031de8001a0bffcc000413aea400620800fd9051e48811e11420400060808ee70058b0805608000df011d8c80300c55117000004803c092fe4005402cc84008e080006b134b68800e083c7db0001fc80347093ec008a36d9b0003e16fd8c004e08002810088e880f4080094f008eb081dc97eff801ce0803cbf00e95c8064080028105d4bc80500800935004114803a0801567001da08072076f14008c08006ad03af6480b20800f4f016f808096262b540014080565d0083a480162e7400002424c9480038083b7d90001288064020e80000802b730002a024b74010c04fc8c00440e5dbc010c080020902fb148032035b00002410c7d800dc0800053353d00801e08000890800095070bcd006e080082114c528807c,
  0x699c74005808000a708001e70f2815001e071fe8010e15930c04b206f7a800600b97b8002e08002831c74e480080bf894018c0800dcd13e20c814a080f9410041e081da13c22c000a863fb8003e403acc00041258bc001877594400020800c2f0023e0803a080012509492c80d20802e930005b88032080069d0f7b9480160800e570b22d88018081745f0000a8800204c84c00700800047032f348002080051ba9d020806a081a9930000b4802a08ad2bb000018805c0800b5d3406408004080353300676880cc996d20001e0800f6700345c81f208003b300d20080d2c629c400486a5024046203e4a800080803a2b00bd28801e2899cc00124dde38002211c304001408009a9002d4c8024527c2c001c08043af01995c80140c29540064081a6ff00081c8114129b640054ac63d401e6080108505bf20801e0ffb4c002ca220a40006,
  0x80af8b000ee080223648b400060800e7500f990802a2f29d4005c0803bf500a5c4801602c2c8015c08036bb000660808a080079d047694805a080037708419883ec0692c0009c080002f080064705dfe90066038204004873a27c004608001c1ae9720805a08020e7018954803808009eb4a54fc804608000fb00e3d08044080123735b8688100627dc801e89552e80078c670480024080068306b5a0804808001cd647e908004080f95f000d3880240800035080015d144d81003e081780700011c801c082296d00102c8012082ba8002c080023308002e300ad510094080062f010248800c049f50004208002573dfb2480180804e0501cf7480123d8948001e852f3c01400800e6b024784801cd9104c033842d7fc0010086a0e70000fc80d801bf54001a6da6f0001e0524cc009a1d66a00014080033d0f5e188006080058f00c83c801c080018504c5b4800208024af001090801c081bbef0003d8804a,
  0x85aad400965a4100003a113ebc00de073d70000c0801e8f0366d8803e0800b65006b7480360801e89013a5080180803d1f000b60803a10000a320a95480120800d55047c28803e12ed1400ae060a3002c2080085100d94481223c88180034243f0000b008010a5197e6081260861b8500002c81b6080202700192880483dd24800480a75e0900000880ea1c41bc0004080099b0064a4806c3a497c003601b7c80008081f58002ac599cc000a0802eb10704108078080022d0912c08096021c2400360800b5d012ca8800c08405e90004b080900f0f90001403c998002e080016700e7cc80c6080091d87e9a080189eb1d0002a08009e300c1ec8012082fa1f0003188050080189d03f57880840af4f000884d940000a20a806c00b00483d40084262654007208050ed0125f0804c620688002a4229ac01e20d5ec00090,
  0x1c048001c080002f068fd080a20800ed10081248078080108511f184804409394400720223f0030009b69001b608000b508000e502f8cd042670abe8003a0807be900789c804a08534830000d0800608012b5002104800c364bec0046ca0080003c08000ad046b18800c08029c303d410802a0814e870017048060080001f08d324800e045ac000220800a6302ed7c80425fc928001e084f2050001d4801a08001df1c761880160800ae7002f3480240800a9300249c80240343a400680302ec000a0801369004cc8800609a1a1500000c80bc08011c5001dfc811a0668300082080092f0021b480800e8bc4005a0813bb3000128821c080041900a040843e08141b9003bd480d608005e700fb28800c080402b013e0080120805b3d001cec80780802bfd00cb1c8014080526d00eddc8012080010d01f360801e90991c0040080065b005a548042023be0001818585000a82bf9e00060080031d0091e0807a,
  0x822fbb0006ac8028080296f000da4801a08051890003e0807201e764005a63c688002808179db000678805c080134300398080484dde30002e01ba5c0036080036d00a218826cc1805000ca02f8d400e40800d8b00246c801a0807759007f4080240805a130122088024080095f25e59080e412c90800420800c410041bc800aa7a4b0002408005fb011f5880268637d4002a080336701bd2880722129d4004208002b300ed8080160806811001df480441a20fc029e080005308000710b1031021605865c0006080004774ddf8804a08024df0044cc800a08c9c7d000030800e1532e4002a0841551000140822608004a3469ac4803608001bb080028d034d8900aa082b3190000c4802e0802a25001f688152080283d08c3bc801808006d3d58ca480c002b4140072093b60000a0804dc900072c8024223a7c00aa719ed0001c591498000c435060008009cda000061cb16c0066,
  0x3c1080024042180000255807400dc0859e73000084802608010250d13a8800c4010e0006c32ba1800460800c770966cc815608132cb002910806e081f26700010c80b205ebf0032c04c1c8004c612960009001c5000006080085f010e9c800e089848000c030740001e08047b100befc801eab63080018146be8000c08004cda5e600804e045bd400a2080035f03c6e08054080370300081880b408cf3001501560d002201f11900050080040903a3d08018080004708007ed0486a1003408036d10012488002459bb4003a2c538000480800d4f389e50809c0a042800188d1a88009833fb380082080121d000c8480420a47900050080006b6dd71080dc655e78021e0801945004d848034054bf4000e08cf2ad0000588010088368001e080842500075c83c60802c87003390804815714000620298c4006c,
  0xa994c02e0030354037208006552472c0806e1d0b7c000a032c10002a03935400bc08043cf0531a4804e0e292800160801f7b10bcfc802a0741d800548eeb400006138624004e080098f0032888080090b3e5000028801608039a700d4c4800227ed98004e080226301ea3480301a6abc0118080157f1b885c80080801d7d000f1c8006160420002e08003fd00ecf4800e080a6cf000248804e4df95c010c2a867c004808321730000fc81a4081b2a700024c831401f75c000a08076b5000d208026080ade700c4ac80960801fa50051c88172680a6c006e4772d800220800cbb29aabc80de05602800e408004e100f12080da0809a4b00493480820802615009948800e485f84006a08008db0029b880c8080391d018ad8802a080490d000bb4800608005290bdc5880ba1e182c00120e4830002804d6a0002a08003e5138a14807e2d64500324,
  0x264aa80034569d90001a43587400ae20ea80006a087b00b000054806008ad49100006c8030080066500ac74801e0801b83002f708020080277700be30809008001194fa6908046080019101302c80480bd5c400b40835a4000e08022ed0a2650802208120790001ec80860806d0d000700802e53aa8c003204f040000c0808f2d000cf880580802867003d08800e0801d091668d48010083cd0900009c801a080187f1ad958809c080008314339080580800827001b6080a40800647036788840e08018c700c88c831e08003f1003f8080dc155b3800380800b47009028800a1d23a4000e089b1df000058800408001df0421e0803e0800be1314e54805808001fd0240fc80f6080290500196880140800dd3008060803c08004090073b880221ac754005a0811501000510804e08006410f5ba48036080048b0af6f880300800a75008748809e44e42c00045f10fc0024b4297c003608053f50030f0800e0813feb001cdc81c8,
  0x80098f0c6f0c815608004fd080059f002e2100025a41fc002e0201c0000210dfa400286f26340012080001d08001912334a90008080010f080026908e3a90072080faed000994801c0fce04000c07c56c006e0801e2f0020688024080085f01d3e0802e10218c006c079a9400320801ab91024d880de25faa4016e0800f47336170864c08194bd0005b8802a080169306e6ac800809d12c0042b1325000287a6820000c08005ad109de880a20809e510081cc8152080239500cb20803c0801c99008048800a957d740054d3bcfc001e09b490003008011a70c0e1080200791f00030587ef0004e12c0dc002a0dbd00001051dc2000240805a2900637880440800125080016f023811000a080103d454194801a1ac8e800c4082743d0000c080120801615004d4c8002081b1490000988028c09468001e080404500054c80a42a55dc056894995c026c080042d0a02d48012,
  0x1a75000040807187011b38802a08005db0e88b480300800eef26445c821835b67c0258080052f6ee0b4809634c558000a0800623004b8482d808ed5f500002c808808102130003cc802a080010d0436208014068f3800480800bc30128d88088096a9800240827517000090801808004c704afa0800e080017500bf84801e7b13480024036a00004c105828002408046330005a0801808003590096908018080028100d2c0806e07468c00ea054f700016b228c4010208001f7034320802a0808b910004bc801208005090695e8805a08014a100da0480600800dbd0136a4812c080024124cdec803c0802173000ad48014089b78900007480060fe750002451317800782cbca801c23d994c04a4081292f0004b48034a316dc003c99fe94009e83c5900010080012523871080060800c8919cfbc8062080072725aea0800408b9891000048801e0800ddb27cb34801e080166d008be0808a,
  0xcf5f4000e080154101c420802a0828ca5000094804008e9440002078c58004802c8780012080166d137b1c819c080fd97001f44815e08bde2100002080240b3d8f1000008804009a39800bc307fa0002a08000bf0ea53c8076080452b02a120803c081d4f10009d88068a226f80592023d0c000e08003b3080058f0061e9004c08000950800301017e810020080247d0158c080642bc3f800082764d800040800101131a60804208000830233ac8002080c3e9001af88006084137b00030480700800f9501caac804e08012c11785308002019ce4006c892e94002e082f01b0000a8800608012b90fa104800e18b8d0003699d3fc001808c1c7900001c800a08003d1049ec08032379a54001041a2dc01ee0881ab100002080ac080030512d57880ba12c294008c027c7c003408026810080f480c8081196b0029ec8042080038f2efd8080100b30a0004a0c040c0054080099b01a654802a,
  0x8528ef000288802a0804291010284803668302800120801ad500338480385c8d24004208012b90679908004071298000c080f4a30002d080860ba28c005a08fc829000010801238c98400fc01b194005e04b108002c11b720006c72abc800900800067023dc8801808016cf0158c88082083b359000054803608016db061338803e726bec03c001cdbc019808007d300334c8034080065525238480240820275000a8c80180818bad00212480500820ab30000f4801008018df001914801e08004eb008340800c08001cf0dc7b8804808030950015a8801a6ad8940004025c2c000808014e71e14ec81ae08014d5026eb0821e08002f900877c806a08006d32e78e080ea4285440024080214100a26c80120a76a00014122998003c08032b700d900801e15d57c002e09639b100001881260801bd1001bb481b80814629000704811e08017e9001bf080780801aad0c1c8080ba0851c8f00003c80a8,
  0x107754001808005f30901a4800c08005e79938c4802aba56700096080003508000430a728d001e608a18003c0800dcd008d30800c08003f50486d8805a0244440074047cfc000a4279f800cc0fdef0007808022e5002fa0825810b15000ae01ead401d00801d5d0200d480d8a9ba94022608150e90001f881ee4132cc000c40ecac00241dec6400160800517014850803802d62000229ea744004208006cd586cf8803e5572c40016024210003e03e68c004c3130bc001e7d2260003c082767f00007880621276b4004808049e10341d4800c0256f4007608016e5002490804408023f90755188046088c54f00005480d808000ef509cac848e083b0c5000050801209a9fb100001c83224f9f98002a080563900c444803e5956a8001075ded8000eacce44003a08004bd00b9b8801a080001f08002691287c500243d3b940022,
  0x88556500015080020314fc000c08008ad0072f48030080137b0013c4803c73454c00340804e2b004824807a0509e0008a0800f430069c482f825c11c015205ba68012076281803240800b2300b030802a080236b0027f480400801b590016a4805a0800fef00187880360803f4102585480060800035080038b05fd310002083aadd00006480221bbb68001412a9c000220800829036f6c80b40626ac000c0811861001cd480025eae280076b2ab7400123b6718005a8dfa440024080222b003ec4800647f5e00048067bf00024a7ef08005c0800067035cf0803408006f7018a08804e0b11d4019aa5ac58008a080244100085482ac2961c40318080243d00df94816e01d060002a120964002e3e32b0000603c69c00180800e9b099ce48140080027718ac1c802489ee5c004c4d4144002a032e80002008097cd0001c0800a,
  0xd97cc0012080b0ed00089880a008034450007f880540217b0017a0800d3f00759c8128080d2470023fc81d250dd380132080148d0a896c80203c3bfc00280800d1f045744800208bb70001c0800fa70014b8806c0804adb009600806e0800a97c6799c800a08006411a991080120801edd00579c810a04ae18016c0800097080020b1a940101bc019bd80026056284000c0a2334003a08000e9080015102ad5100207bbff00042080097101622c8024080011503cb5c807202b04000640800295072bb88086080076103ba5c82ce08009fd97e4b0815209ed940010234b4c00420800e570b9f28802008092e700d258807608005953b0574807808001330a9f748044066bbc0018078b3c004808010c11c4294804208030ef011da08040080245f00d6e080e60800199023d7c81ea1d3700009cc680b800540ffc60006c0e338801380803b45000888803c0800269b515e0800e0802479011bf4800a,
  0x33fc5400e00812f490002cc84b40efdb400020800347671c08802e08001fda9421480a401f594019608001bb07aaa880322407fc001208002e76d6fd0802e84144c000608003d1004f38800c08aafe9000090800c92e158001a04cf04001c0800565009dd4803c080754d01704c82f00800283005b5480180800ae70dae9c800408750910000548018029c940014085f29f00003480a6080085f04edf880140d469000a208199d5000dac80280800c832734a4809e162dc001740801709004c1880041c58d0019a08000c11d05ac806005a7e4014e08000e5019ec0801e081d86f00075c805424e484004808060790042cc8032150928004e42b53c00162000005305e20c02008b981900002080640f3e2801100e0d9801f8080949700404881c6288b1c00300d1574004a779b180054080010d28916080520803a130212dc800e0359e0001008000250f2d008002,
  0x80139f00162c80628034a0000c05ec48000a08072ef0003cc801a02fd80001e551a5c00060800ed10056a880dc08002ab376980807e0591b400680c7744000a03f5a000723c6c6c000c08001010d78d4809e0501f800660800d212f3b7c808208011452521c8816a0d08ac001c08008db00bf7c8044080405d02917c80784191c40034025a1c049a0818941000328800408075a101587080064395e400560805387006b68801c08000530800445064681008008000470800595034581005808027e30ed690802a08014b72c32ec80127c9fc8004a08016af02f53480a8081af8d0006048136080236b044fe8803c04c3b0008c0804b1f000a2880ac08003e501146081e2080993b0002d48004080531d036cfc8018ba1c2c001a0801d69001d50803608006c50ef2e4801608003ad080047f00edd9001208210b5000b34803c08001bb0302c4800608000e5072cf0803e01ca5c003c10591401da08e6653000038800a,
  0x6de84004806cd140024451254001e2a9ca80194080051503e4a081027c06dc00520801f0d011088801a6bea1400e20806d4f000240801808001610210f080060805cf9000ef4802404e3cc000c08007b500483c8006080ad05000f48803208264370004cc8052080ca370040b0803208c18350000148040185694008008000a708000bf08405d00e40986265000014842401e744011c08019a9040d5480540bf4ce10000048034080afb7004d1c80540fe07c006e0807441008f508078080ad3f00076080944a9ec8000c67866000080800b89060fb0801c080615b024f1880a20824d2b00078c80600a5084020a25224000020828bb90000a48034021e640080082fb0d00023c802a08047cb00278080120827427000434800a090b713000048801a1a1a7c015a08526005f004dc80000601c26400409c18240006080b1d30008e88050da43c8004e0723c40004,
  0x100005357225c8042080044f0106e0802408a0b47000078800c080024b006600802613674400660800df3002ba8801e0807bb30164bc808a01f1f8002808007090048a8804a2891fc00405fe4040014080751f00027480180c694f900000480e80587c40050080a22900172c80cc080006531bfbc845c0800829006ebc801c06a2540012080001f2538c0801e080cbb3000474808a08000ef0c573080a40801f99038a08840e060e8c002808001150abfcc801e53ef800030080003d080007f4a9be1005008005296be28080220800a7b0952448014080266f000ea4801c08001f70321cc801e0802527000d20800e080cc4d000d3c80a808003350800443004ab501683ed074011a0ee9f0003a235a04006c04d97c003c01cd04003c08006df5e158c8036080079d00e778801e01b35400440703fc00de11888801c239778c00240d6dbc0004080060715621c806c080478900393c803c08043b500098480e4,
  0x809aff003368802804c518075208007c91094fc809408006a105d59480380806227002a5c80100809bb700041480060800ce30079e080440818a5d0007288034080365300e3d0807a0801169291f8c8016080067f160050800808291a1000b00800612ad9c00220806737014df0806608069a30037ec80080800cfb0035b4802a4e3e800010019aa0006e97708400841ba754004e04b320006631dbb4026a08020ab05adc080cc0805eaf0075e880460800779ba1ac4806c080e40b003b7c809ea836080004080061f231f008024298e48004a6391cc03e40f2a940052080144d081c78801e50b77c001408002bd67dfb4802e0801b7300b9b880c227e7a4008e0800e5909349880260199fc0084080e869000e5c8058939d5c00240800761001ddc8036080330708a360800649908c002a08015170102c080489f1fb00024080933b0015a8809c080006108000d306237100b0304fd00076,
  0x8012cd006fe480b60801b2318b528802a080e6ad00223c807008142810000fc8012047820007e080234501dc948002080025908dc2080180801da7010b7080280800053141ba080740800e3b00a7f880ca6d5c6c0188350834005e0424380020122d98002a1181b4000608026d50297c88018081db1f0001d8805a08087a1013b0484e062a23c000459f9040012082161d00049880124e159c01b801cb7400a202135000940804df900dae880a208001bb080026b03fe4d0006080025f294828802a08003d1008bec800e06158800060800b1179d89480780803a630301c480640800ed500882c803c08007db05ee84802a05e3c800307c6398001208031c30040a4803c7f75a4002c080218500101c80840800b890016cc8024080169f029a7c805a10e500004854dcf000283079e0002a05aef4002c0826a3500047c804c05775c004e1d2ec000ec20b0d80048,
  0x10d5c40076080abf1000588804a080152b0f1fc48046180af800060813b8b000e9480660800fd35f0a0080620801949024f3481e408001b109510c8030086408100012c8012080018d045cf0800208024a1007634801c08003cb181254800c192e04014c0800959006bb480b2080002f0691e0802a080cf9b005394800c0801c8b005afc804208000b308000b51e7ad1004408000890cf2f880062e501405f4082226b00012480b40d1fe4000607d240001c08003c724cca880322782e4001e0848d07000298800c0806a2b000a1080d2080010f0878cc80281ad654002408670af00003c809002c63400e0050254014a0800305873d60807008016e10a17c08018030270007e72b24400120802c9f001a108006080283f001614800e080ce4d0005f880040800107043ec08006080078d0208d48074080064733f44c8004080007113c4ac804208031c7002c408006080030100adac82ee04b168008403d7d001ec0800469004d8880ea,
  0x800bc300b3d082a21067cc002a0802d3b001388800c0800647002e608028303c30002004dbf0004608004270876e480260800751027d188082052f74004e08034f10027d8800e080055d006f948012100c580088081428b0000d8802a02d5dc00ae080006708e6f8802c08bca95000040800a100000d2d5ea48020189d7c003601f600001208034a500b224804c01af4c002c09dffc001c06183c005408004b126baf48006080033b6ae0008030299220000c028ed8000803b4f8000c081056b0033e08012d6175c02c803be5c024808118db003cec80b4084bce500014c83d20800b2901e9d080240a2d05f000008804603f5f40048080fc97005dfc80260804325001160801602619c004809e9dc00020800623778960801008001a5052f8080cc08c703700001880903a5798000e1731dc00104325940042344718003205f1ec0060,
  0x1ff80000604653c0036234be80134945ee0000a036e4c0026080177b001cc0801c49e4980038084043b000158800a03b9c400361dca4800480801085004e4880080808f3f003328806a026394004270a3a0001e0806409004bb4807a0462b0003a0800e5d0c77048162083eba30000d8817a080033502b95c80b607aa2802bc08000a708006f702da21037a1c4a5c0010c75e34002a0b1b8800143f9e30002e22dfc4001403cca400160800035080008310d6a100020fad2c006a247cf8003e0815a430001cc801608004bd00e7608050080023b03b180801602c3340012080044f0042f0801a45d0fc007e0800407094000801008000057b1920803e122e8400280826c7b00045c80380801ff3000a7c800a0802e3700ce10800e7f7c8400c65aba68000408075e500c7e0806808058bd00625080ac080002f08002e31d1e890188188db8046c,
  0x8003012863b0802609aad4003c03b084000a08020ab002fe8800e086a5c000a080016708002b304b4c9003e08126ef0006d4802e08001d309afb08050125c50000a0800503184e6c802a08006490a621880120812d550026ac8026080810d002758801602d83400680800f290021ec805805045402e208033a1008b3880c6080e71f000ad481f808055670002f4810e082fe1500051082be12965401320803161001ef08014080085d0059388004080025108006d3009301001e03c714002c039fc4008408014330c469480120800b2304c3c080181fd3f00096080028119d704800c080013308006fb00d055003608c6865000020803c08010bb0d54e8800c080024b030f70806c0880f870000388048092f18001608005810034ec801e4851000006cd43ac0002083ead10000508112080094f00a50c811c62aa54007e08021d7005008841408017b90022d080a208205ff000244802808001e72813c4800c080249b0013a4809c4b1b3c0006,
  0x86d36300003480220800eb1007248807a08000c1078cbc803a0374a0012c069b58004a080098f3387ac800a04bde000120854ead0000b4803202483800220494dc00320800859085c30800a081806b0000fc80144cf2dc0126042cf805020800dc92a5e2c8026907a98020e0800449004044805a081949f0000d8803808046d302d6b880ea1fbe8c000a080675b0007b08018080067901b000801a0800e35002a4c802e080008b3afc508072ae7a1c0044080071f02df1c8082080198100270080327cc5640058089b92d0000b4800202e7c8003492cb80009c30784800480876a8006e23e23400667f609000580bb7a000060816ed7000cfc800c081debd000b7c8020033c6400880d67dc00140b42840096ab384805140801a03001650806e0801e3d003c94811e2bbeb801280800a9f01b4b8802a082ab2d0000ec81900800871172d7c8012,
  0x3c04400100800dc7006984802002f38c007208031d501ccc08094078318018294897c000602a4a8005a083cadf0002ec8040455b7403fc08002770098f48020080008987b9b4804803c304002e16d4f000860802b27003e3c813688474800c015061800ae080277309303c81442107ec00263f1da800960b95dc00460801f75001590804a083995f00043c804e07f9a0003001f7c0008291556400a25cfec80014081605b0000d08024080058f006548800c080139100d39080540f0608001c0273f000440801d23009218803c08008210050f0800a02a06c005c0800305153f7c81c20800d2105dc4083e8089370000c098970900001880c882e068002e080007172e0ac808c080078d005f8c812408035dd00501c808c087131b00002c80a201aab0001e0818ed50000ac802208007cf00a110803e0801597020bfc8040080737f0032048014,
  0x9caf800207155e8003008056ff0194c880040803f7905aed08012080240b0556a4804803234c002003574c00120801e4d194108803a080017f00ec04805c0800e7102974481fc07b534015e08014cb0020a88250080061104156881020283d4005c0466e40034577494010a080080f91d7a080220808491005094801e0810d1b0008a0800e08077e1017d1480a2044980001297ddf4007208028df011bd8800c25da20001c08003050793c88042080649f000bdc800e08000610ea118800c08013ed009230804008003e50baab08236854eac01e408f31f90000248180080024b026ab482240800641115a6c81a80800503191de4806c080ded70001bc8048057a14000608510dd0000f08012081e7610003b4801e08001b104c290800629990400260dd558007e057c44000a09436450000188038080071f021b68801e03c4dc004e1bfbe00088080c0b30027f0805603b66c0030,
  0x8447040086080022d0172a88004080010f015a80800602310c005005e714007e27a6b803527aaf9c054e0803a1f008a888012022a74000a080025103e3a0800208002a15519a4810608006c500fbd0800e38995400160838cc300007880023b3734001c080422f038f7c800c0802f110598d4801a080004908000b327b981007e080de83000464801e081eabb000a88802808063f50002b8804a0804b43017b0c800a0407100048026ac0002c0829fe9000688803c08007450024b08006081b5c3000b2c807207d600006403f82800262abccc00240803cbf009af48064080ed3d0001ec813a0800dfd002c48810c01f77000aed7fe1402d0050d6c00a80800c9d1a6e7482360825991000e68813c0825e01000120802408058d50025f880bc092aa3f000020801e08091610038e48028039534001a180001f16a0e080b42f6f0800300a6c28002e080221b03f06c800e080b76d00086080c4,
  0x607188005c1ae09002680937e0046e05b71c008c080352d00d60c80060800b15037c608082071ae4005c080009d1268e4802a5039b000606f4b10000c081641b00057880720802c8704765c8064066dbc005a08078ad0004c8800608e47c0018be683c0092080035f080074b007af9004e12f3ac002e08047c30081c0805425a1d80020188b48001c1dcbe00006080b89300a344800e3a4c08008210000b501c19480900801e010243848062086c4a90000508066080a0d9001d5c801208053150317e0802815f450006208152330000ec84140c7282b00000481d23db84001e20800a61001fcc80180802acd00173c802808002e300609c80d208018df003588800e0804a41005d6480ac100002b0800047513aed003c0805dc1005fdc8018080123700ad94801e08008a5016980800e08011a52edb9c803408000ef00fdd4801e056f4001020805c05001074807aa78438004882d6a80052,
  0x5c5c2002b4259d1801c00b82480084025c500014418168006c0803e2f018370803a08001b701674c801402be44008a081f8a30004c080e20802419012aa4801202a5b800d208018a70014f480923d8b30002a03ea9400be1be7c00026083447500061c800a08005934d2020800c08004450172c881b285204400580800125031f44801a0833bdb00008080420800fe9000ea4809c0801471002b34808443ab6c0118be794c022e0800c83002a3083b41188180050046eb8004c080575f003a50801e080011901c4ac804e01d5c800388f8d680060034768000a0800bcf0012e4801808002230702fc801a0800071080016f05ff31000a0e40e4003808967d90000dc80707687ec00020802e93007018809c2f84b000de080a11b00e0d480600801b7301309480461c7e98002c080206916fe108030080f7630007308030080eec9001f30801e2f426c0016,
  0x8000650800305038c250042030c2000066645f40028080700f000b7c8012b0196001fa4fa9b4015a022c68001e91100401340b8c027000004802208000f1019bf080500803bff0015508024080028d08006d3006a890006081aac500074c805808000ef04e3b48012049368002008003e500ee78803a0804445002814819a935c60017e75b4b402880800a975e5d448050466bbc000c13f78400163265b0001a7917ec0018044e640046080001d45c480800658b54c002a0a4220004ed4952c00bc1953ec008403eabc01c2080008b228580803402d4f8003e080247900220c805802465400080800c110436fc8046a03e30004ab43c1c00b808032b702f31c801a082285b00027880220800fb300261cc0481b006c00b4287184009e02efa0000419fab8006e0800e4b046f4c804808057a90121dc801e01a7b00148,
  0x226cc00060384b800640802b6d01bc30819a10ac74001e920ec000544ffe280052036e340198080ac390002dc813a080085f006cd0804207bf4c023e080006d0800239140fd1006ccc2388004a08000e501e4dc807c08002bd00a434800608000a3042ba08056201b9c0012080050900ead080d608006f10e4b948062058de0008a08aa05d000074806601f540002a08005fb2a802c801608003550060c0807203f51c001e0800641003720801a24c1940058372f8400620804289000488823e1ecbc4019e080107300d44081e608006d30093b4801a03d040001662775c008c08ae2400580800665013344802a0824b470003d882d60800199130af4801a1e64d8004c080f9a300078080087780f00022080b8c10029dc80320801069001c78801e7886cc00426feb880096080052f004bac80a22edd5800340802c57001290802408002ef0082388122,
  0x800047197d008030a94fa0002c0801a6b006f38806a080fe7b003c0c810808ba7c024608003b3249b8882c09618c801360468240084081f6330003fc8002770fe000a2080274d001394801e0800925008da08054083bd1f000148811408010b1008dd08006080022d3a627c800c0804e3d005a4c8012082aeed0001b8801208000a7276fac800a080064902181080420802a89003b048044050d9400761605a8005c47b82000340800329005a4880120800c07078a5c80de08003590b26c88012080213501d5bc80ba0801c4b1dec8080d808002cf2934308012080013900f4bc810411eb8c00421fbb6000542164a8006c080009d142120805408000ad01e3c883b293f3b400bc789124000404326c003001d93400f020063400d40807ded006b54805808213790009248008080235304ce5c801e083467b000470801008018fd0010508024080059f004d58803e058414001608009f500a620800e,
  0x8019a3025938802408001e70757b08050d8b8f00028029d600050080014b5cad0082dc080107b033488835408013673b18e081da2b7af4003408001c9127f14800e12a0a800b4080321509a90080100800a3101a220801801e2700036080018d080032b03d41d0090080025103c804807e080100307ee88801433e2000022081a07d0016d4802410a574000e08031f703bb58805808029d7022a8880728b4fdc002c080011500eda48016080730d016bc080480800b9b54a95080740802a0103fdd880160800581002db480322129d800580833d9100019880aa1377ec064c7480ec013a0e3068000407ff20000608047fb02b3d4801a0842d3f00046080a80803a63006970804c4740d800bc0800e75004480802802ee90003c080a5dd008538805a08093b500125480260817c030010b8800c0ad860002a080087199676c801e0a4630d0000108036081a0ad00016c80180564ac003408005c9018c3c8006,
  0x4ce00000c08002830118f88078203aa8002a039fb402e42e50ac004e0250400048d48f3001080803f8b0065608082080035904541481bc822b7c00300801645007ecc80540ad70c001a080303b0014c88048080016708002e303a89901a208025ab0dc8fc800c080e98300020480207efe5c00367800d0007e08f6cc005401dbe400480800eb7001b9480dc0667ec002a3ea93001740807835000378801a08016d907ac7480480e05640066081753d0006e880e40802f410132b081fc080121d00ac08803008005c933304880141bdd500028080103d002a0080922080ac014e080006b08002e30869410006083426b000234809c06d4ac013a08111fb000178804208016750026d480a0080028104293c803e0eb37800be08007db0b240480b6364fa00076084eb23000084800601ec7800b00469a800a8080110503e25880580236b800080870e290000b88010,
  0x83d2d700004080048513e8000c2cf8e0002467f45800a2080009732be24808a0800cfb00168081b0100038b00ed6082721e0464050e08092a1008be08032482a8c000c28bcdc0006861578001e08035d5008b2480480741f4002aa9e418002208033a100243c800e0800bcf595fa880160806fbb0027b480180815b330032948096080062b00fc9080180800dc743356080500804e53000f40809413db9800ae080139d0c3594802c13d54c00ac07bad4005c08006d308fccc804e061a080022080049d8213dc8092083f761000370828e0801349006e5c828e08001336609588196b2611c00060805ae5001fe0802008007e100e4e0804e0bc3a4002a0800527011b1080420800581023fd480a0098d38500000c802408001b102118c802c0aa4bc00044e023400660800b8d009a68803008104a10011888044080022d02a2b08004080d1c30063188062ab6ed401500800c9d839b1c8052,
  0x80023b080036d00f2b100240803d3300ee48803c7e07700018080d943000200801c0800d2d011b0880aa0802bfd01c4a48012025670000c0802851003c98802e08008f97feec48002233db800362f438c004c080045d0b241c80a208ef0e300003080260800493115d8c80120d5a60009a23457c0038080208900371c806008001af080074f008f6d002e04d760002a0e622c000808005ad83cc8c80c00850ebb00011c8012080426103a958803c0362e00040706da00012080430f00503480aa08032f9090f28829e097d5cf00000c86140800c830c896c802a03c730002a1a927c000c49e3ac0042080159b0cb0c0802208008ad01f584801a0862f33000208801c180f300018080001f08005511082a100301446000054080106906e6e8805003e9a8001c449e80006ca77d080030082310d0000d88020080076162874880300800805018238802a08012bf103b14801e0801bef00d9a8805e0925ab300000c800e,
  0x19ab9c000a5d03a8000e4d4db4002e83eb3000440aa6f8000ace5c74000c0800b650e99c48056080f58d000230809a08018c71aac9c801808001f700f6fc80061bd740001a0801a3f00238c80ee080024108003ad029eb101a0c3877000180841a3d000040803c1a160801000801d8901009880420858e6d0000b4801803d6a400900501b4005c41aadc00ea21b818039408039bf0030c080082a6190005203d3ec00a807101c0048395364011c05d13c0054d3566400a2aa78780072080094d00509c807c080619100095481860815265000360800e08009e3c94694807e066f380048085579f0001b880400800b51006648803c1a0e80002c08010e7064838802e0813537002c6480240339b400083cf0f4002a1b68e000a2080051b006c1c8016982e90006c08006cd03dcc884da081556f001794816e0800049057fa8802c,
  0xa840fc013645aae8004804a68800740800107035b60801608006470afbb4801a08021d70229408022100028d0181bc8002081d66b00027880b2325554008aa2030000de0800713009dec805a0800e350025b0801e21d794016a0801949009b8080a0080228502d0c08180083346300024082a0080010d07da00820608015cd1e470c803408002390f0834806633da400008ab3bf00018beda8000f60800a810b3344801cc43e3c005a08014e70c2118800e6c7c340094104f64006e080c92f000a78802a0801979102a54803a080025fcf6fc080202b3580001e0802dc5068da4802e42e688001420bf40000a0802807011334802c7cbb4400120801357018470801c08000fb01c008800208049ab000eec82c80801271034c8c8228080073700534c802cc9ffac002808c5a4004a0805945001f48802e0806209000e948068080050b2b52a4813c091854020c08648eb00002c80c0,
  0x800551d6406480bc0913f4000c080952700034480420801115061c10805a09d0299000014802810881c002a11c3e8004802d588027cb4d4d001b003879000b0080035f00bc508048080275f0020808052b05f7400608bde8c002a0801087001158806c084d55700003081e202d67c008a72b9a8009608008c3006b9c80402d7014002402a4440056199fe8001243285c002803de6c000c363264001e1a1ab0007208045f500816c8042081345d000108800801fd48007e080345700c8248126951f700024080eb850010a8875017b768003c08074890005f08018081b57d0009a0800a08012bf143c94806cb92f74000608009eb202158801a22daac000a080116f05fca08030080a6c1002340802a01f0bc001e0802717014430800608000ef01802480120812c2f000600807408080210032188058080004f08001250391c90006083271f00009c802c,
  0x81f29b000190808208059bd010e3c8014080b4e500051480160608e8001e080038f1fc7c4808a019de8007a019cf40034b8ca64001208000c703ebc8800602576400022a99c800acad130001e83a5e300028080020b19956080fe0b96625000004800406dd4c0066080002f1729b080120849de700005480200208b400c005ac2c03ee9a54b00002080aeb9000dac800c6e4b2400640a454400200b69d40060094f845000014803a080580d000978807e08011d7002484804427859c0012796d5000b407929800f40801145409b00807208005651329fc800c080ea350002948078080141b020454800c080ca0100018c8050591044001c080fac00c20696a0005e1a97cc01d60800c2f0b2fa880c008000a708000e996ae39005a58f17400641104cc005c08025f70010fc809c08004c103e2fc803408005cf69ae2480184b12540078,
  0x8118c9000518807e073da40088369cb40078080027708003130299650168080155f000e4c82fc03e79402ce08001f301a8c880060802acd0065ac80740816057000134804208041b702003081120801aad00d734800606cc0000720811d350001d4804a0801445001528800a2a8a9c005c04a0ec007808001190bbae4800a235c0800020c8d201000004805202025000180865e610001208014021fc800460ae93c003e0801ca3022150805e2c037c00120640b000240802a550093d8801e084795100005480563ce0e000040800905008b688156960ec400b6088ca1f000080800cb9252800ba080152909fb8c81da0a714002943e2a48005808031030031688006080d16b00066c8068338444003a080010d06cc7881e808004a3019c28814a08000e52b44d4808e449238001209609c00180800ddb2710a48062025580001c02b3c8003e080164f0034e4801e,
  0x2aeda4004cbe574402240800a610113cc809004db240174023494007604d790002a28000039051fcc0740820fa50001cc805a08007c90029e0823808001cd080020b085fb100069f783c0024080024103555c80c21677880108081c4bd0000f8800c0802573000af080640800233022b7880aa0e356c00280800c73020f9480720800e4b02c5e08044052ef80010085cd6b0001c880a40801ad7001030801c080041b0072d880360813fb7000204805ac5f7a80042080263f012c3c8072353550002c2bcd0805b6040074002608c36000289288f000540827cf700082880245014e0000e4778440012115c6000346ddd180066092a97f00000c80cc7dbe8400720800c2f0065d08012051144000c08002a10a935c808c08020c3007bec8042066d88007e08001df00ac84801e0800a7f007de080100800377016f8080020e9e840012080026b00935880a8,
  0x8002a106352883ba081000f00156c809208000fb080014b014f81000643e86c00240ad96c00180632ec00a008036350064ec804208009d9030f4880120801aa7011a3c803c12588c005045da8400ea081f42f0017f8804e080074f00c1fc801208e2de300003880220801c2d00141c80b00b4fec003cd4ab2400de0800f0d0041f0805e1e04a4001208059f3000450801a09d57c0082080002f055ea8806e0802a7306a03c80cc0f0cac01c2081626b000b80801611b4c400740801835015004800448a5240204080016101f02c814a080358d0007f88032085ba4d00008c802a080150b00ca908028081a8f7000240815c0e968800c01ec858020008029ab001228800601cf8400161cc710000608241310005ac809218d8e000587477b00062b9233c003c080aa710030d4800a039120008c05e94800341669e000140824ca90001e8800c08000c5018760801e,
  0x7fbe5c0064080009d08ebb48060080010d01395c80180800d2100e12480d20800683069e58804a080030100d3dc800648e1c8001208005ad003e2480300215fc001e037f78003a1b564c006e082ccc9000148800608003f1005cec805a0650a8007e0f45ec000c080903b000214817a080d2bf008110839c08011c300cf288240080010d017138801c080041b17640080364aba04005a9370200012100004f030da4803c08001010404ac8002080034734c1c0802a08004ff003bfc8028080089b1359b482482eac9c0022080b54b0051488038080545f00e9f8800c08005a70664408004047868001a080a2f700c81481a8021324006208035990713f0806a0800fa3110d0c800c0e60dc0030019fa400380a2b9c006ac6c1e000082b8df0005a4a500c001e3cf760007c080069d0409f880fc56c3d0007217952c006e080247d002c90806008018071bf410816c,
  0x80013701003c804e1ecef8002e0801a4d0112a4800c07065c003001f32c007a2e3c90000a08afea300003c8002080312700a958804e080059339310480be08000c109e52080d2080002907d9c48108080010d021eac80b00805f3b00ed9480b205f95800960806697003d74806e07e2e000480afe1001180800049cee6e0846808115cf001e90800e0800a1f2d2aec80060800029080025f07d049007008000b308001fd047bf900480ffa680014080004303f530803c3f5ff80048080d8e90001a8802808017230ec14880240801ea1000c3080620b8ffc00ae01edd00016099eac100000c80b0029fcc003a5b36b001dcd110e800e2080493d02c3948012080077300297081f4080539500a8f8802a01a914002a08004d50048e0801605b3bc005008002410808b4804e0d058800b40e38300292083b2c900003c82ba080083f0041a880043de33000120806ac100029480300815c8f0001bc8074,
  0xd574800460800fbb0021e4801a0800a7f10b698805808000e5080078d0159d9008c12a7c000482963f00054082e0800b20869ca70000848032a5464003be080033502b6ec8392066be0000a051ec4000808006079a2d7c800c104224000a1d799000065ef3bc003208005ab03fb60800c306ab8007e080006d2852a4803c7d1e840106083326f000618804a0800b89002024802e0881a9d000168801408006f70ead30803a18a824000c52812c00020800259080040900fb21002804bf30000c80629800aa080671f00077c80be080075700283880ec03e210001c08001a300f67880980804b49020a088070082588b00010881e0080bc3300982884d4114a2000140a382800180801ef710a2b8801e080018500ae04803c02473c008a080016100dfc0802808003a1012750801808174d1001140801408942c700006880120802b4f006a64802a074b600090082dd150004008006,
  0x4f3d4008c087bca9000034809c20000070800047304b3505340800925032b1c806c035944004008003130159e480420faa28000e023464004609b400000e0457e400160808923001248804e0801e3d001a34800c083a0790000b480a44c5c64001c084654001e04a1d8003c01af100056080013d7dd08c800638ad48007c0804c7f001620804808004cf358770800c08e29b10000188066a4f2bc001a080035b9607a880e8053fb801040800b3f24a4e0802e0804a8f0325bc800c1141bc002c03520c00f00bc9a43000004832808085a300159c81e00814a2900095481f4180bec005208f4480038061f580028082e8cb00016880140874b57000050800a05391c00020c57e800c408004ff0696308138723120009008019150933c0807208015f70403a48002080143304f3a88066080102520507c800c0ad8ac004e080d20d000e08801669261c0032,
  0xa1f8000400800025080007144310100de0800ae7093bf481f8968b5c01be0805ed90002d8829e08350510005f4806e08007271dffc0802205451c008c56738c001ec95008008808026dd000b2882360196cc00a21b2818000a08199f300075c802011db8c0010088130500003c801e0a5d98004e07e00c00980800359821dec8058080f76300063c802a5cf058000c08005030df1d0803808011270120a080cc08003d100c448806a08063670006e481bcda511c00080801391244a3c802a08a428002a0800a81007514805e8ff8f8034e080074f07785c803c0818b350001148006080468100c558802c051cb0006408301a90002e880d80800511177258805a04205400ae081708006808016f7005d2880169baa1400622038b800ba081de7900197c8054080013301d714802a080079f00e038801e08092e700d96c80be5a94200002048b74004e080a9df00d4808022,
  0x802a1d0005a0818e020be4000c08005bf023884802a0800223020a68802a711cbc001808000df03f17c807e08c5597000058801e0817ca100052480580805419000aa4801e0806ae10018308020058490003c0854f55000038803c1769800028085ba6f000030801a080156500f9ec80841201fc003c080c7c10021bc801c12375c002c67e644001210a8280024,
]

theorem S0 : RSFrame.seg 52065349000000 52065349997044 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010114104100044154555545145545151145145155155155555145545555145545105455145145141545141155145555555555555555145554555555145155555555555555155555155555555555555555555155555155555155555555555555545545155155155555555555555545555545555545555555555555555555555555555555555555155555155545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555155555555555555555555555555545555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065348991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52065349000000 52065350000000 52065349997044 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010114104100044154555545145545151145145155155155555145545555145545105455145145141545141155145555555555555555145554555555145155555555555555155555155555555555555555555155555155555155555555555555545545155155155555555555555545555545555545555555555555555555555555555555555555155555155545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555155555555555555555555555555545555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065349 * 1000000 ≤ n → n < 52065350 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065349000000 52065348991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065349 <= b) (hhi : b < 52065350) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065349 52065350 RSData.cov b hb hlo hhi
