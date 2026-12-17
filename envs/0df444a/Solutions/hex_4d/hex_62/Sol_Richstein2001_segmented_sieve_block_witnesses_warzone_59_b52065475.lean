-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065475
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:12:34.784486+00:00
-- url     : https://prove2.me/submissions/7150eed2-da14-4733-b3e7-d685a357f98e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065475. Every even n in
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
  0x8574d900003080f81000035af2da0803c08000e9b47cd880226298d4001a080016797d150808a0365e40010080064d170cac801a0801085010b08800408005d1016740809608024cb000cfc807e080f56b004f3880080803ae1005728804608001c91dba7c811c0802beb00052c81c0080692f001d4c802608002b3080052f006999007008019ed004d58803208007b50ac18480640802197003714808c8ad48c0012142ff0006a48122400a408064090091fc83c60801f0d005b58823a021524000608046a90052588022080f679001254801e051768003039fc1800c60800a210db54c802a08023c500088880500973a8004cd008f0000c080006508518880e612be3400040297b4002c4fb3440022b9be18004e08002a506147c806603c660002614594c00300818c490006dc8034080143b00b9648048080163d00282c806202442800400800577006258802c080222b0070a080a2080254b00925495d2,
  0x80061f0903c4802a71dea8006408001b708002e3047b21003c0800e71082f0880140800b15032380801c08018df008ec8803802a39800220800c9d006624801e0800a97022d8880d89776e8003808062210121b8803c14254000ee08005150d3944802608001cd00f668820823cf580126080599f000a748144080055116bd4483481185cc0098a8db440052295ad0000208017a5007124806011f6d40012294f0800600800af33fede88022255eac002c26d6ec0012a86e48001607377c00060892ce700003080200808dcb0002308052081be1b001adc81d608002d701d32081320801273007004801e08000c10450808004080018d080019101efd900bc55a500000c0812c8f00050880120801f51027bb4802a9d22b0007008001af0ed63080380800257055fa080340803ba5016998806c0801115053ca080181eb2b0006c0800af1001bd882300273e8020808022ed04357880f008000c502df48803c,
  0x80548f000604801c38c1b4003608b4517000030803c08013c300f9a881c2080094909573c802a0848c3b000120802c0a8ad47000008800c0800ae739e590802208012c101d814803c08003b908004c7011005002c08005570cafb4807008007c9003084806c6e8a1c054208078bf004520809c0825cfd00039880780800805714418801e01a82400042613b400ba1179c0004408011814112f8807c09144000260803ba70077ec80365ee0c800121c1554001c08001c9084c9c807a08035d50208e88250914ce8005408079f3000bd080380805e8b016c0080060a1a9810000148016080028d020718801408270230003a08028080a44d0029108002b292bc00a608036af04560081c201c23c01685f1b9403e60800b8d001fa0802e08000ef08001371346950014026bf4007e03f3e00016080fbf300036c800608000a70188e8801e0803a2700cd5c80ec0808ac10018dc801e07eda8001e080443f0055cc80241282ac000c,
  0x36001000d6080002fc646a4801e08003a1021c48801e08003d7077184801e19fe90000808006ad68200080f00954927000020803426d70802700802c4102e45880f2548bfc028c080009708001250f086501b80803ed7001bd4801c0d866c0002568df0001c080e92d00016880020800827003464801e0808cc5003508801e0879f25000194802802672400d408004455a244c80421f0900001c08001af6cc5588002080174102501c8094057174001808145bd0000cc80081888dc001c8ef2cc01a00802abb00467c80be7482d800b408002e7097500804e51786c00aa08054f7000c1080a00938cef00003081ec08cea43000048817610555c0306080201d000d00804e0803cdf008714802a01a9b0000609364c005a055b50000c058778000a1d35bc009e0804bf100ccb8800a1c5e34003c131664003c08739850000fc807a34b7f0010205158c000c,
  0x80251900069c809201f808014229f70c00d417f1a401fc27e64c044c0802d4300058c8070c3107400240805723011cdc805c1c82d400166c8b20007a08007cf311614810c59f8a400a2080005908000d3133e310036292d4c0014b039b4001871cb34001008091030010148006b76c60001a0805e2d00edbc800a1a7e58000208015b507765480460813edd00028880561a8e2c002a50732800840804e5303e60081680825bdd00043080c0080038b08003cb01151100ee9cbed40066085ace50000488006b8473c004a080570700df78804e0805399009f8c812a0216d8022441b990039a05b5cc00484fe4a400200802cb7000ae480220800a57008448800c0802f4b008bb0800208000e508005ab01801d001613b06000f846c270000c08023bf012da880887735f80012088a05f00005480020804945011120801e080018d0800209073d8500300bcca4002a,
  0x5543806340801f0f004680800c06ec58006c0833d03000330806e08001752908cc80160800a1392a79880020800493005bc4801c080004f17cba4800208020ff0033288010080a5290013c880141d9900000606ebb4022612be38003c5eca7000a408017d5019e2880069ce78c003c086e41900005c800408c196d000084800e1756c00024053858002e080302300683480ea08000f1080018d011989037e9bbbb4006e16cdf0001e022e140060083d345000274818a1027e001340962d91000028800c0800fd900106080240808d790032d880420756bc0022023f700132080456100096c80060916e00020b79c20008a080036d00e5c4801e08000c7023690800a204d74007a04ecb8002442e900002a0413fc0126080d03d0010a08010080046900b04080180857929000210802c0d5b48009645178c001e15f4d000100432f00012,
  0x8002779c06608008080015b019630816003b250004403c8a800282086c8003008000710dbdf8802c0805f110293808006080046928643c80b2288990002408032b300b718800e0ab544007c351414003c057cfc0008080f7bb00323c800a0801241216fd880ae8096dc003c089309b00002482420fe6c0065e0969b40008025fe400160ea7c8000c2e3710000e086bfc000408021b500e67c8056054160002884fb10002a1fb33c009e0801c8b102500806a08004cf08f2a48006080003d080050305262140200ee060004c0a53d800720800cb947057480325fa800003c08000d3089b18808e08062410005f4802c080082102d7dc8066230938010201e9bc007cb02f14000c08029050050f4803608000e304c9088024082b3d9000180809c03c528005c08008f5427190802a0474740042080038b007648803408002e7a149908134,
  0x800a7b935a90830617f07c00380802c2f00761c801e54f4b8005808019db240ca88002cd8e5c00047ebe14001a080164f090328803a01b2f40320019a54003408000a7036bc4801e0800761005bb0805625c02400840804b650045bc80ac0a989c00184b2cac002044ac640030625114000a0802d9d0034e0807a3867ec003a08001b7c86b98808c08002a1014660802808001af080059300b251000e088ff0b00007480280801a930024fc80260800a81558cc8800408007553c1bf080620800b6f00e294808808008cb09fec480f6bd3b100062080181301f2a4802a0ad66800040809539000750814c08001c90800277085c7900a8080103f02c87880ba08002d75214c4801c0800fbb008e8c810a08177a70004b885407e297800065d454c002208389ef00019880c808005510043e880a237db940004080c77f0028d4802a1000f31062e088026080038b0067248004080b10500105c801a0800c911573008010,
  0x82871500012c80621947500018056560001604874400ce1725c800ee49bd1404b037fbb400380cb8e6900000480063930a0003608000e5076c4c806a2e13a000c6363dbc00200800949008584801c2f3f3400660c12f0001855ad60005a064644005008010bb2480cc8046047c40002c08010b1001768803c0940f000180801085002840803c06129800961bfd0c0042080416b00095881d208002b308436c8068195a1c005208002f5011d0084b2050bc400fa02605800481c1b38002612accc0006022cc000180537b0001008004eb02d57080181ec0c00152080008907e914800c081618f000af480ac08000290cecc4805608318000760801f0101d28c802408058ff00a1348056087c9c30000a0802213121400120762d80044023230000a6cafd400aa08180af001a68825c,
  0x7c24bc00140803b23006d848058080721700a5b4803c08176270000b480140801c3d0012d4804e0806781015328819c47a360008088576000220804e95006ccc805a08006cd00ed78801ed0e1140008a1cf5c004e0800355005cc0809008294a9000ce0806404bdf800600900f97000018821e087ca5900008c824c3675ec00100c55d40036088accb0000a8802a08000a304815c800204ec2000a8080058f5c2e708034080026940c128802a01cca4008c080d943000124802e080f4a9003a20804808170ef00021080501949b0001208067190029cc803608000c508001bb0136610010260e800062080249b001154819e477b80047aae8c3c000a080d5df005e98800e080022300d0c4802e08000df08000e50da401011408011150088c8805a205df40242080420001c048558002a04137c003c0800e6b6b0f04802021e35400220a65a80074080049303bb308018080587301a6008016,
  0x26034c05ba3fbde800a208044a5001c84801202545000103019b0001a080c3a7000604803c080101f279afc802a080015d014ef0802802cac0005607d7f400969c61a8004c5c7810017010e8900070080033716ef30802c28c3d8000c8da9a000040800a75001ae8800e1fb3bc002208d048d0000188008351c68001c080014b0d7a9080200767f0004008050b70134108056080069d002d6480c69ad9f800c4094ef0001208007bb0049bc803008113ab000d5c805408005ad2340fc800608000df07dc58805a0800853003e9480842430e40044a23b5400720cdcf0060c08077f300774880d80b01aad000008805e037494001408006d35ebb0c801e9dcd6800a6073f7400423a039800181c0878003e91e0ec00d0080903b00024c8018080151700165c80323ad938001c6ee740001808005cb1599908012,
  0x800ce36ebefc812608001a300d3f885ae0800abd013bac802a76e4e80054080d60f006d00813c080044f004668804a080024b080042700d48d0046080109d006ac88002080044523371480161bc378001a0800c951aba14804297a98000103418e000ea080067f00bb74803808001df0ce4dc80122abb5800480b2fe80052b3931c005c765f740006cb200000120801e0b001b8c8004513da4001e08003ad005418801213ea5c00aa080410b029c20814a080032b0d85cc8372080cb7100021880d80814180028080006b0d5df8803204bdcc0040080c6850001ec806c08003d74038b4805468bb6c006c08001b7079e548042361038000c87b310001e08012bf06912c8054136be4006008017cb002ae4817a4b9d980018080238f000f18802607f9cc00220800b5116f098803808065710023c8804e081b257000574803c05ee74002a0438a0005e0234cc006c,
  0x2c5140042080136d0218a080240472c8010841b218006603933c0338167b240078080113900824c81f008000e50129e483fe195080004c0800a3d2450e8801e0824cfb00006c801e0800eb1032c7080060800167020a2480121c4ac000324f67fc007e080014b080094d00bd210070080062b3e0d008026080275300086c801e08092b900d988800c0800089080013d1c14210070080214f0a6080802a0800a6100c7d4802620fde000c605a15400788340640046280b1802960b860f9000004818c0581bc02440d4934000608013c30129008014465ad8000a081665500044480a408214e100007c80340803d210093e48104080150b025f948084b23cdc01900feba4003c080316700570c802a0a9578000e08007cf353e04805208003e50153d88032333d94001208069650005b0802e07c1c40018369dbc005608000a708000e901ea59000a01b5f4004e0803d7300055880a2,
  0x86b95d00007c800608fdbaf000010800c08021970007a8800c03826000160800089080085901a4e500900804ce700096c80680a5fa400fc8187340004080895100fbdc80780879567000054803c0803f5f0017c482e40822e7900118c83060a29771000008800c41af10006c0664e800340839091000390804a14bc4c000a0840b850004088072080229100105c804802f1b4006e08000b51d1178804e080d6850005d4802813f6d400240809fc7002cac803627c5e800667861d400300d835400a80e7324001803c9cc001e08013eb001a7080180318c000380803f7d01363080820800a7f001e54801830dc74007208188090006a88032bc40ac0010080023b080029301e9cd002a08003fd01c02080360800b2306afec800e080fbb10027b8800a081a96b0007a4803608008f50a4478808a0813391001af480c23fd3c0004c2785080008059eb8003c1e18a0001005d600004e,
  0x80042d00412880081a7ba80040028d28001a080037701a3d4801813d5ac0082035fd000a87414e00062080ed790037c480100809ebd00519c801e0800b570018c080c8080015b0e2e10803c080023903372881d40804b59007e50837808582970000a0803a022644001e07ab50005c08003f5021098803a08028130b9634802c0800083093b4480b20800e7d02b36880180803a870013c88032058b5c012c0801d1b002bcc8078080617901ad14818407c98c00120800125080015b010681002a027a4400440b7afc0082539760009608000d301b8dc80120805f950027f0801e0800f5b01b90c80320a2b583000010806608ac8c009a08008c3002cd08056910424001e1be158005a16e8740124080018d11b5cc806208000e3080017f0a6ce9015408037df005be080e40836107000108809c2d34e001460d04440058080052900342c80020801f4b0082a08028080933d005550800208033830090bc8078,
  0x4e8ac001a083e28002808004090804a8800c08004ff122250802616894c00180c1cba90000048024147454005a0816b1f0020a8802a080eec10002b48154144f3c002605ef1000f4ad6f5803aa088a49d0000a4831850bb8c00400800517429864807201bc00003259908c001c9768b400320800107075d0080460801e7102088c80142921740082081b9530016f88026080e2870005ec80340801645001af4800e0819c3d0001d880461d315400324357780004080179b002280801e0800cb52d8694803208000e34be1e080c00420e000b82dce100024085127b000078803c024630008030053000cc080e869001eb8817208042050074dc82ee4e1d8800b408755c9000030802408000b5057d988074080035b08fa4080366c72c4002e034bd80096080193100579c82720801d8701ab58801e32bd24007608065390006c080065cb3140006,
  0x801d710031b0800e080022d08003710130dd00040805243005724824e080b309001670805401bfb801de080026bb48034803c06c1740054080574d0018cc806ccf774c007a01c36000dc097b7ad00001881e6080083f003f84819a3807e800040f8a60003c022bd800300800e17142608803007f008003202fc74002208005db7fd100805609554c004808007db5e970c802e080040712e02880200919a29000028807808035bf008188803a08066f5000ffc80ae080425b0004088056081f9fd0004b480360800d8b004030800c02a898004c0bf9a0001208367eb00026480324ecab805c209f0b5500000c807a08000b304432081b608009c700181480880800ad9001944800e053008003c18b9f0002a080037302d6d4800a01c968001e62cb44004a08005290353f88036693664000a0800065080018d1834f9003c0e66a000300c6c0000a40362d8001c08000df03ee80802a,
  0x84c57d00007c805a01fbb000220800f3105e8b4820a0800cbb310128815c08542b1000060823a0895d730000fc816e14d0f0003801a4a000641ffc98005055be780066080032b01ab4c80487b2f740024080d7fb000dac80180804739032bdc8042080386f000aa0801c06541800140804973017b40805a080d9b500055480780a66b40052080151f0cfaf88018a13b9800141668200012069d2400122bbad8005894f248001e08001f7007e2480b011c66c023e080103d063b70800c080189b009df8807a0801615005f448048083f58300004c80240800301005104801e03bdd00030080150b00a2b0803603466400284f8a74010208000d30800233033db1018e0800a7b5eccc4804808100b1004aec8030061624023e08002d7209208800c4ca0700026088779300001c803a021b100140080059fbdb050800c08005a70251388046d9e9cc00321f3c58001c,
  0x39bb94003c086f8a700005c80341067940036080652f00a2c080140813af30001588004080060d054b108050100008b02f6b0804c094428007e057e94001404e574004608017f315958880145fcd8000580802ba90553b080420808405004404802a03d248009e0470140022080025f01efa8802a0319ec00120804919011a0080203ddbc0005a056624000410f7dc00560804a03000a18804c0800cb506f54080260805f2701b2548088867ffc00fe2c77b8018a0817f3500174c8012023cd0005405a0480044080249b06d000800a077b5c000c08adc95000024802c713c54008208035ef00097883ea08007795478248234773dcc001a08088f3006248800c08003c7b791f0801001a6100020375eb0003a0807907007c44800e027700006040a2c000c00de440003c080c51d002918801e08136db00015480160802f83000ba0803e,
  0x63aa8009408000131ae50081340800e1d1da0e882be02d26c00586f669c007e08010f14286d0805a0801e0116b98480380800d816449d4804632ab400086086e6c001e0800f4d001348800427f7b0007808000d303378080240807a05011868801e96b3f400c20810f570011d88040080003b1c3e18812232adcc000a05a8a00002080cca700040c8118033e7c00bc0802803005a948556023b98010a0813e1f0001dc809608095090004788006080bd4100067c801eccde40001c099119d0000188014080017f00cc208034749028006c4e5b20002a08046d300218480b408085a5000834803e807428000a23cfac001a080004f2d43a0804c080028308003fd005e69000608001397b01ec800833f604002e0e54d0002c33d4a800220800b030027cc80f0d646340060096a1df00000c8018a46ed402f60d2938025618b124029608001d38d7a20802a,
  0x800d0300486880d2080373f01f5ec801c080058f00396c802c162ae40004080010d043ee4800c0803067015b1c80267abec8005491e80000280808fef000210808a94fb24000212479800120801b25006acc8090119ec403421c6eb0033007e710007210aa8c001808150b5001894803a08008dd96a0c88030081642f000468809c04de50000880ca400028068850001e34a30400d20802bcd021210804411d4880022b72c6400500802225069ed4810210000476760a0808208003b308004cf00bae5003c08000c50800151023035003005dffc0002076e40000a08016a903f8c48048080a0fd0043d4801e08044bd001ce0804a084a5af00011c80060f314000229837b4002a0801f0d000ca88012080047f02a8c480180801e4d0488ac802608030e50850488112046944010208001eb08002e700d6e10182081b497000ed480a601af100078174a20006e08002a507ec1c804e,
  0x80042507ec7480a820b7b4008416a174001608004810044b8800e17340400400808acb000f6c8006080085f53c9d0800697db74009208000430800313082a010018a6bd90042c0802e3303a37882e60a76a8d00000c802c01c244000a0c6e40000c43f1e800c008019b1004d28803e6900d4003602cbc0003442d8a80030087c6c1000138802a03fda4003608000a30740888194290e30009008020e700b5d080160806b5f000c5480140803dab000944803a08b01f500004880262efd9c003408002abc9d1c48032023b30001e9abc4c00a0080044500912c80b603030800be080028d162474801207f51805e223ac840006083c1ab0000488026080314b00070480302289f4001205af88002a0dff34000a08000fb3bf88080446f1bf8006608003058d700c804610000c106ebe081b00809bf90006c0811608000e50356248040080486b003b348026,
  0x5ef5c4000408001d307b38480080800b5104cbf4807002c3c400260202c0022201fa6c0310093f8d70000248048080147505a84c801208000ad0e96288032084dba9000314802e01c428001408001b7050740804008008c30636c08014080028d014228801c080661d007da080cc08350f90001f880ba0804ea10005dc80aa080078b5cdc8082aa308124001e080833f00027080260803e23006f0480480c5764004803f154002208118bb000840802a08033b9012e9480089ea6d4001e0399a0002421cd180090035c48003602c05c0010080002f0aa82c801a08dc031000068807c0800dd319788080380818c710011f084188099a0022e03b0c4000e080080f00585880780800c5b003d28801c08013490023408026088427500008c800c08013bb0079dc8030080028d64364c802a09b967f0000088070225738000e0bbba3500000480cc082e03900098c801c27d6d401748e4c04008c,
  0x1b4cc01842438ac03fc47de4c003803469400100903e400261b3238011a07f2ec008408034e10070f4800a283488005653e6cc004c08823c000801a65c008a339730004e0803c710016248034083601100030c801808447070003cc807408009853fda2c800a0800199073500805404e3a8002cd43600001e08b6d11000044801602bae8000203b02c00340237240024569a3c004e080427d007ea8800c08009a9017bb0804888eba000500806f8f00350082dc2e1f7805bc02b29000080802ecd08b4c0801208004bd00505480100807ba9000f0c80443c2f2c000a04d82000060a455c001e11b758002a0800175011f1c806e08023c5123e78801cb3d51000320af2a4006608002510c260080580828efd00015080680893c41000080801c081242d000168800c0805bf30003908080080675b007b708096,
  0x8024d9093858801a0800cc708f26c80c00802395001b4480e8080005308001190c855d038c0806ccb00058c80d0085bb4003808037a90007fc801808584d700013c80665d4490000a1c55ac000808a3d400240801acf0646c4802e08039b30035e880260c26a4003c0806e9300165480a608000f108003350277f9001208008510035048056080091d10355880160803e05009894800e5ab5a0005808004c702bcb0801ab1febc0124144bdc020639d298004203dfc4004608071510031088074158ab001c208045f50139fc814e11a1b0004408007d304a3c8804601fe8401fa08001cd21ec9880a6717c3c004408003f10800449005d7d002a04292000040800959007c08803e639944008208000e3011e68805a080919d00111c8054082b495000084805608003f50b405082140817ec3000198803e9784e4001e8e09d0006a0533f40030080b8cd0005f4801407c70c00220800d7906ec108026,
  0x8037f700d80081dc080036d006f68802208011f500264c806e0a8cb800940800a75010200804e08025d90068c4800e4379080004310440004a4268d400340b6bbc001a081e21b000230805a31926400302591d4005aae99880028080065b00d5a8800c080040907d820802c0813dc9000bf88018080269b0505188250080010f080042501f9c90108122ad803f6081ec7f0000cc800e0fa420000606f0ec005a10a6e000ae02746c003abd79500126c0e01c00360803d91063288801e0802a83000e64804a0a7108b000008800c3cf53000420802a6d0005b48018112fcc0022080019108bab880ec0223a000400801e3d06c12080ea0800d5501fee48026327d000084080a1ad0004788016613284000e0bdad00066084bdc700008c81605136cc008c526ae400de0803c35040c70801c0980b800d40c90b00018080069d0034c08004,
  0x81d5670001208012080730300be8c805a080c197007d28803c0800c835da6b08044080390104205880460800107080066501a06500560f96d001662e4484003843222401600eb5b400081be51c0070080035b1dc9648018080acf70002c4803808001f7080042d00e20500163a32780020084b763000038807e08000490eff9c807226246802580804e1d005588824c08034c903adf0801e08000c508001b708153d010008005cf0032ac800c9a8f6c001e67f3e000900800059145680801201bdec000c080088300f0fc80d8437c04001408012bf00213480960801693172b408018080bbf7000b30801c080022d00d7b8803201a53c003a08000e303de00801208015110120b4805c080834d004754803c2b9b5c001e04c0900048189fe0000a040404008a08005655b64b8803008000fb01792880c20801fa500185c8250052b9c029a08008ad05550080621de1cc007e1badc0005406dbe8004c,
  0x2dbe30001c01b55800140802c2300f370805a175f34030c3319f40180080406d01ddac8022609fc000380abaf001e0080001d080082309625100540800617005518800a080016f026ea480240800a13003834802608016f90040c0802e1b5bec00720800283080076d008401002a0802cb3008e7480da081187f000a4880dc0800b51012cc080660801e95054f6c801224e4f000442784b8009408015bb0c38a0802a083700900029480840408cc00c0080028d266eec811c08013d50130fc80fa080009d03a33880d4080c8b70009b081922f7e2400d237cf2800a20801b730469ac8006080055701b6e8802808002770688f8801e9fb76c00300800f2900912c804808021b300774c803227fe9801fe08b455300001481b6080817f000fb0800403d3c8002a392dfc00960c1f08009608009eb06bb8c801808c3c4000c080044901433480129abb10002408025e1012a3880d2080018d080050300c6b50012,
  0x44aaa000780222700042080266500872c809408025310fe9dc800c0803b8900acd48036019980001808007c3017fd080120800cb30aed44806e08016390516d080a00804fa5000c30808c062728015c08021730025c0801608033fd05dda4802608010c9000f68800a0bb77c0126386478002a19a1fc006e0800d87102238805808000970800469059599007aa59154004c080038f0d922480080800557003694800404155c007acebb10001208341c90000a4800a08017cb028f98805a0d4c6400320800101080025906a421004601dacc01ced1d01800aeaa7d5c04c8032cac003c4450ec00080811e9900058c808208004bd84e400800208016f70036f4803408025b104500c800e080629f0004a8803c0800c5b040300802e08190bb0001bc8008080630502665c80480478b40036126968002208140dd000bac807a789d6000120800eef004bac800c080018503a81c807807a5cc0102,
  0x80217d0065b88014080001d08000977e08610046084addd00003c8032080768500857080040801159041a18800808005031e329880062b4d2c00180811a550037ac800c0840fc700007480100804c55030b4c80264cdc48008e081bd7b000b04803208005cf1e953881a80819f7f000be8801208075bb001b3c808a421170002a0801bd10013bc839e0800a7fcbb280801008053950052208024080cac30001688014083fac7000190803c87bab80054080119b0a9a90800a0802dd30041c4807e0805117006cc080502c222000ac428238006e01d9b4002803acec02120804327008d9880420810751001444804650b72800181ea7e8004401bc1000644d70d8000202d4fc0016090dfb7000048804a08069f7003a3c8028395e8c002c0800cbb2b1a8c801eba4c40004c338838009213b9a400d0408d5c00f25bc90004a20825ea70001a4800e08010bb41c3e0808a2094a400f6,
  0x1cfe4400282ed04c00020800125028a0880780952580052035f7c0006080015b165468801e0803daf00099c80200805dad004c34815a0520c800200293d8001e0801813000cbc8016085050001a10000df0da60c80280806bdb00192c800e0804c790006b081cc0801f010fd068800c01c32000060293c400025f67d0002891ac40007a080006b08001390498c5002e080050307a8508044080018d008ee88048040cb802440656d0027847e8a0002403ddf8002a0314fc00b40817c650003ac801e0800f251d87608022080445100033c80540807a270002c4807208003c7006a50800608021e50188f482481904a400e2152fd000140806da5000298802402a880000a0803e110010bc809c0800fbb0030fc809808004ff086f2c804608013bb179628806e9ab32c002e080191b025ec0821c01bbb8042808008c300227880243e92d0000c2800005ab2368c028,
  0xbda4e800306168a800c0080116f16924880502b5fe8002a0364cc003a2200b0004e2da98c001a651aa0005a5620dc0046086e85d0000608038080003b1c48f08022080011b02b47c80ba080b3e3000168803608000c12df7a48008061b7c00100804df9001944800e08003a101ab00804809e2db3000010800a080166f00a404805a0801d63007e78800e095df400340b8ac400300800ae500c30c801a08002d7080035b0066b1002408000e30b6d28802a20c8cc00de082b1cf0000688010080002f08005b30d76b9003e082af4100023c808e0810189000180809646712400440805c7d001244801c08001cf03224480f8080135708012c80ac0800b2906cffc80a408005d10268248006082b80b0000c8805e08000ad0800151032a6d00380800283037c9483d80804ac3000b84801c0800907003bdc801a078490007c0801145000cd8803c15864000660290c4004e080013d08002d701c6c90096080076101fa94801e0858f000da,
  0xc8934001208002a100eda8800c04fe60000608015b508331c80501cf85c005e07dec8003c08000c70c3c008078080431f028cb0801404268800580800f7f064de880200340180010080030528c038800c242ac000320801b31011c7480520cb4780008094fbf70000288022080260b00a674800e0802e1f026ab8832e0925eed00000c80260801093003020801215f55c00400801885222804809c080510d0100ec82480f1a5c0364dbb154001862d24c009624e490001808093f70008a0802a0ae3e4002a0805e2b0016988030080006b2799a88018087bea50000a88018080a24d001188807e0803dcf0047648032151f8800180800335024148804606ca14000208001370800347030a49001606f1a4002a0357a800ae08002510414b4800c080b74700819c800e080011b0800191169e8900120679f400840831d8d00029c81e60803d37014e1084741f7db800b8082261b0000a88060,
  0x8002ab005dc08012080352d000fcc801a0800295137be8804e0805461001f3480b43bedd402460801ec710b42880240eb2d00324216cf8000a13cddc0006c4a928008448c1e00032019784003403368400561756d80094066180002a0800cbb01a004806e08018b90014f08064283458000c0826245000210802a06e274004a0bd18800460801d1b10a94c800c08730c019e080006708001330347b9004e080bff3000ccc819808006172365a4801202df18004a08030ef00244c806c080184d001aa48030080079f096e448004b44cd4000c04353c003c0aca64001a2b1f6000480d4270008849c98002c0080017513c0008120080061f008d40809408015910ade688086080024b00985c8006d0aa80002208007c900228c80842489f403aa2ecbe0010c0e65c800e008018d70928b8801808328800541000035bb5d10800a,
  0x3f0c8006a095d84006c08000b3308db480562ec1e000168ee2ac005c1f7344010c08000c113608c82e20ac7a00018083a55b000390803e444ac40006026188003a07f2e400200413d400360801aa7074788805a080715d000be480400826dc1000e1c8138080127d214ecc80bc080035f080040700c86d020e080023308e950824c080017b1445b880060298d4005003c98c00161f04a0003e01c07c0066080373f001ac880720803ee70017a48036166af8004e0806c35000c44800a080051b003e58804a0822b9d000074801c261084002608003292bf48080960801d4100080c80b21312b003b00573b0001608005a774685c802408008331abb0c80440803ed70064e481cc01aa24003e0804d27005c80801e0800a67084f1c80340681e400982ae1ec012008052c3000fc48046080097706042080240d4fe8006008bd631000018803808027c10e38788154,
  0x8031a90010f880028fb09c000a080fe4d0004b0802a09edb0d00000c8048080543502820c80260800f4707bd00800a0800b2d03ff2481fe027e10000c080004f1b193880ae0800a6700813c80320801597073138802a03f674006c080015b03400c8004080175d003eac806205c260007c08012cd001a88801408004c7003e0080280800679010a10806008001390368d082e4081039f0001b883040800ef9014d6080021649e40018080058f1565cc805a0801c2b0039b8802a05404c000a08002a55c42708020a57c900094081e0cb000258802c2cbc70002e0801e4f06a82481740802897007104806e0814779001430801e0818f9b000254801008007f718a8cc80e60800c6d02a728800c080004f080007106f13100c0080186706c79080100800469005df0802a0c0ef400020804ecd00104880100281580042340704002408001513f97748002081e7ed0000b880ee083be1500003c8014080035512247480c6076d3800dc084ee0f0001808104,
  0x6786c002a08ba0f500007880300803c2904e8e8812805888801b6c90404012a14ff28006808096d10056a880a008002e330fd3880ec08003f12c8210800c01e9c8006002cc38008e72879c00120c9fd8000cb3d4e000020822ad700031c8010042bac003c0807cd5000bac80060803941016e4880a80804e2b01ad48807a08b4c6d000034809a0800ddb071a008038a51d5001120803109006654842e09423fd0000108052021ffc00500647bc0096085efa30000a080124b3d2400820802263001548800e081ed3f0010dc80060800119041ad080520800bf50084e48036080074b0072c0800e08005ad08008c300280501ea123570006808000c104d780800a11e6ec006c05436c015804ca5c009608055390008f8801c0800199161b80801e057bdc008abded9000aa080300d00ad0c81980bd6fbd000004845008112610010fc805808030850808a4804a0818af90000e88040,
  0x80f2570007ac800a0802353000b708080080007f08003df0569510034080375d02c41880d808588410002288024084e8ab000150800606b9f4000c0aef0c0024080ba5f001884804a09db500028519c6000121b7c2c006266c818024608000c108d3c482321a1fd803780806b050027d8806c080013d00ffc0800e0800fd1555d548010081ad190009fc8056080215f012e988030676478002a0815c190010c48006251f4800a208002a10e576c801c8e94dc00200804603001c94801003362400060221d0007e080894500263480cc019be400620a7909100000881ba0800115033c6c81d005f3ec00220800481008580803c080d141000798809c0929d0001a36e3e40040080055708bf1480020800c7328340880180801583002578805408001a308002e3067041043846675000ae068f6c00120338b00034080057700e3e8801e0922bc007e7cdaf0003801de400022,
  0x86da6b0000f08078081cf01000960801e05670c002a0801ad5007770800c5349d800243534f000180800935038940803208004490383fc8010080033d00c42c802c089a7c00040814b0f0004d480ec03f98c00ba08b8af3000050815c1f313800161e03fc000c08001b10f3324804e080008b08002f9030229001808001373149b88038082c681000118802a0800df3008e8480462b37b8001201a4b4006c080235902837480144076a4002a15b30000364d4c2c01720800a9f018d5080e4080079d00bef880020803b450005fc80fa080214113b3f0801208029ed013e3c802a01d4a8004e0d8624001e080050b0800581002ca1003808c43850000708082082374300095480d408003fb003b24802808035410048e480a408020110192d483d8081146100093481ec080113900161c80c00800c6d6d5f2c800a556a10000808006a3059ec0806638d5b400820800bb9033c3080422f0b4400a20804c7f007a588002,
  0x8661f0037409deb5300000882140819d050001e08026080b80f0004fc8036080248500149880660e1be40054019b94002e0812dcf000108801e0801aab00143480060800df32b93508078081da950001e080540801a6b01db08803097f8a80002080010701e43480040801d0901dd24800c08485b900003c8026031ef800360d3f9400a8080a4d500484481ce12265004d80541e000b40903a0300001880aa080f8ab001264804c08000c5080061f01379501040824acd000164803408116db0001a4809e080cdf700116080240800337004e58800638e30c002214bf98000808002ef032548802809676800264a225c0012080050b0077f8806008019790013e8800a4a51340008080831b00154480940800eed00bd24803c080145900684c801e0802c35008b3880302f6268004808005cfd78f988080085b1a50000388060080b3a50004e8809ac12684034a08011692c77c082e2aeebf4000608026c30212908010,
  0xd58b8003c080650b0087f0819e114ce4002c023bc4002a0801f0f0197088082080004f62109c80120661e0000c08007b5023d4880cc08024a1039db0805a080188f0009cc800e08cba0007202d0d40012080ed410024b8803c180001d0f65e080c03b476000246e2a98005e44a60c00a808002f5077754803c47c034007806e1cc009ea963b803ee080307d022e24801a1923c800280511080048080009d08006d301fc69005a06315c00262e04c80138090028011a081eae5000aac804ccfabfc01b00800f43001f5c804801b4ec001a0805213002eb880125fab24005408003fb0266cc80121f01080034a28b80003e084981700023c80182db17c007008008230028148018080a2c500036c80b424665401f8a72b9c0006080a5c50062a081283e5b700064080a057006b5880303460380092829fe4000a,
  0x4183400480cb63c00065dcd5800361a629400760803d7300375080140803599042ab8801e08000c702cd1c801e0559100030080018d03d5b0805ad1fb6c004814f1a4001c039834000e74a008006aabc6fc002c09733c03c6566a20018c02f93802b208034bb06b8fc802e080038f08005170044e9001e08025f9001644800c60003c0012080737f0026708014081ae9d0000c8801804955800120c0559300000480a20800d79551b908010b6d69000180820c630009008024c00648001204eb04003c1a1b0400720800d55679db8803c0b0c400026083034d00062c80760800d4f548088806e080039709e5f4801e08017a500fd1080d244613400102e17b4008a28fb4801ec080000d2730c0806c36bef800380807e9d000298806606e924005a08007bb00444882fa088fa17000034802e6227e800b4362940000c,
  0xb75c40006a49328007a0800ffd0072c4800a08017950178e080300800b23014e8080960800017080009d358975001408003b307dfec80880801b830265a481280594ac05340808eaf002ee480f6110858017e0800641004b3c8086080011901a1b0801e0ebaec0022080384b066c308042033864006e03d55000a8082278f0001c080062779840066080141b001568803a080003d711ce480362e8d98001e272ea40030713874002a462078001a05731c0028080a2b3000f6c80960802911000af8801e08001cd00b6048002080094900192880040228600036c663fc001a08021fb00310080720801127004004807287251801728abd540312080121d0325b0834e08976c30000e48240080eac50024548008082d16f00028480600800b1501df6c803a080015b00ce10801e01bb1c004e0800ceb00b658802c3ed6a0001e1cce2c000406d8cc001e0802a89055860803e,
  0x8016af001594804002ccac004e080003b044bb080480800c5b09bac0806275112401480519cc03740825109000134805243f7a000c80800dd5270cb083a0080033b08008bf005071001222b294000e08016d3023390803008047050395f0801c0800e710341e8801210251c002008086ef0108ec803c0800ef9000fdc8034877644002a3bbce0001808156910024308042080078d2527d480b00800e57314d7c80300804627000cd4803408003b31d775c8008021934002a236360000c08047cb0105e8803a0453e40020088e44b0000ec80160a0ba800d2080cb03000534805608081890002a880be08005f3bda70480f20801697002f68844a080058f005654828835b92401060305e8002a08000fb17dda48002366dd0001295df4c0046080bcd5000300804e0819e770012fc80b608092150002188010080241703b658801e06ab3c000608001cfdbe31080240813099001d88801408003ad0107208016,
  0x1e85f0006c605978006c08059b1000ac0804629a804003639c078008c13de1001920808b5700037c80a00ef514008a0966c97000018801253fc64006c08001e703e39480860800d0100c4d0819803b600013864b43000a06285f0007a0800fad003374807208cf6b900003880280807ef100c7c880020805399001324802808002a5080035f00990d000c08007550423cc801e0800161031c80809c080062f016998803c0800d3f00b49080e67c98d4000a35379000925994dc006408001c9080020909c54d04fe5927280002080a7d700cf8c8030080066500391480641cc95c006c08011fb008f3480c808000fb12189480c05e873401d2502e3000180433e0001202e0a4000e01e3e000ae473fbc00840803c4f0247ac80760812565000390801e08023350192b48054214344001a0805567006098801e080017b07c66c8022088e6010000d8801e08025d901f8548128,
  0x80332b064168825001b888003e080015b104fa48036080010101a8008018238e700082080472901df94800208091d9001bb8801001c188001201c0ec000c02862c00800a063400601d542c000a0f5718009c105ae0003008016c3041100801a086a3c30000a48010867b94004e083dbdd0003f080d408004ff094a4881303eefc802902b257802ec01ad90009c084bd2b00010880969a9a1c01320801ab104cab88066052e6c005601b59000240a3a18009c08009eb00181080340801a2d02f11880246e09a00002069334002a12bf18004c15ec70002c08006830ddfd8800a0800fbb0042248014081cba7000094801e068da000300805aa3000280801e0802a89021dcc801e0800959004948802a360d24007e081c3390011488034080040903a4d081740800e0959aeb880ec080157d18e8108046080017f00caec801a08051250027d08030,
  0x3318c01b8081dd9700084482bc0804969003144801a0802e2d01d8e88028080024b08004cf014239001401cae0002e01ece40030080063d02103c80de0d3068006202d694002203b760005c080044300dee8800a03552c005a080cff70019e080320ccee27000004806c0801849000994804202e66002504241400464080025106ae5880240f14500046d4f3dc006e0800e5900e8a8802a41f4940028104a24003008001eb6f00cc800808007130d3bac80fc3eb69c000a02a4680012a1b7dc000208000c7b376808064080352d036fd880500811923001fb88034080915100a4d08020080fe93001ff080540ece48002a05a9c4010c189f240018b9f28c002a08019b1156768801abc677c008e08065fb0004f88012080067900477c8020026fcc006a0835b27000150802c0224a800f00a63b800b40806b4100ee9080820671dc0512,
  0x7f7b8c001e0802abb093c6080360804d1b00e6948042080eb630020d0800206a09400340a0e3c00745a085c003c0800137080014b04638501b0089bc6b00002c808a074b3000280800017378660803e9eb054038416111400d208007090804c880ee080121f002b5c803c25371c000c01d55c0030080016117bd1c81080fa98c00380abfa4005eb6ce500012080006703a3ec8002789058003a08009c701d9dc803c084780f00009c81148c01840090082883b00072c809c28434c0002080001f08001e7311ca900120513bc00400803e6300c3fc81521272d000580e23200002080112d35ed3c809a080016f064428825808002d730b658801e080082923403c808601a710002815fde0000e03c6ec00120801e4f005aa08054082946700005880360924da100001c80660bfe000030085ed770001a08034080004908000b55a9ee9000c080025f19aee080620c029c0094,
  0x80ed65000354800c08070cf000b348006080293f0ac62080181000025165db0803c0800d2d0ac278827e40574c004c080b8c1000da48024199fbc008608018e5002ef080a0047fd000ea04b8c4018e085e6d90000a0803608004cf2a368c8022080274d000b10800c08059ff001d8880140824e8300091081b098a1f0013e08006cd00c10c8076027318010a0804e1701ad3481d20807b17000870802c0831b61000098810e1a356c00040803c4300471c8014048964002e802a7000360840cc0002080013d06c980800c080085d0064d880128959f4001c08cd61500008480ea8c026800840800af110431081800800185038790832608373db00007480c408007093a6c2c8020038d4400847d6f44003a0a12e0001a080131908194c8036080061703a30080c008045c70171808136080085f001ee4804e45f648000c08004274c7e208038299ff0011a02f3cc00ba9198380016,
  0x1549200036699fb40006080203300772880080800ae7827bb880caccd704006e080ae2b00600881b4160080005430a428039625c74c0002027b4800901451980010080017f0a51088062b8f65400341bb904000608001b7026d9080180a7700019e8a7ddc00860802f810243b88060aa9d680060089c7cd0000388018083c9670004488034043620000c08fe59f000018802a15a764002c081c30d00020c80240849c400180e5afc00cc08024df00118481f222dfa80048080015b08f2188192021f0402a6b653e8001c0801b91005cd0801e2fdce4000259ab90001c0802e7f04f3f880980804dd7015da880160801b7300450c8074080166905099c800a080321d080520800e47a704002e8d8718002c042970001c6c92e80024042a50004808005cb05be00800c08d471d00004880240800bb95fb9e080ae,
  0x800463005a54841008074150024dc817a0800233036128803425f2900026080b1b30008fc804008020ff09c354801a08001a5011710801e08161450026d4805a080033b0164e080188594f000120851f7f00010c804208005e7094c58802805fef80066080028d02970c804e0802dc500243081584f526000120831c510000648012080074f047a08802e5b85ac00549e7e04005a086670f000060801e4616f400b00805c2f0018a4801208004190800653005721004c08028d9006048807e080dfb5000114807208045af00583880382431e80292080098f004c8c814050569c00102156640042166b90001808000c735aa80802008000d3013240808e24e8ec00c0025d4c013208008f9002940820a08000c7080017b033745009e08034f100523080720802195012a9c80fa0801f0d00508880b008000ef039878804e0881f6d00002c8078836744000c080098900c83c8012bfa7d0003421d068002c0804c930113308028,
  0x26d6c00180800455128e44801e0819213000af8806609f0cc0014080028702c0bc802812b9c4009c168e4c00860233000006080106900314c803608015bb0207e8803c0800907035ad080d2732c8c0108080122b00117480040931c8300000c80426b7990009c0801d9f01d3e882a608010bb00ed0c8276716820007e03cdbc034e080055163ca98800e080036d15e0d4800614a1600010073c8000500c43600018223e1000100804f750013b0800c080063d002b38802a1c623c00809a20ec00d208000b508000e3045c810012081482b0002e4800a0809bcb00034880180800a7f075bb880081642780006080049d4d8114802a08029a701452880180804903000e18806a289fec005488f7c40060083157d0007bc801e020d000026080ec1b002aa480cc2c215c001c095a9c00960803b3900589880f8080ce9900014880ca080210d00378c8168081002d000654800c,
  0x80009d08000d33613210030033fc000900802e5700516080800654a0000a0805dc700639c801e080012508001df079d11004808020c31392c0806c2f96580036081b91900060c80240edf6c001e13a178003208159110003d4805e0800eb701a6e8802613475c00121edef8000414d360012808005fb006d1080b80a10a001940800e2f001a9882fe0babac009e080007f02efc08088085b909000090803c08053801920801d63013254803eda46380048080002f08002770ff339002e0801d7100c774802a080364f00f3d880846042f0002605c854000c02c264003a0800ce36aa0888030446ad8008c0803e6300cf80801e080132d00afb481200978bc00900801565001f3480d0211254000e3e21d8002e901a64004a08054df00f958803a08014b700f8048012080006708001510cf4e1025ac13514040202bbe800b4080b9630005808006649afc0004022794003c,
  0x80064d0028b0801e02031c00186b3454002c0216140012235078000a0803143001554804a0d6cc00036145a9c01000800241084b648024034cec001e24bdf0002c834cb800400801459005fb8801a0219dc002e0800a9f02659880180807f8d0077b880aa08111fd0001ac80a008076df010e6c80081f7884007e3ee348004019f5a800740a36f5d000010800a04ddcc002434e21c000e050b48005208000c70430bc809e2283680028080022d080026b020869004a0802dc7003dfc8114bcc0740052080259702e6f882002d32a80066080900d00079c80100801b2301370480e417555400246418d40018080e6ef0047c4801a080efb3006208804c0267f006200801c4b00a8108006080036d0c36dc801c08011ef000f5480080800a3d0039948018080253d02441c8018060a1c00480296e4003608060d901774080040805e69021678800c,
  0x4b75c0312080017b2f21a0808409bc88002a09ad6b300000c80c60800b510a35d8845c0800d1f009a80800257416c0016080006d080015d03801100f826f7a0004808009ad00751080240807ce5002668805a0806037017dbc801802c69c0048037f94007e3a3c48009a23a0fc00180806965000da4800202b57000040bb2a800aa08263b1001034807e03ba380070024288003e63063400460860e51000210800808000fb1b9160801608004070092ac80262d9ab802400801633064628804c0800e6b2b73d0810ab3af7400340805e7501f8fc868c082a8f90000bc80ccd6995400161863d8004e080571f00060c803008119a5000fb4801e0bcac0005008001d3007c60801e029d4c001e08006a300a52880284c2318002a036b7c0012019e60000c08130af000498800c58d6700006200904002608018850195588052084616f0000b48072,
  0x306d4000a0801e01000be8803608000bf02921480d2138078007a080018593e6e480300a44dc001608004c10172c88030415a88007e080003d08000951feb1d00240802c77004344820a57edf0015c08010250519788494579f7000a20801cf9002dec80065d9f8000280806b9f006630803008001a3042c30803c0263580038080a937005e78801c088b29d00009080f8080010f997b4080180817ffb0000b0801208012970434ec813e05b6d0005a0807ca300ef24807608004450e29b0801ea92444002408000f10440dc8014081439f0024c48004b7acd4002020132c0084081007900020c80301cd23400ea080006b08000ad0e17a100d80807e2f0016d0800a0800fd1320c1c80980800ffb2692b4801e0806dc30040308064080009d01ca888050080082309e94880dc080c371009f3080020801f9900140c8028080100300329480140caf34003a0f19e0000c080038fa0252880c6054294002402eddc00d8,
  0x953ca300000c83920800469005c78843622cb6c009e080fcc50008e0801633b36400180801d89000984802631167800960815ee9001a3c806a02af18002c10f2a0001e08daf8100002c80340800425146c0480120802a1d008ce8801409b950003434957800140803095085f6080100800007c1cc80804a080064100ceec8022080103d009dc880323722d400a2080094f8a8900803608051710194d4809c080ee7b00134c80120800e3b0021588540080224f00483883f00803c290003e8804605a0b400180801d7500123c802c066bcc0028021ef4001a082554d00034080180805341006b908040080df0008a2359ec002c1c8c1c003a1b68d0002a0800bfb10be6480180d1d9c004804815c008c0d6574000a08117f70000f080120801bef06549c805a080ac370002288032467914000608030bf02ee58801804218800a6086acdb00005480180801b91052bcc8038,
  0x24be80006608000b30989f4804a08069490071e0803c08010e7003058808a0808acd00029c80160897d2f000018800e081c28900010c800c0800a4900b75c813608004a303b538809605ae4c00e40800e6b003edc805408083d500081c8026080021d05eba0804612ef9400440588bc04b0080151703661c80fc0a684c01800800757002e9c8042080124700bb3080280802ff90100e080cc096ef970000188008204598001e30edf4008876610400060800d3f001aa080c6a9629c00060846ce700004880720800d550013bc802a0e511000e408130c10002b880201a9f68007c04dcd001be080751f009ae480f608016d9000d4880040800d131657e08018080139301b1b08054261ca8005a03b2bc001a1deae000a6093331b00000c801408037ab00208c800a1010b8006e080223903e7bc8010361f140012080c173003d98800eac103c001e1bcca000d2745c6c0088,
  0x8041f9000aa4804817082c0066a3e960001a0813ddb0002848028319af400320800905004418800c080654b0003208054cd79c80018cd0a9800100807edf000558804208b95c0002143ce0002a0800337080061700628d00101859340012288c1800360cf0b4002a0379f8000608003c700738c80201f592c00c408aff6700005480480802581017a0c80440802735003af480462de190000c40ada800020804db303fb4480a059db640042080abc5003810802a080201b009d448012080156b0171a8803601d79c00bc0fac1c00040802b4b01d8d4801e0454b0003208076850005bc803a080010f011088802a0a47f4900000c8012080334100084080020804b8500c26c805e071880001e12b94c004208005ab078cc08072080042dcb06ac854008000f12a97ec801a032a980004043f2000380805053018af08078028fc0007e3d08640022,
  0x800067027ccc808a080103f076f68800c080006d167d3080500801ebb03d6d0804e2a0c0400160800049065838800e080e003004ab4801005d7140036080071f085380804203c4740228080205f00977482000228640012174d18003a8be3cc00028c743000429bcec400360c75e0003008002e3005b4080787eed7000120800c0700f1e4803c1ac81c00de3d6be800400385f8001e08005770498fc813e28cd40005679ad34000409873c01c8086b83f000084807408000f102f1ec80d8056fa400040559bc001e1072e00006030f840014112114000a0800623037a28800e082b43b0002fc80180b70ec001e08001f302357080280800bcb00510080180ce190009e080016f02ffbc840e08020ed0099b884f824d8f8000408012fd086e808012d6e99c0084080094300516c8072242790000628257c0054,
  0x29ef84000a11c7c0001e033ec4007e080a4ff0004f880c20803463007e1c8030080194501adc48096b956b8010c0800da30052e081f422e3c8003440e570001808018490132608042080743900038481f8080013d3b95bc854c029f04000e08002c5006bd8801808003fd702508801e0c7f34001608317a5000960805a080831b005604800c0305dc003ec1ca08005825a5c8001a08005770251e480d8919714003a0800b9910af10803e446be400720800bdd001990800608001eb06705480122f8fc000880802a6b0144f0803c0803dbb00055880d42ca7900274080009d08000c102df49003c080050907311082b203d23c003e080c48700019080de1a8edc0048bcd244003608054a90008f88006080148d00787c800a11d2b80032080e2fd005bb4802470bafc0018ab8f6c0028080149f0019d4803c0800dc705b6d4810a029a40005407dc18002e,
  0x200d4005e08009f7ccd200800208041bf0003d4817e186900001a0c7db4d000004800c08078fb002044800a080004708003a108e6210198080064903e3d0813a528e0c000608077ad00527080643346c800cc0297f0005c08001390239688090031e8800283961c8000c0803761000690806208503b900016c80ae0800851003c1080d00804ce1004650803e2f576c002e0800061059f2880b60800f47002b348034084666900033c80323a3e80040e0800821004d6c82b60e86f800260f7ffc001009381510000248006066d80003611af9c001a08002dd004de0801e3ad30c00280803d2d000a2c800e080010f021f28808408017f30014f08004090b1eb000048802408001cd020b20812c021f48024259a2fc021608212e9000568801e022b7c0088080037100414c801a7670f8000441e890001a08005ad03c14c805a6d22c8001c082deff000270806c080319f000e888002,
  0x80154302be94821c0810ad70047a486c014cdf4000673fe80004c08004d543c038801e1516d400300eeb3c001e083cfb3000150800c08024f709cc488030080fbf3004ba880600802209000d0880081fc8f80024217a80003408001b103adb880500800923007c88804e080228509385c8042080037701d06880a0080030108003f1018cd90060080065b00511880e00950f8005e080448f0008dc830807e38c002e08002d7007530804e080368f001104806e106588004808008e90072388040588318000e02eec400480803f670083cc805e6c858003c0080002b063000806c083b8450001f88074080b9ef000440805a05ebbc0016118aa000aa520a440018089b10b000044807e080b61b009ce080400800b890042608030184e0000c80803bf5000fd0815c08029ed08897880e80800d2d1884a880740c370001122a651c003808006bb0028548034037e9c003c080017500a80c8068,
  0x8003b905d628803a02049c025a08009a304dae0829a3a8cd4028854358c01680ba2adb00000480180b7738d0000048010095ed67000024800608021950f597080080212200078080121f011e10801c0800049080020906a159004e7700ac005408026b301191c813e652368000216f994006c3b8f6c003608f71f500001080100801459066f308012080022308002410091a500020800b9300fc58802808001af008868804e02b08c0038310814006a080083313ce7885de08019b50039c482320801597000b8880ae08027c500117c80020601a8001608003d70100ec80267a53000058618f90003608f4b77000024801a204790003c0b49e8009a0808ec7002eec801e08000fb080011b01a98900020806e8900077c80241214fc00a8082b98b0001fc803c40c7e40064404a3c002a0800a67181fc88008073588000c081e4610005f080300528b000160800107026d548002187be0004e,
  0x8001f7080026500c895000e0816cf3000d60804c057c18000c2ed5b0005a08013af3d06bc8018a465bc003608004637b5820800e02da8400641f4b5c004e080045d4ba6e080a20ab8940042080622102071880060821b750003cc806008013c30fe6dc800e0800eb703b2f0804e08005a71db93480240800eb9002a2c800a08003e500c52880b4080085303663080480802f27025f8080b408003a90558488002c88564010e304b2800fa01ee0400d80800c313a45148504081c9190002c48014081522d00271480c401db5c001e1094a001260548dc00480800dab3a86b4804a080468b01939080240800aed011d088036cb1d54001e0806b2300850080521e6d74011a050c2800482ef398000e0805b4b0209748054080c3670024c480163e1fd80092152c3c00948c414400020ecd3800120817a1f000e44800a0800061080009507f321002c3e3d8800960800c732960b4802a,
  0x1b4c48005408092cb000e2080282e677000545a88c8001809f46800305cb638003c0805873012a2080300802329027000803e4e57140070081856900081c80b608189410019a880723e0a7c01a47adf1c01000801ff3020a5486660802513004d408198171510001e082bed30001a4803c026a0c0014117fec002a59c62000100800b931212c0800208068ed005fb4801c08094e100207c802c08131150021dc802e038fd0000607a42400367e7de800061d02ec0026080003b050c00801e07c534000a0804d2f03b85080480829fa1000120803208ee4c001808002810073fc805408001e76ca66c8024080049300af94802a7c90e803d80199b802340809a7500323082d60800b5700ad14801e08008db008ee8802411d500002a0c3494002e0800ac10752d0804a9359d400820801ec102ca788042d8de5400382598340004,
  0x9f329c00580802f0500c5ac804a082b7cf000088805a020adc0094080021d4a397c8102080d427006e888014080315d0063a080520800abd127adc80180ea69c001213d298000c038070001468cac8004c080017574bad0810448a7d8022607be1c02600801f4b0065848304c8454c008a080043f0067e08086082e97b00019c804ccf70a4001a08003474b3e788036080046300cc4480642dd4c400204b4f4c0018d5cd1c001c08034a503b49c81022cbb18004e08024410722ac80380800c3103b7ac801e49f7600010028c8000a20be7c400600808f83011b8c800e080a1050013a0803c091edb90000388114cfeb40000408141c50005e8803008000c108000f134cc69028a080031d2d58fc85e830df94001e0802d1d00b0f8800a0800407011de4807415f244001003189c007201fa280006082ce0f000bac80686a2de4001031e864001a,
  0x80356f0768908036ac2b4c00d8080678101011c806e0800f67014ac88096196c0c00a0192ef400a808006c5002fdc82a89e8ce403700921be5000024800608001cd2ef1a080323495440022080012504f428803204d6440088087ffc00420e1000019204844400300802755000a8c80140583cc0030075e440018080146f004b7481480800a610075e480184a4294000621eb98000c080041b11a7e0805c3695c800723cc28c0018024a64001208007db001c7080ae01d71c000616b2c8000c2950f0004c4ac898000208015bb0012348142080611301587080a23ac9bc00ec05459c039c5e3de402da01bd680024050a00003208005513703ac803c0ef86c002a1bcc70001c0800c0b048be8800c07668000265ea36c004008042b501880480120947635000030814c080a280006,
  0x807bc7005a04800c028e8c002e08008ef089df0803208005e747afa4803409834c0150055ca4020408090430052a480f8080013d017d6480d00800db7021444801e02f2b0002a080006b028ca480141cc4d400060bf0380072080f88d00484c800c1edd3c013c1f073401740807db7004e6c82400800d0102d984803c0801763003d7480980f17d4001e489dd8002a4af9cc001608107990007388026080de7700016480480e0804019e17fe900046023bd400661edf980048080500302d378809cd6b39001ee1e2264001e08211bd000158806611ab24003ac6a998003c0f8760015e086841f00004480c09db2fc00820a94a0008c08003cb005a0880360800a6f00775481d80802a97098c4c80020b77a8005a08075e500679c802a0815f67001ba0804603e6dc001408006a308db248004080025f080031d03f63d001e09a878000c,
  0x82aeed00025c803403fc3c000208d81e1000020803a4388ac020c92832400220806c83019e30802c0351c802aa0c9ad40036453f48000e1c3fc4001208174a9001888806c08006d904f7608072044404059e080080f039e40803008059570008a08006024eac002c083439f000094802a08000710654c8808288d484000c080264b0219248062080a5850014c8801c08813f100015080de0802e3309144c801e0806f9d0016f880680809f91004438805419dc600028080a94300063080b408007c3005d18801a0279640006080132741b8888034080139d00bdc08080267140004e083bc7b00007c80a208000430555a0809a08002e761d4fc82c608001670174a084540801b9d003f788188080028d061408803a080348b00276c80080800bcb46f58c801c08010fd021dbc805611ab0000108c4f60001806ea90000608060bf00065480b608001cf080076d009ba900240800e27045890808e08109d50003848098,
  0x801a6b150714800608000c7080022d017ac100024c0dd4003a077f88003c0808215008bb080320f9a4c02da080013300c828811c0845be30001008030094c05700002080060e6894002a130c4000640800463035958801e08000352cdd8c803208000ad2026788036071a0400060801f39164360805e2744c400c2080399501f5a0809a080f2ed000504810a76c8b802680e8218019e08098c90006b4806610fe0000300840997000360806e0803a790009f4805a08016db00493080284c4940000c080279b053ef8800e08003fb3c889c80880800455014ba4801e080009d4ac040808a77ef74001a08002810074f8802ec59964004a080402500c8a881a4176a400088080017f010d1080260800c9d001d2c80709d29840032082e9670000a080a8080bd190003d0806a0800b47a9301480060801051154b90809621ff84000c08037a304542c800202db480054020600002a0808e250059248030,
  0x24e000016080019900a67480de0291480122080210d003f7c80ee080677900448880ec08034d3025ba0806a0225cc00724d75e8001e0f7f140086080013700f0e08010080087101a10080840263b8056608059f30033bc804c026274003221a6d0000c085f15500002880044f1310001a080025912da2c803a08001f70800509011a79001a19789c00043d36d4000e283810001e0800ce52cd8d4803408028d50006b480260b8460004c1e6738001803af080030c5adc8006849d7580064080004f08000bf0799210044043988003008430190001b88040080092b4c8168814408003b9007a10822808000830800119197ee1013404c8f80040ce1f1803de080d5b5006e4c80d2080a561006e888014080263f032210801c080476f000bb880201ae2b800a80807859004bc880361d3524005a3acdd8002e374cf40080abd66c000aa649280006,
  0xc2a848002a0330f4005208019b51cfce0805608052c3000574807e0802d49000748816c08112eb0008a082640801a230130388012080a41d0007d4801a0ef6c000fa08003010cd83c804e08a7359000030833208146a1001edc80a08d97bc000e08023f30190d080309d0a90002eabc7a400680803c4f04b664800a102c9000080e2cc00076096204007208001cd02bdd0800601b93c003808005950292dc8012ab3370003c0eb9a800600a595801dacb610402882a1c640028080013d080024b00b8ed008a643f500036080025f510c9c803c070d7c00660f6fc001d426cec8008c7fb68001c008001fda50000813a080c9b500011c80240198d4002877fa9c003285d590001c0801c13022e18800208000fb0cedc4801853e2d40004080008351d0d480b404784400d20806f6100f630809208000e308002e308ae85009c09608c005a,
  0x82f10d0004a480020804f91004b5080181a16e0012c0277d800b22ea49c0008080134f00141480be0f46c805e4608210002210542c0062080028d0868a88004054b40001e080010f01d4b4803c01c8b4008a0820a890015a8801a5f5a540022176700009808012410c5890801e15ef540018085bf1b00016c80d2080cf7d00214080280803581000db0801e080006d046c5c800e0807217007e38803408000530a7cd081d008000c70419f0808208004c70800617004aad000209486fd0000288096881b0c00d20800853012638801808edf9b00006882882d7ee801ea080035f0800647004f1501b8031c34003c0800971252e3c80c608022ed0207b0801c0800a13023748800e0cab8c003a5fa168001e172e9c003c1a3b8c0084080266900252c800c08265b500018c807e080057700421880505cb228012a15959400200805437000dac800a0809caf00609080120823e91000d7480aa,
  0x735a7400243d99ec001208019fd0f3ff0808c612dd800ba083596f00004c83c6089fd8700002880fad6a31c00486e3d9c013e08000e3013308804e08004d576f1f4803c0afb0c003603d8780060080006502b3f880060800059d5f81c806e080074f0022908012134024000c0805507003644802409772830000148018654c1402020805bb100a188801e0838d73000714805c081281500017c80c60c6c68018c08021e9002f208010080023901c5c08170090ac7d00002082460802cad077e34810202f890009a4f008c0012080006d04f5d880b402e950000c08041e700316880300800b3f0fd728808a5f7b0400380474ac00100804d3300092480261fceb8004c081a5330005d0814a01abd400360800abd0223b0809c06496800120260dc001a0803d91018800801e080efad004f6c800c23b61c0054382c84004c0800c0746079480120800977021f18805a,
  0x4d493c0026027988016208514c10001c4813690c7f80006190134001e0800f070015f0802008317ff00005080341752d8004408005275523a080a056ee6000a4383cd80024080099b032ff0803c0802fd10077d8800a141dec000c1fc8b4004409a9ac001623b21800780803ae100c858804e07452c00620f4018006684b084000416ea8c00361063080020097ad03000028806608a650d0000348370080685d01bbdc80080804fbb0117c4801e0e50100118080004f04344081d40801da7000be880605cc058004e080b7a900077480080800f7f0050b480840412fc00300802b3100995c803608016150046b8807e0810e89001b1c80181b1e7c002208c5e55000018805a0805c4d019464800201ecd0000c05bd1800460806a7500023480b00800907009ae480fc20aecc011a1b8d80000608021f500306480102a0a2c003c,
  0x847b010000488014691a30006c0802d890004d882c40809fc700017080a00815bab0005d0812817e7c000d2080069d6ddbb480b4064a2c00ba080d9ff001f40802808017e907ebd0802a1037c400485422ec001808002b30144cc807203ca9800746772700018080114702f860816e2059dc00040807087014124802408b09bf000054802a08006f100aaa0803e09182c00b2caf08000620800a1f001bd484fc96c1ec00fe080de29000928800408304ff0009c08032080065503c194803401d2ec001e3d4e0800380800d851fd498819008002650c2cb8807a088d540016080030100a8a88014082cc8d0008e080040800ffb0010c880187869d8003e084d69f000124809c08000711d888c800c0f85e40082080b875005538804208001df017ae4805403d70400024ccbb8011e07559400f808126a700010c836c7d58f40012081b8001f60269ac0060,
  0x800a99001b9c800c08007cf09c6e48020062a2c0076080411100cdc880bc08020770010d081ec08021af0007a880ac08006bb074700812264e4cc00e408257b300006480163c74e8003803e27800160800049080024b0345e500120801cb5015e88805a08db64000c080008b01b60c801e114900004e1dd1440042080085f006de080500805d050002c0805e0805567033d5c801e08004810054a88060081c9f9000108801e0372fc007e01ec3000724d5fa400420f5d4800e608000ef01525c80400800a21c17c64811627275002a43e671800d408001eb212c80819825bbf0001660f66c000c040c14001e0800737003e10806601cadc002c0ccaef9000004809a039a380002601e140076082f02900037880120801ba7025ddc804808002932188d4805608137d50006e8804602af0c0020b13cbc000a780348000c0800161037a108042076adc00ea,
  0x8009d94c46b88050094d911000028807208136bd00109c80aeaa8168008808bd78d0000a88072080392f001c7480020800f4701c4308828102320002e0807e7d0068f480124b3ba0003e0815511000b3c8030080bd1d0002ec80d8085071100004c800a03528000360831e9b00006c801e31876800386b4148009608d917b00003480040275ac0012081d7410000f0803208003f129719c805808001d30158648002080075108cac8807c0800a3105f100803c0803e770037388030cf05e800080800c5f00c1e880700c03a8001208004090850d48030080e0530001bc82f0080fb47005bf480940f4af4019a16620802dc0801a0300fdc08028080033728d0708012080568f00cffc816a0800ec326ef5880661f9264007008119a70008948030080397d0011c48030084de4900003c8012039c48005001ee080054089e033000020803a0800a75002634805a0806811006b58807a0800c5b357df48012080a459000820803a,
  0x179c740012307090001623445c004801e4d40056080959b00ee78826208013930b4d2c8252180000b7bcc00809c18a15800de084145900003c800c087ba85000024805c080227f045e8c800608002d7080089f0057d100ac081dd9b000318801a0806697000e14806a08002cfd6c830802c041b88004283df2c00540838bf70000948142080006703fb88803c0800305007cb0800e080469d006f748076900e280120083dd8900034880208d3328002a0ae0640024099d2b10000148028080010708001bb0168b5000ed4f740043808010933ded90831e081008d00068c8010068874009608003b3a1d018800208092a101052c801e2a4b0800e408000ad0419c0807c28405800c00984f6700001880060800cf700a44c80a201a058000808036e3003a48800408002ab080049d00b16140324398d4006482875c00180803071083d3c807e080453101f698800808e3269000058802e2f0004000c08003ad6c09e4801e,
  0x5981800585ce24801a40a32f000660800e2700122481200501cc04be09166810000388028120b28004a080050b4b39ac809c5aebe4000608005b30026c0804e32ea1400247812f4003a08000530e03b880440b19e000d608007c94dc1e4809ecec9d80006485374001008012fd013a048030926874007a08023d50051c8804008001f7080037101f0f900060804f250050ac80260ea760010c080a44d00ade8809602ae7c00301db22403ec064b9402a61efde8004e0815ef90000a480240813feb000274804e080f87b0002688034078b700018080df33002c4080200800e590683808022b954dc001e0800d0f1c0500802c082ddd5000158800aa3f79400180801bd9002e7480480800757002cf4803c239a6c00061cd130004e09deb4000608228830004f880e02ce028003c879430002a08008cb00a384827a08795f5000048801a,
  0x8009350eead080420801079325dac801821abe4027e086d267000040832808001b70741308062023b0c005a219838000c08000290928608130a7e0800044081ac5d0000f88070459d08000e01de7c0036aa11700030080fef50016d080780839421000140800a0801c4b004ca480200827bdb00041c801c2c2be4001808b18e9000084807e0827feb000d98801815d0c80036175044002a080169f001068813e0803a1f002424807808002a1053bd48002080528101a5b8809411790002400577800542080775d00049c801606471000440805123001ce8803c1ac1100018080128f01376080720b92afd000004802403e50c0018080023304ed9480160800b9303aae88014059290008a080690d00548c8022db46680012080eaad000654800203cf7000762c937c002a0800b5100a71080060851e750000e4802a08004e1306e708012080008b080020b0bbe9d001e08703810000308284,
  0x801ab1013110803e080006b0d954c802409468f7000014802208001eb0991f881ac0802b970a667080f0c1775001480800b6f721140806e0801e4f002fe4800a0803a2b005730800e08002a50496fc80060801567018d5880160807a2301086c80060b3d90001e07958400de43ed3800122dc12c0074110dac005a080038f09ab5880940802275011f108008080016100f500802808066b90002d0804e7d169c005c0800a9f4419d4801e080003b08000a31068a1001e0801655009f4c83de083182f0001188142082302900039c8006220f08006646001400aa08169d30022d8801608007eb0033fc80060243c0003c02aa9800a408002d708003fb006e8100e4036c6800b47b9e90010c04f24800180801e13004b188002080004f98cd3480d005079c00380a5e4400780805243017bcc805e089d379000018802a080010d08001cd12c27d000808002830058dc80a00800167080044501788d00200800c2f002e4c8094080102b07b84c8066,
  0x1028cc01d808000950223d480a2080933d00d788805a080214f0a3e54805008024c5002c8c8196080025f010ba881a60801b3100820c808a0909afb00002880721383440108080064d002674800c5bb79c01840824ab500018c805adb7320001a6e785c002e660d50002a5fc484015e828140003aa146cc00320800989003098802208022390f8814801e080396b005178800805b768001e2df134001c080041b03986480c6080024b1c50a880240800067080044302adb1008c7c629800e4081810d000a10800a0800083181a34810e080220309b88083b408000a70431e8800e08000b508000e5039cad000602bb10002a05311c00780804d510006ec8046093660005c080843b000b7880241337600016080055d21ea0c801405afbc00160800b472bfda080500800133091c0080baa62b740426080022305c540801c9a7748003e080018d08003cb026f450034080122b00f8c4803c080103d002d54804e,
  0x8006072536288118080048b03c4f880e60201ec00900adb540210049f8400645b2ffc001443a864000a08001eb72ad58807a080254f000acc801c08015cd00909c804acc9da8001c08008bf5fade0803c03fdf8011008003d7980b88801209af4cb00001c80120801f851741c0800a42c8f400b4080febd002454808c2e9064005209eb0ff000018800608036e9001a4c800e126aa0001605c034002608007cf5f0b488052080062b01ef0c80b0080336b03014c804e0818f25000128804633df440174080065b068b1480de39c018016a081eec02700802beb021c2c80f408000f101473c8026053ed000580ab0000056080033526a0f4800608014210edd78801c08006532fd33080060801ad7000f9c802460d074003e08005a70743c080700818fad001f2081260843d8f00026480320803c29001790805208015bb001a7c80260b78c00006091ffc0042610b70005a,
  0x7cc714009a0800a8100a9508144d4a70800388d04d8002408017a500e17080180802b8d064160800c09766b3000028800a0802a8300c33c80180806ff101ce8480080471f4003408006fd004a7c801e72e0100018081495f002fa0803e90455c00f008003710e65b480e8071a24010e080dc310016388098080092b00288882024fef9c04700800b03006a6c8046080062f00f228801808005c91c43e880540801051298aa08038080006711a5b08034054a3800200d1b4800420801a87000c7c8018080473901a1f480b208001c90145508008081ee890007608034080083f06394880964062e400205cf05c0060081ef3d000bec80366911e0001c07b4f8000e0c79f4002ecde8d000a2da250c00f60803857001b00807808001b708001fd0338d1000c0800e8700160880080250480006d4ca640004086c41f000054804808002dd00e7cc801e01c9080108080092373fba881d0,
  0x8046c90196a480320800065062a20800c081f55b00078880460385bc003c080b11d006f3c80500805d6700052c80100a2e1c0090082634d000234802a1cab500074080085f00a9d8800408be54f000060803808024a100d930801e0445fc004608003fb039918801408006550035c0803408001258005c8803003ee68002019314800a85b2e0800be08d2d0900003c80320804bbb002b488288023be803e4ac37f00042034bd401de899fd0003808009f7003680801801f030000c0804b3100318880160800f072f2fd4802424c81c002a08003cb006450801e0803df3005d84800275db10003c080021d01e508804c165de0003c048048003c08daf63000030807e0800e570f084c8012166cb000aa3557840028080151101f08c80780800d8b003b1c828a08002690cdd7883b40800fd100fa008028bfb710006c0c2f28000608029d50005c480f608005770a82a0800e,
  0xa4192400200810271000214802a5bfa0800280819cff0000d880380805fc5020c3880280803e8700895880140814507000e60800a1a499c01380800a7514655c8008080031d064ab480b2020bc8005a08108d9000114801a08032170013c08006080112d000f6480cc2f645c004604695003f208000f108caa4805a42b2a800300800a81014a58803ab008ec004808f5ec0026080aabf0002a881c0080183707b0a88056035c9c002e0800029080010d3b754100020800c8900221c800c077084002e0361c800260803a2b0019848082820e480050080070905b078802477f1b0014408001a3851738803c5df830007c08005ab01ac8880380800d8b0e2d48817e08009050102fc8018087213d0000fc801a0802e370011f8806408000614ce78080300a1fa0008c08005091258a880240802db30628c080d82b1c900034021ca8001a080085317ef8482081f8bc40374080009d064234801c,
  0x818afd000cd4811e08004fd00e40080080807321000e908066084b06500032c801c080059f19a37c809e1aeeb0000a048b340002370ad800c0d590980172080173300261c80fe082dc800360803d91047c9c800a080ce510033d880140815e9f002f9080dc080490d000678803208009ad0033d48010096a31d00000c800e0807e7d005ab8800c08000292c98a0802e17bb3c002c08169b100020c801c68c7b400480824dcd0000e4804e2fa5880048080c27b006078804a0800ec3035134804008010930011c480480800133031dac810ebdfaf80164037cd0001c0803d7b02ef38857205710400a208012fd013db0801c1eacc8003008008231fcae880ae080259f00573c8062c92e18003a03915c003c0801471028dac800815053c005a080307909cd58805e080064710e4148008091be65000014800a0809a250036d8801808000c704b73880e6085c5510000a480ccb9e43c007c08000970e6bec80a8,
  0x38f1f0004405cd28001608024c5004d4c805c0a664c00460801fe7001c38805417bb90000629e3440050210dac0010195ce400d267d400013402fc68001608089ff000474803608154ed0003008014241178001c080e4af0013e0808008000e90c4720801e7bddec003608021950057c8801c080055d0147c08002080003d04f624805a1cf47800f00343d8011e0857cd10000b480125cb9c8002402dd80005a080050b009ad481760812761001be08246cb4fbc0288042e8400f406bcdc005c080f79f001dbc806c080a6c9003a4c802e08000970291f080860800b6f967f84808a081e44f000730803a03b85c00480800059d5a5848030080028d744e7c804a08010392b7128803ad3cb9c003c08016750c74ac8020080161901c924801c2368ec0098080023b08003b9019f0d00640801c27002d8480320d4488010c28b18000a408bccc5000068837e,
  0x800c6100845c80be2477d0000661ce84005c080667d014d7c812a08000c7031a888264080446f000bd08006180000b90ed9c80320f11e0002e080a459000b34802c0925e810000448018080300100a414801e080124130bc00804e0806661004fc4801c25aa840072ad7a68001e0800a8b15842480b008017d5000994815a0800a4902f17883da08196b1000d348052173160002a0803c71000b4c8008021f1c001e0a130001a4080063d729c588120081997f0007a880ae0aea1c0088080007f1922c48036080199300d9e0802c13853800180805a2f003088802899ed48006c0aa190004408022630924e8807c0800e7d021150804e080030508006d3007045001e0800a7520aaf88008214478006a08000a308000ad022add00800800137016444802a0806bdb0002e080ee080dd5700018c809e081b3ef001838817408014a1310ee082e20812e270027c4837c0802975008a3c80e61ca668001e036374002e08390250006c08018,
  0x80828500d044807e080008908002690f451900aa0c576f900000480220c91500090060e1001400814cf50016f08016936e4c017603120802dc0801807007760831608004b102a42c802c11836400223cad28003e01fd9c001e85a020005e1ccf7400247fa364001802dabc00a40803f67003bbc800a08022390313b0808408000c5106788800810f68800dca7af0000380a567e900001080a8084bbcf000040807008075f500036080440801a8700d628800608277930000a4802e08005990ffbd080b060a090006c1c0b9803f6080073713867c80820801529017ec880020850d490000a4806a08000df15b2b0803e02a34c004c0804ffd008004801a0e2d68006a084a3110000b480327c583000ca026e8c00a2022ed800920828aab0004248238b95f440018080083f0bd8dc80840803a31001254809e0825b130000b080300d0750008e08018a700f72c80d4,
  0x80329901ea3085ec06a338007808030850a3db8800e09892400a053816400440ade4c000a0800d030040508012080095906cb4c802608006ad008260802203e994003e08ec003000020804608010fd001134808c0826fe900010c80120802e070005a8803c57c0200034035148001820d018011008065e300048881ec1000025c3d2708082080194908b5b4801e08a3f000120800821004a4c80261bd2e00040127860009208007457c83ac83f6062ad001b008002c501e6b0808208033cb085a4c801808006fd005a24805c88363c007658d71800663bf2a400684a8c7c006a080006d36a128802a080022300ed9c800c080169300423c802c080159111195c8024bcdfbc00420258c80040b15388000e0803edb0057048022080187f000d68801e0804b310099b4801208009a905476880180804067009c48807229f72400ce08a76b9000098800a06e04c0018,
  0x5a9000176080849500239c80109bf28c0014080025113d12c800c081246900242c8096019b68001e080052700445c802a9530380006080a3a5004b74804c080311900087c804e0800c071813c8802401e1b0001802784000a27bd974004e0800aab7de7a08006be4ea40054080392500476482060883c710000a082c80800b6f001530800c08004435e9068801408018f5009590801c080001f080006b9b12b900a8080102b0019c8803083e1880038080452b008888803c080049d99fd00803a92c664003ea58b700004348dc8001a01a23c004c08002ab1f3f7480d43022ac006a036cc000a40fba08019c080060d003e40801e17255400b40f7d04005608012733c47908130080010708001c10bfb5100500801a4d00db7080ae08108730019248016080010108001f301b0a90014080222502f6c0806408000530800125d4d25900481dcc580020081ab8d0001d8806c080148d18d4b08028081b3a10004808098,
  0x8603800ee20994c00ae1c6a7000c80800049080033d06302100423c6e6c000c02a3140016084eb230000488002bdbd74002e5792e8002003ee78003401c35000420800b932e00a48104080098900a6cc807608024d9012678801a080017f0ad21c810805343400106b721c022a0802c170104e08118080958100303081da1b0d2c002004ac3c00220809acf0001c88024343d10005a08000e508003f10204b501b60800049080006d3ae331019208016bd00e43c809e027fd0002e080ddc500680480021b0670001e080092300b284801e0800647145e8880a00801b730083b8803c080002508004250c31e100a8080010d07bc308002080f7d3001b1c800c489944000c080008b03227c80122d3518003a080027701f82480d2081a7e50014a08020080887b000220803001ff40001e0800f0d004c7c8040080004307f6bc805608016190d1ee883cc0800bcf0b9cc080600a3400001004c5600270,
  0x18d968002008005651291a8800608012cd0ba08c80c0080067f00e02480284655dc001e0dabb00002080045517c3bc801608302290000c080120800a9f039204800c023f34006e0a0eabf000008802e080204d001464808c08000891942f4803402939401700801ab901a194801c0a5a9ff00000c802a080431f003de0804816a91001ec08009c7001938807405b810038207e42c01dc9ca204006a2fd00000a45040980028080001f075d68c02c0807eeb004c3080784800a0001e3999f40016080061f006e2880620801ca3000c4c807e03e4f8002408003fd063f1080701678b0003003a6b00090080017f0a4af0804a04019c00640800e872a549c80480855b6700003c80180806c830014048080324e1400de081c50d00042880220805d9500185480060814e750010c880e0027e38017272de24009808f3911000014806402b7dc006806f344038a,
  0x800bfb002b7c801ea4f230000a0805675012894808462d39c004a080214f048b00802205b254000c162984005008018d100170c80360de728001c1c1ca0008c08012fd00fbf8801e3944e403d202dfc8040003a1b8006cd54d700002057a9c000a1612f80014086dab10000d08004141c1800140985b8b00002081502ec280000420c988001a08467870003dc806a080c4010002d080a208e7f40024080050b49920c804208002dd007560808001dda0002e080e17f0004d480480802ee7001af480140801c5505e6b480960804165001d60804e0800db70018d4805e080c773000b5880060812ae700312c801803a9d400240800821002cdc802020ca7407ba08013ed0131d0800e080086900d024809c02863400043878c4001203bb5000300817195000990807208008e919e00c801a0c2758002e86d69c00ae276120000c,
  0x8023f3009b3c803c0802db30542a4803c0818f3b000334801608001cd018480806c122118000808b8643000058805208000b50497dc80aa0341200040112c200078080035f012bd080240ff528004a4b48c4007c0800eb71292f4819a080348b003c5880062e308400120803571003b088082080169f092f4c800c080210d001dac803203d13800060801ab10488b4800a0805567012408800208012732bd83c803ac9612000180863ef900015080ec08023ad0522388084050510001c4c2b88067e1c5a74002a08000952f6178809c0805e69000a5080200801afb000e9080a80800bf50f02808022080096b004464807805861400b04cf874000401f0ec003007b29400c00804ea1039ccc80061000097180df8801408f760100005080225e316400261f4a40001c3df6f800e01c79f8001208019ed002cb48016047ef800064349640078b6178c0008,
  0x8092ab0006b482588dd014009677110800c67b5ed4012c08049e1000b9484200812907000eac80480bcafc00142c491c004e248fc0001008030ef006ba0804408000bf4f77b880240803bd100043080341007e80008081bff70018588016080040f02376c8018080031d02d23480e008013ff0f5054801e73450000280802c0f00ce10801a02a0d4003c080146b0030a4801e0598b80054080793f0006a08024100d18000608005810800833002ecd00182a39dc00a808ed2c00c608008150742c08064086191f000078801813411800a86e41f8002a08002b3012b948042c4806001f2083af8100009c81040ce90c003c0801d7d036314849c08062a500ce4c80420800665004680801a1d356c0034d518cc00500801b25017b54801c0c68040026081e4db0002c08024080676f000518801008003d73cb4788086080175d00b35c800a08005ab015fd8805408b6255000030807a,
  0x80033d00da348072162cd80024551e5000200800c61051ad0804c08003f5966dc8803808001f708002690522990006080041b00440c80700802e85054dec8044100dec001c3532ec0048092f7c001e08000a3027c90806e1425440030042e4400248d16dc004e1daaf0008208001a508002b301595500aa2ea528004c08001b1080023900cc0100960800527003eac810a08000ad0fe140840e15ee6403ac03f8ac000808003ad0b5f7c80520800b47008208802608113ad00017c803c191fa400481b33f400160bacd800082a86f8004c080051100d8f08024192a680096080a4ff00033c8014039d7c003c0f3dc4001c01de44003c080b3770003b4808c08025bd0005e4803a08007e12158e08036a05c9c0080dbc76c00280806475000c9c802a080157d0066f080c8080010f0788808090a7bba00034080026901cea8800208142b100250c80105cde7c0060,
  0x8001bb011348804c01c50000420800313008ebc80c802894c001ca02894006e080f23b0000f8802a080092b08beac801e1e7a0801a2080078b009774802a382e30004408009050379a880c4080003b08000670417610026040b3400dc5ff7fc012e08002830104c0837002d7e0000e0800a1f005624800c08e9cc005e080178d2570d0802615531401b6379ad8008ad03d540052080166f01e000801e08015170373d4808408313c009c0c5d0c006e4b4f78002e080e90b0023c4800e08005a7343df08066082126500125c809663f448002208037610005ac800e7ef0c8001604392c003cb7195c006c080051701f26c80604f0c5c001e08010f1078ea0801885e1b000480800727c323a0802008010c90139a08240157d600394080033b022a28803296b804005e354ac8000c091c80004808001850800223009ed1006c1ab1e8010e,
  0xc3fe1800ae0800ce5064c648102679be801a408013bb333560800a0251ac002006eeb4006a5ec9f8002c06fe60001c080036d080038b00c649003c08005d5041cd080121000061080007f0315cd002a06ad88003c0801a4d0972c0800c0800b2d8cd97880240800313004aa0800ec8e03c003a080022d4be3d0808c426878017a79208c0060889fe4006c0801faf002f8480b20505c8002a695784000c080035b0bc094810e0a68c000720801f6701fe54820a08000890679f8819e0592140036083814f000120802c1aa278000a0802735000ccc801a1bd40000667662f400480861f4043002025c000e08029ed0008a8803c1281100004080085d028698800630e34c00de080009502a4e0804e1802dc0006af198800564818a400121d2cd800540819cd30005c0808208687fb000024804408075f5000c1c800c04319c0042,
  0x80026500b15880ea080592100291480040800d2b28eb4c8042129a38008a081f11d0001bc802a33f030000808002a110ab40800c084aeb7000178805806f31800380800095026918800408000c1296100809c0800cbb008f8880b016f1380018080980b000448800a0b71bc00180801f390008648026080136d0010b8c0cc081d12f001b70800645bbcc004041c0f4013a26eb500010080033703d9b0808c1acd8803640800c5b90e490801402057800243c98e00010080b1f500108080960803edb003654801201bdb000260dacb4000c02104c0010080894500075c8006d63320006808495df000470810e080068505abbc8070080099b182e14803e1a4da800060801279001db4805208002e3087168813a08074ab00ba748270036404004c01d694001808001370dcc8c8048608c04001e08027ef003fc0807228db14005aa9942800aa137e4c0126,
  0x8003b33a705880305954e8000e0805083025c64802805444400501623dc001e029c900006082d245000ab4802a195f7000280293a000480803f3d00c270800608024d902f1fc80bc095b0400a603c60000143a92e8003c04b560003003190000660dfb04017a06d54003ea0c6434020471e3dc007608000e397f6c8800e19adf400160800859005850801201b3cc002008002a1007c64804608009efcef640805a0dabd4003803729400a008aaa6100003c8014080078b00413c801c8ea25c003c138654000e08017e920edf8803a3bd60c0012154dd0007e08ebb4003c080013770556480266cee10008a07abfc00524c4868009e080076101d72c80d608000ef080028d07227104d6080101f04c22c800a0800b1103d2f08008080855d0003208028080018501db50804e08007734a69ac80b402f04c025a,
  0x800bb702c8588442acee6400da080038f0800419005f8100540830bb3000478800a3c83ac001a228650000c080376101e1b8809a021a440026036848002a080b9b70005848040099e2c300000c8042080266504f4a080180801b0506b250800c0826b750000788002080615501424c808240cfb000020800133080035f01830503be08001cf02ecb080201aa1900028c60240002c0800ae503b0c8805208000e5080038f018a75009e0800137080015b017789000408019a3001b00803e7f3784019ea28eb800dc080010100e0d08020080003d4a353080520800251080064900624d0044080086900c9a480280801d7b0cfa44801208142370010508006080ee6700588c8026080d013002668804c0b364000aa0802345001634804608002f510b42080180800f07089730809608000830800329032275001a03b350018a04c2cc00bc1a28040226ab2958019e08000a7051bf480e408002f9950ab481a40804ab1000ccc81beb3c3900010080009718e970806c,
  0x80021db78cec81bc0223f4006a080215f00c9f0832c054b78014408007cd0ed6108060795950001c080089f07246880060800f4f0b568c804e306930006e11d85400289bb05c00420800851040bc0803204358c003408077a7000834800e0803497004408800a080013301911c800604909800623e381c001608000bf016b48818e080d4f90001b48028100000b4623fc804a080022d10e0e880341dbf20013a0808641000c8c80040801b3100168c80300803c4300074480d202436003540800af14b0678801a07f45c007208001515eb56080108d2b80008c08031db00f3f88018080071f0080c880101c3f3801462362dc001c03524400020926f00024080058114ec18800c1316500078083c00000aacb39c026404352400c801d1ac0028080701f01d58c801424848c000a08005cf2e1f888086080ce51001754807808019b1005a34802a,
  0x80087100ed74803408000a3065a6c804e08002ab11e8f0805a05289c001e1b4f2000da08013070d5fac80660800dc90342a084080805ba3000c10801208003290073c4804208490810001e8800c08002d708002dd011ad10016088c140008ab5f2c0004399c9c000608089d1000f00804e1ec45c009c2a2ae400c6080259707ae208030080008b0800095025441006c0800557004f98837e70716c0056080e40003c0817279000d88803c0803ee101a11080ae080fd9700113c803a102c000084166608002a083111d00081c800e02c368004c0805f650086d08032082762b0006ec840e08012231a6110801c17b5d8003e64705c000c0d579c0028080f635003234805408006b936e1548018752274003808035b700304480100800be90036b4801e045f90001a0800af104fa748046cf201000aa88dfec00b4080327700085c80300804465009cc4802a2be58001ba6c4d340128,
  0x80db3b00027880700800043080015b064cf9003c081cf5d0000f0801e08004a9006a2c80de8041c800120801efd00300c804405036c01060802f0907062080180800a7b0a04708038076840003401e408001406cb9000100800827084270808c080a1750002d88004080dd690027f08002471964006008004cd1166ec809a100003d5f0a1880fe08014b702cf6c81744ad9f4003404f2fc0062080230900075884e6081e8ad000074803a0accf8006c08000bf0202b0806219da1400180800a3930bd5c802e080521f01b180c036b7d4ac006647c9b80060080085901c548801209428d300000c804a08008cba018f080129ccc140028080143325f7c48012080472f021d08803208017f5000b9c8160081ab6f0000b48036b743980072080446f01734c8092869420005e618dec007a657070006425c99800f20a5634013e0800773001f188054346ee000945bdef80032,
  0x1c0660000c080dd35003c08804c16a1300018080048b10e180808a4fb3fc003c9d083c00260802ba500ba08801008023ef0158e880148e43e000180800dcd027d70800c0800c911d9f988028080038fd3d8f880f80803ee7000cb88340323d1800fe2c8cdc0022378528000c039300000c08016930c75a8805008012c1001118809406f3600078080228505f9108296b6d38c01560800829364b588004b7a47000060802803007fec808608010c91d51188070223c38003004534800360800d2d0edc54801417ad4c00060817929001cd880045a8cd00006080017b0a5e04802c0861a2900028480b20801cc90027d880840820bbd001380800808004eb003c50806414d7c800080801ff301f53880340800223015f90800c0801f1b002bf8801e08013df00372c8012081cbcd000d98800c080044f0721e0807e089dc930000248308080518f000a9481ea080bbdb0036c0801e0801b8302c91c800e,
  0x4db0f0003006ea5000580804061046200800636bd6c00388d3fc4001e080125303a4f8800a08006530033cc803c08000351c9d64802601f3f0004216d2dc009601f4c000fa025e0c0194080421f00516482046799ac006a34fa58016a1461a403fc3cc67c005208bc380038080244d000898801e55e0ec001c08f9bf30000548018080294700ae548030080003d28cecc80120336c0001a080100f012754804c08006c5bf7354802a0800355080d6080085b1e90001e0802821013484805a02e72000280803e33000ff080d208deb2d00003c8138080298300ad94814c068be400763780d8000c082fcb10002a0801a093cc81000014808408a2cc5000094801601f488007208006fd004494838008004c703b234832e08014bd00be98803603783c00442f829400120802849032560801e27e954001e1ef6e80016080010701674c806e,
  0x80005345603c804a062dc800367b00dc003c17510c002a38c6b000d0cbb5900018da7e4000261e5e4c00dc08002f50e36ac80440800251196c24807c080d40500255c800655e39000b401fb1800aa0ca76c0016064848002a082b51900018c8044019ec4003029ae6c00181762ac001e08000e904cba0808204b36c001a1156780088080e68f000d68801a046c6c002a08064030004f080702cbc50001213e4d4002602440000942e1628008c0801c81028840805e1c14e4071c0800b9909145480c408044bf007d04809008c3173000024800c081d8eb000114800802636c002e9bb9e0004a08007db0156648030dac10400348e02e40024080e7f1000594800c080a03900102c808c0801d5302fd64800c0f212c005815453c001415593c003c0803bb900062c801c01e0e4000e,
  0x2229cc000e08034e1012680800a080a0df00cb7c803201bef8001613c02c001e7d47e000a46842f800401d10d800560628fc0012080011b162bf8803a080c9df000a1480140802683002d1480660800c6d029ba0803406cca8007e0801f01004f7482de089b6930000808078077b10010c13a20800241cddf0001808001eb00ba00801e080042d171aa481b83e291c00f608013bb002f4880cc08000bf080034706da31021c440c4800340816589000390801a08001cd48ea7c808a08009f50026a8804c08001b1030e7080360809aeb0026f48038081c1d1000394800a08016970112208024082fc090006188012d474140002080496d007b70807612f1140018096e0400420800cc7002d308020080042d00c7108064d1071803d8202428003c0815dff0004e0809c08001150405d8803008f717700004880540801537042120804419a0c8003460bf10003c0802333026c58804e,
  0x8007cd45881480aa080047f03e3788016122934004808007db02e38c800e080006508000f11c6b21004019d6a0001e08021af04494c801e0f3eb8000c08a4987000030803008abf1f000090801401a408002a1e4b7c001208000a7023cb080dc889cc800ba024da400680433840024080094d00461c80060c8d40003c277c18006cae32f000be05631c016a080abf5003e60820405fcf801b6081af650012ec809c15ff5c007e215908002809f58800a42651200082082c6ed00024c801806459c003c0809b51000ad4805008003e522a00c802475bdd4007c0800ec3009f6c803628f4e8006c08000c513e1b0805c080109d001328810c08004c107cec0803c2d5f28006602f25c00f020f22c00aa0206c80208080003b08002d7078e2900da080067f004114800a080006d0800445034ad1003c10000430e6b68800e0800d85003154801c028bfc0084,
  0x4a4f00002080003d135f1c806a75c0d8009008004ff0893e8803602085c05606edc5c0042163a78003408029d7000de0801a08001df00998c80040801f97109cd48066080e7e90002888014027850001c0884e8001e07d784000207eb9800b20b1aec00088b13fc003008208a300023c809a08350a500063081680803d910020a08008080017b0800209056d11001857fc20006a0808d910004748030080f40d00066c805c05d82c00ca081089d00072080020816735000b8c80101e6234002608097b70003d0800a0805bf1016ac480540802a0107c6d48020080b70d000f44805408124ab001dfc8004080040900897c800601a088001a150f740006117e48002a5f64ac001e0825d3500009880640800e750a09e0804462bc18019e0ac15400dc083dffd0004d4821208003fbca6d00811e48fbac003e0440f8008e081b72d0002f481a401baa4018c,
  0xb93a000ea13281c0048024fcc00083b942c009608030df005380801008008a501a520802c080014b070b58800608010910257fc80460801c8d08937080120802f5702d9fc802608000f101a900802a080546b024b24800631a3e000420803e3300476c804208007bb0101f8803cb9b72002160800ddb003b5c807c0eee54000e08046e5002060805a3ebd84008831391400421f4a48004a0801675074f24814408004693ed64c800a0b41980006080076d2213f48078080009d46da6c821e0febf0019208338f300073c81d2080283f002ef8802a7e57840054692e7400120802e3f023ce8804408001eb080033700bcc100480fdd500010080059301629080ba0800049359fac804e08000b57fce008002080f455003bfc801c88ac7c00ce06992802ca52a72c002a0800427124b40802e080588d0146f4800e0804c0f001ac8801c081518d0016b0805c0ef9f8000a0801a3f021dd4808a,
  0x8011f54a58f0800208003550ede24800a0801bd10c6ca880e608025930b240c803a574bd800ec03d300006a043284001e080077310b6908038080064d520a808144080c145001d18823a0805fe701765c8198081039900235c83660809b770073b8801208023b10015f4800a0b757000a8bf0d00000606e12400ba08002bd0acf80801202c5bc003605823000080406a0005a0802965007e7c8016069600000c0e647800240800101080013d3449a1001271af240036080360500093080c85f3380010223f654003a08001390179b8800201a374002a06a1f0003a1c07dc00aa08304330002a88304080006b154620803c088818000616194c000c0805d1701da24802c26bce4001808d21400ac64d64c00e02644ac00420884d7b0000a080220804945005f4c808a08040a90015788066083bedf00057c80303c039c000608007eb01c5f082b8,
  0x8983ab00008480840800aed00740480b433156c00260815db70000b8802e080004908000a7b545bd00ba081aeb500070884740802db30a302081560527f40074081761d000d24810e0803215000dd0801e0800527007cdc806008000ef08002ab01183500cc0800cc700268c800c08021e503b09c801e0804b43000fc88018080d69d000d58804204a5240094bbdea4002a11f2380002bceaec002806c1140002080009d08000b30cfa010040080b2a9005e8080e008001f300bb40802a0801bf700086c803a193ff8006008000650f8988805001ac080004080187102f010816e080dfab000d44803208047510078b08694080006704bd6880bc2e1b70003002c4d000280801517215d00800208359cf0002e48058402a8c00a2263748005c0cfef000301e4150002208017951b3144800e08077c5001ed08042634b5c00461d958000060805a85001eb4802608006650661d8802e12e28c002c02789c0022,
  0xb8737c000608ac23700003080780800065080013d060781001803fd50002a080279b03fb4c801e0800a31003fc0802008001df06ad80803acc3d8c003208039ef0011f880cc081e05b000a90800a080039707b6cc8044081e4f300016c80108ff274001aa2a1600064080041962f448802408000e90a311080c03e12d00042ab531c01ee0a2c5490000108012042fa4003c0800f0b0019b4807008005990476dc802a080015102e1a082300800e3b012d00844a080d76b0042bc802e080e789001dd080381aef60003a0800259022dc4804415a16c002a3e88d000420801367001d8c800608043f1001640805401be48003c080008908000a312e0e100700558c000a20c9e340038237ed4000408009071e8ae480484b1ca40036205e780054772920002a08122710006e4800e0b8c3000049e38c800240802d4d00dfe0801a08033c100046480940816741000a74805a75d110007e,
  0xad33c000a0c8d1800180f3708006008026c3000fd88014394f00000a50b43400206de23c002208fa780026080977f000224801008014cb0029ac8074080101f002d5c805e047d18007208019fd000cfc81820485b000460800b4702d1448032080024b63db808136080070905bf14801a6ebfa000782036f000289b0a6002c40800dff37114881565f7f0c02400813589002ea4808c0820d2b000244802208fa9000442b6738006a080022d1e0b34800e036e680034027090005008006fb07ac5080900800d2100b650801802dc4000106c70e000b0080420700094080400800139080015d118bc1004ab7209c0034080f50b000e9480a8a00044005c0468a400f4080012530a92c8194080b0cb0005d480ca080e9e7000198804ac9d2ac004c0802051094fa48176080269b00860081922ad604019808099290032a480541132ac00c4,
  0x1e6fc01b2081110b0008e0829a52ddec012c0804e1d0015d4803a5c2620001204a394003eae0f80003c08006111d4358800a0368340020809a4c00040802cef0008f4804a08004691d0108808a0bcad4003c0570bc003401d28c000c080095500845480245b458c002a06beb00174a8baa800cc0802635023fd0814a080024b89ace48054080159710eaec80e608016a9012dd881242948a0005408028ed01b8b882ca0fffcc005c08032ed06dfdc8010082b6e10001a482280802abb0cc2ac80440803e1d002864801808001bb008404801c08007cf003e048002118e58000408000830507c0800e105fc400420c61a0000c03fa48000c083210001608003fd00e964803208007f7005a20803008025d9001780805a08017f500227c80c6061e4001ae5b28f403ce945c6801781330f800b4080035b08003ad00483100020802c57000a848060,
  0x8693650000d081206389500046080015b00a854806c0860d6700021c8020080042500533c82b2080279b000638808a0801d8702c7f480d208003e50b3fb08558037d0000044e3408001a0813c870001348096032878000a08010930eca0c802a0808fd5004fb0800c0801b4f00a0988002080166f0652948022087cf0003c0806fcd0019f8802a0804417000ce4804408108c100016c805218000050800049a8e449002a081c9ab00027c804e08254c9000078800c0349b0006c08039eb0372a880140c701000340776e800440800829058520801c0fc888011c276b3001de050ba4002a68bce0007808003053b5ad08062080079f5c58dc803a0bee7800560804d9500155c80180807861003f8c806001d3d400040800acf00152480a4080569b000c2c801c03456c00140802419004e5c804608000830221a0829c0815faf0002d880526c429c0008083dea900043c80046ffdd40062080276b001a188112,
  0x8005cf02d258802c8fd92000be098dd7700000c8404095bcc02260800679004ef082640563e8004408002a501a200802a84fd4c002229b30800360800301027264803053e4f400bc032ecc001054dd7c000e083c0fb00026880101a90e8000e08006c500fea48024019db40018040f34005e8f5338002a0803925001ca4801201a100003c2acdc8002009470b300003880ba080292302966c803a16caa00042080181d212ebc808043b094036c083ddcb0001e4819e01f40800a20800b8900de5c813e01f77802560800a6f1aedac8018d0e7d40038021494002802d6cc003602a9000030080083f0473a080020537a4005a05b2c8006a0b40b4000c413eec00a208006b9796ea880066d3a94008008001b1009fd4800403b7fc00127d4d800018023b50003c08001a50139088014,
  0x1ae98000060800a49cbaa5c80480800abd0a4e7480ba080028d08006bb00ad1100fe08011d70039ec801c021c3c006828d17c0010af2b34002608013ff001d00802208003e50051fc809c0bab7c00860806c9b00032883b8080038f006a088024080004f06b940800c0800c8900f828803008008bf007b48800802f0c80006083d38100005c80048e1454004a0d35d0000a08005f302cd9c80ec1dd76c016e645e98032e097e96700000c80fc04824c00080814f5d00038c8024080842300092c80463f5730006206e2c4008a05c558000c3957e0002e664b24001a7a4530002818cb4002480916d170000108232a9f7f4004422c1cc007004581c006c0800c9100162c803c2980a4005c0821c2b00010480180800283011384803a0afae8003250cdbc002e080125f062ce88002080010108004b1042e8d003c2269c40054531c14002e,
  0x80027705021080e4689cc80034081794b0025208096080006514691c802092288c000a08038d7031860801e0c57840176080c18b002b5882640862699000050800c0c52e8004e4dbe44002a08cabaf000088800c08e48d700001080041e580800064e194400424cc638006c08dd3e30000608024080597b00076881d608002935bee8c844a94a398002e1abb3c0048080017b011b5c801e080106900a410806c0a66c8001e04a0ac000c072eac0012080178d045660807a150004002202338800380802f290289888052b0d3cc00120801d1b0e1a50806c0803775004a28805a79f6740042080071302b1a080268d569c022e08057d1006ec8806631e0c4000a01dc88001493e5d0002a02767c00b208000d30187088012457194000c07716c001a080107301346881aa0ebf34028e7f121800284429980024,
  0x86a7cb000048800c08205ff0003c0809812adb000d0a5c7b00408084ceb300012080380a51bf30000108024185e2800a01f1a78010408031b10039a081fe030d640012080230904a44080463b20140026080038b0800511005079012a1a5c8c004a08010bb00740080100811e73000420801803ff90005c88e308003a7cedec000c623de4000627f7e0002092582000780800409512e90804208005f301097c80ba181b9800120360ac04b008013df02f5dc8058550f1400722500e0017611bae4006a08001993a63e080ce0810dff00080c8028080023b02b14c801808003fb08c754801a08024bb07841080fa21bd6c004a080143b006bd880ee0800455027654800c0800d3d033774801a0218e0000a0800b6f0019148018080016f0c996c801e08005f300ebe08038080de5b00271080520917ebf0000248062080759d003b38802a080163d2e765c804e08000a30209188084,
  0x800ffb1a2aac8044080205f084cf480e2080026b0d3f80810e08186e5000ffc80920f26c000a226164c000a08000c536496880ec01f7b0004c08005d100da28800606ba6c00185726940086080042703ab508048080098500a9608070080085f01ac40803c589d58005aa01c1c000805d9bc004e080047f00a44881f80802b1301a58881140810715000e90812c08372802340800cf1051bf08042080bb6d0005848028080b9630008dc800c08000670e9dcc803005d36c002a3f525000185439c000300800a490028e080080808365001810803c080585d02fbe880cac2a8f400bc84d0b4009605762001420800683036aa48062086ad89000208823e08016090101dc80560800773029b30803a17d87c00741aab5c00582ba31c005c0804219043e1c801002f81400120d66f800560801a4d098cfc8036084cbef0001308096396f04000422f9ec0042,
  0x802069003c58800c0a5a22d000010807c23cdd8002a080855100a26c8044081eedb0007dc80400805a7f002de480082c980400660216e000f00825723000940804293f37c000a01ac5801aa0821d67000d8c80246a7c6400b6481720009408014e3163b1880120800f310027cc803c066654001a080df8005408005d10ae80080361557dc004c092d8ef00000c800c080b21f0001a480980810b5500088c829e0f94f8013ec3102c032c080044906073c800c18dbdc001e08041f900b4d0800a0f342c000e08373370001a0806488a118005c080014b440de0801c02ec38000e0800301005cd4803a02a0a800d2080010724a6bc80020800fbb01fed08028080148d0f34e0801a0802ba905fe548054c5782c009c083444b0003648004080ba790024e481342dbc5c02d41d24940062080006d02695081680273e00048080277700ddf080b8195660002a,
  0x800dc913ae5c8062088893d000038804c08002c502eb908032080329f00047c800a080af2700b6e88012b9b50c0038080c83f00016c8156080020902811883b808043f1000fa88084080561500d2c080140803d7b018298802216d7fc00504581f400364f7ea80030034f58001c080003b108ed0801e08033fd00a73481440804b65003a1483c608188b90002a0800c84730800140801a2f0281e080180675500030080008b02885080240d1548000410000ad1c1ac0800808004a308004d5007671000c1a0b18001c0d21e000aa080067f00eac480b84a2d94000e44c180002a080149900529480120ae2dd500000880780ac3e801ea080425b004c5c81dc03c28c021c022d3c02e0080024b020184801208008f90115b0802c080210d03566880160ca79400440819e3100059c801063f42c00060800269096468809062c268004203948c00c20a457a900001080420800907007b7c8012,
  0x80873501011c80085f442400280800af1002844803608002f900e5088134080016109f470806408000a30b11988008080a6df0001d880402b47480006080c221009a2c800234c858006608007e1002ce4806008018b308b1e480968a0b50054008847e50000b081f20802f810016e48036398860003a095724000208018a70bf8a88078338518000a071f04006c0cdbfc00066a29c000200fc800000a080b8eb00542480120806c35006d0880de080007f021bc4800208056230329a8800a0800e0947e50c80c813240c002808000e93f37748002080a4f30007f0807c0800d21082e188060027ac8003c24d9e0032608075250192bc80225647b001140800373006d3880e0429ec803dc4197f0000c4cff98002c100001766d6c0802e08001df01784480620800f0b23d1a0805a140f74001c0806c5b0024cc802c086aa8700004c800a080004f53a378807409a420000a,
  0x80763f0003c08008061cf000040924a8001408008f9012a00802e450c6c000e08031d500a838801208082c701483481480806d2700057c80860816255002ca8803024b28800045e5de0000e090e04f00001c803402cc7c00a8b0538c00020800e8f003548805a080329902c3bc800c08024f7008ca48060080015101608480180c075400c64b53c00094080aca900055880184c3bd800740800eb107160080166dd6ac0026796b08000408001bb03678080b6081c1db000b0c800608000bf07bae8805e081466900045c80ce022ab00730080018d234e708062080564d001534803408008cb002c4c80260673d80010080c15b001008802c08001f708005bf0160a100ac080004f080006d042b59008a08005774a490c804208011a1003e10809c08000710209b8801e19b66c000e08db35900002080a808000530800259046991000a0804bbb000b94809e0801e8f0733c0803a524ebc001e01deb000380812c01000920802e,
  0x80028d022ff080e20837fdf0000fc801a04ae480052080a213006cb480140800e7d15652480c608000470d4440805ed92d2c028a080099b1b1e7083beaf70dc008a0807bfd004560803e080035900638c803c080654b00895c802e2dc390001e081cce700050480245b4904000e08226f1000590802803d02000720894ddd0000e4807a08310c30000e880420815c130009ec80760800a750025c88006026a9c0042080f5db0002588044080268f012f40805a210794003c080e5a300013481600800083870a1480aa276a000016080395b00180c8048151b3c001408031c70111ec804001debc004297f4e80014059b1000420801241010144804e080017b0a01f08090080276d0047b08064760c0800482bdbc801081c6cf8000c0800d850069f08618080175d054600804401eaa800180802a010097488034080023b733860805008005cb2bed4080280800c0b0486f08050080153d1111308088,
  0x809e33005c108006626c1c002408067ab000294801403983c00580823a6500063c801808000f108001392f8c5d001e759768000c0800e21111900804e0813a81002fc4815ea03088000c082db00018a89d600004033378003cd0a0a0000808002653ec3308012030e7400840cf1ac0022080016708001a3026a6100320801d410058c48012080040f01d848801c0cf8a0008008001cd08001e704a5a1004608039bb02892c804a0800aed01498080a24da2a4001808028d902624c81e001f6cc00ba1eddf804cc0801d69005940801a68302c002a02da780004321c90002408015490054d880cc0885f15000030800608001070aa49c80141fcad4001229f878006a080025f0e8be48012198a800042093a2c006e4c35200048046af0002808008a51631408030080003d07f1a080d40d2d480022083972b00017480f0bfe7dc001410860400ae,
  0x8001cf31727480920801a17010b2080100894f4b0000c080260289ac00121ea7300004379fc800080af2bc1000008801e1ccaec00a208c064100003880040803fd3003210805403673800ec09b90fd0000108088081d8cf001b608012080089f00269480d4080116312deec804e4f8ce8007808005ab0538e8806a080bf7b0016a4864aa75e20002e0803afd00ec1c80bc0ae79c0078322f640034080b5df0002f4801a08000b35b798080282462100008088960004205f3440088080045517e56c80087c7fe4003602a9d0003a087272d0000b48018c08b44007e0800287035bb0801e51ca5c002c18335c006008010b1207c0480040805219020f7c803c07b4740086a229b00034051018003c0803059004bf08036080009d0818ac80aa080a289001870801c6bb96800261fa5f40052080e93300013880f208023bf00131c84d20825e5f0000c08348,
  0x8326c8000e08436d500022480120800bcf03f59880300ac078006a03a68c006e08268250007888060085a0a30001b880340fcba000448d9c0803d808012fd06f778800a080bdbb00042c8012c5f4f0032c31011800423311d400b2080035908004b100b1f1000c08002650106f8802a7aaf840060ba0b7c0050080e92d00020c81560afd48000a0f6cfc0014080fb2d00602c808243e108001808016e51c999880080801849012718801c0801b4f00348080301fcfe0008408000a7052c388012a5e28c00320562d0014a10105c000608abf000040801c8103ab188048080883d0028c8807808000f1080098500ff7901f40800bb70cd780814217e854037208005cfca69988060afe678002a052cd401504e95dc001e08024d70011e8803c02e4700002085233100017c8022082126b0002e8804401b6e0008a0801fd3004e3480b40800a6716231c8070,
  0x3fd68c006608013c3018498804ad8a09c00fa3e1360000e3876bc00c4080352d0018e481c2344118006c0917a00134109f2800900b2dc802e20fc5a400fa0804b590017a0802003b5a00006080561500184c802240d0100050080154908b730802452bef80022080138b13ff8c801e08021dd0025688038080114700264880040807b8b00081080688f2ba000b8080177b000d50803003651001b80801e0701112080640800043080063d08c029000e08006f7009c7480764625100150084b59f000090814008350710000b0859808005d14ebc40802a086bb5b000084805c080705101a76480060800089367bf88004082814d0000608032353534004008030ef0076ec805c080014b080044500e3bd00180805c4d004304802e0800b2d0335b88068c50e8800220803ee70005f480981087cc000a08017e101cf2080484f3770002605102c001c08002c508003e501848d00380e1c040022,
  0x7a61e8002a08ddedf00005c80c608002f5bfe0e8803c080274d0006a08186bcce0401fc08040a30493a4805408022670b9874802408001a301eb7c802c08188330000c48076080316d03e118805c3b2570009c08062dd00048882e8080043f40559880880806377000348819807507800360352d400d20763f800383553880022080550d00072c807a0628f000360420ac0028547584001a0800c6d01198080180a3c10002a105fa4000a080020b20f3288044084af950000e0801e080044f012194802804d214004205e1d001341e3158055049c068014002c7e800ee0801a7b0035348032080160f020a0880180511d8008a0921ec0030ba9514009a080089b0029708036343cec000e1313c800100263e8001a080085329acf4803a4a3160001a53b19c00480f3c140052080340f067f08800c08002d72de8208036,
  0x801aab152ee48016087d3dd0000488002049934003c0ac2940030080065501ba84802a06a1c800040810c19001260800c0803b710520f880200c6a2800c497938000d4672c5800cc0800239048040812c080553d01f708811e08008dd1f65e480e6032aa000f0080011b063b00805403a888004208001751863ac801c08021e900318c8056080c181004990800a08000b3080066502b88500ba08025f704ff3881e80dd168000605c93c007c082eafb000084802c71f0bc0070080ef1b000114804a01bf280004080017b08002a101d341002078598001c608000e52d2eec803c41693403080809ded00310c800a0219d8008a08000f1021d14806008017cb002994802a0d8bd00002099998700001c801c08010f3001f2c8018080150b02e10480800807dd500034480163f0e28005a0312fc0080080c6910070548006080664d00eed8800608062e900c89c804006aecc00323902c80018,
  0x800949009c90808601d374003a08ded0013408008a50103888004080088300300080260c27d8f000004800a0802519015ba080423e61e4006608010c90a1c7080800807f390001f0816808d88000280b5a1000022aced405169ca00000664f645400b208000b501bf90801208005ab00bacc811008016f700113c807882dc74003008007270100cc802a080227f003d488048080a1ed000688801cd19fa000120ee944001e0a4c40002c1e108800280cfa3800c6080b213000174802408002330073d4801410e7240054080199300128c80a0d2588c008c087150f00004c801008003fb1d9f4c8018080122919c2e48032082262700023881ec04eb5000760800c07001b0c808ca1c2f4046ca59b1c01144ebb8c00500800e9500553c804002d15c0086123ca00006853b04005e080da710030d8806627798c00a208215470001388062,
  0x376ea401f04ae2fc036c080015b0177b4805a59f01000180819fd5000a20805001b4c0005a08010f3000d4c8064305454004a08001d30f26b0803c4c77b8000c0801ec5002c60805208a269100009c803c0803e1d0045e480300809a13000ce480200800859006ba480780800f531c090480161d2698001e0800a810326348096080481d02d2a0809c08039a105fe3880c208000bf0800329012cf5010e0803c650063f8828e080134f003cac82fa0825bcd0004d8803c0800133121100800a1d00c4007a0ab118002e0958d0500000c802c080009d08002390ea9c5003411b31400b40800fe90136ec803617a438014603b65c003c08034f101999480060802acd000a288004080051168e9b0801e53becc003604b8280036080061f0081e4802433756c000e08109c90003c880be0822a1b0006e4800608000df08000f104b751000c0803e7700a1b8802c080064143cb8082ce080004308000e309bbd500aa08502a500011080820802479000f54804e,
  0x6f21f000bc0fcd78017208032b30005dc800802557c00600800d6964ae9482260800059086a7880386bed380004080028d11e080802603b624001079efcc011c082a3c10002748012080521b018e488058080079d022fc88056024ba40054077e64000a080037301fce0800e9af514003c0800097136fc48010906fe4001e60d1d00006080049d107e7480063cb1a80050158df800220804453000abc810415190c0064081c39300017481da080036d009c3082e40800281006ae881a8a624c801041a0a70003a081546f000a8c800811b89400161681e000c8080037102657080e813410000140801fa503fd2880606c42280016064b54006608076000120800593030354805c0372d4003c0800da3014374803c24534400661b73e80024087640021601bf8c0004080064d49b1a4809608468d30000608032,
  0x8f3b000162e8114000c33c51c002402ab64000608012bf2f0298801808003f1115db88188021cc80270081ca53000ce884388714980132377f4400047820f4001e08013810027008036adc874007e0801d950796c8804e0a0ffe700000c8024137274000c09cb1c000c080014b028a1c80120800047af3b60801214bf44001408030a3000ff4803408003ad06f234806824323c00422e11e80030080595701ffd8803c0801cc9001d80805e236c4c000808006fd09cd9c806637236800160800407018444801e01ed800080080eae5001480811a220bf4001c0841ed5000144805a083d7710001208050270140001c080096b048af8805401e120001208cc340042a5e778002a1fcc8c007a080e69500017080120836de70007e4800a08039af017a48801e0804937000ce480361d96d0008a073ee4019803e9f403ae,
  0xd2e28052207622403120b550000360803b23000f84805cd5e74c00162ae490009e0809f6d000a3c804e42c7b8000408000a7045cf080980808fb7003760801e08019a9024634804c080d540014a05064004e0806e8900054880064d9f9c006a0f61f8000c080463d00063080262ffa44001ed32fe8007201e5fc0022080085f00c2a0802016ada0002a01c364006cb01224003c08001c9564c1c802a0801069007498800c080073700a070804ea5fe54006c080d15d000e248234052354030c080c91f003de48028950424019ac3fa5802a604025c001029f5ec00020800f670714588070080001d08001b1177d39002a029d0c005608003476922d8800a08e4040072080ace7000150800602448c003c0800bb99f8634804806f114001410a884008a095600013e0800f4707e6ec802e709f38002c,
  0x800d3d0013ec804e54b760007ea3764c00240800de502aa44801408004bd00805c80120800a6300a030803408008050029b88120036c4800ce42b7a4001808296330002cc801e0382a0001062b5c00060080624b006900800c080005308000df038d490008080a1050003988004080247f031ef08072081b9fd00045c8188080051102b78c85ca0a00411000008807612861c005408003050138fc8042a81a10002a0698f400020800dd57261a880587e1938001401f00000060827dbb000194800a10e060012c096228005468382000d27caf6400020811e1b000328801c08000c5422100801257a404001e08024dd04b1e08002081036d0011d4804c08001150236dc80a4588d3c001608f40c70000308014947948006c0b63b00012080350900454c809a05785800180482b80054080074f6b3d60800223285c00b4080020b008954803a080152905b380800c,
  0x80032b00767480740ac44400360809f7d002ce081c881cf10006a32a7bc00de01ff80003c0c41b800d2967b6c005a08043ed013110811a08002b300f32481dabbfc98002a080894d003ad48008080c4d30001e48082080448f00066080860b3d5c0148080317f0030848002080570b0023c080060807a5900622c801e1dd54800ac0479a0019a0802be70030ac80840805f95000b9c800c29fd34000a0287b8005608001510800257091eed006601e1c0000c025718011808ad64b000018803809b2a80028090c18000e01add401da08007c9019da8818608cabcb00004c8072c47f18008208002bd01695c80780d47e400060bd8e8001817a49800300800acf00ee988090c0c318017a0800e71016d9481040810337005504804623cdc000147a13f8024c080026504178080d60805a95000444803605ac780038318098011e,
  0x265b0000061040dc00360800f0b0044b8801208004a308006790064bd001408006bb62f4ec80284e75fc00480800a570015e4803202c4f8001e329414001855ee2c0016080028d3e21a080360803fad00956480060805aa1001ab88012080051b21f30c800e0408b80042081165100077c80220248a0006c0feda8001e0800043080017505184d001208004b1a31c5880680801693007a3880426e705c0082080038f008130803c0ab678008c0812f050001c0800a08002239e9e44807808d2119000024800215c18800160ccda4001a8b1fa801da01ee6c01c8a2b894020808059bd02ffdc8098081ea970009c4804e0a743800d20801e6d0018dc81740801b4f0098e480040e3fdc004208000e533f36080120800e750098f480fe08024cb036a008102037ce40054080026b005cec801c08000ef2decac802401d8a4000c080009d08000c1018c55003c2c9fac002a05c9d0007e,
  0x2ee0c000cb7f18c00a4080e125003644808e0803bcb014be080840dd3b80002080127d0f7b8c80280801a4d00f6fc803208020470ab82080ee0801ef70122348008080246b0023b4803c0804bdd03947c802208007c92249e8802410ec30001ebc889c009808001a500a53480c008001b7040b94827c38be2c034608214cd000240800638e56c01dc081b48700026c80285c4414002608002810142a0802a08139d5002594802a09f45d500000880a808001610da4f88058080773500cac880c008002695de148802026abf8004608003550710f48038020f1400c4080059f42522c800608001cf007e18801201ad3c00320800c9d007fa0808e0241bc000c22c71c004e563f1000540800dab2e7bf880c836f95800100804b1f02df7880864446dc04380807eb900040c801802c9a405700803e29026944800489a39c0042135ba00026511a0c00524726b00018,
  0x802c5902ced48062080040f049ac8801808ac36d00005880121d2dec00ae049bf800060800815244fdc807608035bd0006f080180a92c000080800577069af08022260f4c00ba080016700f168811c9e3b4002d60347ec00e814c31c02ba08019ab14ef10810c080aef5003438808604e16400ba080116919fa6880100478680030086370300019880080815eb7002af880d0ae0798006808de480016464f1c00240547a4000872a654006a080035f0a7d60804a044ccc0034080867d0004ec80020c236000601df1e0008e0c16ec00de06361800260352b40276404c5002e60280440030036f24001208004fd0225c0802a080043f51b3dc80080801ec509a6e48070086973d0001a4809e0ac4c001861fdddc00340800cb906113480a203c738002a080156700441c800808003d1097184804218dde00022,
  0x8005cb0216c4800a1e97e00008594a10000c080018521bd0880be1b2a2400189c1c44004e557d300008080bf7b000820803a080006703a8e4802a07b228004e78f6240048080028d08901c82101d7ad4003c08002b39c081c803209209cd000010808808026dd0b26e08044041138006c08002d7a2f80081fe0973981000014827a080095f0b42108008795500003008004250800655008de1000408003135d91c8800608193a5001dc480180235a400600800067080013905222500260d271000900800277043910804c080b7cb000468800c08001af050280808a20b08c00960817065000240800e286624002e080010d016548804a08029a101b22c80060b8318009c08268c9000770825c020538010e027ffc00d80873cc00622454b8001608013d5001cec804e0804c7f003720803c08004ff016518803217a344003c083690500005c801c08001f300972c80320ef8d0000a,
  0x98bed900001880560800e876ac8a4803c080067919445c804807c174010008ef2c00420803c430032708012083514d000234802a0800c95001188809e3b61440046205dd000260800c5b05551480940800a81004cbc80fe02164001560811fab000c4c81269afc7800a60801c8d00a86c8038038c0c00962b76e000460cd4c4002a0802ff9022e0080780807f4b01593080c00fec10001401cbb80054080030113b7c08052080018500a5b48002080159b000e18820805800800020cc0d4010e033118000a71024400240812f970001a4803cb45064008a03120001bc0800bdd475db880b001a768007e0801f49005eb483e803642c001a0e8dc80004080038f0085e08038082bd7b000230800ad8a6bc005005828c000a0800cf1656aa8800893ae38002220a57c002a0800ab50a6740803808001c9027f1082ac0894b590000388042,
  0x800c0b1cc2248002080908b0013d8800c01e6100010080025906d530803c0801fff003768806608001d308005fb00b9dd00140d564c00f039650c002220000030800089580141408c0350c800040800bfb0056a08020080038b08004b1008f2100ea080082106f09486a208037ab00107881720806ca900f57c802608002c5008cc8801c045360000c08008513f35b8801e822a4400c0354c5400fc5c16fc0018031f14001a09523000060818b65001964801cc5733c001e080041b007830805a0834b71000324801e08001bb3e1b4080140804efb0021288046080089b003dec801408149b700019c80180801ead0720ac803c08c585100004c80120809715000e38802204a8a40042022290007808627130001e0802008053ef00196081fc21f0480032041bf4029e0801e2f0021488120080004365662883f202161c0042080da9f001d20800a256404003c424a340086653af80004080335b0270c0800c,
  0x8002870705fc810a058df80028081792d000498805402403000060802f4b001e6c80cc080e5a50006e481460801b4f002a2081a2098283900000c804e080011b08002e3051181001208011e7001404802c8746cc00280803509014e5c803808073c100055c802e08d6ddb000048801808029a101366880025a8624004e255308004808004cf00b4c8802a05bbc400a8080406d0006a480460a9128000c0814a97000240800220b1840030155a34001e09106001a20800b93008a0c83a20f44e8048c08010030e4f00800601e2940002b97950002408028310062a8806008047510078e8802221a80c005460b0040008068e0c001e0800025072fb080460800dd50015548018080451100cc3c80260809bcb005548800c0812e77000fd0801e18991400120804c0f006d70802a080138b15ab1480180815e51000ff48082bab8f800aa080049d295ad480360a9ec8002a05e1440004,
  0x21d2c00c8a272f4025008007134a58cc80f2c5d2600076668a840038b9b40c0078d02454003c0841eb10003dc800a0801511000b28802c080109d001070801e32caac002a034460001c08002ab019b48800c080dcc70001b080745e4408014e0802e25000534801a0e24c8002a1b634c00160802755001bd8804208002598cadd481b2394f1003b208000ad08001a304af4d003c07a5bc000e08005cf35000880102bccf8000e080364f0013fc80040802c0f001f44819a1c3f0002fe3c62dc000828a22400460811d110000d8804208013eb00270c8002081b87700032080700800593133b00806008031910005408098080007f03dbd081560800a931c1494803a581f1000081d1fe00022154a94002466caa400020803f65000730801c080050b0b94a880322b970c0024831acc0042753fc800faa033a4008408017e900299483a8,
  0x23d28400240878b2f000064801202592800160815c790000b4803e08f519b000010800c0800a3d0247d8802208005fb046ac4810e26254802180801183004ef8807e08230f900008c801e029450007c1c8378000e02b634002a709108001208007c90a0544800c08016bd018d6c80120805077010b38803c12dd300034bf560800269e6b24002e08007bb004a4080600801e0b001e00805a0804ce101683c8054084a21f0003cc8056088032d0000288012081afcf00065c805432ee14030434884c0006083157300007880bc78fb200064b1c3d8005c080148d0280a081de215acc00c808275d5000e5c8016341598001e100003b33fe6480960804a890003c0804e7ccb9c003e0801b050fe678800408001c1380ee0805008018eb02bb8080d2358064003a08020e707b978817402da8000060800185c8283c80080d0334002a080098900497080180800a75453be08196,
  0x800e2f11c7d0800c08005030298d8801c08000c70800287041041005a05301c004a505bc8001640e3fc010801c44c00ae08004eb011a608002080503500187c80300800cb318a21480106dba74003808007cf00a774801e080010140223080123a51340124080063d06c7a4854e369b1800062dad14005e288ae000120805eaf0008ac8012dbbfb8000e0230fc00429167f800a0080286101d8c8801e08001e7080035900867d002a0800a850017e880480e9748007a0802881020cbc801e080fdc90007b8806c0806b390103708010564b700042080034705655c80240362f4008c62a6740054087fec10000d4807808004c1003c448286033c4800440800ffd012fa08022080c0290032ac81140801021300c54804a0576a00016080047f00b76c8050081e0490006bc805813902c001a0804fcf000bb0809c08006410ad2e880300848cef000088833a3c21e4025e0802197003be88032,
  0x17c958003c04c710015c041a180048080193307dad88114080000d3a23c0802008019b5000e808048080023b11057080060e563c004e08003cb004e288040080015b02701881ce0808fd5010a1c80b4310cec00c2092a3570000408006024bcc00180800641008e64808e01cea80062094ab0300001c8064081cf990003cc8018080094f63792c8032025d680046083945b00060c801208047bf000ca88026092b84500002c8060081929b00041c802401a0cc0084080358100464c80a208091c9003b08830a0800c5f00fa2c8024089ff40014069c4c001608000e9a3bdf8800e08001610271f48046036a200014082ef0300005880ba080807700583486c008003ad06b324800408007e11dc8bc80060870c250001b08014080134500abc8805230c924001e0a6c98004e029cc400480810da50032dc804a08003df1b2048801c080057708009e3002a91000c0b548800240986700066066264001a,
  0x8b032700004883980802e6f00d588802292b32c002408011ef015a5c8020073e4c0064364494001e080010d25429880200800269025658804e0800dd339dd5c801e080689f001c7080360800239221e3c806a0800fad11463083a208038c90114cc803008065b9001adc807e0800cb900345080380821d0f0000a080848b179800300bf7e80018080dde900092880120c3b29f000004806008007b5044294800408002e70162cc80620805149002c3881cc0800049178e0080500800035082460805a0803f5f02ab5c80ca09ed3390000188014083c67d0000b0809c080187f0449d8801e50b30c006a,
]

theorem S0 : RSFrame.seg 52065475000000 52065475998376 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000411515411154415545504514554554154555441555554515515554515545555555555155555555505555555554555155555555555555545555555554145555555555555555545555555555555555515555155555555555555555555545555555555555555555555555555545555555555155555555555555555555555545555555155555555555555555515555554555555555555554155555515555555555555555555555555555555555554555555555555154555555555515554555555555155555555544555554555555555555555555555555555555555555555515555555555555555555555155555555555555555555555155555555555555555555555555555555154555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065474991808 0x0 D0 7626 = true := by decide +kernel

theorem F : RSFrame.finOK 52065475000000 52065476000000 52065475998376 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000411515411154415545504514554554154555441555554515515554515545555555555155555555505555555554555155555555555555545555555554145555555555555555545555555555555555515555155555555555555555555545555555555555555555555555555545555555555155555555555555555555555545555555155555555555555555515555554555555555555554155555515555555555555555555555555555555555554555555555555154555555555515554555555555155555555544555554555555555555555555555555555555555555555515555555555555555555555155555555555555555555555155555555555555555555555555555555154555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065475 * 1000000 ≤ n → n < 52065476 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065475000000 52065474991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065475 <= b) (hhi : b < 52065476) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065475 52065476 RSData.cov b hb hlo hhi
