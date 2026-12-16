-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999737
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:36.772489+00:00
-- url     : https://prove2.me/submissions/1280fef8-855a-48b9-85a1-44f7c905ac40

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999737. Every even n in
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
  0x7a84f4002a0800377090ab080721533cc00260801af3002e6081540800fd100832880980802b690152f88010080754d00dae8800c8e1c10001a0803f0d01eb6c8010080061108a5f480380800b1100175c800a83ca480012277c740002080316d0100908040089edcd000090811608016b5001124800a2320b003300800529529cb08006042a8c0024080158f00b52c80e408008ef004f1480201a16ac003a0e41e000867ed804011e0811449000228839866b608000a080413f0160ec802a48abc000440803b1b00864880660800d1f17b04c800a0800d0f0a0de880da0800c113e6e4c80240808dcb00031c800408001f7606474801a0800b5d01936080100820123000780800e0808f1d0009648054080e84f00142480043a7214003002df3c0032080c349002170802a0801087003dc4800c1c8b840078a425bc002208064270005108078082aa43000060801a0810e4d00244480720b136815e8,
  0x815ba1000580819e0800f0b00d60c80287cacc400600acc44000238ec300004157c98003c091890003208033b9002894802e0770100044024c5800520802e33070b0c808022374400185aaf94005254f45000e40800dd500ab48801408022e10940008024080c98900096880a00801ca30078a880c2080100f04401484620802ab902407082d49c5ef8006e1f779400461cd8200002317c0c001808019a30a31148046088085700006080140801d5304ad2881ea080448300bdb4808a5e3230009e08d14c7000014800408006f1003564802c0c96ab9000004801e13a0780004080013d08001850b0cd1000c0806ee90002e8801a0808ba90003d4802808001a50337d48030a41a740018024864001a0800aabc88eb080220a7ca1500000c80489de92400e44d1f6c01501bce4c01e2272450035a08011fb001cb4807e45e560003c083cc370001288022,
  0x51ef7c0012080028d0fac08805c1d40e000160800d030020ac80540808ed30016ec800608000ef2af9008032082996f0005848010246d8c0012334098004808004eb0039a8c0300fd938003808280b7000cb8806a08b17a900003c80bcc1c51c005208002e30129a8804e08ed88d00006c800208099cb0045388052d736f400420819cc30000c0828404b788014808002f90315d8809e4b8b6c031825d4c401bc0803daf00c0ac8028080095f01083c803225b7d0001008053870020d08054bc7198001201e80400145d196c0070db357c003001f80c0024081b79f00186c8042082ccbf00009080120800665033b4c800250ad5800100800269133008803608027190453fc803207cc580042226c6c001e6ed368001cd0fce000a4d21378008a4d065c008445ec9c02ec085aa5b00029480e00806b8700110c81de08008230800829002ad90254,
  0x80003b081408807408065ff004c90812c2b9828003401d250007808005c90027c0801408006110164d8800c01ca80009a080055102264481b00893fb30000b4807808002e7bc00ac80300800a85002c64802c08009a920bc6c802a08018e5003cd08036111e140078080026b101b4c803663e4b8062802128800de908f1c00080809a7f004714802412effc002e080015d06de488044080119b31eee0801042c3c0001a05cddc001c01fd9400200800bb710241c80ae080025f84c2788004080110b08c070816808046c701a820802a1c256400260ad9c0000a08008a55d5acc806e08000ad01ea7080b8080464300bca080444524280046080007f4e9d8c8018080009508000ad207e9500d802ced400080800355005b24809c08085ff000dc4807608022910c13388042d4b16403da08105f100218081bc08004430083f881620800a1f00230c812c0800a81015ca4808208013450027488062081d7650002448034,
  0x8e140f00006c802c02cdf400220800a3121c0c080c6080010f028f148072080078d003090806008001d3c947d0802a080337302d20480120800107780618826408d30eb00003080d4b9d208001201c93400340803fd3012e3480120b5e180048080cf19001fc881ee08028810034f4826208026b303dc38801e5c075400240800ef90014ac809c08000b509f5c480020800b570d0da881aa0612bc010e08017d502c8788084068e7000040e5608003808083e9000a7880040c6450001e0803259000dec809c080334702925c80ae080535d000840802647bd5400581a4ce4002a07167000500befd000602c53f000100801b47000db08012ccc09c0122080a5f7002548808a080a6df000334801e080134f0012e8801c4f71000054083c9e300004882a008bb949000018806e08051a1016dd480240800a3d084b0c808ec50e9800300d73e8005a0af794000208008a50075408034,
  0x85a6c500002c802a08070ab0005008012080189d020014800c6aadec00760800d030a3d88814a09762c039e08041ab000b38809403996000b608009f70189dc801c08001af00858c80141043bc0016080267b0c736880140637c0004c0807eeb00322880621eaef4000c08000e9031574803c0800e6b002a1c8054080476f006ecc80360927da500004081602b110000e08945c0002208003cb053c1c808608141d300031080340800d87001a8880080802777003698802a0800fd900191c80460800455052458801a044e1c00fa161f70002008272650008308198d999000408022370000a30f0b400200cd5a7d000004804e080009708001bb01b40100669f589c000a085a9c700006080300816cbb00024081dc253ee8002465c6c000220f2d6c004a3de788001608001cd08002d702b35d00120c2ce8004808000ef080015105ec0900080800e4b06ae68806c0b3ce0000408003ad080040f003fa9001e,
  0x57f4f4004008016eb00ae54816407b7640546080040704d6488040080009704876880180d5bb8002a0801669010b6c80262fb28800220801091095f048026096e99d000028803032f03801360599040024080044f04782c800e080026b006698800c080009508000fb020cb10012462a2400480816a7700251c804e0b59c0000c0867289000028808208000f102e734801e0800167026d188008080c401001b2880be07530c035404c3ec00200807361003ab48024080011b08ebdc80a6603ea00428081f2df00101080241347e800764b3aec004e8387400014080ae59000ed88030066128004208006d92c05ac800a01e7200050080135d013d00804603df14000808004cf003f8c80100ad1ceb00000c800210dec0000a08009e39f018c801e818490013ecbd2940330080ffa7000264801e08001eb08004ff01c669001408139130000d0806a69e844002c08023d502d4948018,
  0x80995300134c82c408001eb734bf480160786180014080071372a9c0801608043af03282c803e2a4808006a08011390311dc8068080741b0045d4803614cf680216080036d024484807008010f302cc348032080019948d6788088080013906079880a8080b1730010c8814405aed00066080756b002964800e91c6d80028019e18000c08000471dd12080140981c9100002880c00806c5b0003b8801c069000005a2edc7c00f80e42a400ba74cd3800961473d4009a0801541004518855a0801ee3087afc802a08001a308001c904718100364581c40010080018d080036d00a5b500121496d0001808006a30f2a608014061da80012052724001c763fbc009622479000ae43a43c001208004bd00cf3080e00800257008fb080dc059028000608033410005648044080138b000fec80400979c4b000024802008000e502f2cc80900801af30f6584803408000e91858bc804a0800823004bf8807e,
  0x2d7ca40048043c8c002c08002590f9884805e08021d701abc88012080002bd6a8bc80c208004c7056fc0802821d4d000060840d4b00003c8002073120001e01e8b4003c0800f95001c9c806603ca60009a47a92400020801ddb01af1880182a6ec800602e8d580136207e3401ee0802c090026908004024ac8003c0801ec5061d108402032d6c0092077c680016080059f04869c80022936d8007e080006d082fb480eac3a2c800243fcc8000cc0802b97003ad88010085c203000078804a081dcad000614804e08001eb2cb688803aaf37dc005008e2213000014805808465b30002c48036080229d004e188062b27104006c0815dd90001fc806a0814bf3001818800873b4180084020a20002408125090004d880047222b00038ab9fa000b4aaf66800dc583e000048080c9df00561080808fc0500090b588b0029a,
  0x8080e70053c8805e1caacc005c08001f701d7dc80221333b0002a0802bcd05afb4805aa9dc88000c08006d9029190802008000950d8f1080423be4bc005e06087000060817cad000bf48062080346300c8e08048080010d0496108046080160f000fb48366080074b003b88823008004fd0030e881f87b91580162085744001008023f301041c800e032b8800100a738800623f9124001e0801f85000ae8808e1c770c0030080028d136a04800608003710e79c0803608014cb07592480805f8264000c4d8324001008012cd00f1ec800c08018130025bc8062080038b46594080100373e000264c51cc0012080195b050ff080400887a4500003080263d94a4000a082e4cb00009084101bded000280872db5000120806c080001f0800161087f790084191d000014080118100d8e8801e08008712a6254802a0800137690428802e04b1a404ce08039250098d0808c08003e5d73e588016,
  0x816eaf000290811e08030cb011a6c804e3fcb28001e08024430036cc8092023e780042050bf400fa0800a750113a0812608005d503a6d484a6130288000608c6cc00828391180002143c8400160800445019f08800891d108001c0b4780002008fbc000e80800101035c1080a80815b230011a0806e080f2ed005d6480f655eea8002a08010fd0be94c800a080014b4a0f1080f00800c1104e7508008c631000010080094f4cc9e08074080217d014ed8804608004a98334fc800e090b8e30000108028080051778d500804206c4bc00540f3c24004a08012c1001dc0804c080079f0065e8800604142400020803bff0013e8808808007db02b4e8801808000df01f7b883c6080026592342480a408030c700077c821c2f3d2c020e02ea70006e090c001000044800408001f331137c80083a5e440018080023b00e924802e08000c73a51b080fc08001a507b558800c080266506a320802c,
  0x800bcb17ed4c800208016cf225f388022088e24003c08075a1000264802c0818a3100113c80520800dfd0032a0805a83f43c050a0d72f80030114a38000207f774001c08000b308001cd0a79dd000c04868400480d46f4001e080159b0bec38802a080023b5329bc801402f79400b44a0e2400240801f0d002fe4807208196e1000d58822008001f7321858811c080116901b7d08028080035b0ce64080800800bdd09bb40800496faf800240808f69000690802656680c003c08341e90007c4805404601c001e08456800be08000c10256a4801208007f718b988817a0800511008cc4829608006230b7ea881ec0d9730004208001b708001f30b2b8d0004c696e4003c09a5b4005a203bc8001e080109302229c801a0800713013d4880e265213400a4c33f2c014e08021f50a6e6080201eaba0006c084b6d700029880de0801edd09ff04800a060948000e08012b3003ecc8006,
  0x800067034a3080040800241125da881080811c3b003198803c1527c0008c083a08000c08007451b4270814a0800fd9003cdc8036080100f0dba308012056a8c000608021350015a080360805c4702b904800660a058004015dc98009208002411b4cdc801008027b301c65c800e0804c330007e8802a57ff440112080243d01d1908272019fdc001808001c908003fb0183c500a01e68ac003611aff000b008014d50c90b080b807cc80001eb49f0c011025c27c004e02ae38000a080025f0172d48006196c3800082570780012080065b00e2f48004080008b0586448026296c2000b278b5a4013a0ab268004208002c5044ad480e808001c9008694830c028b0c00740800f6b000e848006930848002e0803c97007044800208009ad0025b88024084500027c08004cd01ccb8814407fd80007808003f508006a1008031005a080010f080052f02656d00400afefc0060,
  0x2b83cc003808000653469e480162dad88006008006d30047e8802c0802635001ca0800639a504009a0eade0003e080820700617c80a6080221b01c81881b00c7ff8003e09cfd400a80863d8b00019480640800029078e1c805a2d62d0000602fd6c0180099234010a0563f003904cc390000c01ac380012080513500931c8030209b3c00bab759e000ee08688f100009c8024080037100a0d480500804c9300f2ec80040802b33003a74800c08023ef014a0c803c080ae6b0018cc8008082ce490009bc801eca9d18000a0803f5f04884c8012080010115cc00801e080810d00369c8068080799300357480040804d6b00453c8038080013d0500e48006083bb670003708004081124f000378805a2560bc00f608033f100070880e402ca00026408006f70542b8802001eaa8001c0800043080011907b0c1007a043eec005a03f2f8034608225070008348144080634301bffc801a,
  0x80059502d0a08036080187d00e824804294b1f0005820fe80017608002950117948046081815100010883000858f8100007880de08eaac00260800419070d00801e028064001e0853e250000c8800c080fb170004d0800a048ce4004223da08000e0800f4f0017b4809603d370023808002b328a46082523f983400561a81f0003a080296f0150e4801a0806d25013cd880220810d2300018c801809bf51d00000c80060b143800380803f79004f78801e2559ac00b808013af02ee2480969e8f200032372e5c000608010f10110f0803014ef70005a0806c35000484801e090ab8d000020804808016d9032ab0805401ac1800c030bb7800904a0ed8001c080011b1027b0809e0fcddc006c080df670001dc801008016c304aa54807e0800d4f44f8e0805c08039af047648832808000290800257091489006e080043f029054806c08017ff00e674804c0800a1f02ecec8018023cf40024,
  0x43278008008000a708001f71c310900480a75b8005a73c534030c3c0904002829ada4000c0a638c00ec0801bf700161c817e08001b100ccc080802800005b79a40803a47aa8c0002080adff0006b88028080016100b928802c0558e00090080a0330006808022080004907d6dc800c0800283210e0480c20806a93000ca080a203ac64004e0800cb30fb740800639e0140040506ae40054080f0ad00039c800608000fb00f480803c08001076ece98808408610000a40394d8010008004250612d8843a0780ac01743e63b4009c01fc34004e06e81800182ba378002e941d8400068ea4300012b7f9540024080060d002cf480183431c4011401bedc01aa08089db0003a8808604c99c0022115758000c08003df09249080560800a7503e47c801e03d97800280802221007698802c01d7a0002e0800fbb032ba48032,
  0x81c6a3000118800a0800c8906c3cc8002080122906106080601c01e0017e0263f4005ad1d7b0008c0808be100138880405a3378002c08009ad002c808042100004f02d70c801ea971400036080285d00318480400801c4f0239048074118bdc0466080060d044a6081b6080244d00ad7c801a821a80002408003ad2e9508807c032c40007408003d100d46880180800377012b68818a122874010207fcb000542cc5f8001423df40001808000c7032ef080a23cf2e4004608000e3470f40802c083776900005880720800de7078f94800cd3016c000a08002e30099488104207470009608095890004248004080144d0111cc802422a04c002cdb1edc001c6708e400320960e00226080075700fbac816e0b755800540ae2d0008a0803095048e7c803608045bb001cb080385ab720003608172030002fc80d229fe3000067b84640016,
  0x8019a907f26c807e08012470b2ed88038227e2800a008000d301aa1880360804bf70239f481bc101c9401260e0fb80050080c2bd000248803c0804be5006ca0804808024b5000a30803030a7b0001008ad46b000030801a07de1c0078080c54700592c80780c78eb500000480a60801ead000c3082be337d6401a0b5c13c004809f0085000014802a28e1900006042df40016063588001808001070ab13880260810e47003eec80e836edb400e601b2c0002e0800011278c4c80b422950c000e0800db7053c20800408000bf08000c11c6f9900200800071080008b22df0900160800449003c0c809e243830003a0800fa102aa74838a021678000ed6c3b400ac08400cd000474803608059ed0006a8802c02e2d0006a080035b6bf25c805408001cf09677482b80744fc000e4e3b7800665c1ee4000c080b1b9000d1c804e080006d1943a8803c2d1450000aafdebc0032,
  0x1f440006c23f4d800da02a76400a231bb90005201cbcc000c08002e71ded64801a08018130edd00801603a1dc00c00804c33006dbc811608073e50002d8802e0a7c91700000c8006080240b0009c080240800199544908c0a40814be700077080c6080337900064481660801931257bc880140800287006770821035d73002f40803c65007fb881a208010730018b4803008000df0862a48062080b0690004c0801e0c6e2c007c01cbfc000c0fcb7c0038080be8b009664800410000171735d4800e080024b023120805a03c47c00480806cfd0030348012081190b00191880701062d8003c0829fff0001e0800e9769e40040080529301115480020800139081b00805e0244a4000608023c501b64880501166d802741c3ad0034a08005c90836bc80340cd55400060800b7b005f88804ac52cb400340800a99030a8c80240801d750502448014080011900e45c805462c9fc0040,
  0x802c7700058c807808260d700017c805814ba1c00180a32a1d00000c80320812653001648804e080028d017e6c803c1cecec003605904800ae2eb8bc002a08000b555985880be080480702ccf48066cfb100001e080048b004c14800c0a3af4000e6e1af0001e3b7ddc0052080009d0604508018080041bc18d80801a0801af3000d3481981d71cc05a003cae4003c1a6c0c002e080189d00fa98807408006fd002120802a080b599008384808e08ca2df00003080060812ee7000384805a089490002c080004f08000f109da19003a193d1c02360ade7800160800265177654800c0800fd1017e5c803c4a234400026d93480022048cfc00ce08041f30006e8801c08003550136e08012080096b00d76480325ee9f80052080794b000d2c803c34a8bc021e0803229017900801c031ed80008080ba2b0002a880be069654004e080071f07ec608164d10a98010c,
  0x965763000030800c0807ca30118f8802408002e7038c70806c0803d2d008d78800e3f6634010608000c50601b08062137ef400dc0801de10027cc81c808043370098c4843a0802a5f0104f0802208016e504b9e4800ed89ef0003408001010506b8802004527800122c340400300536a402d61720880094080031d0048908096080022314883c80145cbd3c00060cbfb0001e1ec0ec002e09f108000808b86f10000988052087fb59000024800608302ef000078800c08000a3042f008002081bceb0002a4802e080122b0104a080320493f400126a6b3800d8029218004608193bd0005ac812008003e500ba6c81b8080b263000b5c801c08023e3003f0c8020080156b0416d4810c0776640018469bfc037e0ddf1000021e76ac0040081fd99000f848006080006724fae08030080116332448080240814053001a5880086d13c8001608c9f4000e08000a701d260811a,
  0x80015b049734809e3858c8001008c74bd00001880600802a9d04b1c8800e0914343000034806456fde40042152df0005010a8f0002208039bf002a24807e0354f000380803bad001ae08046d645d4004803210c009c085f8c003662eaa0001e0800dcd00348c802a331230008c08003b30158788018395c4800240425c0005807acd0007e08000136f1f748092203cf00082080238300090c8092b71808007c08002ab2c74b080600802309000a5083e6021bbc02f40806d4f003634802e072600004a339304000483d35400fe2499f8004808b71630000b8807ec46f6c00e8080187100f7ec80320801505007ac8801c08000f1017d90806658d3340006080009505d6a8802c087940001c08002b312586880020807baf000be4807818ef74002a08047c3001dc080065938dc000a084e4090001e0801213db440036,
  0xa8b9c0318210cbc03fc027064000a08023bf023ce8804227d6bc00140829f11000bd48010080022d082614800e0800265080041901382100400365a0005643ffcc000a0801ec104d8208042080015d08002e303fded00600ed1d4003e08ede0003c21a388002802f1d80066080011bcef2a4803808008a50304e480120801acf002158804c08800db00006080920f094c004e080014b080041b0294e1000425444800480800f950108a88042080011908001af01c67500261336a8005e080211305523c804208016e10842e8801e0d08240078150e4c009c08000830e24348314d8660401501638940034047acc003e0803119000788804e0a7954017a9b3668039c08000970707e0805205b0440036080003d05049080180802581046f20802008ca0f700002080040800199080080500ab4900145b4270006a08006df177b948006021750003c080045501f7e8803e0f15bc0034,
  0x100001d31072080120806f610012d4803c08016551ca05c801802d3c400049e964c0086080049dbdb680801e09a34c00160801b650098e8800e0800017400a548054632c3c009c08007cf03eca4808208000ef0800161017f290074039190001e080c1c3000d648004751614001e096358b00003080840802911048558801e08e0e8700003c803c0800449008d54800202ce30000c08001a513ff78803a02ddec00ce04dc08015a08006650031d48206094ad804da0800fb50032bc811e0897aa100007880021e1f0c0064435294002008017bf0013b48178080c3830016448008080bf8d00013c8010055f2c0006080077301e1e0800e08008db81b27c803605cba8004815cbd800160899181000054804812fc0c00120800727003f78805c0801ddb0234d0802e08000b5637d4c800808068990024ec802e0805beb00f2b8802c98dc500028911ac000382e85f000b808001070698a0812e,
  0xa604e8001e0832cc3000954806c0208ec001a0800a850161f080360800617004c8480100234b4000c0801a6b00425480320800293198e08801210e8cc000a080035f0905d080181cb5a000a808002c5070710801208018d1004fa4800c0801c1903b31c803202e4500048080b46700746080126b74ac005e08047dd016a4080380800551085d908028080028100ff00859608053830002bc805a0803199008f2080341318c800080f863800180805a80090080446f003268800a080958f00dfbc8092056ba000a8754eb0003c080029502b208800a04692c000608000b501426880d4080083305b8b08028022ec00036080007108000ad640b6d003c62b23c000808007097a2b7480961106e00012080443f00894480040800a4901f59c801808043e100063c806e0814287000298802408636a7000160801c6ae67800500802027000c6882b008248d5000078810403bba0010c0800f0d0125588374,
  0x1235ec003a0b4f0000140800f4f141518801e080098508148480128ceaf8000408000e30126f080660307a4004208382490005a080323b232400c0083058f0004dc82100803fad0010cc855c08010c942ba2482185f098c00423581f0004006a110005a080004704a10c802008f28270000148030080af4300189480162fe5900018127080002625ed7c00160802fed0034388018097cf800060800b5705072480143d186c001014597400308e18d400322abbc00022080065347c39480020800b29002098802808257090006a8802408000490758a0808a1629e4001a020ba801b60812f4900027480c0395c54046e0801c4b00391082f4461188001c083a4bd000270801e080050905f9dc800620d6a8003caea8f00018080004f04aac08006899a0c00d2086af000182c016000741fc498000c08062210087a08004,
  0x2222fc001608074e1000b58805614fecc00d21016d80034080004f080006157fb71031e4363bc000e080017b0116a88010080033747a4f880740802479018550808a08135a900086c80700831a0f0000fc8302054e38017205262c00060801cb707cd5880aa058d54008e1045080048cf33780068080788b003a7880220853b4f000204801a05d920001808006bb00d6f080100fe31000200809deb0045108066079ce4002808016d329d234807849a67c005c08021fb000f1c8006028280007c08003fd0592c880060bb47c005c48e4340046080035f0379f885a60800b2300e01c83fe4e89500084364828002a0c2f0e90000048004066bf400900800eb71443fc806e082366f000170804808046c90103008010080004308000df0dce61003681fe1c001208029e30180f0803e080010f012e8c80060933280012161524000407fd04000208012b50476688012,
  0x817dfd0003c4801645a098002c0800083080021d0f68f100060800b230049b4801805e50400ea080285b0068008060080052719aa40808e08005a70248c482b40535e400fa080115f005928807808018350158e88002020d040010580c8c0014080e46d0001f4802a035c3800b408001a3080033b00cd9100c0082580700007080181c00a0007008100730012c0806c6bf958000e0812e2f0024ec804203d508007809d7a4b00000880a00692880192080824500ab5481ce119238044a08007c90103ec801808014a1019dc4802c081221100145c80420800b5d0076b88028080050b6f4b7880a8080410b0014e8803208030e5000944805a998d80006c42f38800287e06a800080800eb70072e8801008000f108004b1018289009e07df5c0016023340000808033c100925080060cccbc002e1c0668002c0809167000790801008026270921f0809008000ad08001190271b100ce106d54002408453bf00008c803c,
  0x800a63023cac8414088561300005480ba0c8220001a081c05d0000948024080001d14baa48046652db8000e0801d990388cc8012082864300018880480800a9f015208804208038ff0015048072080042d0f4660802809d89000680802a9d03c74080289f5fd00056080249b00cbbc80d807f27400400800d2d05c8bc805a30546000300800af12250008098666af001de281154007408040450122bc835201ab980038080067f13e578803c08044830178a0802e080006708002391e6d7500020e9440005a10982c00162a4560002408031db028de880320809d9f000dac803a1497c0003608020690776ac808c0800b3f00533c80de0d1f00008a02b094004c080181d1e5d5480725dbd90004808036d1003f60835c05544800060801f910027c48022716ce8003008008ef025d88802608152c900080c8028184d7c002a080246b03b11880d80236e8029a0af3bc0008,
  0x80026b0dc62c800802afac00060832c8900024880460853d29000234824e08011e7105eb0803007a4d000783276e0016008007ed01bde080621b7184001c51999c002005a61c00120800cc759ca4080280f627000080803c6b003ce0803c04fc78002a080730d003b7480be0800503050f288068080ab190015f88040121f98002408022b7002700802c080029307c0b882ca1323ac01060800049177b28806c080462701ac1082d20802dd300f9448088772dc4002c08039ef00061c8022067fe000aa0853e1f000044801808222a70000f48052375a68018c0203a0002c08011c3015c388040080038b020718801802b3f8006c08149530003c08030d1c460000e5483fc0058081516d0000b4800e0ca7c8001c081c5e9000e408044080019900bf68801e083c5c0034b6e5e400240800a49007464815004b4d4007409f241300001480a2c3c40000e2,
  0xbe872800a802b978004625248c001833771c001204b9d800320801b3b0243c481420802a1d00084080800328c0055c08021c70021a880324ee0ec004c01d96400c80800bcf9f30c48016080096b020df0806c0cb2680014045e3000040880f8700010880202adcb80054530f60007003b1000210143e200056081a3050005d4800412a0440020c2d094008a03cc2800783a25d800247fc5a000180800a81413050802808006d31b492080060abcb0100000c800e080138b1e9e18802408001f3092a50802e08010a3003f0c803e0802795001628822608d232b0000548050080076d161324809c0cda6c0024080510b003a9c807c08001fd1d772c80fc0378fc006c08005fb020424806e520e380016034b0c0036096c9000a4080057714c528844e080023b008dcc80e60ea380003a0a6a3400060800b9336de008006,
  0xcc55f800328109c4009a076c8002f408005150376988014080023b0e1a10805201c6ec002608002d7023a80809006b560006c10b7d8000c080134f1bf83082920879ea300003c802008012df135cdc810c0800bb9069dd4812eb0ae08013c0801b310679e0800e08a784002e08353350006a880067ad78c003c08002cf57ad7c800e10b028000c100bd0000a08179f50001a48014080a8c10016e48078080030511e414809008094c300031c80280e997c00420800c9d0ce8b0808401c1e8003e0813e91000344800a081807d0007c885d808a7de90000c8801e080031d007c4c803008032290097c4800608c4145000020806008008bd865e20802859079000840bf4d8001a0eda04000a08048ef0217808048080a3ff0078f0805008033790471d080cc14a60800f4080008301d4f0c1b2081392700031480060802ce90012e080220821b5d00011480120800685008688801e080004909ca2c8032,
  0x11bdcc00481e6844001612b658007202fd24003604a5f8008c142340001e08070ab003e248030021a84001e01cb3800040801867008a60808002e82000580800c73464d30802c02bf58005e080e22d003774804a08005db00c938802408018fd01e940825203e67402be08af35b00002080cc08000e5067dd8804c01ebd00018046ec0002012ca00003403d2a8006228a4c400780801f970975a4825608022f7000c4880a2080015b080052701395d003c080019900b34c800c07c14c005c0801f0f000e2c80460801ef7001f2080060df8cc001e08002cf004f38801801f9f8001e099571b00000c80365f130000c2b32f640048105f94003c2024ec003a08086ef006c00808c058a0800e849498800c6084c66d00008480080801f8500661c802202c7d80038b10878001e2395c400185d65440022,
  0x800a63098db48002b3ac800082085c06500006c807e054180001e0865dc1000084802009bc7d900001480400479ac005a080e9a10027f08056080076d450b3c800a080003d08002331e5371006c080077306c2e8813a085be9700002c80104c434c02cc4c888401e0086c48d000044812a08003cb00d0088002081468700187c819803ca6c0042077540000c0800be16f335880b42501c000169512f4001408011c302e3cc801608905c50000c0804208020b9013fec800c0801a4d000c9c80aa1248d0005a080928300e56c80820e8f38004808b3c1100001881aa08000c7a5468c80780844df70004748020080016f06404c8048540ff4005e08aefc50000a88630044bc800020f728c0022080107b47b290804202724c0014027364001e08015cd021668803a02facc01040806b2d00c35c801e0800a13a9a350802a081058300025480040211bc00380801f9d001fb480360801e4900be88802a,
  0x2de948001804a75800103150d8006c080002f08000ef6c81c1002005aa0000341a377800200802ccb00ccc8806c2c0980009c0b99c802aa08001df0cc9fc816a080227f0987a08010068700003c03910800aa2426e4007e09e078005e5ac6cc00062d8f10003608003d1021c8480181f43f40050080115f014bb4805a08001c919628080880839bdb0001b0800c025ff800685ef418010808470150000388192080024b093db4810e08006a1018448801c0800043080050b0bd001002a0687cc004808694c001a083b11f000428802205f2ec0006062d7800780803571002a18803c08008a504d73080862f473c00460801d1b002118800801f01801b61a7e54038a76578801080801163002638804c080612d0004e0801281cd5c0006056790001e0640ec00380800ceb0867bc802e080004308000952ceae9000208001cf080030100ad8d00d0,
  0x6bbc40082943800003e08045050019ac8042080060700cd00805208011450708cc8074080095500572c802805765400380807fcd00a31c80064c84e8000a0801e89062f34802002d6d40024080033793064c8006080d8fb000400807e08070790010cc809a33915000180800985002ca0800208012b900346c803abd57a8003e0800257009b14833604304000580d06b0003008018e5056c10802407a4780006185b8c002617c21000100800c070074d0803c08419e30000488120080d34b003eb88390080149f1a8788800e535b2c0028082380f000864801e080187f002610801a0802e9700112480606bb6c401c008004430984e4802a07be580008195088003679d53c00126de86800a26a39cc00ba0437f0004808028df000dc0802adac95c00a0080036d01a9c48074075b44006a8f6070010a17cd5c01c6144f900074,
  0x2ecbc00f6080006108002ef06d129006608e4ac012ec5a5900018a807c0007e090c5c002e08011ef12c4388002091ff150000348030064bf400541156f4005e080059f3100e081505b8180001e08058f100276c801a08004812c64108070c9a0b00012080037113b924806e0800bfb012890801608055070031448038080528100676480840800c0b0eb47481cecd53d00318835e40002e0803eef04b5dc80360d4898001a080061700341c8016083f5f90001388056080172305d95c80827af6880050080359b002b288016042f540002271b0800d0082f9650009d8811608031990004ac80d2026a38023241dffc00900820c950000cc8018080006d03764480143719cc0022083c4f70002e88002411e2c00220ef6400036080760f000204801e9fade80008c83cc8004804e80800346d74300090080069d7e8df080ea0804f8100159c844c,
  0x254788015a087190b00003c81e20800a57007b408010cd5660000c3dc818008c0808ce9009bf081a2081286b00053480860531e00058080055700f2d080120270b4001a08004ff5bf6d8806c01fac0003008419950000a0800c082357b0005d880660803b450024648024082ca8900008c80280981840126113ce801aa08000830b47bc8252080020b1148a0826c0801df9184288804274d84400343100bc000802f8b4005a2e9b680004cc6bd0002c0801ddb18638880780554a801500868f9300017880f4020c40004a0803a6d00622c8028025ac4005a08207670002e8801a31495401c20a4ed0002a080059f01050480520804c01002bc8805603c34c000cb57b24000a6ab120002c08010a50044a880600800aa901f3d88084080119b02b3008046034794005a2c2d4000ba6ac7ac00baa1ffe8010408006f10068908226,
  0x2ba54000a08095bd0019b0811001ced000f0736f900022861054010a2056e801e008e5e9b00002880284a9598001202d5f4009208001cf0de6e0800a08073c9002dfc8008082f2a5000364800a0e329800060554dc00200801db706c5fc801c080e7df00042c8024123e34006e080006b08002e7191601003c0807e050009e88010080492b008598805a2bfb24004a4fa2a000b2081643f00080480b62f9bf0053204c7dc001e2b2b10002c03ea88005e08010a315f3fc804e13a100000e0803d19006674804c08003f549e1d480b641b5a0002e080211307fd3480560800199010e58802e0801583000f3c8192080107300220880240800e3505847080720805ea50039548006080c3950092a0809208023f3005554803c41f9cc006002a2ec00760800373020028802c080a0b50009808066080134508d50c8006678ce80070136d8800780808341012cd88110,
  0x800f290c9a10806c02ced8000c30b78000060966c9d000014803c0800e6b29aeb480960bd29000eaa91d74037e3c0b0001ba498b9401c208018b90017e880201b702800700d195800180802ff500b148804a0802b97001eac8046080a22300037881aabda53c000208001f73c67c08018799c1000123b08340060080107b01d6cc800a0805d170178f8800208007c9008c8c80300590440028080fb2f0001bc808c3a607c002a080006d03f458800a0804429007134800e06177800b8056898001e081d51b0004bc802c041edc00de0802867001d98806c0a8310001c091cf8010e04ef84026601af5000ba085355b00017c82c4bd476c000408088eb00a41c8264030c9c0030082040d00015c800c12900c002c5ed7bc000a11f0a0005c5d185800909afa080022080b821000d44800c080020b47c3f48044,
  0x54ea003aa29aa54001209f3c75000008801811c428007e080016f080033d00d0b5001608029a1000ff0816a0cdcdc00780800c91002c6c80762ef8600054033768006e08011830826ac803a224f580122080a7bf00016c803008380ab000154802a08003e5042b90808a08441df00044c8052080ed37001128800817fe580046046794001e080657d0259e08072095d9c001a08008ad001d3880041f7b8000261af7c4003008000c150e09c801608011c317fda88074c7db40000a08025d9006204802c0801d89004cac8028080d9f7001c1484d40801855019b6c81e00924b8300002481bc080139301af1c80380c3df4003c106b1c000c0801e4905d6c4801808008ef00835c800a0805245000de0804e08002f90ae15c8044029c84001c9390e4001a638870002808008690cf000804408d598000602294c0040ddd41400260800d210aea60801608052b100732c8002,
  0x29da680042078c540050080047f3d711483422c8e50023808006fd0030c08066080307d00536480620804453000730827008005bf005ed08094080015b091788801a0981f400424d51b0001c080046908006170062b9001a08008bf00322c800a0800355012870805c085bf670001188126076d440018081681300025c8022080e275001d58807e08005d522baec801e0898e9d0000c0800c080010f080070900d729003c025ad00012080690d001e54801e613590009c49ccc803fc08003013527a08036626814000e0806ee301b29880241734b00408180000dd573c0801c0800233232b18801808016cf00b59880080804adb0048f8803008007d3008168804610f71c000e0817ce70007c0804802023000040800e6b0010f88018556b48000c08059ff00d62080501b4fc0009a3c9bf40006080083f0af08080680800d6902953080162a5094000208085a9001880801c080009708002930802c900ae08042b5000d1482a6,
  0x807c4900bc48801e081278500139c805208004190ee2a88008080a37b001018806c6dd39000400c1ad000420959f4003c0804a8f00969c81401317ac018c282cac006c08001eb08006f700ce45002403e5dc0034087b00d00003c80b42fb9bc003c056f7c00bc0800049038fbc81ec0803c0d01938480460801433038388826004b71800c008003a9309508803c0800b572bd3608040081a34b000120806eb8814c000a080189b0283508012080187d000f84809c10da6c000208099ad000f50802808008bf007f80806e31e99400820800101c5f3a0801223e20c00542fd78c0006080bbed0027a8801e08039010031bc800c08032e903ebd4804e0803ea102ef98801803af08002a0801b23003eac820cc960a40046080004f0369f08038080a65d00224080124a42440030067ebc00160801df90021f080a21048a400240801b6b05beb4800208001857f880080dc753a680078,
  0x81c171000098800668b184007204598801f208011ef06115c81b0d9d3ec047a650d4000040800493133f688026056144000a0800727043d28800208000a302a8a4801c183e7c002c06c22c000a080029500b25080242e8588000c0800da30120f0803e10234400220804ffd001cb080b008039cd0382108022080e9830001ec808608c3575000020803a4106f402d00801b650013ec8018080010729e41c817c5436a4005e080085d023b3880020815ef900238c805412d94c0042081e9a90000c880340800a6705d5d080b604aec4000a03609001f29deda4010e07cef002b4482c9800180805395003d4880604a1db8001801cdd8001808e3b80016062d3c000e875ed000040802485005a18801a08168ef000d54801e51f4a8000c0870d6500014080044604b800bc06c1c0002e08033fd006b34801e0804ea1003b288098,
  0xfa924000a158f8800ea02d8dc0122080026b146fb0809c0800139080015b010a1900beaee28c002a09c228001e0800083080009d31adcd003808b724009c0995440010080001d08000d316ee65003208020630017c08028080058f04bc308018080150500c5408024081fd5f000348816208007b500d62c80068727d8003c0800517020670807206743400440811f33002d2c801c3a07dc004a0806cfd0035c883e8058c980342080cc89006a8c800201d060009609bdd0b00001480540806ae700b534806408061c000e0a0178003403e5800068080b7000240800337d27b9880280800a13007b4880c6080661d00116480540805b8701097480ce080c91f000158806a0820af1000114802401aa54001e47a63000800800d4f018110800409dc51f00001880200800137020078801ebaf364000608013c312b0608046080114500369c8002043d90006c0800a1f004538800a08004cd177564803e,
  0x800101094bbc804226d35800a00811ec90004f8800608007c988539c80b4082298b0000b4803c0830acd0001a48054022e2400a40800cf12f85ec8096080a88f0027808040080391d00bd00804208040430061d480060d43d0001a8fe2c4010c08040eb000684800e0801ab90037d88082081673f0005ac81166796e800460813f0d000474808a191c280054080529d002d9080b008054a9002a5080907839b0000c401f18007c080496d008d0082de0254ec017e0800b5d11d4988120614028001e082932700006c809c48264c0014080856f0024ec802e0800833005fd08026080062301d4a4807e08017a503faa88048070378001e080041b028fb4803c01eb54003008152a5000d9c801e039ad8003c0800d3f008090807c037bd801703e2df80180203ab8009c08169f100172080460805fbd00288c800e08039790027c880940807a0f0008d0806e08028df001dd48016c168780056,
  0x1cf8801b408000a7015ae080025dabdc001c35864400300801369008ba4807e16da4800120345b400b60d5218001e04077400601bc3bc000407f644009673c4e8004211169c001208000890800257177de101dc087a5d300003883c4089d2410000608024080a30900556880180801e71062568809828c148000a0828ead000564802c1eed040030c327f40016080006d025b00806814377000720b546c0012b77ac8003a2ec7f4005a080c7fd0018008042080042506cb64801e75d2c000e0650f8000180a4e2bd00001080ac89e87801a02b577802be080ae670015c48028288594055a347188000a08005cf09f00c801a01db7000060800fd31eb4a480220802a4f01122080180800943002010800c269ef8001208001eb3b1f6c80120681f0000c0809a55000be88048082b48000608001cf1eaf8c8008,
  0x7dfcc00420800059080006b04f6f101380800cf7010f00844206aa6400200830dc30001fc80240804327023a64803c08004a91c3b44803a080040f03a428802a08009552dcf6c800c0801d991ab4dc801e08019450094e0809609b942500000c808c08743ef000124803469b904030214da3000720b33b400820802fdb00154880d405d8e0000a07d49c000e0800ae7013e50801c01d2f8000c075a2000149ffe680046080b8c1002d6c80180801273001f74801a0c12b80006882124006c0a9f1c00360808af50117c880880820c8f00010882de0aeff401f2080285b06213882a67b8ecc01680811a5f0036bc8006413260001e6d781c0040080077900a50c801e0817a4f0004c8800c0803a51000690801e0800af1008dcc80a208000e548543080200801471000cb080a604d5bc001e080013301a748803662afb40032c70e28001c2a2d00001a08f91e500004c8042,
  0x5743d8001cabf2a0001a0807159005134804e35cdb00012051c3401bc0800ce500130c80300859c690002a4807808006a100b56c81ba08000bf08001a50b3e51009c100ab800120801471007b24805c0879fdf00008c805208002930316f880060800b4706942c806808085d5000c34800605185006220932f17000024809c32fdb4001a21b9200016d252d4005608001d30085a8800c0e9750005408011ef008648805405eca000480d86d000d208013df01fd24800c0800b510980848012080079f002350800a0804a5d007c74805c02ab9c00420954e0000a083c2ef00027c803e0813f55003bb080460801c55008fac8008082e03900009480221ed8f0003099ac5000660802bbd004494810224b940008433e0e8005c08008bdcf1d0080180801459018cb0802a049264001608000a34c5b70807a6a669c000615f9500036640d3c004e08005f30058b8802a,
  0x81209b00044c801835a4c400b403208402e20803b7b02d43080467bb63400147d175400160e3d90007208019ab23d594802408001bb15dc8c80141a64d400d0080336b00bf648152174d7800ca4fb3b401ec0807ead00249c80da0c9208006c3b84e0006c01a3f800c408002f935eb00803c0865a2300019880080613480024c07e10003c080224b0006988046080469d00051c807e5b0410006c090888004e0800dd34db674831e0817e97000d808036080199901c65c8014081500b000c74803c080159103c57480f0080a8b500196c802a01cf40001e03d06c001c080e1ad00464481aa6553f801f40801b2510247082e008000b306bb50801e6da73c001a08000fb059f60800c05789800580800a3124718880020800335112b5c804214ff90001e08238e5000254803c080152501ee5c80060805c2f001210801008092f30006908066030edc0026,
  0x80f835000d2c800808003e50047cc802a098ebb100001080607c59500066054664013e6d766802f80800287009d9880183e5f98005c0800449164b10800a4a19fc0026083a03f000290801601a73c003208009d9001d208036350ccc002808004b18bf2fc80a4080739300b714806a0801cc900dab88002080217d00a94c8040081df81000f6c801e3c2748006c1426b00038080128f01a3c0853808011050021f0808008015831dc11080764c6134001208000530620408020076480005a9ec0b4002a1312d80012080433900a1a481ea080035bc77b80808c08000df021728800c08072cb001f10808e080562f000354802408013d500cbac80862c1d60003a0802db305565c802017467c00645bf61400720801a3f001f80800203760400a2085504f000098801c01fe00004808000f1895c50834e320e8c007e13e168000808029110008a8803c7b43700012,
  0x80194902bfb48040080d12f0028bc806037e60c000e0802fdd00a97880302a7ad800401d8f68001e0803dbb00081c801a080055d16e6f8800408007094665f080120805dd701932c812206528800d20c3b84033c080006107600c81920800f67006b18809c08003a10100d0805208028df0041dc8072080003b2c6c28806808012af00a558800a0808db50008948042082bded0000608006080c7c10015cc80145684d4008e08004ff012510800208007610094dc806c0802b7b01a5b480480de16c02340f541400106a7d3c00180801763001d34801a59421800b808000b301eb88800c08002c5140cd0800c37f9c800420801faf02c2d480067b9b88000619a67c00300800e270026dc802a245388007a08378f1000094801c08bbceb00003c80080800cc70e11648034065cac012c080008b22419c83540801093010044802608018070020f8801808ab4450000b880780801993003c98803a08004a30062dc8078,
  0xf531c002c0802c8700f19c800605cef0005e0834d6500009c805038a2440010080020969a7ac80121eb3d0006e0803dcf0019c4800a03294000120274d400083fa2040004080205f00078c805675eed800340801da50040b080e40806607000588817c1053d0031808750001e416c36800066135b4005a5386080008080281b0137a880520801a35003084802c081dae9000254834e0497f0003008002a100b0f08004045318001208036af01b9cc804e08002570093788020d862d800a2023434003a08002f9027ab0803608131630002c4804208000ad0b7fc0801808003df02b710800e0bce3400a6080028100cd688054080003b089280802cd206f800a29fa70c02029f9ea001b0080010102508080a8080aa39000210801443d4c8013608039fb020c6480e69c3590000c221cf8002808002a100ef88808a9ab51c01b8,
  0xbd5b2400100303cc0014b52d54018a08108ad0001508014329188000a14ab94007e0803173000f788008131188003c0801fbb10db1080903b3c90000c0802db30858588088081f79b000ca880bc08096a100ec5080a60981ec100000c800e080017b06212884f809b6180004080307d01b9f0806801cb80005a38891c000a347ec80024463ad0004208455f9000294800e0817ee10001d080121485a4003c080045500a79c8006021e980034080232f00fb40804e44c22c007ea80bb80044819220004807ebf0004611d59400360804cfd00a728805608014e72a7274806a08006d31336988062039fd40090136e2c03043bf06403d437bae4022008014b70013bc80062b3b4800262f1fec002e09e0d0002a04581c0002080266501d938804608003c700e304801208004c1a508e8801208003a10246b480d8,
  0x2bb88c002e08000670546008116024094001608ffe800e409fc600024082926f0005b880e00daa88008208003c70d93d4802a08000c1216d80801204071c009808005d58f479c800a4d4a680086064d7400040801a93002424808408003a1b02a34803c0815f2900047480120227a0007a18c5a401da098218012c0d3de000f408036d101e9a8800e0bd05c003c3d2fdc002e0802359000c48800e09aba4001624abc00092058afc008e39660000320807d1d01672c801c080968f001194812e0807e670003b8808a08005e701be54802a1e57e0007608010910390e48032102e300036081bd310004dc811216e24003480806ee900855080a20807f310179948144080009708005cb01db7500140624f4001c0819b97000324817008f7b1d000014801e080207d00426880040800a814bab60804a08186a300212c80520800b9900caf8800c5c50b00002,
  0x1efa58004c0800ce5091c80800e3252c4002408004b100736480540803551085e8c8004080052906ede48006140ee0002646a04400240804aed009b6c81cc1c31ac01820801bbf0008b0800a40719c009e080644f016de0803008ea800048493ed0004c01cf38002a080061103b664804e0800e7d0813d8805a080031d01a0c480ae3a51c80078080036d16b918842e01f3cc00d008001750420cc803019fdc4000208003ad01862880541772600018371dd0002892f0a0002c080014b080051b0108e9005888cf980078081f9e500016881b80a845801300806f1f01534880440800f0d38f750800c080021d0168088004080025f08dff0801408005db03750880c408023090651c080360718740042028c5000740375c803000acabe700000881e408001cf02d8a0805c0800c25004508802408004076ee060803a080002f0ef244802a080031d1eb29880b617f9cc0048,
  0x8005d50033908012218f4c003ea55e10000c11691800306db7a800be08002690069b480185e53b4001808024c50009e480060800a21010cb0801e08017412a97bc8024080048b022ca4804e0800af3061950825492abc80126089ca2d0000c4806408f4fc00424c52100060080004708001250dc2310014a09948003a0841b0100057c834a0800281c1fe808148730770002c080b3090003b880600805219001d4880902b9bf8001608489b500018c8042080045d245b08803c4cb7b0003c61f6980012aa043c00aa8b41a000a0862320001a085fc4700004c809008491c002e0800511ba6090807e0800f4f021624802a080fef30034e0816408066b900180880e8038478012e327a7c00ac08001376b4294821605a6480068716138004cd258800074080156500329882f808003053743e8804e0819e7d000d8c801e093d71d00003080240802b690218288038,
  0x68da140032183a0000845ab0180054697390001c4421580014080465d0332f0808409b5d8014408039a7014c6082c82a6750014408001c100bd7881be28ab040190080077901c3a4805405e79400620748c00010080059308bf208054080002f08003470d5fa900480800b935f155880260c59d9d0000048012080012510ca988096088b44003a080539f014f588186042d140020080e7490001f4800a080cea70008e8801208001b108002a102cdfd003208018851aabf08054080125301dcc8802a34991c001e0800191080025700f599004c0802159002b2081e22126e4009c0cb59cf00000483660801d53002e2880040800151019cb080500806c7d01fa308010b9ba100060998430001808003a10148e08024256e18001a081101500076c80160800c770084788056024e0c02ca03b5b801b00801ec100528880040801d890543f080200802f09043c1080462cae34004e08f8767000018800c,
  0x80028701db5080126d5b34002407098c0092080197917110081f20812bad0003f483180800b8928760c82463147e0002a085ea390000a480940800a6f00621c801e080018d0322388008a8d298000a0b1fe4005a08008dd0199b0800c036a68007eae36cc008c0800ceb009ea4811a03ceb0002808003598282a08078080006594c5f0804e08265d5000b94803c080691700072c800c08025d90e112c808408021a100077481040813feb002cbc83d00800ac1003054805c082791f000d8480340af9bc000607141800060801e4f00aa1c80120877c030001088098087336300003880589c8ce8004e0802231089f1c803e08016a901c60081060801499057eac806808000bf023fec80040805ebb02be2480da0820ad30001b880180800cb300ce4880640800095080016744e0b1004e047fc4006c0804d41001824815810e14c003c080027700d51c801c23ce74000618801000187ae260001a09b7ac0064,
  0x23d48003217302c006608689fb000188808e1a0a9c00386dc5a4007c08007cf00617480124354b0003e6e2e440076151cc800020801003034cf4803a082dd0001a08011e7002e1c807e08b66e700008080240800251b3e7788012084f7dd0000ec80240761d4002e202bf000180801c33007ec080260295ac000c137cbc007e0800137100d6080b86b8d10011c0800e4b013708806a02462401ca080191b023770801202ddfc0054070fcc00a608004490fcfa8808605c4bc001c080062f0387b48218081260500036482760800e750030c8809c32ff60000403934800a20800119080017f0277a5006832987c004008049b5009744802007b124001608007e1202cc8804e3ed3fc00180d3ac40042080006d1c2438805c0807e6b008b308030080e8e50027b080d6980124003604f33800429575c4001261b9900030,
  0x8191ff00019c801e080060d0088d0801008001df40665080380807489019b4083900b2ee0002a08004fd0050fc80540800a1f00cc7c80d208002e72ac680801e0814b490004348028c0a9bc0036081d77300088880840a308000cc0805ea5007038800208001910c59a4801c0800e3b00a824807e080028301f11080180800335c7fc8080140883b80040d2d99800aa0230fc008a5fe150014a08017f501949c800a08036cd05e12880485cbd8800300818fad000ac8810e080061700954c8080080b91b00016480d60801d71001c5082c6080aa7100025480a202eac000e408002393446788118080015102f9e8800c07d7f000540800d853e66e8800c08028bb000870803008022670008d080320800581014f2c80060811519000160809cc6e1e8002a05b30c008a4c1300000a0801669041dfc817a0e9d7800de081db7f00029480320978de1000028806c08093d70031008028097b9000decf06fc0546,
  0x4682400261088a800780800b8d0a8958805a10efdc006623370800060c4db400165089800090158160002c0f222800be11472c00de080018501491080fc73a0b80128080892300470880960805789003254806aa5f1c801460844ae50003d484e40a3006b00000c8060064314001804df34001408000f116249c80300805deb00394480040806ae1019efc805627a0d8002a05fb1c00840820db50002a480100800d810027248054080010d018b94803211c48000888a7d70007808000b30bdd80812e0800eef001564800a024030001208020b1000744801e0fd4d000c22e99840024080a44d00017c80280eb80c0090084f73f0000fc806008080f500b004806e08b51f500002880900800599051a28800a0a95b4005007ce04009a042690002a0801f0d00ad34808415c27c00e62da2b803400803335076c98800e,
  0x350a400480800de530ab4c8048047bf40046080298006c194d30003c324df8002a0880140014080358102a064801e0811c030001608070080030505670080380800b990028f0807c3d900803c86a4d0801980270880054141430000a1033ec0012080dbeb007188806e08108050004cc8058080b61b00585c8104080113906af5480ae080775d000598811404e52000ae080e1fd0008bc80300802f830004f48064270f540006080078d04be7080140801ca5000e18802e080b80f00708c8006042cc0002a0246fc00240845599000054800601b2e8003001cc9800a80801a3f0080e880440a3420001e08001f398659c871e080c29f000348801204236c002c0814503000724803016d92400165bdee0000c404ad8008a0814a950001448104085f1050000d4801c0801b5500092480300cbf1c00328a52100042028db4001c,
  0x8122b3003a388200085eca300002881060801b25001adc808c084af590001c4804608cb080012d454f400720800745006c9080083f5c60000a08003970075b4803c0800f594c553480325ff450008e098b921000024800e080031301a54880a208006fb18487c801c0a0b1c300000c800208000b507848880940800a8113b5d0810a1aa99400400801de10016a483da0800151080016100ca79000a1bf18c00240800d3d00ffb480120462d800020232e400120801ad7058d6080361fd594005a0800f47013000825e080094d03713c8018369e8c00661793f80022080139103e694807e0903859000048803680e5840014213ab4007208006f1024010819c0808d0d010f98800608029bf01bd8c801e1fca7000361f9b0c005a01d2b0004a72632c00060b16b0004c061788013408004d50141508232300714013ed87fb00038102800001c09c355b000018801a,
  0x80125f217f38801e080071f003c5480120800ad90055c8801408020ab02e090800c080ca73000f38803005ade8009005f69800120b5c24001e4f6af8004c03a500001e080082702e4f480e00800209080036d02680d010608005e700835881b62b095c042008001cf01088481320800eb9013a28801465ecc000540800527006998800c0800101015e0080540800fd3001a78800a3b6acc00e40826c7b0004448006333210003808008bf0049008054023468008257741c003c08004cd02577c800605583000380800be902b160800c080048152d308812c4cc490004208007090169e4800c08034f1000dfc808a080008301b8c080280800061080008904f7d100180822d6b0000c0800808004e12a46d08018080004f08004a3038a810004080098900487880560e47c400360800d0f009fa08106104f64009808070570008ec84f80f20d4001e080e4c7003f5880d0080049d85b468809201cb04003408296110000b48012,
  0x6487c000060814a010005b4800408384fd0004bc8012697998003008070a50020588020085cd83000158806408007c93866a0804e08002e708004a9008afd00140801df5002224802808000bf3a0584805408058b500e46c801208018d1001ec08062081a3b10006a480661628b000963e626c01063d7fb800ce080020908003fb01b56d0190080031d0048e480a8080514700149480063cc5a0004a07864400160803b1b00852083ae0801271016e8481aa08003fb1abc508006280b840054080cca700015c805c092f540028082171b000564802a03b2200032080132d032614801c10000b312f4bc800e0813d330024e8802e080052900b874804401afec004855e25400720816d350000d08054080629b000e9880720802ec10026bc82040b8b1c031c04efe400cc0224940110080463d000b54805e08042d3001ad080140209c801480f3d98010e080955f003384806e52c4600048bc5790001c,
  0x8005cb003ca0801e080c4eb00152c801e0800199072e4880b21653e4000c08038dd06327c8014460b04000a080134500c7b080180803b9f062d00806e12df2400a83ec324011e080095f0a6b48803236118c00ea08006231bcbe080a2080e6f30008a4809a08004251823e8800278319c011208036590042c08344080c8e3000a78802208005bf388ecc800e0800821089368801008005290094f8818c08001fd080045d01b4e100860800a9f08acf480b412e73400040803a5b051264801a08018eb03f130801008000250dd1308014080058f0665a8803628108400ee2209e000060790d4005418fd8c004208007bb043fc88218080357701d57880b2081fa69000d14803c085fbaf000234808c0801bd100a504802a0800b6f0066108006080007108000f104e41d012499b07c002a01d9280044080037104dc80800c1af9a800ea080bac00cc080009708000bf028dbd015008005f3009d9c812608ec80900007081fc080059f00f9d8802c,
  0x4ec3c0003c0203280048171be8001a024e8400061313c800b208062a5004104802405f39400320806065011018801e1e2efc000401bda4002a08009c78101b080180801a2107c7a0802015cca0003a080205f02643c8020080011503014c80040801c4500132c80ce0800a21012f98812608c0db500003484982d664400942a4224007a113d70003409fc9c30000188048080031315271880600dd928002c10402000d808000a350f05080cc08016bd009c58816c08001a338f1c080a2085f6d50000b48036053fd0001e0febd4002c080120d178a3c8010080061f3b145c801a080061104148880220804ac5000e04802408000ef09d9a48026197e70007205f69c02bc080788300ba24802a02022000ba080e323001644802c66356c02b0089405b00002480240804d8d0006e4809008005fb006834804e08008a517601080540815f670000d880440800cf1002fc08030,
  0xabc3000d25affcc002c080e56d000614800c08deec0006080a913000370801201d01400ca0801d3902320882d20f4db4005808018b9004c2c817c080792b00026c810608043370124e0808c08001d3080025f025ad900240802755000b00802e080295d00059480420802c81024ae0810ea64604011a08001f7032bb0801a039244007e080032b94a4e0800437cf68010408013eb007910813c29d348007e0824d7500030c80302dee8c005a033c780032023fe400480800035080006513db35003c3006c4000c0802141000704802a08003d71071d0804207987401a8080244d00075c80c6089b27f00003080b4082ab8002607010c00161aea100032080d95700016c8048080079d0fec0c80180804f070002ec803c27f5fc00ea58078003ee080009d17a3fc8002081422700122080164aef440020113d1400101a5b6c00da080210d02dee08054080030500e63881fc,
  0x800d55005a94804608004cd9d5d98801a0813f6d000ecc800a7ed9e0006eb16bcc006408003d700e8a4803c09e37fd00000c80060802fcf003f48801e081351d00030c80a808000a701bb1c8464034204000c080018561e8b4801c01ab8c00800800a9767ebfc80460800f6b001338806c0818a9d000270807e0cdd7c0030080e05300066c800c04a304001e0f6fc0005a080006511d15c80a808009a36d9e248002082f92f000a88803607f94c0010031044005601b58000040800287005ad8800e08020330008bc808e084c7ff0003c080265ef75c00280800af3bfa444806601e43800080632a801ba7b1704032ab22000030e3a02f4001c0805a0100d854806e0c0e90007608008bf09870c8098080146b1bb1ec8030080f91d0003a48004080051b00c294805a14e1e8012c557c40001e71d8640026048b48004e3a309c0024083b4830000ec8022,
  0x802b4f035214800208054f7014138804209d076500001c800408a1c270000248002915c88003083f6c8001003a4880056245ffc004208002bda38ec8801e02de7400480800dc70b098480120802ff9016508803cce04500090b8c61000d8062480001630144c00120804f7500f69080180800755d9380080420801885003264813430830c008401b8b40048082f3390004fc8024062464037e1733f80288080025103a2c8800a0803bc301be7c80d2020490002626a4c400d6082b2d10009a8801208000ad080032b0308050030080047f24fd14809208371d70001d08036059884000a0868b000060800a319297b480ba0276f0004a080e01d004e04800a0800aab479f58805408007571ad7808002af69dc0064139d7c0086080016f0224d880ee08023dd00d44c81340801357015c5c82080bd7a400c6080015111d948802c0801b230056b080420482cc003c,
  0x80051b00e54080d00632a000201b57e00024ca4d38005e08008bd01b48c800e08000650359c080346be7e8005c01fa6000a829bf30036a02a5dc001a080006508955881e0058958002a59c5b4001e0807267003e38805260a1c400500adca40022080a1ed0002708032081482b000efc800a0800295b1f228805a0800e21000fcc807e080021d080025904a749007e0805afb01b15c8020080118100a13c81d408bbef5000014804e076fd8000c08013df352910805208004433d506c800201b68800400c04c8000608002772f2f8c80060800805014af0803c717f780002080b3e100a024802808001850112a480aa0801b65122a1080d0585cf0013a39d46c00be080079d6e4fc080ea0800c3119383c813a080275f003ba880e2b8041c055e08d0b11000018804408032a702c8d08048080386500d7e0801c080dd9b0008e8803e2c731c001608006b904d280801a08009850c0cc48028,
  0x325738000ab3931c005008030cb00e7dc805e08029e900b8088008d055480004195900010a367f54005a15b828003c08003d13929c08066080e23d000364800a1fc0e0009c5c8c38002a08b89c700003c805a080c97d0001e0801e01e474000c0800685014994800c08000b536c2f4800801c54c00762232d800182163d801985751d802780800647003d28810c0808d9100ca50800603c18c002a080708d0002d0806c080292102d798808608b0b0900001c805a9284c80268082f76d0007c8810e0808fc90055d480ba7a21b8004a155c8c0046031e780014bdbcb000660800653121894803610395800127c1ca40132080063d252350800408009050081a880a808020b90029b88026080099b003074800c0800c5b022dbc807c29b1dc002c0802e3f0186f48024398044006a081714f00106881da080087107e9cc809e6bed48000c,
  0x17127c00140ab02c0016080005319e5a080600804087032a6080540275280002088cf4010803aa2401d208000f103bb808044149b5801a208010c118a07480aa084a1bf0000a08016bd0ef400620801c2700c350800a0803dc102ae7c8012065e9800060800a85001794802c16b98c004c15783c001a024ce8001c080257305a03082f00800035080015d063f11028808006d35258e080248194b800e408f855b000010822e14c77400900dba0c00288e116c003608003130de978800c080002b14e3808072094164001202c1a8002a080410b03264c800e080557900123880180800b0328d108815a01a3f4000632e0680008027de8000a07be64001208007c906b670801808005d502202080240804025018678801402ea90007c08001250bc65880429d8ec400025446900052033d2c002c08425f500019c858808698bd0000d4828e,
  0x800c5b001c58800a0803ee10033848048038c1c001208011e7027a50803c0208f800247ee7900024080093500d5a88056080079fb0467c80281438a4003208023c5006ec880346767a0031208001bb01e11484ee081e5b30000a08066080046908004cf004e8d002411c35c00063b86400006080d6af001d248094026ba4001e1b7b90000c81e868001e3e46e4005a01f15800184ed1b8001402ef1000423bebc400d60249c000240804d0f008d1880020448c4006618f668005a04c85c0004080092b00633c800e32fc9000b2049d7c003604ae8001a02d24400282085aa85000034801c0830f4004808002b3029de4804e08026d50144d88020080d187000298803a0802a55000bf4802a0801f4901e0908014080015d08006bb016a3900de08051f502e6ac8078057d840216080a3d500053081aaabaa7400a63d12b0001e,
  0x8000d30222e0800415c7f807ca0c18e1d000004804c08000e501da84804e03dd700026b99704002808003cb009114802a0829f11000060801410f5e800061866340016080ba0d000780800e080895700031c802e236388002a1e90cc009c08009a9002de480ec08005bf00801480106572dc00723e4660000e01af14000c1a94ec003a25de0800d808001cd200e38802403930000800800fad001a008016080080f02187c8026080026b3681888024af3dc000060800ddb019b2c800a3683a00008080071f266e10805a047d5c019e08003470cc0a08378069550023a02731c008a080033d0073b880060808acb00685c80c405a834000c08000e31907dc806e0803bc302fc2080de080135d1a34bc80465f8c68001834fde800180392e800082af5a8006c05d670002a08005ad0037dc8094043434000c080028102d12c8002,
  0x88e1c30000e08052114204000808ba56500002c804608549af000060823c7805a800b2ae46d40044084d49b000334812c3e2c7c00960990e8000402019000d808001df143700800843ca300072186f1c00581d8224000e257540000a020e5c000608003fbd7fbe0800c031f0800669dc0a4001e519c00004e080549d0020f4803808018b900185c80160800c61094cc88260080e6570026d881c8940508047e08017c90133d480240800c9d023fdc80120802e39074af0805c0802f1103ebe8800c08002c5124840802e9356f40090081e9cb0018fc806e080570b005fd8800a08013570013d48008be51f400120802d4d044ea0804608162c7001e0c807a01df60000408097f7010b488032104674005e0800097044dd8802c0802b8d08dfa08010b5f980001eb920a40108083689500018c806008070ed0012e480a41b9d1c004c03141c007a,
  0xbe45b00048d1d5a000b008009a30890c0805208006bb075b34803006503406380800071035c3c806c4ce044002ec25068000608016a9125a0c800e207eb00004080cf5f0011e8800e0b58d4008e25f770007234ee940036168420005a08006170800679003895000806020c002a0800ffd006128800c02f930001c1daf4800020807db70002b48012080032b024eb0802e0a78bc00182e757400508fb18400d20804ed10040008394081d50f0002e8809801e2a8001e04ca2c001808006110ae44c802e0800a9f00366080ae0813ab7000c3c802407c68c001808008dd03b54480300800b8d004674801a0eb41800481473280054357f4001c60800bcf02e62c801404664c024a080008906e448827208007eb0c4c84802a0b4a40003a333984001e08002a5b71650805c034fd8001c0607200014678388000c,
  0x8007e101b068807e0810f79000eec804608003d107e630800e0802fa50073ac8060c9523400123868d0002a2989340028080489700056480140aee84001208084410072a08028b85030000e7a1b8400120800abd0f7f3080280800047053ac0802c0808c81000c288058080058f004758801a0816af9000184802272da40007a1af0d40036d635e001ce01a6e4005208533530000608050080102503cb80848008006230056808198ad3b70000a080118d008a24810a08cf18000a42795c00180844e7f00045c8042081db090011a08056080888500dbdc804c080136d00774c806cc6bf7c0060c034d400ec080390100175c805e0807e73004110802c080163d009bf880040280b0014c08002952081788036195f1c0046080003b0e0400800c415fc8001808001f30e1c7880622b439c007e180568004c082e3f900036080246dae98003e31925c0076,
  0x75044012a0804973002a00801a4504f4002e5086b00020080046900e530805808024f70f8e8080260805e490002d4804c28b774005a080e1310002e88026080018532ee7c8012654f280076114d44002001ad4c001c19e51c00840a11e40020050f5c00a8c9f7fc009a0808f690019f880a80804e35000df8819a86ee7c001cb3f9ac010235b0c8009001fd2803480803899041e68818208002870341148010090c0c000608001bb0bdd08802c080020b0155b08046080006b02d96c8044080aec007e1d71c0008e08017f50eed0480aa080bc0300a4b08018080ac570004a08022080a9fd001704803608019990288f08024a1e63801c202c3dc0032093040000c026ea800180e78180072080644f006d5481ae5026c8050a0406a40060cc6b4c008cc742e400361f9a60001608ba2c300003c800e,
  0x8002f90a3d608028080146f0053d0801e0801fbb009bc4800c8f85fc008c5e1cec0054044104006a0800ab50060d880508774f801545ae8e0017608000a308001f7186285032408014e300ca0c80c408071e10007d48200080387d0015a48046053fe8003c080015101de2080080800853083bf0803408001eb08001fd02b4590018293f280042082d7bd00012c80180804eaf01259480a80800a39004b84805c120bfc004608003590cb3d0800801efe00046080005302d7a48044080028d22450c823a1a3d080046080036d037e9c804a082fb630004a8806a01a784011c095f25300001c815a0c217800b61ed79c013c0a4b31b00000c823679f9180022100001d9128c4802a08002f9006810804ea412c400682016dc0016032d780012417e3400141b18dc0028081ac0f00054c807a0800da300b9488054083d5290001c0803630364c00167f8558001808005150040c882d2,
  0x47fd40082080efad0016688038080042d007798805e080037701df64801408012af000cf480a6bb45f801dc095720001808a2d1500007080fa08053e9000b64800c08002b30f84e4819a0804177000af0826e080059915a164807a1ad86000880301b001080800233020100804a1e88b4003608012c12f6e00808a02060c002215544800360a43f400424285c8004e8e87ec000c25af7c002c090d34000627e5a000120c884c002a0f5d580006080d96f000244803041746400701131540048027d8c00f2080023b02ddb880281000013080003dc822490134080085d00527080d008000293010b082b2085747f00003c8224081c0550001c48084082ba8f00088480c60839e230000708018080202d035860802e0801c130302c48144087b8e3000144804808008cb02cacc802c3819bc00180d547c006008012373d7d5c804608015cd0c18d8801a0800ad9257a348102,
  0x803e23022194804e09f588002001f228001008038b7000c4883ae9e92ec01c4081573d000134830008060cd005cbc8012080033d00a940804608029ab001ca4801a03058000060802063078a3c800a08001d308004d501a5e1000c0823df50004988002080faed001454801c1e138c00ec01cb7c00460819cb5000888808c0804c67008b90803608016c314ff84801029415c0002080006d093800808e080238f001ecc8048082520d00018c8014084c07b0001fc80100d17cc0026080a9bb001240801008001f39b2f2080c60800a4903c7a481ca0c058001ce0801b3b164084802e09f43800429025bc00120800c610c31208030080001f0800061314e81405a080387100119480c6080013308003b903a14100561245ec0028080521b0041f481dc0800329016bac832808001f304df6480200801003004aec801e080004703d04080127b0a3c00280866b8100002480920810da50012f88058080103d05ca788002080067f4f31ec8154266b740008,
  0x8002abd7d02484ac03f694005e080004f08000c11363c9002a0fd644009e080011908002e300e699005a080035900b0b480480c88b400f4080033b0080948164080082100c524803a46593000062f874c0020080298700aa14805808003370187bc8024080f121003a448036080281b053a6080a208217ed000fb480180e46fc004a05f5b8000a08000ad08001a52d3a8d000e08005170821d8805a08002390133b48058085910100030c802c554dac003c0800b6533c47c861608010030bd6d8818e03a73c00307f3b140018080a6df0056bc802e1dca0000b608000a7028eec801c08023a700a89c8072b97258005c0800c250040c0801c0800c2f0064688006033f6c006e4d0c20000a0802b310006e4811c080856d00e0848052081270700021080180844927000180803c0bb9c8000c080060700be50804a08005cf007174804c08b63830000b48002d385c0008408005b301697880180800d3d0077a880180818df10000f8800a,
  0xaaa38400180812b9900051c804e080b49d000480800808000df0adc5080700813c0d00111080200800c0b05ae3080a8080882100a300800a647d54007e0801ca50009308072080057703f5dc800808078bf0003ac80be043f80005c080035f1f7df880060d82cc000c0805c5100256c801208000c1080058f02c181005e080a30900e5a4805615df7801420800de5002ea486d408fe5400282b52f400360803b53000750802403c10800180849e370001c8800808001851d3fa880c00821e93000478802a8a9dcc001208044f902e010805a080078b09d7fc801e0800fd91091c0800a079044003c04808400020800851557c50806a81b49c003c08060bb000ce4808a0800a6148bcd08002084255700015480480802f41000bd480060802f75016c90809a072ec400145d3b24003a080f827000960803c080d5fb0001688014021d40002a0876b3b00002c800a08007c9cd9cc8801e02ec74005608007619784d0818a,
  0x968e1800422291b4000c080002516b6ec800a186078005a0802abb001eb480127cf860001a0818ee90000ec807e033a90014208000e50ceeec8696560e80003e6a7534000c0800ae500739c801008000bf02c1e4801a0802501044588804c046500003c0800af100ac08802008005d100fbc880b202c13c00321af180000c02400800340824fd3000600803208b8769000034807c145b6c0006080092f002d18800808090410011988024080a5850010c08010c0fd20005008001cd5bf580804e2d97b400a808057050006a480c60a2bd800ae0802351052dd482e6080b7550013e0808a0810399000b948002300ec8000641d46c0028080146b0011948008080094d0019fc81c80874edf00002c81c60800eb700c84080c82a8650004805582000940a8d98007208009ad02b8b4804408020b900a5dc801e047950003c02a8c800280803e290072d8801e,
  0x4da6cc00e0c414ac00281be124004a05fbc0006a0801e4f09795c8018085d6e50002c4804e021a20000c146b6800de0f8574002c080a6cf0003c4807208000b50995f080120801c2b134804801e080064902f5d080524623e40030215a8400620810c1f004bb8801808594730000f880760802e2d017034802c825cd4005808005cb003114802a080003d0800329170851004408003e501215883540805da300134083d80808a4f00cbb08042d3af440004a44b1c00380800f5b001e74804c080004703fcb48018080210d019af4801408004cd6f6824805a1902b0007808007db003b0081f2024a4c00420802527002e588048083ad390002f8800a0807e2b00396c802a460620002a08024a1063bac801808412f100027c802a9e98c800480801253005718803c755c40000c0800083080032b0262f90026080864d0005a4801008a481300009c80480800d01002f94802a3c0a0801920802e790672548026,
  0x14b644003c03d89c00c808071870003ac803409578d900000c803c0801039003e648192517470011433e11801620203ac00060800e270368588014287030001807586000120801933005b9c80309767240054080671300275c80b20801b59000cf0804e08030ef001f2c80501342dc001209ca700006080189d011bcc801c08003a900b01c807e6e9f700032027f140114080309100de2c812a2b0290028832e740000208032ad040d8480dc0800985001cec80b00800f0b00145c811a08e620f00005080a248707c007e9dbfb0000a083fac004808009711c8f5480540814e9d000e64804205622001a40800137080089b00dbd90036082b29d0007d4801401e94400060800c2f0f98f8804863bb78000c08024cd09c430802201d76c000e3a90f000e2080335b001434816e973110034408355d30002a881080800313082a98809695d6dc0154,
  0x8000b308000c712ed61014608000c10850548330d0a50c0118080b65700065480080814507001bdc800c0476bc002a9a0e580102080127131c66c804e0a982bf000008804c093790900003080240800295011b98802004730800286706f800245c1210003608013ed00755480240800139080022d00d80d00660800e4b0964b0812e18160c0184d3c764003208035b70221c8805208615dd00008480da1135f0000a0800a9900d8cc800c080024102b7f480060983b800380800fbb09ce38804008097d90005e880c26dd414021c08074890004fc80341727dc024208036e30397408006474a240010149f340042080055716daf080260c16b4005424742c00a80800c910cacc480280819907001b6c80260f85d000fc08103db00336880345ca15000b0080082300afd082d40800b156f80e88026027b8c0004080204709a134802646bb48001c0800269005cd0801208005ab0047dc8048,
  0x800b11027cc480160836f0d00007880c87f44c8002a0812ed70004ac802e080013d28ed38800e0800e4b040a2c801c0809d3d000654803c085cf6900029480480d8e1c00120a6158009808000610800139054119004c0800ddb0034508032c6cac4009a62cdd8004208000f108001910bb645023010371402e008002f50800373014cdd03a2c24090002608019990025ac800c0bad231000004803a08000e914a67880060807bb3005afc80b008034f100992c80182be64c0036096790000a0d2b1c00240801e2b031f44808c1a704c0108083c07900022c801208003df549d18800a0803551001dc4801e1406b8000e01b2d400225e8f78000694d0c400320842779000238804e871724000a0803dab021978802011c828004e3505f4001e6f3340002a0b44fc002e01ac70003008001df0378f0805684e52400d208001151297a080300800067087d00805a0800265080036d0095a50196,
  0x80189b0b6fa4809c809d8c03a041f28c02c0531e6c002408182510000ec8022080dbcb001b78806c86a420007a080023b13df3c8016080e76b002040801208000ad080061f01cefd000247dba8000a08d1a4004eac675800449db3e000180839719000310800a0272ac00a801d7fc0012071688000c0800a7f001f508008080159b118a0080ee4ec06c002a627a50014035bb50014a247304008e08002691e96608002019f6c003a21ff7800060803a4b005fc4805402093400020801f4b02b91080460800a39023ff4808a0800ffd006870806604926c002c08271210005ec803c08028070007348006080bb4f008438804c635790000e3f8ac400b40992ec00d20804c5700045880ba01c3f402a6080023b00b3c882b20b63cc002808157c3000a2c80363c60d8000c0801085005610801808010fd5019c0805c08058c101c3b88012,
  0x85f39c006003096400720851f25000040804002d9c00038080295d0046708028080020922f680803c08bbd95000018800208003a105977c804008141410035dc80300e68ec001e02aee8000c040a7000182c4ea0005a5b2dbc0042109218004208004bd349d4c807226e20000601ec6c000200800125022700803408025730186a880080a93280028080042703ef88805a080195100248480240800b2d003d14807a081ae99001fb8802808001a31272a881da08508f100006c826005e7d402920806c050023a0811a03954c008a0817aef001608804e8120940002033a18002a360d4c002808172f10001bc803e0810f0d000ae880400896859000018803801b5c8001205effc0064029f64004408002cfafde94801e389ca8002a14be9400100822e1300033c8050031b44004608274310000a880420800a81008d9c816204ed50010a,
  0x806dc1001a788012489be40018dca204001c0800dc74dfa24808005ad34001c08030670486cc805c0802c69094ffc801e0803173005b9080220818b290002dc801408077a70142ac800a0303300024080059f02bae8800e080003b0800287058f4d009a080006b2a5358808c0739c0000a080c0bb0001bc800e093886b00001080303aca5001f60803e050008dc84b2060b600024080009708002e701a06900cc0800d8106eb00802808023450515d080e0082a4fd0008f0803c73db7800100cec5800380bd998001c08030cb0032d0806808041f9008ae08070080003b0660008014234d8800120814219000904805817099400120800d85002220805001c9c0001008002bd055da0802408005ab003c7880360984af30000248080080602f000574808802fc7c007a08a8180016080037100ca2c802025a9fc00221ef01800500800fd90368d8818c09260004b0090173500002080f60803d9d041b0480a8,
  0x7dabc001e1c6658002a080035f7c0f9480060800aed012ea8810c081b6eb0002a0800c021318001e080001d28dafc8018080151116ce248050046bbc0018035984004031bfe40026081b4fd000280801219208c00a008010f100b67c80200800c0b3acb7c825808005fb00583481020a1f4800e80804fff0017e883240804ed700e6d080f0081f9a90001b0805408038530273488002080230300143c80120800e4b001f6080280802c2300117080380f63e0004687f7a4002c1772240024205afc00e408020470661cc80701b66e40008081ad4900046480be080011b080025f03e7c10006080a1fb0008c4805021b234000c07a0440028080007104142480fc080831b0036b480ce01d6d8065e0315e401aa1d53c800080808f710044d880340805471002b5080180836b2900006080140800257035dc88082b99eec00140a67a40016080009d080017f030de100200801b91006560803c,
  0x63e4fc00e69ffa780040085d7c70001088014021460003408041ef02a0a88062080ef2f00127c81180801d41001014802c083471b00012480240823da9000b24807e65bfb800220800c730210548054043d0400327ef898004646a1e4008440715406660a1c2800b00800989051818805e031a7c002608008a523f4b080720802d07002144803001bf140012049e58000a4c433400320800af10244f0804644fc6400320512c0004e0856ce70002ec801695977800181597c800cc0800ed50018308014080010d0c6d5880f001ed8800ba7f08f40136091f6450000488060080015d06b0588032029144018a080170907ecf0843e0801693208c448062080cc4100029080060800f290023cc80060802b55003bd88046080108509f27c805c08032cb000b84809ca8ca04000408085a90007a4801ecebba8018c08004ff04b7208078089e9a7000030800e,
  0x8d878004008008a5003888801428b410001808008f51ff2a080300812ab700028080d60c866401e603dc9800360f9b04017c080b17f0003bc81720800859007a408012747aec005608002a55128f080280d04a000500800c89696100806408000bf106218818c08004070fefa081f85222700098040600001e0898507000064803a08003130d2b1080324b295c0052167da80036080a32b0001ec805008004cf00446c80360a0fa3d0000108042516d040018265ef4002408026ad0033ac806a080010700ff00801405c4b8001c085023300006080140800e5d075f8880400f907800080790b8050e03296400067f134000083768d0000608009c705fa3480060814017001bf880120e8eec00280c3684000c08001b700eb14808c08022a30c448c80160804c67000c4880380808d910109e8801e0801f75001774800c8587fc00b20813fbd0015608006,
  0x806fcd000cdc80900800ad99859b4802e0801d990036908006d1007c0008080930b0013ac800a08009ad637e60803e0800043080006b0e57150018088c69b00011c80280820c1b00024c80b6a1439801fc08006b9079440821c0800ac10055088054720c60000605b1f4004819b2340032621ce000120ec30c008408011c500f76c800408000610a005c800e304370000c25af08000c08009a3059e60805a0509fc0034638f04005406ecac012808010a5111a9c800a030798000e3ab9bc004208007b500d4c8805808001190308888002080057701267c87ec46a944002438ee5c00280800eb91ab82480240820c21000e34804205d318004e08008c3067e9c801e024c90002408216c100046880180800167089dd8805008010b1014db8800c08001cd3f48a08004101988005634045400400844bc001208008cb00517880c008016b501dfb8808a02a714003e,
  0x803191011ef481740804bb5004e44800c080016701298c800a08a7b0003603b67c003e09bf780004080128f0063c080900812815003360801ac5f344004208835df000028801c08002694277d08060080097704c710802630380c007622a178000e12038c001009c93c0084080bd5f00032480120821c950000f080120803d37001d34800e08062530044b0800a0a2bdc00660fb970049808003d127c9008002433bac04480805f470141b4800e0809cbb007630800a0447e40002038e880054080016184ce50809c0be798000408008e103d8908042084e26b00036c801a9c1508000a87ce7c006e4257e800045eb12000ba08015cd0599ac80260704200046085ac4000c080358100506480260800a1f0046908018093a40001c0805da9000e88806608002230155c4800608001c127e5b0801a0e8714000a02e4b80008204c080006,
  0x7c80a8000c109d40002a1e0dbc004408004a9021874800a804e7000c608000e5bddecc80bc1c64cc01d80808951001a04824e080036d00b18080300bf4e0004c08007c3150ca880240801877002940800208153d100054480d20a080800760b9244001e0b84700036097bfc00d80869d1f00003c801808001cf04161c8074080032b02795c803408005770216fc8024080385704d604802c096d1dd00002c8052080310300fab080385c18e0006c09f9cab00000880160800cf711709c824808004e1023ad48022070a88002a08008a5034e54803e08005fb95fff8801c05b2c0000291fea4001c359f1c000e0803ab704db28819807af1800421a86ac036c12c5a400580807db7002cac8006080051700786080480694b0000261f2440016080015b00eee0801808019c713fcb0805a20469c000c08016751000a4801e08000671011488134081c35b0004c082be,
  0x80004f0371a480400a9aac005a08003fb012a80804e0761f400841eb48401ee08003f1025a0080ae01c93c000c614a640042020e18003608051b9005d44800439e39400021da650001801e7600006080275f00ad0c803c080074b0076348214187d9400c02ba67c000e0800de502c96880cc5fcc80007e098b54003608e358004c025980000c0800a97082578837405738001b4081e45d00007880500802fb300f57880160800ab54a589c8002566d6800041437c0009007d2200006081167d000a5c80e008008db001b3480a60827eef00013880380aa225500000880105a2aa80200080031300891880240802a0102d4f080ba080010f08001d305b2a5014437caa400a00812cbf0027848188080010d0190b480e881d26c000808000a307970c804608007cf06a6f8800c08012b300c6608098080adff00095081e0080161501b6d080300803d7b000ad0801c,
  0x8554030000cc801e26e7d0000e20db74000a028860001e5672c4002a0865ed30000308024080037301cae8802008005e700b16880100800c6100409880b008233270000f8800a7962cc00427da87000960801b4f0ea54c802a08021b507c7d080120800053107cdc801208000a7dbfb88805a0800cb900423c807408113570020cc807808006ad0059fc81800801a05001eec80640814a4f00033c802a080c635006cc0804e0825415000abc803608011a500919880145071d0001608019db00f8c4803c08002510144848036020b80000c08020b106010880660802f8300194480140800d2b21017c81ea10a6a001be0bfaff9000004800a08001ebc29010802a080015b00e40c802a080008308000e502ee19007a0806c05012c7c809007e0c40022bc9f1002d20800d8500484c802e0e583000a2384fcc007e850ef0000cdaf958000208005992c83248012027290004628b234026a080a49b009210803e,
  0x86d2f10000ec80280800b157fea44802a0801d7b016020837808009f700939081c42af568005811ede80002080986f0001c4801c0800c0745f9cc8032032dc8000c2bc880000a0d821c00180801f0f09e01c800eb2fba0001004f500002a080016f86d42c800e08022e10198b080400de750021c0f0e28029608011c31844e4800a0309a80018744f48007408005174e45808030197020000a047ba400180801fb500341480080802ee7009ed48022080015b01f788801408003b301b520809a08016970061ec800cb48a84006e083ebab0001188108080dc6f00681880e24ab80c00d4219b2c000a0809b270023588062080637f005a8c8004027bac0026082695f000290801c495c780134037610020a080109d2e45648348ad8e64007206d748000a08096c1001b3c8060416bbc00200807e9b00290c80461a00280060080017b08001c900fdf9001e,
  0x818d150013448014084697f0000748006a76ae80022887a54001a1edf70003a08000711b744c800e41ba00003c08072f50025b8800cd8cfb0004015a8f000140215d8005a0808819000cec805a08008f9afbaa080101a5140001e3c74c4000e08001250800185078329002813b0480014ca0c90000a0808ab5004b548054bf0934001a083ac43000080809c417748001208019b1002654800a08006a3015b10800808000170e38008084083257b000158802a2f0aec00760806d7300b538817008058a300048883b4277ed001c25207e402ac0c62133000004804e08000e3d5ab38800408012af0010b0804e06035400620cb1b0007c08005b31806a88044080f077001ab0800a03d4f4002003bd5c001c080377f00b574800c01f41c001e08a0f000060678cc003c099e1c00120800e270061c8804808022850450d88054020d300026,
  0x8037df001700819e51a0940304080139f0016748152233de800300812e1b000668801208036310004cc801e08002090491188046738384002a09fdf800089d08f800240800d13003560800608059bd027754801c0806fb5001b9c80060c0510001e0a77cc003608064390003d88020082b67b0003988004080245f06e5e080266603bc0010a413e4009c080020b48c4bc82300866fc00940800bdd061f7480c608000c101a388800c080021d00e070825e080ab890018b48426082c08000e0b1914001808004e159dc34804008014210b66dc800c08008bf010e6c80060ae2b800200800a97001538801e08057d300214c80b408099bf0004b4800c08016ed00410c80282b7d3c001408030d701d914800408d717100006c802008906fb0000648012080009701c65880463cd134002a518e9800440801069002b1080660807159007bd4822008039bb02e494803c08696406f059955c0018,
  0xbb14f0000808002770962808004dd1888000e080c49d00295c800608001851b16f0807c080044512fa3880020915307000014804808050fb000944801e01e598007808000fb0800161054579000602b01c00ea0ee62800480806085001d68802803406800120cd92c001a0808e6300878080180800295080035902a071005a0c151c0034080114700170480420800b1500ab90803002415001b8080003d0857208018089fdaf0000b081cc083abd70003a8859460117000b4081e7510005288002081d5ff00022c800608290d7000628801e080855100704c803c080eb6100037c8010099658300000c8044080045d02a2e4801e079fa000a608028bd00147c807208005bf035a90805a08019a900581480200de61400224d3928003cac2300002c08096d100132880ba080035f00b63c803c7289bc002408001f70dd26480ea0a58e000549570c8003a0c56ac007208002090856208042081e4c1000f3c818e,
  0x805a7f02fe30804c9b1948000e081165900307c80120860e210001188054080134f0021b080127246fc00be0801091001c508008080096b005f00800a062e44002042521c00423d48d8007008356d70000788008073d180004080139121d290809602dd740002120a0000d0023160001e0861c1900027c841c0801181201ac480c6437d20020ea416fc02d252dd20001c33de18000613955400780679d40024387354001428927c000a08001d312022880264d983c001008323f900015c805abe44a8001808027ef000dc8800208000e3080010701c2dd002a7f504000600800095036080803c0801ff3012ba880180b8958001c1daf60004a397e7400060800071068b008040118f80014401d9580024ce84d005d0080102500513082a6aff1f400c06f36cc000808005650f60f4804815dd54000a,
  0x800dfd0051a4806612b398004208029c3003244800c0800d2b012034802a08cda6f000038801c3a9350000c08005514a455880c805826800100800209222a9880e0047c18009613c6dc038a080092f592678819e080574d00250481a4081285d000be48046080022d07bd0880020801fe1002284806a08001b1025bc080b403abd800120a58040042080ae9b001830816202daa4001e080036d07ff5080360800d69005e8c80120277e000860801d53001ef4802ec5e7e800480804ee900169880080800265005cf880220216b4003608004ff003738801a03a63c0036092d28002a08000fb3e033c801c026b2c000e1246a000520c7a1c003208005d500a23880f4080085100549080e603191c0016080227f01beb880fc0808b0d002dc08140c5c6c00010c58920018608208430005c4814a0800133080042d01578102400801ead16740081bc341bf8000e08000fb091634801e,
  0xade7f4003808038e300b6e480047ee9040012092010000608009d9079c2c806e0800eef0079e8802e0800035080010112d86d0030101e74021c0809b63000594802a08000b5070380808c05d488010c0800f290d4e50852808005a707980080380a3b8f700001080d20801b31110fa4800c0801f850920a48076080f4630029e88050080363707a0d88016080018508002c502e3ed009808007f700493c801e080abc5005630800c7a4a280012084bc13000034803a08007bb11b200800e0809aeb000cf480305c908c00060fb828000c080006708003050e3c6100b290e484004291dc880012080cd31000f84800601d4d8007a03f034004e035ca8001608001253039b480500805cbd00c1ac806c0af7b407c2080178d048250811e49fd7c005a02f760000c080035f2acd6880061d2b0c0006c9e2b000440801aff066998804608008cb00f1bc805c284a14000a080abc10001508014080260f0116c88042,
  0x80074500b98c805432d11c004608149d50000c08044636dd8002a080cf79000ca4800a088d5030000308008080214101da40801e02186c001608101870001088054081f83b000390802cc4b1780024347c3000280447c000380838d250006708088080001f080006b0c6841009608039a70195b48002080012500eb30801008d0300066080631d0005dc81040aeca4031805c29403ea0dad8800227f541400320805597007bd0804c02317800b4080079d00ea30806c2225e800305438280030615d38000c080f047004740801223036400060374d00054094938007802f89800206ea7a80016080c3bf00a4348014080476f0010e4802808011590010ec80f608012b300af68801e07545c00140c6379f000004802208005cb008280803814dd30002e50bd94001a080018d01f1808016067cbc0012080022308003c7009151001208008e1016be48060,
  0x800bcf00155c801802c50c002e08016f90019e0806c080c7cf001b4880200aae99f000008803a08008533e3a6c801aacd0200034080005308001fd380dd90086081fbd300055c822c08000ad01dfc4810e0800cfb002aa8835408786bb0001b08296083a3ff0000ac80040654fc0018d4a3e4006c0838c7b00074480c68a5928000e132f44003c93ef7400060bf6c800700800115080018d136de9002608a81450000a480540848ccb000094802a08073810082c08018080149905a6508010045f30002639214c0006080123100117880a2b57aac003a080637f00ed60801e0883e1b0000848054ad013c0002258ab80018080a4690041a88028080154110207880140842ff70003b0809a602dfc061801ac040116087397f000140828c0357d80026ade42c001201f348001008828a900004880120800a6f0029c480084c552c000c0804be500034c80100fdb6c0042376e18001a,
  0x14bbbc005a07c9c000541dc408031e01f6f401e60806997003410801093d71000180802e1905d5408020080d283000500807c08001cd00d7e88006080637d000474801808023ad0009fc80420be2a8017a030ec40020080c9bf00035c817402d3c4008408024af02375c80120800c6d048400802a08009f501c97c802208005170db07880020ad0d4003434a694002a0803085000a6880900808d5b0005e8807a0802bf300e2cc801ca2a01400540803103005a24803008000a303366c801208000e5016fb0804a3beb64001c08119cb00344480480801acf008ae4808ab16840017408030b9003d3880fc15d02002700800647003300806008742210000c0824808004bd08007bb004731002408017e1001d1880420803b2d0006a4801843ce7c006c0800cb300412c800a0df8d8009e080018d028e4c81620801e6d006cf880c408010c903bc40800c0a0878000803e0a8001208019cf02c7dc8024,
  0x81d2010002fc80180930c5100001c80840c805c018408127330003cc810a080280d00394080b40812f350003b8834c08003b9009cc0823692f35c014a29d5c00006080760f000a248004221a6c002021c85c001e0805147000370800402c658000605508c000c08425bf00039c808002a724000a080e753004fb0801e0800c6d008ebc80360808077001488804e0334ec00a80805ad3000c6c8030771edc005c08014e3000cbc800a02a5d00018080166d004e00803808003f108004e100d39100480800595004d00823a0e4e5c05ee083dd7b000550800402f5c8001216700400120802c69000d2080300804fa90030008038697b100088080009db119808050080006509b5a0801248755c00a6063030000608012790346d4808a08009a9072d508018227be000203bb36000101002c0001238265c0018019eb40008082424008e0800a930257408026,
  0x8590cf00016c80e41065f4009491cbfc015e0800a6300449880d0080d643006bb881f808125cb000e58806208003ad080044500bfcd0012080011503800080460eb0a4000e08095cf006938801e762d54007062c754004237705800020db70c008a63fce0001606e754006c444a44003c0801c81003a5c80187bea84005031e2ec001046d5d4000e1a832800ba08084cd005a6480c6080010715cbc8801604499401a6046420002a037b5c06be080562f000ff0806c0804633006f7880187cf5a80008084b0fb0002f880040800a85013d70804208001b7080021d00c775004a4e8a08000404cdd0002c0803c29001438802e6e3fc400367e4fb0000c102648002608047b1013804803008002c500dbec806c080654b0011d4802e549a6800140b9750004208155dd0018c480360471a00054042d1800a608001f7358e54802c,
  0x804d410013e0804a10829c000a0502c8001a026c9c000408026dd00b37c804a08004e10151d8805208009ef00176480240848dc0048080011b014fc48038184144000c0800fe9001f04801213b380007e080025106b2ac809c08092d70056a480400801b3b15e304808608005ab08006df0046c10006080c6b9000d9c8046304308000808033fd0043d8807e080100315d99c80be0800a1f006f6081741ec558009608a35400da7d5778021c01c4e0020e0802da900390c819a0938e9b000010800a5f75dc00bc0802b3f0c19dc800a6c789000260818d3100107c805e080064700aab8800e0800581035eac807808002e707a26c80363c51d0003c08002510910e88046080348100243c80020db9b80006bed69c0016080006b1773f08030c8127000120800fbb02283c80720802185000eb880441bc1000036087657d00019c821a0800757055b6080b40800e9b002a78804e1b9cfc011c,
  0x80045d00364880c808016db007a38814209feac049a08049df0110e0801e08006a34f753c807e2ab0f8002e081406f0003fc8032040448000c2ba0300042080d033003e24800c056dc4001616bfa8002408000c5030240802408113bd0013088026aa2d6c001608044ad001b00806c080010f0311888002080492b012284800a0801349002430802401d35800140800a7fb40fa080121775d402760802d1d006410847a01a5dc009c081977500053c80ac08017f5000b4c80bc08001c100b57c809408021d7018a44808409ba3c0008080035b06e93c802e0804be90004f880140822fe50001d0803608004630253c4805a0c4b7000160806403015d74803eb336c800be08242ab000ccc80200d8424001c04cbb400243a503c000c08182a500038480301197e400200805d4f007634802808e5c7b00003c8264080035900ff9c823c080067f01607c842016caec010c5a53640006,
  0x27e44016ebe0288002e05e404004a0800b6f1a77588214080017b00d890803608db43100002480245ab61c001434772c003a08003ad01386081d0986e40008a080004738839481ec12757c00c024f49400043560ac000e0848a910000d0800ab63304005a3c3f18004e080f605000294801e07aa3000120803509009cfc80fe0a5515100001080de0806f9d00037484909cc2c401640202cc000408006fb003144800c08044ab000cfc801e080928300bd9080360801b4702df0c807a1eb8100004080d0850033788080080b755001a388024080013d065d4080040eaac800020466dc002202a1b000b008040910399b0804c4299d8002a08030df0362c480800329ec003ab71e30022a08071fb000a1c804e0824715000140806cb8feb8001001a59800080800bb900ab08800a08003d1073764800cb4ba3c00140800d69001544805e,
  0x1c0e000186420f000120801dd7011544800208011fb3da2b8800a081b5f90001448006119898005408021c100534080e69f361c003c9a9744001c080069d041eec814c5586dc007e2edef00010080236b03eaf08072080060d017274802a0803ebf013e4880e008106af001f48803008086cf0004b8802e0800dc00d41276f4001601da48002618be4c00040800b8d001794804e080013d08007b50140e9001232454c010419d69c035a08013ed002998800408001a3af7cd08024090a98001e08003a900825c801a080047f007f188006080052f002b0c800408003d7a80d448012080015b3966c0807a082a901000aac80580ec1b400120cab4800c013c84805460cbf4c004208583190000d8800e0831a7500005c800c08016190203ec800a080380b01cc20805a08000f11ac5ec80080468f4003008016c3017df4800a0801d7b00142880861c892c004c0f3b4c0110,
  0x190fdc00340800a7b935ba4805c080850d003c5c8100328c8c03c0072114000c08002d743d2a4803c0aa4da700000c8006073a10001a15fbfc0078779f44005e080015108001e700b67100b6080006102a9f48148019fa4000e039f68008203eb740092085aa5b0000d0801e080c137000aac811e0fea18007808011a501417880ec3cd6100036089802f0000c4801846949c00c008024170015a4832848b5440024081630700114c805008008051da94c806008007790535ac808e0a152000060803ea10503c4803c0801ad708aef4800c04d364000c055a0400140215cc004602680800081ed868002a08135b300416c80607ef254001e08240e9000388801e0804357004424808e08001af08e08083660849b7700012c808c0820e0d0007e4840e107a800060080782b0089c0801808126710012d0802a08066950003d4805e739c80003c253d580054,
  0x9be98028203adf400180a3345b00000c80bc080275f06487480420801ce1000d58808e080078b18e6c4801eb0f5e0000201b46c003008000c5180de4801e0cbfc000ac08041150101b880146aa8c000060820aa90001fc807e080042d0052d881de0307a402465375d0004408003d7a371c880460f4c5c00303f0f0c00180800a630060b4800e08005fba91cf0800602476400300bce101000004801208003133c69a080c0080036d006fa0802a08174e50014a4801e080018d08001b7009c510006089d64000c085bf3900004480ac0801981005c7c800e0811da70001a8800ca924a000a282573c00600801843000a848096170b7000420393ec0018085d391000094830423ebb40026080035b0086c8800408089b9006120800c0811ddd0006a880242fa6c00068137a70007e08d70c0048086125300013482940805c6f0276f480124bb068008208179590003848014,
  0x254a18004e0593ac00020bf01800b40801855259270800402d828000e3d30e4005e0804561000bd0803008010870011d08012080e56700075c8024a7a174002408003a9011904805c08026dd02e00c808808526670000cc8290095cb8700001c80420804ecd002f308004033f78003617418c004808018d100641480140800209039f44807007e96c00ec0af00c01b407e3fc023647696801a8386fb8002408005110a46a08078080e2c10002d0804e0bfa2400680896df300002c80060601d800240801d35001430822c227748004409133000821732ec000e080144501307080280800acf01b66080065810f40084080af9f00210c803208001614c3c1880180805a2f0016d882880800779a057e881b00800cb30351088028080061f04b108805055c868002e0a7c4c000c080189b0482ac80420226e000d2084ad400420800c2f0059b88108,
  0x509b0001c08029870093d8806e049d5c0006080074f002330800602e57c001e08001b707dfc8807203ec54001e93b528002408007e10bf4a08072080284900bfbc810c080396b0124a4855a082163100007080103e9250002404dfe80008080c88f000278803008023e302735880300333c800180bc798001e2f845c00a00d371c00260800d8b001f4080dc03eaa8003e13ceec000608001a50f218080c4080143b004ab8806808369b30000b8801031fe180006080afcf004d948014080009708000bf67a945001808012cd305c24805a10c3f0000a0800115029334804208004eb0054d8802c08037a9012b0087d4083e4800042fbdd0001a080a079009914807c0801069002eec801e0800fa70241388002080586d00c32c800a091ef0003801dce00064080c06500052880480800a9729e36880bc08000d30d6150800408001190800191025729007251bde400486c4bfc001e,
  0x80015b027850800a0800fa301ebdc802c039f34000a028e90003209de94008208014710069d8801408036cd01ac6080422b6a0c030a235608012008008270237a880b6080319100388c811e08004c7015660823a080017f0456fc80a40801433001ce4801252abc0000a0801a4d000d5c806808033410027bc804022bf9c002c08187210000c480300802c1706483480780800d55012d5480040abcf3d00000c80421a7e5800841daea0009e080ce0b0003348078cbd7fc002a08000c701cc6080342a61c8001804a4a800420742a4000808059e30270a480640eb074002621796004d832163000180801f9d03030080360800097028224800608008f90737e8801a049084002a08f0000078081123f000e50801e08013ed0f1c7c800602108801c60801ce1000f2482fa0b28d8001e0808fab000eac80360b2da0002408042b501ca888054029f100020,
  0x80a41d000b28802c16fd90011a01f2d4000a02a73800809370e800100c5a1800260888c2b00001c802e0f2e20003690de8400d40860eed0001b4821ab59e1801380800059bd853880e0254a08008e1de41c00b4080001d080013d0b3f4d00d2080008302df00809868f8f00028080bf71004080814c137618000a0802cef007b6c80440801f850993dc805a035d280066080020907013c81bc082b963000124806a27d380002c0800935001c788010094b3db000018803008a93b10000188066c93564003608003c70118b080663075b4006e08009f74a3788836002dc68007624225c002a036528000e08001bb122f6c804608007bb14c0a0800c08000290ecdd880ae08000ef080045d010705001a08a9f8003a093e6400cebc931801da080aca90012ec820243c3b0017408006bb07c1b880140801d9f0051a0803039c2c0000a118e0c003e,
  0x4317dc000c08046e500bb548024540274002a08c52800b80800dcd06f9a8807e08004a303b5ec804408006fb07a41c8214082426900047480de0536a0002008024cb035c2080362d53bc0090082c7f5000b6c800c0cf1f400960cfc5002267bf744001e080077900aff880800bd908001e09ca2400a803f8cc0036081ba2500011080a808001b104bec080a0083a000020080071f15674080062e753400b201e7b001500801343018990806c080507102a3a8804e0800db7008a8481042b8af400180800c6100de4c805e029a48000e0bcec4003c0688b4001698bcf8003601efe400560bf6500006606ae400120800fef00bb40802e08006d31f98548414080720701d2bc825a080029309017881ea022d1c014008096e5000794804e06e008002208009ef05b7dc801404dd2c00280801afb0b510480067c88100024,
  0x82393b00034880020807b71000ff48046ce02c800420817a0b00042c803c081bd310000e4819a0b27e6f00000882fe085309900006c823a44e5480030a6f9980014080b91d004540803c0800089166fb881680803d79002c08801e2052ac003012e7ec005e080b9cb00a020800e08001df080063d00eec5000637fc1800960816165000254805808303a3000714802622a8d0014e059994001a0816411001b8080281747b0005a1e1c5c002c0278cc001c147ffc007808005bf00384c8062080891b00093880700825159000228800c080055703744080302225a000b40800f471f74d8838608011830364dc80dc08000ef010d9480a8344a9c010a02d0b0001e1ceee401d8080045d0249b481560800fbb0013f880140be750002808361310000c08032087f829000074804e080160f0251c0804001f5c00054023058004208032990014c4801e2b7c28000801d408004e,
  0x80018d01e2708018030060006208006ad00265c80a008008db821f7c8002081c5790002c880c002952800280824d7b00088880120800dc7049e0c8014091ed3f00002c801621f150009c8d2d18004e08012530b8eb482f41e213c054601a7a8000e08b597b00002c80160b47800084081302b00094880980ad1c8006a08003290047f480140e6a640028cabf84001e1a61c00002080097700808c800c9231ec001e23dd580058084d38001408001cd0c9f50804e080048b00fadc8016498828001a0801a4d00a3e4806608003ad07e568809408001a503e2e0802c01afa800120801d21010144809008008ad07a4ac853a0800f31002e1081ba08009a324a53c817c080425500426480282feefc0012080016f0209d080440813e9700264880229d7d54002408000178437bc802c08013f90047748024b841ec00040802ba508e62c80120864099000030804e080136d27ebec801e,
  0x100000d900750800801a540000c0800be9471e7880060a402c000a03f82800ec1b005003160814b4b00084c800e49934800340800d7901e000801213a5a4005cb0bf94011a080015b02b8b082ec02d43800aa51142c00a2080002b080021d058281000ada70cc0030084b91300003c801e0806c5f0011d080500802905000af0804608002f50fb874806e08003df00b7e880ac7fb15000fc98431800184f49b8000209e7dc0022035a00000808007cd0209f080120b24e4004608016ed1971c0802c080136d145388805e0e91fc003603b64000060801e6d0168fc813a298640000c0819033000a888276080254309c92c843822ab340162080187d27cf28802808031610083e8802a081c9330001a4806e190d98001e0800aa9014f3c80c06c2d14001c62f1240018089bca50000cc8054023cdc0006023a30007808032f90248408018,
  0x2fca800122dbc0c0034080002f0b5dac805a080b8d5004f988096a1db34000c080ca3700096c803c08012df01cefc80420b8d580054135a20004208561f1000294805c3b393c0048080045511a16c800a08003710c720080bc2b1a9800060ea4cc0022081fd4b0006d880660801c2d000cb480085b29ac0058098274002601d7a000100803a1504404080a40b2358001608004935f3cdc809608000350800125053ca1006e752fec00ee07b94800b608008e100cae481180356c4000e0803991005ef0804c080263b04d7d8808621ce14000a63796800a440915000045c4df8000603d49400240805d67010b9c802c0809a91002704807c18bc4c0002081ce59000e80801c5ae418034a5f24d4003a08000430a73408098080058103db70825e080036d08f0fc804e07fc7800640a9110002a0805aa3011bd4801808028db002c7c804e,
  0xc37bc0032080008b02b6888012169b2c000a0800049080010da3bff1003608736c001e082b871000498809208e6f0900003480160800aed03a098803c0803c170032a080140803dab00bb58803c08057610008c0800484d6f8001808000b5080032b02caa9000e08aa12300001c803c08003e5161c8481cc73bbf4000208047b1020338800608d8c3b00001480040806d3100024c80800853d610000f480ee080089b015798812e2a3a1c062808004550035dc800c92034c000e1062c8003a080195b0061ec8084092814002c0800acf56752c80220803d97060ab0803e04924c00100c7ac40014080d75700088480be08001e7009e70806e082191300026c803a0802b2700336080740801675002278801c080008308002930c4d41006208f6d7b00001480120800f0707aae8802208283e700006c80300800d3f00263480261eb45800427790e400124feec000460800c5f17360480200800ab5004c6c84926ccdf00378080010104dae0812c,
  0x80006706bc40805c01a2e8005208000e9049d3481460ccba8003c51152000060b967b10000048006091c58000a10665c001208305dd000090805a08011a501542c812e08003f100cf8080181096d000040802eb10184088018b0ce38001202a42c008c126a4c001e080e2190006e0805e0948dc500000c804408033eb0045048034081110b00033c80140805f5d000f2c808a080040700398880a6900144053408000170d52dc80020800ceb02c500802a113ad40010080c4b70005dc80023873f80016080671f003eac810820c604000601a34000060c204c012e02ae98002408005cf0033108004080b0cb000e588020b5fe58004e080184900d60c804803f404002e080021d08004a3020941011c026e28009408014330059a0801a05986400040a7844001410fd4401d202d6d806ae0d452c0002080026b55ade88018223448002e,
  0x1d6d400a208003d70a3480800a080024b0689ac802a27cd680008163438004663ca2c003e0800745016a00813e265214019003cec4001e08006d90e72e8804e08039cd01cd4c8054105c9c004208011ef00d920805008001d30ade40827c0818b1d00014880d8109618018aae7254011c02c08c0046080050b00a74080322e68ec0016085890005c08009a93fca18802e080241900bb2c805c05191400700800e7100546c803c0801a8716674c801e083a2e9000330808c91df38020a069bfc001231f00001020841a7f0000dc802808070ed0077c48018080086900e63480420807d45008958802a968cf400960637f8000c080326f0007e08044029a98016055159800540bd3f000c09a8990001254d794007a080c2930002a8803c3e0da0004808000fb080012503b69104267184d400040802e85008ba480060800823024e708018,
  0x8000a3cd7238800e0800db701b394803a116dd8007a08054f700266c8082080187100db30810808013af00396080b408002b309df988018084ca7d000198802408013ed0708c0801402e7a8003c0807c8b0002e081c6080151f02000485ca1ca100000e01b254004299c7a0006c5ab5e800069550f4002a0801e13026f48801e0827a9300008c800a0bf748003201fcfc001608001df4412e8807408020270081a080240664a8003c08009079253a08054080314300e3488066082064001608005fb19a100802a04878c00385b34fc003c08000433854b4802a035dd0002804026000200806f7d006fa0807608057e5000ef480060800125080013918877900500ad8480112080b345000a5c8008080009d080044f019ce50046080004308001c11d7e2900b408001eb09c720818808013671935b0811a4c3ef400d604aa9001b8081714f000340808e080bb610006cc802a04f8f000bc0f3cc8008a,
  0x80018501a29c814208005ab09a830800202c87c00a607a70000ba080180710a214802c08001d308002b3024cdd01bc080d2a700491c80240823ab30002fc82a40371640234b1b04c00b4b02824002a1254a800540813b6b002d60805a0802429080ab480422b9e1800720807ce500bfdc801a080cd57008110805208045bb0101ac805c0800407011cfc80060801a87003868804808039eb00fd188088029a78007209119eb000024803e083168d000068801e5b459400060808d5b000aa0804808011390034f0804c08070bb000468803247968c00222f24d002061ae21c0066110618059e82c9a400660828115000390802608000df0800293010cad001c08003cb05790c80362b8840000208d7a4f00002c80cc111284000c1c091c004805ccfc008a080013700e678801203f22c0016080cf7d0012488020094928000a5e40c4000212d840009a0808c53009b1c802a,
  0x8125150008a483fc0800cb35bcf3c80040800d2b004a6480600801edd0038c4801e0800239006cd88018028ff8003e0800185039bd4808412335c00c060c1e4001cbffde40042080017f08001af0358f9002a08013bb01935c802608015d7031408804602e794002408002d730af8c801208030a9067a10804e085829700012c80ae0804c99026748803008000d305e4588032082729300045480ba080181d04ea40818008034810007c0808a08025cd084e54800a6d0998005a120d2c00b60801afb02006880126cd7840526b935f80036082f90300041480120800cbb07096880264b052c002a01d3f8012ccb2000001c080862f003438802a20c394001e08002230dff988054080016f089970801e01e2340078080005302e68c801e0800f256ac7588008080edf70004b8804e07342400400800c2f0099cc802c080d6e1002cbc800a080169f01599080560d6e2c00820800e590013e080380803637001310804e,
  0x80178d001cc4800608123df003610800a08007bb4d9bbc802a08e6a5b00004880240873b01000120800606564c001a080069d0cefe0800a0805bd5007bfc8032093d28004008019c7108108803604d0f4000614a93000360801f7b07086c809608bed80068ae6338002e080a65d0021b481380f13740018083852500015c80e40801d631c214480120800b3f369a2080140917080052080d82f00015c801a08156010021e08016081e75700012c800e07d8b800245d8950046222d5cc00e44d353c005808010f1022e2480f20800cf7042ef0817a08107a1000d9c80101f9674000608033350384f0800c0801c0900bd1880260911a4004619abe0008606c46401fe12f2080120655868000a04fc8c003c100000d080006b6047c5003808004a30039a480645d7374003208f6853000010802e0237fc0006131a7800b408000d30a28a080800aa66000f6,
  0x6a97bc001c0800265bfe1348018080094d064eb4805a06ea18006e47beec0034082f8d3000054800663580800080f470800a63255fc001a28976800ae0800125cd5f74803a08001bb0589c8800602937c003e04cf40003a0a54bc00b033a45400640808b2100039c801208058000f8cd1ef0001c08005ab2c05c88066391c8c006e0800989159410858e0822ed70006bc813c10931400c208009495331c880280801675094c38803e080d6ed005c84807e080008b08000d306545100160858a8f00005480380805045005a0480180817dfb001ad480480cdec6900000480464f0338002c0b4fd00018085d60000a08020e7001c148042715c38000c080006105415080688d7360006a0809589006414802c50b87c005808016d300444c8026091e091000028801826b558002e0800f0d0f7c7480f208068390036c8831802b4c801fe0800313055f8483c0,
  0x8008692c5eec80b80800107080048b0114e50018080dc9d003dec801e0ad9e8003008002c529d3a8800806fbd80052080658d00ad34805a08015170576c0802a1b04ec001e02f1f000060805671001584802a08078e500fc308008080026512a640801801c3d000583000003d864e0c08a0a7de402ca08001cf00cbb882b410453000040825b470001f8800e12823c003a0800065080040f0382990036080144500323482ae080c3c700181080660801d87007124804e080296f0232a8801c135f30000e98e87c001e08003d7552b788006080011901550c807c0816f610017dc804408043070008848028080008b080041b030b4d003e08033ad0052608060080d549003c20802a3df6e40022208638000608005d12595cc80f0c6555c0188080009d01c8c4805282e9a8013e60b7b404b208090af0094b880ba8a48dc00d0da6514000c3b0a2400140800f31035e1c808202dc3000260801bf706c61c8048,
  0x8012cd011cb48006080968f00e788806a0502a4000608140990025088054072780023008004630071608078181150006008005a7012f70801608031610004bc804e7db9c8001e1b07ec0018b04abc003c0fa1c400c20a5ec001300f6a2003260800f0d003374811808199130004a4801e789438005015fad8002a0800d2d3e86f48036080127107a7c8801c0800ab55eda9080027d4d4c00820800ad90023588026080035f02a57480be0801da5029c408008087c075000050801c0809a1b005928807e0260c4001e4ca9400018080ceb70001b080180803901005ca08084080144d035b6881640800133035e30819e19848400463b8758001a1c4c2400702ad85401140800853083034803c08012c100171c81d0080052700699481b008d22c01320800b2913c810800c08009850d791880a60552fc001e08003550054f0802a08003b900f7448012080f485003708801a,
  0x80048108a888802c074170003c081156f004e08802408396eb0001f080640800f5300b808801a3481cc00c601f4f8006a02436c00f867c6fc03a808009f7007bec80100843aef00015c810e01b22800242204700030081239d001170803203641c0028080d69d0001448056080035b16dd50801808708b5000020805a0519bc002e97c950005408002f90053b88090080ee0f004ff880e4049d40004a0816a9f00019c80284a5944001e056fa00042080149f011544800c080169f005cc4805608001fd07a5288004b789d000840809ce3000d688032081276d002d9480184afa1c0232080003d08003590af9b100e40807a4b000588814a0bee8400020806ca9000410801e1cca8c0018080348b0063a4802211f4c0009008002c50800329025321041604fe8c000c41b48c012014b5340048c66934004808008a5105f4c803a08024df02230880080828380072,
  0x38b48003a0804ab100dd7c8030080a8370004d4805008005030be114803415c174039608000e5015600802a08011150044ac8032507f5800f02b2f2800660801f7b00462480120814ad30000c88004080003b05bf50802c6b9c6800a246119400940800883d144ec82540800e8f00a394801208009c70aaea080a2080083306ae94809c080358100062c803c0800305bb795c801e669770001e08006490162c4807c080013d4a8c44800601c110006208005fb06f1fc80223acc38001a85f43c0022094baab000030801a38b67c00a008018d9001494805a0a9b48004a056e0401b60800125072218800a083bc7b00003c83c00801087012c3c809804cbac003a02f2b00014220a3800a83221a800220801ad508ff4c80480801bc50012b4809c457be4012608030cb010740816206dd7c001408343790000d48006042e1800240b4c80001e5e108c005e,
  0x636fd800300803ebd000ca880442ca500004006eb80004e0806dcd002a6c810808008dd0ce97c800e08a36910000b8821c0807a27000880805e081758d000204818c25067400fc080952d003da4812001e75c005c5b9d5c0022080051100316880140803b230003d0805a080048101110480a8c4792c017407c694013c26325c013408025b1015b3c80641de3bc000eb894e000346df93800420802ab9002db480bc03bf4400060800abd004b708058047880008c0816e430016188034d8e70000740800a1f268ce8828e08048b9002fd4819003252c000e0804bd9003440801608000fb41cae480020803833010370805209c474005442a224006608000b508000e50dafe94086a88c7400760831e1700018082c608001a509c8bc80d00202ec002a081282d000600803c08057b50005e880600ed8b800b00257080006080112d040de4801c08004b10722dc800e,
  0x9b2b2500001080d00800599015e7080d201aae400b625664001b40802e2d0171d8802a0366fc00321c92e004f20bd5d93000004800a0805aa9000e58801a0801f3906a88c8042080016100ebf080a006b670001e13c20c005a0a4c400008080017b0a2f10802808101f9000420806e0b7f040040d0f5540006d4d3180096060114005a0801bd7002868802c0817ef9001dc08060aea300042008e4f5b000040801e080227f0a6aec801c92919c005a02aca8002a01eb4c005620c1c801ce180000d331994831e168640005a080045d028ce4801809d0c40064080977f00df448030034d0400060812805000138801e0268ec000608000b508005090428a10030029a000024b63e08001e44eb54002c0ae9c401780c3cb400740801b37019e7c8012080010f08004430296c9002808077cf0004088030020238003e0803991000bd4800a,
  0xab1d80454080000d753f90801406ce980124265a40001a080041b00c404801e08010790f1630800c080038bb707d88012080156b00152c80280806a69013f74802a08002e7007ef080380800049105d00800c0804ea1000cf8804603285c000c08001b110199480fc0802f090082ec801808016a900291c803c8de3c4002a0800101048990800e080ba5f005d14801008a66af00003c80cc08008db1a6e7480240e289c000e5ace7800a008004e1a0ce78802408001cf08004bd009331005405f29800fe0804289001dbc820a07bfe80084106d30020a02d31c0132080cd09006748821a0802c6901652480384d2d24003c0903cd900001c80100805917002db4801e06a4a0004e0800cbb4c038c802c6ef504008a0eca68002808005a77960f88002c7c5d400101b0dbc000248ca6000040297d800f607461c004a172fa80088080006512f4f8800c086bfd70000308020,
  0x80028715942c80020800b93001bd080340803f37002568810a080139f0097b4801808018eb070ab48042027fe0000c87e038002210bad4001408004cd410d14802e0800fd10918c080784357b0007a0c5a74002a0804c0f007bc88058081dee5000888806c0806997000f0080840801d7b0436088020080048b0862e8800413a310005a080417b050964800e091f861000020809401fba802240817d0000c2df1b8058c08002b30594c0801e5ce28400480803aa5000fcc806e02c5e8000a0800277012edc8030065784000e080099b002128808a08006a18f4284801c08051470161ac800e0318a00042080e2030002bc8018551e7c001c08468a1000204803e23e95800409d6a280006080017b00e544800e08006830031d08054080e1bb000778808212dcbc0044080026ba8df54800a080044f008688801406ffe00096232ef40096d97a88017e7ffd1c007a,
  0xe41c8008a0801dc50069b4805c17b88c000c08022670e792c801c0800101080065b01ce8500140800f4d31cdcc800c1b581c00a00a22b8d00000c803208004c10071188012080047fd214cc8006080007f08000972777a90004070b6000500803c6b002500809401b198000e0801c99001f84813e084d4730001c0839451a2d8019a1a18440136080218504bd088024080022d00d9b0805a01bad4008008ea45b00001c80ac02e23c002c0800a63006ca4800c08002e70207ec803ab53440000e28a33c004c2a33cc00206d930400d20a8db800667b5c440012185df800040805c4d00093080120800eef04ea44804e1cfa70004a032354003a0800c0702ec6880a203b5a4003001f7f4000c080d9f700015c806c080e1c10003b4821833623c009608002bd26313881360872040506080042700c380805808000e9018ff080380800067080020b14f3e100044bf0a80042,
  0x2bf98000da24311c000632bdc0000a051744000808198910000d4800a08006a101ae38804e0800595002db480120800cb91f62788066080079d0205bc80cc0e7204007406bbac02ac080069d0c31e4803a5d2250006e9736c400d80806b5900308c808408000fb0173a4826e080a1ab006b40800602136c005a082356f000d80800e1c3ce4000a080738100c27080200802f6f0006108010080f2f90002d0807a04c954005208007b50e53988044081afa70000b080d8a83e6001143a14c80076025c44000804fccc003a028908000e194aac00701db2fc00600ca5e4008a080259d018c7882780801a93047ab88016041a9c0038084fea90002fc802840cb9c00560801e4d0756d08006080413f001ff4807808199f90017d484ba08108c10003c0803002142000aa08011e742da6c803408009c7001a7c800c06b3c400420490380018,
  0x8090370114e0802208002dd0d29e48006080144d018c9080682ef240001808007f7002e10807864c8200082080064d1bdf2c803c08000a33fb0dc800e03f8f8001c080000b166e30801408b170d000028803c08003b302d730800408000d30c68e8801408018ad04348080040c8ec8003e080042701fdec80a80806ac900255482760aa540020e080079f0b5e54839623f568018608003cb04dff4802424b754005c0807f7901232c801c01c464002408011a70bc5bc800e080d77b0009508006c7a9bc00420724c0007203788c000a038bc8005a0803e0900d9a48008080150501a654804e080390106ba08801c08057ef0015f08038080006d4f6840800608008530064b4803609b5e800f0024ff801fe080dd17000ddc80725d645801c608763c00d80cc0cc003e353090000a080135d007044805c08dd340010051e9400ec0802329051f4c80a84a2e7401de,
  0x810c33000ec4804a27e870000612eb0c004e610d38004615a44c000c08000c7030e1c802602d008001e61a27c0034863094008009ccdc073e07304800c6097242700001481620802cdb008ac8802e08113ad0001a48030117d1400240804a890008dc803c080115f009e4c80544c94ac0002080033b925040804e195254002208001672f32208060083d2290004e080840803dc101d448800208167ad0021bc803a08024a10041a080aa080c0d9000adc8034083cdfd0002dc800c08003b902211c80140800449094c9c8004080336b000624802408035a100b8bc803c080009508001c10d343501202ea88c02f60466900046275b1400722df24001e602a77400020219b000e4065e78004e279c5c000608485b900008083b20885fa300003c80720c12480018080e72f001098800608019b1064f7480800803fad00afac800a080b08d002958803047a1080014,
  0x805135005128802e0b0214007e548040004214e614020a080a1ed00a2d8806208000a7021dcc85a00484cc00040c7554001202245800260807ef700ef74802a1930d8007678f83400ae147cf0006e861764002808033a3011154801a041f5000040559c800c608288490001ec803812bb340042080010d066718800a080710501c3ec80061000071869c28801208cd4ef00002480420804bbb003120801a160b34000c0b2a74001e0805a95002258801cb06b2000de0800595053cac846208095390002a0836e08010e700261480a20800db7001600803a080076d31e92480620d0318000c0834d090002908034080009508001c91959a900440800329054d40801008002a1080031d031621001e080017b0559d4c03202390000426f7a6c000a9db1c800780644280050c1f448000408000970a7550801408006d900fea8800c0800595379150803608009f7001ab48010,
  0x80586f00387c8012080006d036300803240e97403c408003fbb4cd748062b6d730003650887400942c415c002408000c5aefcfc807e08004d500e59880080802f45093b38803c0803ba700709080460802fcf0063848030080003508000491975450026d6551800220800dd50079ec80c001f65c01624c13100068081764b000160819c08dd68006e080b0fb00827c806c3fbf44001008004c700fcb4803804231c0040080309107c554805008b392d000044800c0800fef2c638480120820f830001588046082160700008480d808009c760939c836e79427002b203e7ac000608006f100a90080700800119080021d00cc61001e08002cf1b4f2c802a03e5b0002a033534001a3557c800ac08003350045f080e40801837028ed880f2165dac00de0800443022a6880240802849000a00803403319800262982a4005a03d478000a0800b8d00b964802c0813607000a548058022d4c0032,
  0x928758013208000b508001010c69e5001808003970f4854802608008830078e880240801387000cb0801808320e9000200806a1d3e5c0216080018d08003cb00cf01016808010870324f0801e0d257c002608000c10228588076080049d00345c8284080065305a5848006080969d00c718800408003370a75e080320802a250547ac80240803f0d030c74800cba08ec02020878e75000138801a08556d30001048040028eb4001a08004071328b08016080120d01457480080804541002e54801e05c28800940814783000150802a080011908002ab02c9ad00440843c4900019480100847bc300005483f20803661001970801c080821f009c48800c0805a7700b52080140815b6900177880fa080afa300197480600801cf313da6c80080802bfd0b20cc807008b2fd50000b481b20817b9900017082680802d430088e0803203ba74001e08000b304bc8080520800089032b14801e08021970baf6080bc080543700e4e880481fcfd8000c2c188000060275ec000a0b8920001e,
  0x8004930780f480040807a6500a9d4802a1af5e000022e2ea400dc1d517c00f603ef280146099e20300001c801009d8b400320800241006b08800444622000b40867a95000048804a03133400240802597002264808808027af01098c821e0803299003e5082c81896c0009c08100ab00043880020800eed00395c802a46c330001e6e4194005e2309b800a408003555d6bb0801025ec90000c0800329010428804a8eb7c4009c0800bf500d1ec801c4ef654010407dfec006602c1a0006408003f10206e883026e4a4c0102662bd00004080006b08000a7043639003c08080e100045080782193600066080332f000894801e080b5730022f880a4087a20d00007080460801169043494801e0231d8005008012cd006268805208019150341ac803e336868000c080434f0034f0801c13243800aa0824c4f0011b4801208005510163008282080063d02942c8052,
  0xc1135c000a03027000360800af315c8ac805c080a1110002d4804e080060d0b9170801c79cdb80044080977f00caf0813c0800509080058f0066790018080004f735dc8811c5bec10003037fff00072080299b093e8c80fa08001cd680b9882e40804ed101217080d802dc80003a28f5fc00fc5d4f44014c08432cb000134802e081ee4d00012080544fc84800025a2b540012080187706eab0800a0802e79019d64801208be3e7000078802c08004a300b6c0816c0803413004338804807a6e800680824709000da8805e0617f400861d2fc0001c083ee670001688122152ffc00e4080269b0024c4819e08005773b20c081b4106bd8000629d29400086cd18c002e0800d793dae2080140de7e800420247e400108a726c01da086c82f0000608036b9561400060801aab009198808c01b250002808012370015008128023b9001c20660bc0018,
  0xdc66e00006085c48f00009c80240804e950379d4801421ced400043258b4000e080094d002ec0802e0800b9b03ec1c8002080038f012b60803c080013d1ebf18809a54794400320803925000670801c0eac78009e02ce0c032e0801df500d50081943eb8e802f2080986b009ad4819a0801807188cc0804e0807bc70070e480400226bc00080802113000a0c80a8be21ac003a0800641026cd0800e08096a9000364801c0801b470053ac805a06b50800360800b29001df48038080028d2ece448048080003b168124800c0871af1000164802208003b900450080480809f370037508032080051b0100048030ab2d740004080146b042f0c80620805e69001d60814408062d7000868819e02d19c026208019ed00c0d8829009d4c2b000008800a080832d010584803008018c1025e6c803e080092501398880300c0f68001657a2fc00366714f00056083c440136081dc9b000c78801e08001b1b7cd14802c,
  0x1b55ac03e80800c7758a904801a17eaf80066cdff0c006008020470067c4802815aefc0072c6418800384dd4e8001e08009354e818c80963ceb40006a080056500c93c803008001e70ee2fc80562cd9a000a6080040f0149ac809e08021e90012288034080109d03015080240910c8002c080462500a1f0801258970c004e0817a0b000370800a08007e10025bc80b60c21d00010080106901ce9080743e652805b01e37c800180801ec102df48807208009d906e6348048080015d0f2f1c82060800b1b3f34a8806a0800f6b1c4d5480720627c0001a090cac001c4f5dd4001a080008b080017501d0210022080146f2addf480067803f0000608002bd00851480263a1e5800483b47580132080886700328c803c0872283000154800a027678000c,
]

theorem S0 : RSFrame.seg 52999737000000 52999737998450 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100051440510411154415414015510104555451415555514510514114515514415414551554554515554115555515554455455555115555514555455554515555555554555455555515555514555555554554515555514514514555555555515555555555514515555555455555555555555555555551555555555455515555555555555555555555555554555555555555555551555555515555555555514555555555555555555555555555554555555555555555554555555555555555555555555555555555555555555555555515555555555555554555555555551555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999736991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52999737000000 52999738000000 52999737998450 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100051440510411154415414015510104555451415555514510514114515514415414551554554515554115555515554455455555115555514555455554515555555554555455555515555514555555554554515555514514514555555555515555555555514515555555455555555555555555555551555555555455515555555555555555555555555554555555555555555551555555515555555555514555555555555555555555555555554555555555555555554555555555555555555555555555555555555555555555555515555555555555554555555555551555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999737 * 1000000 ≤ n → n < 52999738 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999737000000 52999736991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999737 <= b) (hhi : b < 52999738) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999737 52999738 RSData.cov b hb hlo hhi
