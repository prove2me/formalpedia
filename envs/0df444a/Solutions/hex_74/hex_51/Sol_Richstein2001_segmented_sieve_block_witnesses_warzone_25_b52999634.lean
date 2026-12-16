-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999634
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:03.460781+00:00
-- url     : https://prove2.me/submissions/183658b8-e31f-492f-a9d2-b9bcb89dc6fc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999634. Every even n in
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
  0x3d28d0000e0800c9510283c800c080079f00418c80529114180012082356100120c809e08001bb085d78800c037b400034d958880074b13d1000100804087000450801e726bc4005008c2b43000044802e29cef800260ce344005e080015100ad10803e080061700ebfc80720800c7300305080160800233080025904815d00020835077000080804e03947c006c054c340036c642e0001cd7af780080c15b780112085ca0500024c84eeb043680262653ea4006c025a7c00060e9940001403956800163cb4b4003201df380018021a88004e056a14003439225c00180800f5b003f24807a0800419012c50801c08005f35f113880061ca85c004202794800264d79940006080d4590018708010080008b0f57308050080015b02dcd080480801145011b40802408022030742d880240552b000fa028c5c15e2,
  0x8e299d00004480060801247061f00801e35eb2c003c0cfdac0016081c8df0005a0802c080067f00252880240802669003e80800408010c911a858800809ce1800840801a2d000da0802408003f12565e8805a0b523400182fc29c0004020e5c005a0800581023868817c0800061602f808010489c60000808004bd1bd3d0801e083c2e1000044800c08015650022e4808808003a1174d1480e608001751e4f6080d6080009701a40c815e080567100e87881fc02d0c001a00805afd00ae8080840b8c1800ee0a072e700000c800c082027500021c803e088e980052100fbc0042d591200018080025902a6f08038325b40002804155000540803f5f04951880720803c71004b0c8024048d2c002602fbd000b20e784c00081413a40042094948001e083d73500056c802e0fbf4000860864a7500002c827a0800f170078c0840808003b300ad708086080037702755c800a,
  0x4f54f8003edd45b40016080004f02eec080260809f53001f0480660800f0d0332c8805a0aa164001c1ec06c00cc425d54000608002cf4cf5188086080017b07fb74801e0813d2d0004f080580891937000060804208000351f87bc80a208000e33d3038812608007130181a4804a080082900c5188006647be403a80800b93003a0c838e0800e590a5000800e05ecac00640226740030080006d1e767480da093f58003c02071000400801a7d002a908014080763d00054880a8080130730fb7880340571b00018080328d001200801a01ce8c001208039910126e8801604e0b400060801499045c90804e1456d4000e08002f9080040f005219001e11ac14003008144ad0014b4800405ed0400cc08a0793000024802c080bf6b0039ac816608002650799c881085e45c802043f87c0037215a17c025e08001070be260800e080049306a2ec802805316c0012080002932f5508002,
  0x8036cd0292f880da0d5a8400ee09cb8800381c494800c408001b1025530814c08012fd0a51288012ab46cc009a130800001a5dc8fc007c2b8d8c00bc0808d9b013154822c080230b0009b480b6080039715c9588174043010001c080e375002c88802621e26400169aec00002c08084f7000358802e27872400c008011ef0084b4800c080048108006d3006a7500800801139000e148094080305505ab0480ccd7762400380e33140030080358100b7ec8024ccc01c001c0923dc003c08002f96266f4801e080009d0282f0801208ef44000e697b10004c08030cb094f98817408000670271b080c65f1aa400e00807b77006e5480400802af100066c803208002b398cc008294080034700585880b808041ab000c4882780c7bf802621464cc003808000e596b8c4800a0800a7f0e6cd0804802412000060802735073aac803e95fa88004008015410060d88018,
  0x1cd300046aa85e4003c0802cdb07514480060866b810001e08014022088003a08001fd365cc480023febc0001e0800727005c448052100008934a460801e0802f090006fc805a10ffb00074080024b00aec881ec0803659003070814e08001bb08002b30576cd00389b0cbc01d4080063d087de4801608049ab000690800c0801247009558800608071c9002994802a025d28002a04bd2c005c0251a4005804dcf400c60803b21064050805c08bc2800c408007610604b0805a407ea4001843c6ec01dc08000f101cf6c80a60800985009708808c22d810004e51d3dc01d20347d0000e28059400060804eaf019f48801e071c9c05e6abeca0000208003a9011684800c29aa0c0012940a20005e0800cb3641fac803c08048ef0009b480241c4814002a064d10001e42942c000c01c134001a0983487000028803a080015d080045d01766500ae,
  0x80f0010046588090080043f602a5880a808037d5001fb8800c0596c0001c097338001208030d7015d5c805401fcbc00260801345081650803a0804aef00174c801e080314b03e340800c08003a10093a8800c08000c5015b70803c0800745117798800c08014a10093008054082885f00073880560764ec03fa0808e910002e8800c08025bd100e6080741b05f80028080008973e3a8815608badfd00006c80780803cdd001fbc801402989400520801297132600822a08021fb074cbc811e116670000e126b9c004208025d9001150803a314ff40002027f08007c0800f07027360800ed13be4001208001852a9fe080462f4504002cc843d4002e0811be10009608002078094001c08074b7001cd48032080025f4798c080a21acf2c05500802a4f001794801a029bd800105b3db8003c0825877000090810a044c14022801fe4c0066591020002e0805297008fac804a,
  0x8b632f00001880660af9140026125960000a1a259c0062080224f000a788016c6c9e400420805a5b00f948802408002bd0059d08018080004f08003e50b8e61005609a8f4003a080026b2b7100801e0316a400261c6ad800b204913402369bd78801721008cc00780800e6b3d0e9c8062029e70028608284e10008c4817608082f90005d880ac080224b0777c0804e08571c00020802fb3000d6080a8283e1000244c3b88001608000e90174e480180472ec003808006ad00445c805a01b78800222e5a14002419710c0026095f3f500001080d2a180fc000a0800373288ac8805a0805ba30030b4801a6f2810002408309c5000848801e0828487000064801208050770352e880160dd34c05ea080091d004d98823409b68000401dfa0000660843b0d000054803608011e702413880600317e800080811b6f000da8804808016451c44288090,
  0xb629c000c08d23c007803cde400060801d2107dd1080100dd2b0001408003d78d71188096083f20300007c8006545c90001e230dac00220800125012a50815808006550dd0c080281728f000f2080006d080060704a95d026208003cb106008831808003f5021108804808171950008b8805008009251393d8800a08234370003cc803808030df091b2c8040067d94006c1376f400020860917000068801c01b570007abbb524007e02f4e00058080004708001750383710054035a78000608af3f3000024802c08037f7002c54801e080044500987880608d14d8000c080064d010270803c598be8003c06626000cc347c98023408307f100086081920800dbd1b952c810808054eb004ae4800a080ee0f0016c88012364704008c6f925c00480808c8900ebcc8288026f6c01920800bf52545788010026c28004808374e3000318801e0800d4f008bd480560800745007ac08004,
  0xcc39c001e0933e41000018801408003b31ef88080040802fcf0026b88026080185520aa6c826e46437000320803b9b020444800a13eb28001a08013372a60c480725de2c0004c08000590a4478803e1a3984004e0d76f005d4046a280032120b74005429f60c005e779b20002408018c70031c880084aec58001c08005c90040b0800c4c63f800144a3810001c09670800d2043314000e04f4680036093bec000408004250404f4801e08001850864a8c00808000c14479888004099150000e0801d1b037504804608000d30800125015139000e04b50c08bc084ec590002f4800c029ff4003208008c3041ed8807608118c700033c80208bd7ec001608005bf018300800606e6dc00421e5d30003008030950017d0801e08011c5036ce4803c0808be10010ec80f608002e30a3bf0801a22cce400240800e5900161c80640800049055e248014,
  0x8050350009e0801208796ed00002c83400fffe40182081ddbb001568809a06eb140236094586d00002880ac1d3880009e0809ebd0076348094574d34008608009f50053b0802e01cf8c003c51b484007a0806d5d000d48802a41d1ac00100518ac001e380328000c08001610151808002080340103b48c8006140b3000220536dc001e08019450bb2308024072cd8004a14c90c00280802011000edc801e0800a99002dd8801a3392140034084ecd300003c805c080972500955c802408182c90009bc841a080f2570012288370ce6778003e11c4d400220800de7002b0880140806c2b000530801e080f751001c04803a08009550080408012112ca400bc0803833030fec804609119a10000188024cec310001408095bd000d18808a15032c0148080031305337c807a080063d02aa90806602ed6c0058081964300009c805a2c3520005608005c900749c8028,
  0xb141f500000880960903cff00001c801077b44c007a739868002825c5a800087522b8006408259bb000e10802a3cf90c00080800053080044307df3d002a0d84d8001e081784b000a3481e60810993000b50834c080016fb70b28801a03e6ec004c080357b006bac81d60800509006200801c12dd58022e0800fb53c477c801e08024c50055508014d7bb0800840800cf106d00080a207d284000608006411eccb080a810f520004c06a818002c080e84b006cb08034080151f0f8e08802cb0b0f0001c5ef5a8000608005ad00296480f01496c400e046010c01600800a7f0100ec82f408001cd355a3480e01bea74003c08029e900a36c80061f0220001608012b9000d8c806c02952c015e0800059080017b10e6e1000a2d2724001808013ed000cfc800e080180701f3c080180813b2500079080461000b8d001b8480480823a4300015c8006230a7800081a5958009c,
  0x3a36400161160d000620833f650002cc802a3efac80022080b5ff007fec80860802c93000e1880eeb064540062064b580052080062b1a0d9c803004500c00380802e2501960c80400800b290018b48048080622701c50c80a2080006d0f8e2080120802c3902c1b481160800737006370800a207f540002aafac8006603ee6c039a9c4518026a31e12c00426ce82001b20dee9c006008003ad080041b00685500240800c91003e14806a5f3520003e080699700466c8012041780003a0886b330000cc80b623bea0007c0869acf000198807e57984c0012081bec9000f188014096ea6f0000208066c19db40022080474d000c908060202bf005a80800a853b84c0803608d94c004601cf38004208021e5000d7480028daf400058c43b90002a0800ce500f56480180800f4d1666bc80183c2f7c00248c433c00140381d4005a,
  0x8047e100cb70801e08001850bd18c803c08021850664a4818608004cd223e90807a08000df043ce4805809171c000850bb4c022605eb3001d0808510008808008cb0b52008014bfec8800361de3ac000a05e3680014028d50002497d2d80082036ad4003611bf0801a008068630163d880a2823304005e0800d3f001a5880240805083000a50801e08002770301ec806e1951b800f0033e780076856f140050041e0c006604682000a0080089f020b208138081133300093081be081dcb10019fc809c08aa1f700001c81cc080782b00d5b4801e0963d800420801445001c5c80200897dc000a08014e7192c90806c080af2b00043880200809ef50016b8803026a3b8000a0822c610000b4804808024df0090b481fa980c800262080f7730026f48020080016700b504803a7989d8000e06c4c40094080341b00146480024688c000d2,
  0x37c000058035430003608004e1048b1c8042080467f012de0802c080b8b70007788072081280500136c802861d664017408007bb00fb7c800e080ecbf000110804c954d68004a7496b4004008001f304c3a480f204394000ca01a364004e080109d007350800e02b81c006a0800509010fe080d47d14d805b00801b37002808804208003a124801c8008ceb2d4004e0800c3101b9b88012080a31f000a0480180ef9240012021d90002a080f56300286c800a080552b0004c8803e080d4e300020c80060aca8000ee03ccfc006806d3dc011408012c1002e4c808408018430a328c800a0810799003b108090b8cad0003008004250062d0806c08024430604c88032080111502a47c802208010f30e1ed08030154c50001e0802777021dbc80260800727004c1880be0800137080028300e6dd0032080244d04a5d881f6080664101dd24813e080020901a9a08032082e43300008c801208f4680034,
  0xb91e40012a6933800320245e4000ab2ecf000384b5a4000340801e2f032b68801e2c85e4003e378860003a129b3400c0177eac015c029bbc01ce02caa8003008008db01aec8800e10c06c000408002b300561c806809f71c03a82ff264023402b4cc006c5380cc00480800d87157c9c80160800f31001c6880a808004a306421880140ff5c00024081427f000d7880160374c400183bcc04001e08012b903b520800e06b3a4007051de8400fe08008bd087c2880420800f9502eff4801e08004555e9fe8809a08014cb13e5c4805408225d70002c48042080c6650008b8808608335b70001648154080076dcddc948326ac4a280010118fc8000e080017501b5b48076080836f002460809c08f988002ad8c2dc0044ad66cc01a40ba6a7700000480d6080b6b100baa880240964500050bb3c900018,
  0x80b48b00039c801a0802a8b00158080460801e711625dc801e080006d2cc178801408009f7005f30804e088423500001c80580800377100554800c1000ec001e036810000c0803b5f000ee8801a0abe3c005a2e5ef0000408000f10800209010cc9009c080024b00b8b0803001d7f000141f4008022208093b50012a482a4080150b206f34839c080095900621c801a0244f000d00801f000661d480400029d00c0004808018d10011508024080119b004df880640801c4f04aa60800c1194a8003808049730082a88022080014b58c0bc801e08014a1365028805c9532a000600b0c20002805997000c009554c7000030804e505f14001408001510219448012080013d0800337024e3900420f3a4c00541452f400b41af54c0510080101f375cd480f67e984800c069b85801380801ad7001b28801c08024d707ef60800864a2300004b827680014080010d022960800a,
  0x6135f8004e0a8e4400c008006d900a1fc80128412c80016080cfd10019a4803e08035b700089080b208000e31c59cc80a8044cdc013a0adabbb00000882ce163644031ea02b700054656fe800320800eb900198480241bb08400cc0801e89001a8480ae08080e7000c38800c0800fb51008b0807808003e5005d20801c079308005039f75800340804c6700cc60801801af700062080cd9f0089a48058794c94002007732c0010dcda6c003c08002e701b90c8038b3407c004c0800c2f1a4fb4802a084a5210003a880300800529003d68806c0bee3000020802773024d24808a3ecde800ae056704044a01f79802d008006fb0715e881f811fcc8001c080040901e48080060903fdf0000248066025f080002291afc0048081d86d000094803a080a2a900cde08050083de61000100806408003a100e1d88008080018508f5e8801608043a902049c8024,
  0x5982b801cc08010e70022e0802c0811d110008f88006081e60b0000bc800c08000b54f0f9c8016080c7190021188020ba9cc8003c08000a701ed00806a17b7f4014c080051b039e0c82ce04936800d401c8d000d26ee244002807851c00060801f990030f0802a08055a90003fc8026226d9000100901cbd000030806808bcff3000040802238f6ac0020080c34900025c80543bd67403b208039ef0052b0803008561f1000030801208005bf005e748012080269b05d3a8806e162c8c00824eb3e8002c08069d300ffd0801e080d9ff000dc4804e45abc8001284606400420802d6500a4f08306063d7c0016d236d8002a08003fd004d4c8006046b78002c9bbd2000529ce45400500dfdec00a60438f0008a9ca95c000608065530056d0804208040a3008cdc808c0801b410053d4804608005810039a88032149fec0052a524000014,
  0xbd58800300801a7b08c0b88018320418000602390400382095fc0022080137b007908800211e0cc0046080023b09724882f619126c0186ae93800004088f98001408022850198d080120803daf00f35c8096080008908001150d160100a00297c0000c3e3e68003c080ce7b002010801e03e4fc002a03a2600024626628002008077c500201880340943b0003601b63c00202030b4002808020270559ec800238a8300028034aa00048087f3000ce080769f00cf948118080153705f94c800c081095d0003b4803c094d340066080e4710002b8801a3ae9a403460bffe80038080beb10013e88006080d981000c1c805210c1b8006004dda8002001de48005e0914f400960803085005a60801e4b9bc400c601bca801381ed3c800080422f8002a28646c003c08001af1dae7480ea,
  0x8300a1000710803c08001a300e6188010080d1ff001f9880362a528c00240b4ffc005408000c10cfe9480ce0800257368480810803bb300148080019905b8608002080265903970c80160800d1f00df50801408000b3aa2018807e024dc4002a080c1bd000b78804cb18ca000ec0802ee700071880c40a62c0002a0812e4100315c80260802e2d01072080120800c9d09e914804601b2d000a4081d35100009882920b88e40140080020b009ca480400807c49000f0c80ea08007730cf7508006176cc400140f1d6c001c04fa7c00d4080046904819480e469a43c013e0801ab1001298805a02fe0400a20800593096e208042396b0c0022080a4ff001c08805008073ab003a58804c0800b890ad5e0801e0800dc906c72c80060828a8d000198803c1cfaa0010e2901fc026014ee1c02d69366c8001005a6a8001208003c704bbdc807420f284005408005150d1be48076,
  0x800a8b0bcf7080023f18d40066080d20d0002c0804001a64000382f921000062f22a4012408001fd03765c80e40800427526b9c815c080303b0087fc80148537b4002a917300001640a70c01220816ef50011f081de0802b13001644800c0e4ce4008c08c24c01c00800d2d058b248144083167900015c806c080312d001ac480920367a001300800065080006716fd41000207c9540042080009701a9c8802808009890132188050c2abc80030080014b08002d702ee6900100835f8001a70781c005208129b50002708020083d3bd000070813608025d900336c805003b2ac007208023a7001340802a08c8a5b00008c803001b9ac002e080007f1121d0804208082cf0067d480360489c0046a080020908002e301521500b408054c5005f54809caacd6400040805071000b94801a370cd0000a0800ddb0058d4802a08001cd08bed8800803a228005ac101ec001e030548000c,
  0x61ed8c003204ceb0003a0800065080010d0db9fd00360812b35001110806c0801a87156e8881340800029080002f1ff9f100e402ea9800049f6240001a080357d002d5c800c4b85ac007231b890004208001011a8c7c80220b320800240800035b8560080203c01c000480809a0f00b8708022dc335c00e02e16a402267bb160002008d560005a44d52401c008001d3017f4c81ec153e6401200800463016bcc800c0461ac001e0800e27603c00808c0800065080032b05b20900d808000c708001370b8499000c08071c30002208006080114711039c805e0844f5d000108803c0801d23002460800c4513f8006242c22c001c080655f00120c804407eab40066095443b000028818a080082702a65480300b53140012913f2000bcb1b3a802281b27b803000f50d801c80801d35009928808808006d92669e8801213188c00060800709062718800601a4b40096,
  0x57048001e0806845000f24808c0805da300028c807823cc6c00060700880028215ce800360831cc0066080036d0f01e0809608000c715f5f4800c05202c006e08022e100ce00807e36836c002e67f99800242f0760004a83038404320818a5d00009882b20800fef0089ec800a1c5150006608002dd1ed1c480020b3ae00058081474f000e10808a09db54007e0c52e00006080178d05bcd4802608001af0999b8800a08bf6e700009c801e0482b800b6080076100795480160803551005ca080121c3eb4006e08001b11c1420800c2746e802500800239037038806204bf74000a07d070000c74566800c80f8b48002e086984700012c807a07ff48003c080052902812080e2080917b00027c84f808007cd03ee2c8050d9ee8c003c08006070365748034210d5c002608046cf0163a08078090eb51000050800c4796980082,
  0x80024b047a54801408063670039bc805e080049d00493880120a73c40014080562f00d144800a0bff5800120860413000294804808011150bfa24804202e8300092080085d006974803c0836cad0002d4806408020b1059b5c83740801619000e54854c06502400241993e400120801b41000ce08066080011908003d103c76d007601c9c800240800a930022208012080029503686480480800acf40869c8030080370300048c800208008410129b88072082b7210008e4807e572008009c09b5f0000a3cbc3400020826fd1000aa880120800b9b002abc801684df68008a080a351002544801e0801e01024b58802a7b2694002a08017e10035d0807e080002b056d9c80120800647002550800c04639800e410a910003cdda0d800480801ac90bd0d8815e725d940228080ecc300043484260800ae741fb30801c991968002a0800b2d00450c80e0080039700f52c803636f0f800ac08003d72251208054,
  0x11f21000e808000df092580801e0801bc500711c804808037750011ac80a80e708403c839b584000a3780c0006c0806dcf000798800e080156b02fd0480780bf18c000604ecd000780bcc20000c08f9953000028800a0852cf30001a4800e095258002855bdc8004a080cde500023c8052080335f015bd0803c080214f0027d88030080249b0006d8823023c158043e0801253022dd48028080758b000264801e3eaed000680803121056c008066021764000408004a3022bcc803608896470000c0801a080cb710096d4804601ce00003008103910004e08026cfb624002802ea7c00c6080254f0139f8800c0804b0b000d2081da27327c009208072cd00093880761140b400202bfa8400360805a3b02a3708108b84f600070080018d08002e7032a01005008000ef01b3a0804e0363740034b235cc0012bf2fc8002a0800be1540984801213a940002a,
  0x80521f00039c804a080624100df30804c15a6680018080003504b7688026083a2530003ac801c0800125011fac800c080018d02466c801e08033f100087080660e9934003208066d10023e0803c6d8208004808015c1188b58805e08000ad080014b01cb6d00d419e4fc003408000fb08001df037b850026080003b08000476d4981010201f7a4003c20fc4400220803fdd007ec0803208016e10292cc801608002656f0b7082d8c5d880022c01f8780320a18a1800e8871ab800440801945057bb0800c080009d055b688012053ef4002a55c30000120805c77001f6c800443985400482516dc007408e31f100006480160868e850001508096078f2400020810bb300340080a601f5cc00a408014b1000cdc80460800449166fe08014a71bc800ee0800cbb6e1dbc8012080059f0098588050088b58001e080144d00931c8018b0a124003c080020b14e79c8028080e1f7000a5c806e0f0538045c,
  0x86a0750001f081b401e108009e080040900f91c80f608004190069808082bea55c014608401a70000b08004041a48001808006850279a8804e0801357051edc803e08092d5007de080be080fd3100063c80c6cdce18006e41b324014408004cd02974482e004313400a20800fd9001530801408012410049d8804876a4b80024080018501a7708052046b9c004e08000c108000e90179d10014086a07900002880221df724003c08021fb00101480ec01e2bc02462927f8004e10ef1400ee080496904773080c80800e950603e08022082fce10007ec80c01b093c01803e93ac002a21be98002010e3b8004edc2e2c001e03a7f00076080e1e50023348014093f61f00002c81b4c8b0bc00360805c390004f880b006d6d80010080005323a168802072c218003008000ef03a5988046080033731fa4c806608060790043b0803e10836406e408009551a81ec8064,
  0x7eaf4002204cf08001a02858c001604ced800301407a80036040404007208dbed5000018806609cf54008656c680007c08262430005b8800208010a50b5874803608003b300c17880d202a97400640800c2f52cc8c818e7670b00552065ad400b8080adf500504c801e15e1c000182db7f0001208000c50184d4801e17f2500062080028d00bda4805e080094f0023108006300a8c00360809cd900b628802a0f10140024082e8af00038480120c5fb8000c0401a000320803e650003ac80580806d31000d8c8018080003b2b728c81a02f653c00180813381001d0c80600803127000e3c816c080300d000aa4802001a2cc00222487f0004aab21dc002e356ee0000608214d30002dc804412fe8c00240804f6300933481120808357000ae080500c9280010c08001073688c8800203c5fc00ba0848f410003b080f0,
  0x96660700001c800a080c547004ae880320812c130026b480e808001c933c3cc801e08002f9870e88801e1dc70c0012064b78008408002f5135f60800c080018d01555880122a71dc00c20812dd500272080be080070906c6b480ce0801b2f156a588354379460006408029870413288008098b581000028800a0805ced003a5c80ae0804eaf003948808c0d86400208befe900248b0be20000a082b64f0001ec800ed5f01000242e24b8001e43d4640016080c1e10021c080140800c6161037880a805ccc8002e0803761002c04801225a3e8003002d618001208001610382ec803c080315d000d148068cafa24003c08fc59f00003483160843f39000558805a0800905006a74815e08019c700f33883e808a91801820c41799000004802408074e70003dc802428000056754348028081a17d000474804e0800829005da8803c0800d0f04c620803629cfc4000204ff9000243f8c98001e,
  0x82ce6300006480ca080006b0f5f40807e0806ebd0028a4802401cecc036c428fc400140801c33004b8c80c004355c00120e553800300800a21055e58805e038184001e080085f256800817a0800277080063d009895011608013872e47e080ca459354024c080f50b0001ec801abd6880000a093e64005608071950008c08004c15498002608103db004c3c801e080027701a150802e087749b00015c80600875c4001a0b8f60003608241cf0002148006037c58001c2738d000740800b571738b880540800b7b0021e080e208694a300018c8314081d3650011248258348de4003a080dac900807080780659a0005008003f1007300805e2fa5dc000808bc6c004276943000241a7988002e080130d0039e4820c08002ab16caa480060802d1f0034a8800a0801b050196a4801e9a2798007a05672c002e17977800900814a01002388806c0e7bd00062,
  0x4cf5fc000e166f580040080013d00bd788048080009d421c08805a01ca1c04141d79e400c00350ac00b60801237001de08096039f7c0066148d08000636de2c006c0c13f170000048004080271901518c800c0800dc7072d2c8014084b9c0420094100700001480640817fcb0001a4801208001e700d8f080380800a85226ba0801c0809c7f000a38802667d4dc00f407329c00da24f100009c0800e4b0032d88034080035fb569e08090080003b0800119940a410044084498300003881b6029e3c003abdeda800140803fbf03bf508040b563b0005a080b8d500905480067fcb90001e0216b40006080150b00c1c8801e08027ef000e1c82c0033e74001008000a70682bc80240800053050154c0300495e4009008052c300ceac80260807d8f001c4880d00804115005d1880fe080fbb70023e480c008017c0004a6b234000c08885f700003c800267fe680012,
  0x490140001a08140330002d4804e0800ed556e1508010080a4630001b0802c0807b77013ac8807e4a456c012608024fb00881080460800223820944805a05bc5000f80800d8584800082460803cb50006d48048080057700cb1480be08003d7053c888060022c68000c08002f5037bf08002089ca670000d4800a02f9e80036080204d09f99c801e0800b5daf8ff080500816c63000590801037deb0005472f798000656fbd40038080025901250c802808006110085d48086025250006408204eb0006d881d699373c03e208002ab1c3c088054571bf0006e1a56b4011419caa4016808001cf00de1481186ec7cc001e08016d30fc0908024080221b004e78803009b93ad000018804808000e90c2f28801a081e9770002e4806621e518000c248020000a080160900a92c805a43f6680086080521b0020a4801606c660005c0802875000928805a07b844000a0803f7d0012608066,
  0x814aad0000c0806c6ada78003e0806c770015bc80ba12d928036005dd7800c4082cac50002d080660800d5500225c8066080ce51005748802c0f95c0003c08466010000e883c0080298f05dc688022103dc4000808178ed0002bc800c08004272867e4801c08003b9901c44807808023b10014dc8096d90a58004e0392f4002410956c00140614d4003008082490012bc813e420fe000220800e8f0a7acc803006621c003008503db0000b482fc0801afb00f69481d2080004708004fd079681005438e2d8001e77a6540026080118d2e319080169a8eac00cc04b534002c080017504332480160800f5b0623588056080139d0025e4808a497108015608021950018c482e605e110004408008f9039e68804669fb0400200582a4000a08010af001308803e0801a2d000a54802e080003d422f7080120804d6500b1848036080061f02700080980a1a11d000010819608004e10067d481f2,
  0x80ced7001488800e080efe100070480a00804135002de48054080017b159ef4819a08003df00b69080e84d32e0000e70240400180900bc0148080d6a50005648002c796c0010208fd2c004608003139e6b50806e5f8ebc005e0800d7903292880380804613021f988028080032b00b0b88348080f7cf000168816a24797c000a080188f0074a0800821025000360800313125ef4803a0802e2d00093080ba033f0c007809a494006008017230072b481500804253001a7c80082686c4000c08000fb080011b052db5002808000651b44dc808c022d44001c08116b30000fc80fe1ca6480204033e60007006270000c808025cd0159508084334d3801de07b714019a01bb9800400cde180012080064d00d4f4802a0f7680002608000c723833c8016299b38009c08020e7000ff0804a08022f7014edc80180824d61000fbc804602a7800038080094f9974908028,
  0x54fe5c001c08019790340a4802c2762cc000a08003f51edaa08014080028300cdb8803008000e50171388004d73850015208044170004948268087e2ef000024828e01ed80002a080017b0a1f348030082e2f10002c4800864e574001209d94bf000008800c616e80000a080031d59211c807808002d7d4d654805a080074b15e4d880020856b27000214807e0800293080097100600901d80820b9f00043880140803a1f0101308028080001d080010f9b1721002ca8bb48000a12167400fe08003b308006d3007119003608008f504b784802a08029a7003478804e080006508000b302fbdd008808001af0091a481da08000c1015498803e0295ac00ba0800bc30033b8800a0800745002454801418608c01440538ac01fc2ea514024e43393000340977647000018805008bbf8001208005cb1882ac801c0814ac1000294801e0800827004650803e0803acd000ac4808408b58f500004480040800805522d5c802a05cc1000500b30b00004,
  0x8013491fcc3880426aa0c4000e080d8f50036f880a00800d210021a880200809b59005d8880d205ab3c013c08098a7009c54821608003e5033420865008005270055008016099efd7000024800808032b3001004800c3a6b9400100806449007e248020bd1d840004085353f0000fc8006080058f4e0f48800c08001cf0face0805608005a7099e8c80280801efd00ffcc8002886120007869e150001240eddc005e0800125115590801e42006c00500cb1ac001e08285a70003b8800a0801e89009b4c8006361ae8004812ed7802580a3bd8006c080065b00d8008006085a94000e0804819001c288006023b24004208004070049e88016080013d08006ad01823500480244440036274320000e08a807900001c80100802c6900e87482ea0805dd30008f080060ca454003a080010702721080381c2ca000c68d751c0066d78c48002879c84800087704580012,
  0x80099b07887081ac0835ea90008788142b1086400de01c398005c02dc40008a218c54000a08016bd001098801a301f1c000a03dc50001ecf627c006002e14c00924ba73001c008006fb22467080420804fd900252c801a08008e1006388800c0f202000122397f40012083ea800360803b210054f4810c0801f6700272480a20800bcf9a3bf0816a09ebdc0510650be4004008062d500024c8042080aa3500016880320801529002ddc802208008dd00ec10803c08006071d52d8800ec8eb0400347694f4001e08000b30250f8802a34c584008019a1f40052b1ea00002016d2c000360800a8b009f5c800a080d77b0027c0804208012b9039e1c8006023370000e451634002208012fd00db908078a01fa0004a031dcc009c0800a49017fa48088020d54006c290544005a062208000c080008b08000df0f49e1006c,
  0x80d0a3007f38803003a908002c2658b0003608cf3d10000748070080006d06ad4c8044165d0400040800b895a93cc8008080faab0017d4804e0d38280474083bd290002c08028be80f0002a0822fe50005dc80301792bc001e0c018000240814def000288801a3b0c5400460838a7100007880c60803be1037efc8036086cdeb000180800608003a9b9fd548018b82d2c000808001e750b61c8016081825f0000a8806208b603900008c814e3e1d38012608002cf025bb4816e0802add03fa8080aa9673040018b51f8400160803a6700b8b080080ee5400028083619300009080980233c0009a087b58f00018c801208042f1006858806e08002870cc824802e0800515014a90802008000e5018a10803c08a949b0000c882520a5e5c031e133018006a080281f00dca480240937dad0000248042080015b048cd8805a08034130058d48012080038f007020801442c4b8001601be7c001e,
  0x5a02401aa0588c00014080224f027e38802a0800cbb0444bc80163425b8005c1548a0000a098d54000808183430000f4800a08000efaf45c8808008055c900fde8803408000610800679035041023c080004934e72880ae312b5400d20856c87000238835808000a307ccc8803206356c001e036f98002808015f701306880080800095061f28809406b0d00036082e00f0003cc803208002931344e08012534014007e197b00000401b3180066080340f00b4e4801a06c6380250158ef800061fc61400660acf8000084e0830009a08004cf00d284801459365402dc190e7c00820800a8155f6f88038126998003a0aef0c002a080008b08001bb06f36100544688580078042eb8005a0833ded0002ac813403b5040048043264010e04e040018480cbf8008c3d1c2000340801fbb00dcf8804e08b6d4005a,
  0x169640005a08002f50a754c80100800d8d0076a4807a0800e350075088052080025f0b280c800808bf7c7000014801c08070cf001b9c804a6af4080094080955d00fa50801408002e72fa87881f208002a50095a481b43ed1740012085c6c90000488014080ca75000670801c083258d000078800c080006d069fc080020774bc001899f38c000c08013d51090dc801677a7f800d8080aced0023588014083a51d0001f08034773148003c08000491817d0837e02cc4c01e00a1c4c01c8080064d0fff3c8048022794003e0809d150097e8805409295290000108018080017f0183e0802a03c9ac00548ae3fc0004506ea400261141300034192168001e0801855017cf48006080060749c86080202cb5a00084080058f011228800a053c94001a1d4b90009c052f180022155fdc00780303fc0036a1c5680002129cd4009c33967c0214,
  0x82b7170006d8804408006d92dce308148bb1ac0000c52450800f00984df5000018818208000e30a690480961037780078080232f07fdf8800a76aed40020a9e46c00660800869006cf881320257a4015a080202d0025508036cf89dc00740800fad00c80c802208000df08001af027709001808001512a42d8802601d704007c0953b51000024817c2a55c402740d134c00269c8df80034134eb0006e022e94003a080b5af008e80810e0536c400321c0700000c080041915dbe8804c6a5cf00110042a9000220800455005004802608d66d300002080060800b93002534801808004bd046d3c803c03f3940030080417b00085c80b202170800eac6b25c017068769400eabf03e000fa0800827008acc80600807939009eac80440801df5001ccc80222375a0034a7708c4001c08119230027e4806e04644800e808005170039488134,
  0x94ae9c00720800ed1002a40802e48261c0036080092304a83880321dc5640012126fb00018080040f011840801208abbd70000748034080694901a2ec801e08003ad004e18804401d6b001fe23c5f4022802845c007208d636f000040800481cb28000c0800eef00afe080180588f000140f054800b8080280700af0880600801bd102a0488188035188017a08017cb08e324808e08007ed3204d88252080564b0003b4800e2c8e5800400e08c80078081436f0006a88008081165f00020880ac080689900ebe0824e55dd74004e01f1f8000c0811c17003eb0800a0852a29000054809c0828697000c54801820af24004e081cd41000168800e080228704cb5c801c032934007a08002950057b0800a080a6cd0056dc81400ac5c4000a0800943001e18819a0800e7d35d494809c080016101d984833c0d5004002208008ad0038a0800c0800f4704075880180884e6f0000a88060,
  0x46b480164080050b00b350826a080076100289c804208001b708002330a9b39000a08192e500009c800208000430800607075941013e069fbc04080800e5700bbe4806c0807b7100528480400804193000ef4802408004b102918480060e4a080012087182b000054813808345e300006c8026493808001c5bf3b000300800f0d01e930802a7328dc006c082bafb0007a48072742c80007a097c33500001c809a08003d7004398804a0801b41033dfc80160c7188000628000035854e4804e05097001dc4511d800042dcf90003808848750000408010080098900816080b60804d51004ef4801008034ff0037d4801853aa8c003c083243b0008648024080007f080008b06fd4500480802fcf00c24c8020085ea8f00029c80060801d1b004568801002b1b8006cb5695000121ba74c004401bff40162243fe00028517650015c080c2ff000ac8840e02a39c0002080003d080004f0dbf8900521922dc0038,
  0x4b60c000e08004c1018f8080064a4f1c038e0801271000c1882e48c47d0010808009f70ba980810e0808f53002494810202f26000fc06a9b8002425aae00034254298005a0fb0f4004e08001a30127f88018080023b080047f021019002608c3fc700006480342f49cc004818f12c004e0a9f68002002ac28001213bfac000a0ca7a0000c080017f00bef8802c0800185022f308016080747b0004748018080187d0009b4803c08001c108003fb023275011408003df0078b4800c445d640062155018000a45072c079e4776d800cc2c667000322b789c0024080062301999c8084032e94003c0802da10007ac806418fd2c002424b2bc001a052ac0001002d960004aafb01c000408019490712ec804a328310004c08001f72e6f98800e19eb9c000a0801e2f01879880387361c800220801543005d24807e,
  0x995abd000014808e0841f3500015080420a638c00500805d05000e0c80ea05de78037208008cb0a7fcc8028080001708002f523d36d0062080116304fa0080463a39bc001e8457a8001e08000c7433e3c804e0800419dccda081040800a93029428805acc8f44004008000ef08004a903fc8500320800223684bc0807c02fec8003608ee8400123c6f1800bc185bc000220801db3001d6480620bccc8010e0801f9900150480d00800c9104a81480aa05b768018a13553403980804f2500f2ec80528f8d400008080a3a5000250801c080015d1878d8802a4ba0bc0032080045d02f5c080e221fa8c01821779c800dc08000670228c0800606660c003c08005bf0055148044080050b00e32c802a0c3820003a0800dd3002244800c080838f012c3c8026080b6590043e88048080067f004448800c8a87e000160c41c4000e358ac8008ed1f9ac001805f7540018,
  0x2b014002ca09ab0c00de0807cf70002d0800e08003df00da14801e0820f090004288036080e4a90010dc800608043bd02cc60803a047214010e08023f300291082be0807ebb0019748074083747b00033480126df98800360a4fa4001e1440e0000c0808321001628806c040810007e08003fd00437c80ac08070ff009984802c08a7e4b000034805e6f5088003c038730000e0802069026a6480280800e7d03f7d4806e09c9cc7000008804804a9f8007c0808ca70015c08066080163903fc3c812e080a8c1006e0880a00a258801100813429000a5880be08b22400ae080e01d0019e0800e039034009c86ce1c00fa02944801940806c29003b90809c0a3bcf1000008805413d2700024077f7800acdc50f0002a08020630970ec80260805701000910806c0b73280106159654015208004a90164c8800408036e9000e40806c0803b2301add88044046060002a,
  0xca76e80066026934000e08034e1000a1080220802ce3002b4480200800de70034b4806a6a26d801880ab4e800640802011020640803008001759641a0812009005af0000608006080b0470035f480620a0310001c0800f5b1314d88002dc442c008e20f8f802cc449c60006cc270c8002e0826d290003cc804e03b310002a7e855c00320803c53000628800402c730005c08055d900e67880280811c8005408038530199e0807808002870da85080e60800ef905de14822208014d5003f2081b0080003d08001cd05d141000a08033cb000c3c8078082148700048c804201ac88002a08002a102af6c807203ba00007205412c007208006d90cd128803ea901d400542704b4006408c3281000054800608009231509c08008086f535000070801c080025700a0c8806815a418002808003050145988014080325903b0f0806c08006550094a880b4080139d18979080460684540192,
  0x8001c1364b6080b47d34a80030089a48001408001cd029ad0808221faec045c080023316c944829a646a40000802e8700036636fa4002419e41c00062e05b000188e8c400046080009708000df9a728d003808071c300c9348028080cd31000b4c801a90fc40002a0803cc7000d5480c43b5a1c021608000bf03382880020837bcb00034480120b71300066049234003c0800eef003e14802201b888000e0cca3c0094080019900e7cc808403cfcc009c1efe1c0036677bf8016401cf10001801c5e00048082b20b00007080d80800f2514546081b00807591000f80801c0801acf0fc468807242e73c00e0034e5c00de081d42b0000c8830a0800727002f04807401c2d4003661d98000540800ac1004b088034092070009668e59c008a025110000c0bce68006e095974004c0802bf901fa7c8066,
  0x801b4f011a94800a033c48000c1d4a50003e083ee030001b48004084acd500020480200800067024f2c801e0884500004080129709c1388008276f8800463fde24000c609174007e08007550028c8829406bdf0002a08107150000fc80140814e7b00280c803409619ef000024801205a8b800060f528c0020080363b00053c8028080012506813c800208005db0027f88088080042758dc5880aa080016f06e72c81b0080e3c900035c80ae5e262802220800083ddc5ac82a60e2a98013c0819c55001da0800808064090010f08030080155f17be70800a041eec00180959f4003c080f9110000fc807e08009550058988030bd13c8000e080285d006dac807e0803085072280803c1675280064a3c740001e1530e400180804d8100633c80120801cb50020d0805447c26800180c66a800a408000bf166150810008004c700e1308020080349703bbf080dc14df48003c,
  0x8718ab0001508018570600000ecd04b400660800151022af8806c080a1ed006ec0824605b4fc00ae3a553801c6192a5c00da08132ad000cf88030052988004008020c3162228804208e674005a08022730d170080781fa5b000de08005270137f4806e080008908002951a268900041e2c7003c0057db0003608000c7067dc48002297e80008208001a5018894802c09b804000a0858aa5000030804a0fa0f4008203b7d800e6081f6750000ec80240801aa7000ff480301000029080008329086500520801105049fe0804a080788501558c801e06a610002a080048b04f45c81ea1e32280012080028d2aab5480f608005a70861d8805635e2c4000c07fb4c003408018670043ec802c0a14d4003c0800e6b02855c800408100fd000144807404e0f4005e0806c35000b1083f803e2c003660803e770265e480160800509103d5880020801229031724802e08001fd080040f01c66900b6,
  0x801ce10c9f3c80060806f17002520801208003fb009e7c802a080034708004cd009e2900ae080016100c66c808c082753f00055480c40812ff5000e048008031f6c00640803aeb0013a480801bec0c0324032aac00f4096ae3f000024806008019ed01356c8036080159b010ea880140bc2900042080391d01e274800a04c6c800a4080266f00fe9080042b80a8004208003a100ef94801808007e1220a64800c0800239662a84802c402ee4006008e225500001c80a60803d970073c880cc55c6e000ec043d78008408036af000680824441fce80024029fd0001804b1800026c76d5c003c08029d7008174805408020a1008e7c805e08368802300414b801ae0800d87001494803c04d91c00f20800de70044c080040800d1f001668806c336a2000b4c5dc18006e0bf924000c080621d00cca4803008003a922abcc807608072e30075a8805402d990007e082663f0000b48072,
  0x800a9f033dd8800a79458c00540817419000f6c8128ccb4c407d209e538009c0800cf70133e0800e0806fcb00167c807e081d7010000f88010081222f00022880380800a7b58ed7880822584ec00140804b3101defc801e08004a91402308030286930007e08163f700023c8004080098f00804c8036038580000c5de598007408000d30bd3808004080375d0771d8800e08378470001ac801808069f7001a2480660ab9e0003627d96400340896d9f00003c802a5b20a8004e37e81c000e0800ceb016e808042080d4f500017c8012080410b010078802a0dd6e400544f224404f2080011507343885161c0814000c03049c000a08001c90b082080142d53d8001203397c002e08006df144a68802a2b767c002a058cb000320803ae500fe84802a08050710230a880040808e8d0001b0802a0800d2d004bb480260804ee901fb10800a3122c4002008008e90438148058,
  0x80003b080015bc6ffc1001e81584400140568c4001608002bd0ebe90803c0806c9b001de8800608083ed000264801a17d4b800120803cdd00a454813c91f3a4003c080df990010d4802a080019106b850800e0436b4000a08030fb07d3a08012083755900006c80120800b7b06d3f880320800f5b06f2fc802235577000060800f5900b34c800e072f280090080ea19000e0880243cfce0002e26fbec0096080050314e8a8806608016b503e4848230c98fbc07fe39e9b000100800fa10789f0802c0800f31002d68800a139914004218f1e0001401de2800240cfcb0003608d64c0040080224f000bdc8084080014b08002ef01b3b5002a2537e80012080166d00189c801e080139302a82880180804bdf01b8b8804e04b054002608037df020170802a08040b1025e64800aa4be18001408473f5000220800a02f30400200bd45400d27f620800e20800ddb02e464806e,
  0x805747000d84801c0800883003f6c80481f02fc002003fc3400346af3bc005408007570399b480a43fc05c00240802581003db4807e0841baf00008082040501b80328080011510c038801408000b5081d008016026214002c21440c002e08010bb04bd208134080aa8d005d0880340800a970055508036085f14001e080003507972880180800d010064388254080078d00b7d0800a1c55dc001a783db8005886dc1800020800943008534805a08005c90055a0809065410000f401efd800cc080001f369780801450297800300801ab9014758801259d5fc001608054910026e8801e3ec31c004499a84c02a408e24b300005481be08000a703c0a0804008003c7019560800801fa30001c08001df053e08806e04f1b400220800167245058802608046e5000e8c8186082c7730007a0836c0825e800340800d793b15a0800e08083330028c480b810be1c002a,
  0x1ed84004608015d7028ed8812612bdcc00eab2f968002015f9c80016080314500090c8456082382b00027082ea0800ac1a64aec80a2cc891800120802f83001dbc80a20801d39132b308036080156b00fea4800443203c0006347730003008004a90088b080080495200012080b5af006f5c8018026b84002e0805e0d029b5080323db13c00061b2140000a08001331e75848042038928004a35e28c007e08471b900048880fa0801ac9008c648324583674000808005150047e4851c0813895002224807208007bb5083708022087a0e70000cc80f008038e30048fc800e7fc57000162772b40062362780000643bbb400340801d411af5a4802c35e22c003a08001df0759c08006da36340098066d6400040219cc001409288370000348018198f74002808002770a6aac801a0342a0001e055ebc0036080ba7f00b368802a,
  0xc07bb4000e0800827003cf880040208e0009c303ac80008258ab8007e0800dff001684802808024cd0017dc801a4bffe801a808bc72500001881682c1e58057c2340000008080031d029f90803408071d10024a880200805c750181a8800a16b59400380805cbf0002e4803c080023903b4d4800a083c81500043880180805243004098801a080244d1203f4802225c6b0002c08077cf001b3880360800f0d001b4c8012080a53b00b018802a08000e503a27480640800713007eb4806656034000608e620000bcb52898034e1d287c03f009ef44006a5bf87800320808023001e2c803401a25c003c080049d0047f4800c04aa5400089ed82400049e0394001a6e3110003c08003290a4308801e44d6440018080bd17001b048030080003b15fe74802e515250005c0e3be80016071ea4009c064824000608001d306b598801a,
  0x80001f2d3e94804a0805215003218800a769f5c002602e35801060803daf0004d483d40801b250126048226080103d011dd88044469130006c080002b08000b51a61e900d00800233019ab880f2080555b004dbc802a08021dd01d8608028071c700012087345700012c805a0801bf70a534880267ab3ac0016080001f0ac440802c033758008208005cf0fa6ec800e2965b800160803f67036a74801e31dee00008080074b00fdd08054816f88002a02212c009062962c00ba08001d3016f408094080074f002da886360220bc01020810321000708800811f528001808bdd63000068806002a268000c08d8dff00005080300814dcd000dd08006037e14001208001af0800313009681006408011e700559880020804b770004e4806408065a500084c801810272c006e04c820001e040334007208009f50020c080781e8f90003a080062f03c30c80500800b3f1cfcb480b20211f8002a,
  0x80012500d658810688fc740158b75a6401d8084fa030000b480fc01e39c01920800281db0db080080ddec00060080f503000e80800c08911dd00002880703fbd48000858e008001e1be6440030934ec40046080076d0032d08086080035f02dd4c810022a4b400020800ddb2ed9c08012080227f0103b480180819787000dc4804eb56850016c05ad680036080026501b294800c1a6184002c080122903d8048054053abc000a080a65d0002a08020080001d1476208028080022300e790802608013bb0b51cc855c0fd9bc004e0800f53002bb0806608075eb0026ac8012a3b6c0001a081517f000344806a05e308003604b5f400620801a110048e880762a23940014081178b000974806608007f7b565388070080138b37ac2880743d3420001c0a2d080014081012700088080460872f8f000174802c25852c0132024278000c08005cf01f720800a,
  0x95e4f8029205eb24005c1e7724029e08007eb0672f0801e0221dc00020812253000df08082080041b028f74801408001150345d4800c4fff0c008a52b758003a23580c001e3c15180066080013d22a7e480c0080421f0068dc80128dfb2800240800445015150801a0800a1f45f58c80300800bcb0013f480640f80640020080191b02bb1c80060800ae7003cc8804608293d10003fc8152080163303c38880f6083672b00041c83c0daa47c01a2092d1801287d0d3800280814363001098802a1a3c04003208030710081b0801651cb1c0044024e8c001843e2ec00363ca04000041bfa68002a0800bf54aa48c801a16dff0003c19aca8007009514800426f90fc01465ee748004c025170003ca5f25800180220f8016e73d37c00fe08007c90616d08028080c3d1003d20800ea4e8ec0036,
  0xc9924001a242f60001c0800eed69cc48801208007b53c0fb48086123b4800040800511d17b7080d4064a7800282e0d88003e08008e1001eec8084966d9402b20228100004719dd80498178038000608005cf023dfc800c080a09900033c802a0806085028f20800e0801af300136c80c40a59840018080023300e1548054080009508000f1645115008c135dac001616bba000261a258c001c0300fc0002080354100a018804cc5f70000147024d800182e6cb8001c08026ad0154508062cfb65c000a08006d901861880360576cc003e0ae2f0004ec04bd4008408141f5002dec804208a98f1000028800a67929c008a080ca73002e20800e035dbc00120a3ca0002808020ab015f9080300ab210003240f994002e0800593004e30801a9c5fcc002208005bf105be8802408000c5046f5080d208003b90c669c8122,
  0x4052000040803f5f000a08800c081b30d0012008006080ce0b00012c8012081dfd7000150809846cee0000c01c89800341a8aa000380811b67001bd0805208001a502d414801e0804a5d001c508008457cc00004139fc800440802e85003670803408038b7003e2880da08000a303431c8166080170f17b99880480492d8001a0534140052a7d960000202884400100800287231624801878da0400781a82fc00305cb14c0030085a90500009c82de33122003be29e44c006e034fa8005853c9b8007a080a12f00094c800a4d8050002c01f9e80024080096b01e91080180801345033dc0801c1d2ed800380801d5d0009588034266b500030023130008c45a478000c08001bbbfd92080340257e8008462781000ec7bd56800d202f1d40048080045d00ac04803a05a4b00030022110001e,
  0x802221068034802001b5e4001e08004690057f88012164f6c001e5d1b68001e79a654007e08010910733108046081208b00264c800eb05028002408015050033a0800a0801c270049a48012081d10700184880020801367005b34800a63bf10003c080127905c0b8811c0800bcb00a060805e05d29400a2ac782004d607fa84034608003fd0be1b8808c08006ad00ee708004535c68000e1000065bfb9248046047be0001a967ebc00540b5fc4000408019b1000a448008206e1c000ad7d22800125f8cbc00744f439c00c40800397086b8c800208000d3029440804e0801e950acb5c800c0b80ff5000004806408006d305c58c80961cb3d8001403d730006406e32800020cb93bf0000048028022284001418845c07b60800089030ec0814a0817b39000184800a080063d30169880060800e3b0016d4807e033f900086080127d004d548072,
  0x8052c300184080340802e790113b8805a0813c21000c54806808142430005d4803408004b1121f74800cbb0dc4003208005db1e21d0800c41b648002e080becf000ec480d4080002f12629cc04e080085101fdd880820801e3d00155483200800e8f007db480b4159cbc0046080004906f900803c080026b04f8a88014d24ba0004808000bf0d0030822608373c024605a1f8003008024c5002ad8804e0800107080018d26a175000e01ea60004e35d7b400600812d0d0010348004080088359c424801a0800dd503b638801e0801aa7000bd480be0804bb50129f080140800463080047f00f519004c08040df0050d080740800a97011a08800c0800d871e5fb0802808a18000b60800a6f0020148054082934d00025481ba412968000e08001750a5784803c080032927e954801e08004d500d8388024081833d000320814e04d49c03b6086f97f000058820208003d1007d94800203a1b0000a0805bf1000e4c802060670c001003c864003c,
  0x80207d00c0d8800692856c004208005cf009cd8804202f544003e02c938006008039bb039d88800c07b890001e03198400482882e400d008002ab016ddc800e08004452c5e28803c0800de7009890801e0801a1101c02487f2d07d5000041669980048080069d07dc28804a21b42c01da6dc07000941267680066080101f00110480080807897001144801c08086d700033c80200801d1b008fd4801c08000c5051114800654b010008c08004ff0031288004080011b02145080144924280004080010d0112808024080d9f1000dc880188f3c28005c080508300305080360295fc002e0800df3007b7880060800cb500a7948020bed3d40016084ca93000390806c08028bb002868801291691400180802275000edc80180801d630a4cdc802008014e715368c800c0812fe9001744800a08004c10d0128816808025b100b9e882d20248e4004615f28800384f46d8000c,
  0x21e0e8001e040ee40084034134001405fe24003a080546b0007c8807808000c108004430148c900de1313ac0152045fc80100056e080132082b12100047480f20804bdf0368f080300c8a5000e80804b59027ea080f20803d7b000a84804c08005e7598224802a067b9000420800ed1003aa48002080251303540880180800b1b00614880060800a7b8e8c9480542f95ac006a0800e172b7af080c8080009d48f080803c25de8800cc0aaa10009a08029e301fdf4808c081203700477480840809aeb000adc805e080184d01a160803c09ba9730000188036023cf4000e04c16000600800d01005f6080f447338803440821775001430811208075fb0149f4815689a0600044080b46b002db881960800d2d3e86ec800608023ad007e608042080214f0a206c800e0a8b00003a0809de700018c80508344b40052080ecf3001098800e08bbbfb00002c802a08010f301b6e8802a080116f0030ec8046,
  0x10001c119a1d880a8080042d99973880500826f030006b8802204e45c000e0804d0f005068800c0800977224ed0802a35704c007eafafe00052080ab7100038480488576ac001e082c0d500021081e61c51d40162300d2002e2080026b0a56cc824608338d1000390804e08017a5058e6c8018080240b01463480322213600006080032b0149ec80401e3abc005009014c00060803ae5013cb8809a0a28b7b00000c806208d0d0001208010390071fc80786be0540036081316f000170801217d34400c0080060d55dcbc81de08077b3002d30809208e084002a5e490800047c9ef0000e08819ad000134804608001b137cf38814002f60800cc0f5390007808006fd0221208058080144d03309080320800a9f03302c8046080010f08001c1039301000c1f0cf800140803f3b008cc081ba08002f901d45482362ab3e000be01e12c0020080322900055c802a0609b00004,
  0x80220314112c8002080130d0206208012c0c1cc002a089389f000028807008002f501ab6880d808012970130c8803c871560006808008510f6c1080f00801537000cb082dc080047f00b9d8815c02d380001008000e30800517015ba1000201e58c00349cf654000c03426c00d20806b2d00b1d880541a0a30003e0867b49000104801c08003e5080040900744d002001edfc00700805999002dfc80f808024cb0038cc803002751400160801da5003fc0800c08004190e4ee880266b79d400ee0800151093000807a0803e4102614c81c0034e840002080229f004e988036080226302aab4800aa9e678004e081a9ab00078c807e081507f00015080067ef0fc00120885a7d0000c0804e080055761cefc807a0804771005630820408064a300747880b808055c900853882b474e8d002580803a3102b76080183e9930002a080280d08869480e4081fbb30014fc8010081313b000b4c800e03e4080034082230000c,
  0x66298000c0800b99032960800c0e79380012080443b001b448028080029300d3a480ae037d58014a01a06400c85e9ae4017a1b6e60006a08005150043a48014027e8c000a080028108009a9005d31002c08000e507fd68804e098ecc001814d61400be0808a5f001650803c03acf80036168d44002a087f63100016880de08002230ac9d4803e473f0000240802285005cf8803c8c974000e8080015b010a1080023abacc007c0800dff09c11480320801b830747d080beb23584025e080477d032f5881081e6a3803d8083b845000138800808001e7623a6880220a5685500000c801a1c81d0004808000fb91900080280802bfd000b108008029fe0001c089ed670000188072492ef4001a080710500449080d6951894006608002237d2368806e27d0dc00b458cf94001c080123700309c80086dcd24003008002830d58ec80100804a8f0031448054,
  0x76760006008007f7001ca0800608105bb0004ac8012080326f004e50801031cd7000c8080004944d8c080660800859078f148102d2ac900052080058f263d9c8126080017f0e3b80813abfd3dc000a0800b2300913880560800665005e848042080610f0007a8803a0800d690d6f44801e143f58001a1943b4004e1c170800ca080002f080004924167502c643e368036cc0d190003405f508000c081531d000e70806e022264000608002e301e208805a08003df04ed7c816608079930003d880482162b8000808107a50024f880040800e211182c08030080001713b5a08030bb7a00000e08237830001b4801608035650438a88078080139d402198807e16cd9401a40695dc008602240800540eb5d0000408253c70000d880b0080b465000908806a08008dd00464484f286db700014080137b089cd8800c0800e95131ad0801c02032800120862c110001748042a40190002c,
  0x306958004e0810c3d000334804008190bb00071480140b0584001008001cd01ea8c8096081202b003c788008080062b0f1a08807c0802a8b0d07408008081a47f00019080d208066cd000424804802a22c003008002a100dd2c800c0801307011bf4803ca0b54400281ce9b40002081b66d000a188030c2b77800066b197c001608010930023a080cc081359b002838802415d740003c0806857001f68800808013450250b8804601c0ec000c129d8c00ea2571c0014a02523c0360231384000e055090010008005d100d35080480805f630003c0829408010870550c880148b3c10003001e350007e7162dc00182b060c005a5c3cb0004008a450005c032e58001228140400841bce6c0012083b28004c0801db7003630800c0800ddb00688880080800b47001c88800a0800bfb057b64802c08007276728cc802a08009e3857ee880e4,
  0x429cc00024b9c88006c08000530554008024831038001e080014b024d04805408003350130e480a004fa64002a55b0c0000608012df0376a4803e08008e1010df880b23394ec01f2022b3002e8080044f011fa080500820a2500010080a20837cf9000094802408046b10030ac800c16c63400163a2ab00006080043f003a5c8048080006b058c748002157c9001080805c870003808048080156b0075d08052070d0401fe0811bfd0047d0801a05621c007205e4080016080038f25352480260372400024944d5800166aed5c004e08004bd14e11080060b4234006813cd5404ce08205b50000f882860800fb50dd72480560800b3f034a8080280800823002c1080320801e4900c6ac802808001330cd1f4803c0800a39008ebc80200807ead00d2ac803a07adf0009008022251308f080080801ac90025608132057d1c00242968040040080092f001dac800e,
  0x166fa40032080408702b498801c080032b00bd60806208000b5080edc80a601c470002c0802383001498812c0ce7e003ae05268400ee08008c3c6445880540e1c0000260853f830000dc81f808023c9021db481bc05b73c002e180000d9de150803c08005c95daff88036dad564000661b9000026a96d6c002a0801ad5000ee0802208001b1089e8c80663ab510005008099bf000410805808043cf0240008024080006b080050b03c109000e0392fc0042080919d000818803c150520010c250f9803320a2d64002208002690245a0807e080b8750011948030080101f39cbac804a16673000660861edf0000ac808a08567730000d08010080455500171084580247c000220800eed0c3d74801a08001f302127880720800c9101b50c800a1804b000060803ba70012848018081382300063c806c0a846c900000c8024081aa71000234801a0801247009040803c299e48002208026dd0012cc8054,
  0x80028301be7c805c08899cf0000bc804e080b3e3003958804e0359240010080785300492c801a080041b33b69880160801f75139bb4804413801c00be27ea480032080a33100de1c80280800b99203ba4800c0be134006e0770e000a60805c7d0077dc800c132324002c06a9ac001c0802fdb001ca480329ff4b800c002c618006462b6800014074bb8001c08000ef0257a080240c2b68005420c9d00060080010d080016f025b91007205f39400f008894400a201d92803384320e80082035244030c042114009008006cd21c57c802008017b90772fc80060802cdb011530803c08003714021a880460801ae30f1c5c8126080041b011460803204834c003c08004a31a4914801808047dd0052b48046100002f3d8378803e098c929000014802a080006d08000c5064d39000a59c60400209b45a400420802da9000aa0802208001a50721a4802694d8f0000a,
  0x80004908000bf0e7835005a2db9580030080246b0eb93880c6080c0b500039c81ce080629f00483080b60800b93006f74800a080085931fe908006b124b4003208c630100004080182678f0001c775998000e03e9bc000a987018001e39cd8c049a02af38011edcb1d400d40806f530002bc806422cdc4000e080232702939080120801b4703e5f480584158fc00143aae94006c08014e7002a148016080025101ce308044353078017402dc80001e0801051009434806408088930002948048080062b002d8481560805d410009c0802c0800a490019d880040802285000c60801a716cfc007c080acf100036c8024080006105bac480360bdf00006e10be9c0058039c2400840805ced000e9480f60826ddf000180853c0800e27007b6880ba2a7874000608177350000c8801e06c50c00dc080da1d00300c8002970190007008c18af000030806e080514700470c804c,
  0x80057707da888352020a24009e0800d13005668800c076d0000d0081bf290005a08086094c29900002c80109985a4002608002231f0138800c08000ad080023902e9f1001c40f36800020800ddb002d148016080026908004550186a900da0802519025bac835208000e55fa4b0814015ac70000c2290780046080048b44c88c805a080141b1b763880420813df9000234803c0800b1b00438c803c080f3af00045c816808002a100dbcc805608001b701b598805a3f5914001013a1b4000808013f900394c808408003d706c21480720800727299d588006071f8400dc08001cf6a253480e009d9fc043e0800a39014c0880cc080063d0b1d60804e129974001c13c6bc0066410340002a64ff5c001208047c3000a9880300800b9b0377588048080017f2c61a8805020af88003a0802363001dc4806208002dd026300809c08002bd01692880040807a150006c0801e4a6c34003c0804ad5019a34800e0802807009e308082,
  0x8013f90d0cf8807a08003ad00900480180ca75400280336fc008602b468005a0800751686194803a02d5a000900658800062080016f1b894481380847939000284809608016af2367a0826a0800df300708481fc03c8ac000c08024190354cc8006057c300006175e54004403a04c000a0800a7b022ea8806c0800445a1f4f082120805689002d6480486753d400480801a7d075f5c80400803e630135548014246a3400288050a4000cc39ccc006808003f100833c80360629e0022c1ffff8003014cd48005a08004eb0449f480620851bc3000050817e0773ac0050253b34003a0801ab90f3a20802c0a3bb80082080015102fab4804444ee940010ad736c005c085640d00008c80d61027f800c61a775c012c080092300e3ac80c60809deb0044e8802c0803d19004730806c3f98d800300800bddadfc7880be08016b509d6d48002,
  0x2ddc800500801b23000a18800c080099b2b9600801e6d6e14008813fe840518080246b0a8fa4805e0879fff000048809c0732900086049a2400182b4cbc008e0800685009d6881f40800aab008030816c080065301072880201265d8001628c854004e0800595005370804a08017d5003794805498c3d4001e0803bb901dbb88016055cbc0026080440900058080400800d81006c0080027dcb04000608077a70010908076062c7c001e080007f048408803204e85c00040803455011b8c8008096da43000014801602136000623082ac01c20801aad044f9883040801e2500d7d0801eb00cdc00420800425056df080b60800b7b02c89480581d22e400d846425c01e03dd07c000e080577d00153880f008540c700023880cc03a5d0001c0822147000ac88002049cfc001008000950e7ad4801e725598002c08000f103dd00803a08003fd04239c80a2,
  0x801a690084d082ee1314c400d64a5b480044386f2003a20811f63000c74804c0800955099bdc8006080e76b002838802c080068504e76080280881845000030802a0802ea500210c80081f4ac4002e0800dff0228f0800e08010a30016048042a75d90003aa9c3d4001208008bf43447880089271a8000418a800001aa5f38c00461bb4c000fc0801d7b0b4ac8801e080061f00cbac80720800445046a8880ae082ef8700009c803e08003fd00a91080640abe28002608028610050d4808813a0640564036ce402601d1344002408164e70023848036095170004808021730178a08006153d1c007659d5b80042080006d187c14807263030000840803095001ba880440800c311c85f080240806c670003888010080649f00d548805a4feffc005c080024b08002ef0067cd000c7209c4005a15a0f0006c08011c301454880120806d610013c4807030f1bc001e,
  0x128ac8008e080101f119dcc8038080069d00670c805a029608004e0803a1305ccd4802a025198003008048ef021f888016080002b2aa29c802a080e1f7003cd8802a49263c00781b792c005a0802b3106eb80806008004eb53dcc08062281984009a0800bf5003f18802408021dd00978080323b0a440028084ad4009c8c99dc00240804d2700030c805a0800683244ed8801e056b44000e0fe2c000820801d35000e7c806c2119a401140800d3f06cd7480200803925003c8c81da080ef950065088148080029301825882f0027e78015408006bb0c1ef0818c08001d308004c70165a9000e080aed10006ac802208007db009e588014080144d00883080040eb72800440803347092900801c0800ab504a9b8800208059e302f83c80280800685007b0c8012025ef000020808699012fd481240800d8b04af9480c64cf0680020d8554800fc091b43b000040816c01f6c8004a08016130938a48012,
  0x81d2cf000c18805408027a7001890805c0800827063e48801c0800373029be08128080010d0381708022080538f00036c81aa0800925001d2882584a18b8002601a744008433789400880800cbb026dcc839008006174f2da4805008044290015ec8012081016b0001408028080158f00d890803c080077321fd68800c081666d000360801e1b252c000c01bf8400384b2c9c003c08054d100085c80220800133646f20805a08086b30035f48008b06bf400060d823000220803a6700147c803ebe3990007e08062e9000514802a699c8000707de26000566fdb64006c5fdfdc0162031148003a0801b6b16e75c8284080089b02a84482f41468240052086578b000030804408056230004d880780ddb58001608003dfc5ffdc80084771c400160805bc90056d080240801e071761a8801e01dab4001861e95400bc0ab02c002a0801bd90196d0800a14898c00aa,
  0x8003b3080049300701900280800dd3002cb8800608021c700099c803209117010000288102081561f00010c82aa08019a901e87080b608001df08004cf00af6d006608394ed0002988004080006516ba508074083b3bd0001488046080f1e7000174800608001cd00cd5080080811b210006a0802492d0e8003c485020003a08a670300002480080805d79000334803a08703570000a88006d82394006e0801cb7002600800a0803c6b004884804a2c90f8000a0c41dc00ba080181300c930806003b3d0006608007c303cd2c803206182002ec1af74802b443b56000e41fe988019e08093d700023c804008007eb014844804208156c700088880180800b57341d4881b202b18c001e02da5800242ae4800022092ffaf00000c8014080046900aed48024071e04007008014e3049fd48086085fa0001c0f38880030080f595000618800808000672107a8808208029d5013ecc80021bb570001c08045ef0003d88060,
  0x80076d0136308100443fd0018e08086e9003f4c80b20fb8b000b6084fab300031c80520805053032160807208033a100057c81620c3678001402239000340801c8101dd788008025088000608002390140ec8004431bd4007a0800fe9001670803a08000892e5f3c80260802cb3016c10803c9532d800b81d4eb80038146e7800940806737000ed080fe915db4003c08005770148c480b20214f8008c080004f15de20815c080415900b6d8816e2b1a94001e18c2f0001c08a3abf0000a8801291e204005a08180cb00078080f254966400e4085f0c00ea08013eb00380082160800cf100a09c801e080181d0253d88016080042d0aa94c802a01b4f800240688b000547815a8002408136330002a0800608006d90f1674801808005b300af5c800c03f444001810000474021d4809008000430678b4800e080452b00a8e080a80800a1f01e7d082920805d5500b8bc8092,
  0x80ac6100135880e80802ba30c0648806c0800335bcf040800286824c00a2225118003435913000ce080358f001d74815c080312100163480480800a81009bb4808a0915f7f0000388028081b4a50001388072080070947bf748410080042708fe24800c0c28f400b84ed08c007e8efec0005a08251dd0000cc809e08ad30000a080022daab3a4805a0800ddb265c68807405d5e00028133230007e08001f708003a101c11d0026080026901080880a0409608002a02816402c0088bc8500009480640800b2308ef2c80b408013df34aacc8018081036d0001d4804408006d35d73ac806c090e82100001c800608001f30d992880307b59d8006408009051f17008014794818000c08000bf0800709015641002208e4b6b0000248002080f7ff000488801c0f0240010408030b9016b2881962654c4027c02295c000895d334005214a1e0001408059ed002968803c04e34000360801583001cf48072,
  0x7192f000529a218c00240806aa3019cbc803201acc0001e10000531e7abc8058080d015000fcc8050109454016202899004862ce91c005824d0a4000e0804f7b022ce880245811b00004080035f05dd38806c0800b51002df0802a08024f50bd4ec803c7969bc0308080e29d00313c80f008012d125832c802e0800ae7682c38802408017ff0015908026a75054000a7a859000a4080a3490051e8803a1000007080009d4de5cd002aae8d600002080319901925c805e0800df30282608024080157f094968801208010730154bc801447d3ac00de0847129000070809a4723ec00424a48e800ce0d76cc005409cf1c00580fa59c04ec03342c015e0800493008990802e02b554002a08000e9080035901ffe1008a6c8094001e049410008c0865f57000188801808010790031e8804615306c003e08004b105ce00803c614138007e080329900440c8012,
  0x2509f800300d4e680078028b18000e085e645000094811e039990020c08005e701455881840e9df0032c08021b5001768802e08007cf01566c8026339430002213fcec0014030a54001e08032d100e9d8801e08001eb6b66fc8046080144d0ecee080120803eb9003714801208022bd019e788018080b8850001988114080115910b0c0801ed99b24000e78d47800d80806a670007488054080075100e5308058080028110266080020eecf4002a0842241000068807808388a5000538804e080a3af0002b4813e08000e5080058f02300100a00800029080052f09b641020604367c069c04ec64004608004250388b0800c0800fe9159ee8800c9141c0002602950c00340800b6f81618c80360b47e0000633c1bc00320804f63003590801c080406102f6b880260210d4001c035dfc003808005770800593009125001e026b580004080141b3b8140809008001331490a080aa345974001e,
  0x67c3401d20804859032c28800249d914000422395c00121000053918e88803006d7b8000e0700240384084630300004c828816945c002802b974003c081268f000b1c806002e29c000e0a56700010080422f00201080203b803001020294ac00d2080077922b08880060810409002dac80b2080194906487880aa300b1400120800bcf026c00802808000672ff0d080721512840008080011911d56c803a08137a10002588054030c600018081520300081080b489137800181818a8015c01f8600212080a0990002e4803c0b7214043208129830016a080361d05f4010e0d89f800180800dd3343fe880de0803d3f0143cc800416ffec001a02ec900036b3065400e263a5c00026080018d080031d033aad001004a7b400060800529006198803001e318002408ec9ab000060803608113cf00035480de08000bf029f588030,
  0x8009e30241d48018080051504458c80380c4889500000480046fbd9c012208054df00fd1081c008000a301c2f0804a08000ad47d0f48006022d300012080059f6cfcd480540801d091befd480120800e173f214081b00800713180ee08132080f8ff0001648336080d1710005f0804e08002ef0682c48054080008b05881480420802135007c18800a026ea4003c086fdc0048080010d0fbacc800e08022a3001f30809a1114d40002087441700011880460806a3d001be48018080041b09981c804e034980007e3f7eb400066ea138024257b81c003403b5d400060803dc1002580826c17fb88047808000ef013e78804a0802ba302c99c80340888240002b88bd80016095bd4001a0806c19006dd8802a082ea8f000a7c80760849f87000258800e396464000408024af000c9c805c0800cb3002d648028080105100e6dc800cdc5ffc001e3ac69800aa080072702c0b4805a0845473000490814a,
  0x80016102ae4080860800b47010ec4803001df440058035d54003008001f707389c801401f5bc00060803109000d1080780867e31000220850a1c132402223a08680064080023b08002a500f001000823b7b00004080099b1d8608801208707b10000b4800e0800d3d0078088088080576d000348803c080296f001fe0800e0802291002234801808083dd004cac805a080064109b56080ac0807e55000528809608003a11104cc8156080384b016a10800c097728300001880740266b000040807e730043c8802c080092b0ee910803c08320b70000f8803c080096b01af60800a02d63c002008000470af2bc803a08006490052988032080013d029bac801e5d7ce80004080fd51000d50803811ac400088d2a530007808002e30081c08044080eedf003628800a1db83c0048080019100a02c80803931dc000608012df0055d8806a24b9dc0026080366100050880603aebc800b479fc40005a080854b0043fc8028,
  0x4667300018080585b000ca0802e0eb32c000c080b57300486c8036080f7d30026408044080011525cfe8800c08006bb0032e080124b7bec006058a504003c0f71ec005408001c908003d70086e502b80801b37006c6480de0800709018830822608075d100ae9c8048601f5c004408023ef00c81481da2dd978023e0804f7500063c801e051c60000ccf451800021e3734005808045af008c6480e4419d24000608002dd080035b02fa0100080800d21001390803c08267250002d8800a080154100876c80020816b490007608004030618007a03fa34004608001f706ed4880660803103000714802608005cb4db84080580806631018e10800e0c1a6a7000004801e0884a01000058804608030fb0465fc8104233c8402284caf24019005721c017004454c00b408037ab001d6c800a352098001e7a4b3400080800fbb001cac814208005c9705888806001ad18005408029050146a08030,
  0x8002f50c73d0800409ca38001a080201b0063c480b4080021d01654480960806b05012ca0808a08c888700004c80485e3ea4035208023bf0115f8803c0802d0700b9a08008049090001065f730001a54739c00d2080004908000950cb5e9005808013f300490882ac08002330800373019291006e1c43ec024014049400900b0bc4000608004b10112e8806a080128f03006c8030c6b9dc002a2d9cc00006049df4003e0800fd900c06880480ae155500000880640802beb023ee0801808007eb002190802024df10000a5990ac004e5e6740001a0810bd7000cf480ba08000a73cd9588016937fa4001a080177b0038d8806002bf5800460bae04000e1d48300070039f30039808000b5080038f02224100e8144450030c2a6d08020a1ec3fc00ce0800dd5004bc88004080be790002a080260848f2f000074800a0892a970000c0800c08098c300e2f8802418000050800043782d610008,
  0x8080a5015774801873e9cc00840802d430054cc8050cf993400220775e0010e081babd00093c837208034c9002ee0803e080dd7d0013fc80460859233000228817402a570000e08008dd0a2d7c806a080e2030006c080180800061038850806e0800fb31b4d0c805a17768000060a6b5c001826009c000a08031450244b08038036bc0000a0801b4700090c844a031bd8003232910400a20a66243000010803c0803a4b009b08804c356e20003203cd0c001894f5f400304e492400846d4dc400ae082c683000088800a080069d00f36c800e62d2f8002a056594000a0dacd0004a0a5a340016080018d08001b705c49104080408600020198e60005a0802581001ad480400800c0b01d43c803e08005fb0048d0807608005d139d1ac801a0800337007e508046080f60d0002648042034f8000080d8430007e080038f0aa8cc80060801145433d48803c,
  0x800a8b00553c813e45587000ca080164f009d44806eb4bcc00018026090005e086ec27000024801e08002230289c88084049a7000f808000fb01d7a082b826299000040811c3f000b28801e08000d301209c800c08001cf02dd5c800e022468005ea1873400427b5c580060080002f080009d4b5989002a080e879000b34806c080050902745c80120801369003f7880060800199080033b03a89d00540827eef00020480021590500004624768001e032fac001e0513f0001808007d3005700800c0800115096bb8803608000c508001eb1102bd003006c3fc0056026b30000a11e0ec002a08009a3c4f15880a20808d8500054c800201c9c000220800cf1015714800c0c5f9400b608016ed0ea0e8806008479ed00003880280800035080017b0636a900540824d7b0000c0804809a2300026080d9f700010c8046bf26c800660d0a04001808001c968bd0481ee0800f5900e00080b411dda8002e,
  0x1424ac00660f4008001e080078b01a8bc801a01b8c800840801ef700b3c080060801565002d7c8232080002f080004304d85100e6081da1900026c808208014b7002d00816208016330066b4809cb505cc000e080189b00c3e88004083dec10000608032080033d005f44802a36f08800363f93f40024104e9c002a0381e000f619f70c019608003778be9788170080130700108881ae264ffc0042082c23d0003a880200807441001fb8811808001af012a988002080153703f6bc802808011c506ec34800608127390013f88020bff3d800ae064abc023e0511e00020102160007c08e4079000048817a11e76400140254440012628fb8001c0807b71000e7080660800e9b016ecc8068545a94000a08001c10a4a0081087e62d0002a080030502b3a4805a5def580062081efc100014c8018082097b0000f4834e0800329061348801e68b9e40088080139f00647480b0,
  0x22dfac0006040ec0001e08000f1013ca4801e08000c7080042501fba9002c0a0a30009408051c10002b881be0803d1b006bd483a6cba600000804c6d00058080038b004d40800e0800cc70026b480060804831001408804c640080026c08026290035f88190080033542070880146996200054611498005201c2b4006e2e2278003a080160f011e14800c080005908d75c80788d7a34003c08001d3cdc6d48098080038b18c1c48016080de77000138803803bb78001c05d240002008b60000c00800ffd00568080e80800a5700db308042b4fa1401802a5c7c01a4080229d00caa48044094860900001c80060802acd0492108034453af8000816b758003c0e4c20001834e29002ec080010f042c48829c080060d8db2a0806a0802f6f01f9ec8030b2b39c0012022f38000e0800b9901fec48004048eac001a08008dd00e9f0805a0dce7c001c,
  0xbb46400420800ad9005640800e080011b05d79c80b808017e906c23481ee01d7e8036ca65b0002580995b0002a8571f40046080067902193080140741f8001c080a17d00027080600801a93000bd0803c05cda800561f930c000a0807fcf017c28803c6b1de0009e0466b4003439d62c001816df7c004e96117000060802345012dd4801808011053aa784811608041f3000488803c083bf7d0002308028035700004e080018d01595480600804fa500948c80180406a4000e0800cfb344678805a0800577109f0c800a0800a49002070834a080240b000f4481ae08001370591608026082a3ef0000f4804854274c003a430110009202c7d4002a2d21980028614fb8010401d38000f4080546100580881be263e3c002802711400260867393000080807208001df08002e301f265003c14621c002a0801d0904ae90805e1d47a40024,
  0x8dc8ef000054803808012790706ac801e04ba2800660800f950e9234801c53d5f4007a0294e0001e1a37dc000c15af6c00460802e0708b0808074081aa290004d880368c3b1c00100800fad01494c805008211930000dc80483c16240028096f05700000c800cc3240c006208008bf07e4d0801c08006d3017fe881e008088d300dae8832c08000670246a0802ad740ac00180800d0f01392480060801ac90cd7b08028c77e80009c080015b080074501060900447dcfc0016e080048b007f04830a08009351316708026080016705350c8064080658f008cdc80020d2f88003a0801cc9000a8c80120800c950029a080180fff30003c165a6801020855dad0000b4806808018fd003c5c801e985a48004008002ab02c2c880060800ffb247b84808a08007d30164e880440800125080015100f641003c0801a23009da8817e08003d705e6d480200277dc002e0a1c70001e0282e4000826a62c0010,
  0x3a095000420269940054080085d005bec80120800fbb0019808008a84670004627f204050c08001d31b1e3480340809401000444801475b1f400123e6fc8003a04e624000c08214e50000cc804e03c870002c0846c8005eb71ecc005608011fb0ad4b080180e4d0000520800af3147f6c823008020b10933dc80400bc10c00320836b99000188800a360ec4002612e9f8000603accc0054109e4400a2083ac13000040808208c465b000084809e081dc0b001880802a0837a1d00016c81840800dbd10e1d480d4089138700004480604ac5f4003c08053630002bc803a0808fad002190803c052ea8000c080285102634080da08922810000f480a6080023b00c3c080f8080189d0209b08016080146b004fbc801a085b7d500005080280817ee1000960801e0801951007044803e080199705127880161276d401b609fcf002220800b3f03534c806002c5bc01a4,
  0x801c2d00987880dc0802e3f00174080084d29700232746cac01020803fad018fd883c808400490001888048083d5fb0001b8801608018490b490c80300800d8b2ece6c80542cc7e40044082cbf30000c4808805b29c0002080125f002288803c0801945010360801205ddb4004602325000840714a800081d2358007e2c57fc000608086cf002ad08012082380900007c80c4083d93f00036c801202de40009e08005fb6165348030080116f00bcb48036a7ed6800d804ea5802640803b7b0026c0817408000c108001b1052299002acfa90c00962252480004ddf250001878a02000060801a11032f94801e080191b189df8804208010690ec724800e3dab28002203b1e4006e0802d07001bc88010081001b00544880d2092ceb300002480f20801edd001a9081921818bc0016080465d000ea0809c080264b000618803008933c500010880480e37d8001209446a700000c8042,
  0x8000f122104080060816127001d4c80200330bc0006080050b0c597880280338e80006093371700000c801a080059500ac58801e08068c50068ec80a208003a941dc98801c08016690076208002080ed11005e1c80d0080006708000c70e80bd000e0801343005f60801008001b7080044901a7c1002a07a64c00960a41c00002432c4400100800443010d4c80c608000492572b080ce0800647002894803a08001b100f6008032083c9f50004fc80ac08059450002f480900838795000774836c081b9190002dc834e08007c92d8610802608000f10370948042080a3550083608018080136d01b770805e0803a6d00fa7480020800f430029b08078080013700e50080a6080037103915c8032218810004e1215d4005208003a9004fb08008031400001e06a31c00462142780090145a58010a0e2a1400880805045035f94803208012c10010308012080636d0098b48052080335f0053b880e4180c00006e0801393109124803a080782b001770805c,
  0x91968003204db9c013608000efd4dc188050055c780012046da4047a0990500220264e10001a080040fbd14e4800c0a015400be08b8c97000078800edd0d5c003008004939ce78c802e080563f00ced0803615ad9400f066270c006c21afd4002c0311a4003601a648004637437c000c528dd4002a020310000649d82c0036048108006c08492610001e080022dfac400de08005a7057a6080404a5aa0007a061954001808005ab02fc0c82b874500402ac083ffc01fe08003d108003f100e93900420801bd90067ac802a088a0d7000020803c0b472800340800f67021540809002b6200006080023b1417bc809cb8eb4c007aa156d8001c04065000a808181f90002a0802a0800e2705184c800209de4ef00000880460715ec006c08018eb03f3cc805408005cf00e6f4800640cef00018,
  0xbbe8a000780a8f9000020a033400581e0cb401a60da4d00120aca7500144bf5a780042125b7c0366038c780006080032b00e51c800408001d3212e1480180804285009594801208001f3007ad0807a6c3f1c0012080ebb7003ef8801605e97400c6080017f01b4e08030027900001e080013701245c801e26cc280024080006b112d40801e080eb09000f24801e5d07f8004a031804010608000c1061008800288127c00a80801ef7012ebc82aa08010a307158080b608015b5013f8481901726d400440807a110019cc8078098ec4022608012293c9450800c08052ab0064688038080002f061238800a0803bc30013748030080032ba7046c8078083dff100053480200809931001cfc81ea2773b0000e080232f0011d4801803934400220832b9900012080480800611028530800e14adf4007821aacc0046083bc800482e8a380018,
  0x1dc40001808a16d10000308014145f48003608011a7163c24807c045dec020608003590121d8812608050d5007d7481360273c001ca06619c009c5db86400f44767cc0006080006708005b3046081000e08125210001648006080524b000718802a081dacb0000dc80b20800257035fa080d2086f4db0000fc81b208092d7001618805808013870e0628806e08149c50022c4801e0a46f00034020b080012078564000208029e3003440801c031b7800263009d40042080251900bc08804c0295e0003201dac400306d411c00e808035a100128482762842e00134080305b002b2880c404bed001c2080014b051d8c8014073da4001208001a501c0608010b310c00038027730001c098637700001880320802e6f015794801627bb380050a5d5580112080079f0510fc8032a80a60002803dd7000502c8510000666b9d40022,
  0x8020270006f0806c5f4cd800bc42d880002a0801a030026448016080011b00d500800e48586c00066947780046082163100066c806e0802e01005530804e34c10c001c0800067dc268480a8086a3cf00017480b408009a9001b548060256af401340cfbcc001008125d10014f48038383f14000a083a8eb0004688024652890003208004cd038c5c800a2696e8003c08008a59ec82080680809eb30004f0813c3dc458005a95606403c01e3e1c02fa01be7000260801b73020f6c803a080047f71d930800214452400580801237005b5c800e0664600010036e400074080f8c90009c8800408267770001b080540800de5273e588014232c00003008599770000a0813608002e320b1c4804a06c2e000040219780006027d14003208002b306ed68807e080016f0a22ec8030155f9c003c35eeac001808000f10bddcc803008007ed0207748082,
  0x377c5800060808bdb001344803810c1d4008216df8800122c08d4002a08001d3080050300bc410024080038f0167888008025688003c0801087004c108040080438b0454b0803c0801a2303eb68803c039d80000c22b1f8001a1609040004080010f0898ec800808003cb3e104c80460807dfb00057080da080013d080049d0354bd01ba0800ae571bbd88402021d8c005a08003d1003c308074092ee73000038801c01b510000c1000011c2a4f880149fdbd001182359e0001e0805fb3002cdc801408005bf02299480640800a7b004e6c816e080094f0136c880d20801f9700d2b4804a0800115080016108cda10012088173d0000ec800696a2b0001edd044400540801885000b3c800a08017e10060788048087ee8006208f99c005208001391cfa40801a3ba4ac001e0805d4100ea10801e9b314c0120081e7eb00014c800a080b5ab00b34082900c9a60015c080011908006530112b9024a080051123667c8042,
  0x882309000028831647f0f40048234ef4001a0809a8b00d1a8802202381400506415fc0016080015b05e188803804cce8003008017e907d18880160800a75001cd480da1bd4080028175e180072022ecc00120800bcf004a10800c02338801be08e427b00001c8072116918006c08002570118a0804e0801c2b00a4a48016c624d800fc0800e1d0c4620810e08024dd002a9c808c0ed3ac012c4c2074010e58ddc8018606e4ac003a0800d69168bb8800e0807163005fec802851df14008a08002cf010308803e0801931000d6481848216f4000863d90400283eb14c00260818e21000188802e8929bc003608000bf01f50082780820e4b0005f080ea027bcc002e0812b810005a08050081c4930008c0805e0800aed27e934800e037bf8002202fdcc004e08016e1075cd8829c0560b0031808001f302daa080223e766c0012,
  0x107b3400580800a67db810c807235f9b8002c08007c30030d080704d9310002a0972cc02000d839400041a583c001e0950e800600800fd309220880721f9a3400e68a83c800a05a4188002a080079d005f6480500e0c5401c208196b1000230812608216f50005cc81720800b11010da08008080341900379080a00800115014b50803e084894900007c802e083a6a9000168801208001071ef3cc81040803d850006acc0840e0d9400fc024d9401662394c001ce07f944006c0804505005334801e08000491b7a10800808002e7086a8080540807033002ac8802e62aa8c00188654dc00a8081985f001914803e02218001360803a27016d348098036bec009c066ea40036080094d46aa4080400802a25001bc08066080015d08001fd019d35019e944d48017699538400180800e6b001c6c80be08008ef63912080440801d210020a880cc31e5000024,
  0x800409009a70805e081744002a8939a00068259ff0000a0802e2506afbc804a34289800100801c2d018b88814c0802795000f5085da088b4b9000054800c0802a01000bf48084b9ea94008a08005990b65f88080080009d0f63b8801017a79800ae2e8ce4000e5d26f00046097047900000c80560801d89027cc8800a0802cb3057c84811a08c9100036198abc000e0801f0f0724b880040800aed002ca0801a08122350013e48040573a2c00261050e00078080007108a610804808004a308004e1008d2100ee080022d1f9b54817008001d3329a648052080003d060cc0800cc0ccd8012e129a2401000816e050015cc809e14e0f001da44a68c022e0800d13002800801c01f008003c057db0001e0828b17000c0c80981078f40192080468b01d2c08024022ec8001043a8f8001a080051501c35480340800107015444802a08000fb04ea08801a0804f91009614800c,
  0x80721900f5a0800e080e77f001e5c80120800f7f00ce60801c099e58003608ec73500002480060800469005eb0803208016ed0021ac808434b3dc003c082a8b100032c800a6ed8880032028c3c004808098150025ac804208015bb017fc0803c0285c8005a48475c0090accbac0058080004705976c812e085fbaf00026882041c58e000b4040a380034080032901b33080140803b21009b68802e0809d3d0089ac802c080017b08001df1180f5001601fa580024080da09006cc0800808009250759b080546448b8000c05fbd0022625c14c001808007cd0035f4848208033ad008270800a0e95bc00060800101080055d01cd7100cc1f2ca8002a082a8b70000fc8050080007107067c81f2864a60011a146104005e081d20f0001b0802a0b645400080258a4001e056b100004897fa800080804645003958805a081c693001dec804608001a550a528800c0800b890325e08038,
  0x800133159830806008018f5006850806a080d84d002c6480c239b768020a01dccc03220397200038080952100845080820801e0b08214c806e0aa510002e080576d0002ac8018093420700000c805608032cb00122882ca6e527c003c0800e9b03cd4c80280802ba500186c801e08019330411c080a26147fc00360802329003f9080300800985001f50800808033f1000fa0803c0801ac91aff68800a150234002c080021d027c94802208c7bad000018802402fe50001e08005090a863c801a10c0c00054080107300d2f88054080023b05275080100c6c30000613ba8c00140803c5b04216c802267ee880008a3d2d80024080024b016a00804046ff80002a080065335ef2c812c939e04045c0800ad908a35480860cbb9000300481100034080057701d838810808007730740e882a0080f137005028806210afec004608054b30324488014040a800054039cf8001c,
  0x80074b023cac801808014e31e6dbc807826f94c00480800cf11d3c4c80fc07c26c020608f840008a5100140186080655f01eda0802e08a17bf000024804e2769a8004e080035500774c806e08005274c5e5083f0080110505669080420eabfc008a0803127047fa880d85be7e8000c080134f2864508028080004703c1e08012080011902a90c801835b5b400122251c8000e0811bc9000a4c800408001cdd4085c803c0879dd5000174802c0869e710000448046020b68000c025650027008016151cf35081a00800d7907007080dc08041bf01648880ba080003508006a106f0cd008408fe5c00240800551120ef4803e0800ac10040d88124080297500909080b408082fd00163882f416fce000383fad5000360806703001e4c800c080006d04f394803608000ad1d050080105636a0003c08036f7001ab880440800b510f60a08006080060d12a9b4806008034a5012df4807c0801c2b1075bc800807615c001e,
  0x8002b30159a080f4d89678001a08036530213a4801601a71800124cb0e4004a1818e0007622f5e4004e080006d08000df0c4e79022a01f2dc0162085a000388080233502d6f08012034a1c003c081d39500012c802a08001d3020a00802a2df27c00063827a0003206b1d4007008015c1004d04803e080b82b0003e0805808003350c2df080565832bc0054051ae400780801ca303b35480100801271036144800e0219b0005ad180b40046080550701af10808cb0040800e40809469005c30801c01c8d8000667701c007209ec5e300001880fc02661002481024a0011eb60ae4002a080062b02637080a80800df300a500805a0800cbb02e7ac80b40800cc7867a2c802a262ad000500800f0d008bd0800608004ff0069d4803c062f44001e08007570053f0800c15218800480805cc30003c88060080096b0579e8805e080e9630023f4800c,
  0x23f6c00640821d3f000204808608241a900026081d4048a5800ea08011a523c67480760801c990044b8806c080028300df20804840467000203cd91000a008000e908001371eb3d10060bd579000e650edbc001c6f771c003608014e70012608030aa6f40010808031db009bd0802c543868002a080240b007a4480820800043080006b6ae00103500884149000020802812cbd000364fc584002a08009490028b0801e0801bbf13d48480086f57a400ac0805b0f026bd4806213ca78006c3d51d00012080269f02ed54802a08005650efdf8801c08060d90278a0806e49b21403061994380082081bf9100014480a208069f7002370807e0802e2d00b61c802008b0e93000034801002a11400781118dc002c08069a30015ac80960827769000220802808099f100039080740806c77005908824a0407dc008608053ef012128800c08001b111d7d0801e08014bd09c78480b201a9d00098,
  0x3530c002808018a7009c2485d8161fb400341e254400080801e170039dc80540801583000fa4801e04a3f0002808169a50002a080440803b7102dc088040055f68009e08b93c002e080003d085e00807e0801ead11274c805603f77800c6080032b00b7ec8028080048138b7ac80023d5ba80108080305902d7b8803a080113905358c8006080134f19360880740800293071500800a09c7b6100000c8006446e20002a0805aa9002c948008080b8190036c4803008052610002d4800a7967b8013a08023ad00232c80340802b9700d59c81be080568f007b708046873534002c6f4274005e04de50010e0801241000d74804a30cb200016080f0470002c48014081f501000314827c2c5c04008e0ae138017c0825ca5000e0080c437afb8012217716c003408007d304034480320802e6f017db8802808020e700d4588002080050b0f72ac800a0835b07000300812e0807dbf0021048018,
  0x2431a0002a08012b9018b2480be146a300012080011b22acf4801208001b100fcd8804a0801a2300095c81b4071d0c01d6080094307aae0800a444a1402caa27e180062080635f001b44806608075b9000e08802a0805d470021bc80180606c40048572e3400540801aa7000e5c800608022670092e08018081c037000a908030080629b00b710801c080006708000b50cc589014008001f7080037701ede901ec3c8a8000640800d3f07a1a8802a0dbb34000e0e073800180800bc316d28880bedd86bc00140226fc001608001e7080028701873900d80807e29017d188188080701f000ec8815a08002e70e145c810e1267c801800812659000e2880380805a4d013d48802a080fe1d005ce4800a0800503859620804a0801d9f00a724803602426000640802dd30017588066834564000e247a500024085a1f100011880280800bf52ed088804a0251bc0072080dbcb000160801008000d30af80080620c4b8f70000048078,
  0x802be700a8e8800a080037700902480f803d28c002418191c006003efbc001e0800f076024d080220800679008ea480360b49c0002c080079f00e0f880f0024538002808001f70cb6b8802408be8d3000030800e2b9dd401ce0824b870006f882ca0a448c004c0814d7100014480120806809012dc88060080d631003a68800c0804d33000e10802a080147500df8c80120800fad001ba8804a27d664000a0813fcd0001b080420800d2d581934803e08004a9349fd0825808012df0136c081e60806d310025cc800c0800c950081ec804ea28ec0000a080017b01e54c80c003438c003c080013d059844802a0800dc91bdc208080080cea7000e60801c082a02f0003a8800c0801df501905081ca083a6fd0005bc80460800a49b9151080a20800f2564f08c812002edac0002080071f02ed3880520408b400ba1dde1001c80204c000140835021000058800a21b7240056080232900287880122fd674002a,
  0x2601400f40800727004c8c80020801b2300ae10803c080c55f005e8880a00800737011f5880440807207002c30802e071ab400f608030c70091c881da0fecdc012208038410024d080fa0801eef000bac80ea09be6800fe0800c41002f2c8028080158f0b505c80202b95ec007c08008830281ac802a2f7510007208002cf016e3c807e61c2900158080102500eb4080460349bc001a0800b15004880800a08005cf0037148032043558001e080f763001ff4800c080024b014b84800c01ca5400461e8af0000e080ca07001b2c800c3f30f4007891e7cc01360d9080033808111df002ab081c80800e8f2f6480817e98066400ce01d018007c63def00038166d8000645d88c8000c02b020005a08215f300029480500800c3100503c8046080025900bf40805408093190106c880300fd78800021d9a74000aa83a20006c080ba650024d88008,
  0xa8f6e400b0080360702829481bc080083322c8ac803c06fe240006021f20000a16e57c00200842c3100004c802808008e105bb54801a06f0f800700801b550c820880660800dcd00144c802408009a312c75c8096131a18001e09d9a4900000c803cbf50bc000c080d0810001a480482000c4003c213d14006c082b1e30000b480360800a1339c93080ce03b45c02fa13f3c0002e08a012100009c800c0419c400a4080006d0400848072080a6730090e0805202360400a801aae400200801c550a9ccc81f60800623100c8080e4022998008c08002c500a46080b20310a4003813b9ac001801c76c006408033eb0068ac8050175f4c00340800a810a431c80da093dd61000038800aabf804002a08011d70022b080780a9ec0004808067c1010e30809808070ed00710080ae08005951f8e2482640cae0401380f9d64002e100050001a,
  0x801f7b001028804c07d9100054025bd80018cc1d8800d20800137044634803608000610253688008083a8bf0004d8803a2b4664000c08009c709a68c802a0818b3f000138805a080415900257480082f5e04006c2108fc000a0803749016b78804a08002f50063dc802e7cf1580150687b28034208002b30f92348002080010f1e1a90801e080040900418c801e08001f30b89e8801e09dcd23000014804603633000e40800cb93a5588805008340ed000068802e0801b9d024b6480a808050a100087c810208003b90fa758814a08023ef001a0480f8080280300541480180800871055b4480120800b7b4d48608030d657c0007208021a101690c8034482424001404daec005e08004e14ebc70800e658c34002e08006df04903880f208ea941000014804008205ab0005948018956a240014090b0c036c0806b410006ec83122ac2e000161e6f24002a081039f0001208036080d559000894809c,
  0x215a80018088d3a300003880124a0894004e0800191080021d0391a9003c0ec890007808048a101106080c4099fd3b0000188042b69004015c08174d30004bc82d6080e0b7002430802608e65400f605049800343543f0008c08ff2f900002880460808945010644802c022304001008006fb08008230024cd0068216814005a0801d71004c70809a2f543401b20a04ef900000881de0800f0d00495c8012099fb05000018800e12007400240856c2100002c80063104080046082d2a5000234801e040200002c08016e10275c8804208003c709367c8046083d6e5000318811c0800eb948f860811a12d25c036009baa40060530854001609a680006c206a480018bef6c8004220763c000c081cbc70000e48042545c880054a6c65000140a253a100000880ac080529d000390811c0571a80258c8ec4800280804031032808802a08370930005dc800e,
  0x801a93003f6080200803b1b04cba0824a081967b0004748008080013d080064900bced0046080102b001170809008001b700b49081ac04c478002206c27c00120800fef00d3508056081aac500019c80962bbcc80010081c7710000a88074a1045002920c24e401e2745bf800fc0f4bd000661f4314003608001a30252f8801001f218008a0484d4003004ddb4002cb575e4019ed17710002a080125f06d8bc802817b2540012080181d132b2880660809bf9000bf4802a08a555d000018808408005d1040080803c110f88000e1a89540048062fd4007c0d874400184efdbc0056214348001e01c7a405a40257dc00060800b7b083e388014080970f005350803a080be21001aac8366283a100050080ae610001d0800c020f680058080017500aa88800c080048b59f370800802150000101ac820000c6647e80008,
  0x8032d1015d2480580808dcb007794822a1ab9d800e207488c021e087dd170000288046080030521fd2c80080802ac5002164802e08003f179edb080060800eed01359c800808064390207bc8018189f7400ac026a3c007208000e908003a9032ad900560800373011c44808806d0ec000808017f301a7ec80960811f8900077080e20803a1500ceac8060080009508046c802a080160900dfc88006080064d002c7c82d2080e609000578802a06932c001c08010a5009f2480262aec50002e01c71c001808690df000114800e0ecb88010c080df09000a50807808006df032a00816a01d1c4024c0803c890006f480d00804be901509c800e08024fb01809880420800c9518c8b4800402ab04006c031b3c0008086957700007c80040391bc00060805aa10214b0801a072274005a7f301803b439310000ac099cf1500001880bc08350710002b0800676d9ec000a09bc7000142896880004,
  0xe9070006e08750c700006480a24a5310017e08012470321248104080312d0287cc801879c24c005408009eb001eac8058080049d0486fc8026154928005208002c50176c480080808a8500d1b480d208013df008e60809044d44000286599d0001a08321a70000748040080e1310001ec806002ce14001e08081b30075c0808c08281150001a8800403036000960803605004a94807a080524300088082a42e150800a80808d410002b880b008018c1027478801837cfb8011e0631ec004e1c15800002080283d04c01c80104f16f400620803daf03a178803408000470b3d308174084ad4f0002e8801401f6a000060c3914002a08049ab000dc0801808213cb000110807208023bf0006ac80421ae468004e08003fb0692a4801e024ad0000c0983480024083339d000050800c8419e8007836a418001608046c90207e48080915be4019208000e93820b88006,
  0x9626c0012080036d0042a0800a05888400063d8fc0005401b8b8000608050e3018654810e0806df701ab50800808940eb000020820a081514f00289480224cfea801880805f990013d883e8c095b800f05160a800981c2ef8006008025010019b8801608008e91e6fcc800208006fb027238800a0372b40056080a9b100578880340800d01865380801808212db000750801e10f52400127aec50001a081a8850001dc803c9287fc0174080116f0bfbe480040800abdae89ac80b00ddb6c002208000892bf7108060261e70000208004630c35bc801203eb4800845eb7c000160941e4d000024809e0d05b800ac902100008c0803ea1001148807608002595ecdf4801a0be3880028a430b8002a16209c005c083857b0000f4810604b8a0002408043f10010688054145170036208004c731e764804608003371a586080020812c47000b448076,
  0x8000ef00f09c8032045838000608006b98f6adc8058080087105d93c800608000b508000d302c521001812a0b0000c0ed858005a08016e50043d48068058acc005209abf000320800d8708ac148168861b2c034c336a8c00fe04a2d8019208011c315769c82100544f4004643c728001e0832f5100024c800e08013270dd980800a081e7b5001614803802bb1400d208098b1006d48809a1e7b3c0012080028d9a3800801e14a8340066a337b80044022b50002208010fd00fffc80083461e4001c0345e4003202198002ac820ce8002e0800c41001554813408014e734df0c8010b0858406a2080002b08000a32e2001000c075df8002c542e10000408003ad003ca880b0085448d00009880229004a400085bd27c005a0ef060002206bf3400180800f4f0019d48038080290300ba3480640801d89037d7c801e0851863000048801a,
  0x800f4d045e74806a0331b0008a089a540128080045d03a07c845cd1ae5402a60801f49000bc8807e0801d99004cb4800c0802c23000604801e04d008000aa0ba2c00480801efd04127480066f5c88002a08029e3046e9c800c080c27d000dbc8030080002b3fb7cc800808032ed00082481ce08007db01b53080340820ce30001f8802a041afc001208354af000330800c080167502efc8801e0806e930024e480240800a9f0c08dc80660800dff00c0788044083235f000460806c0817585001e88800401ddc00096335d3c00800803c1f001d24802201fd70000608000a30aa49c80300802a5f00123c800e1b28b8002808e728003008002231caef8802a263c1c0006200a18007e0804faf025074829050d674000a0841f9f000168802a0803c3501d52c8026081cd2d000b188012083d9f90000ec805e080094d103f08806201bae402bc08010911f802480a408048cd0009d4804e0aa919f000008802e,
  0x8006f783254880260cd694006ab514a800a813beb800da080023b009efc803a12d5c000060805f5d00048c803c08000e9080026b027cfd006208016e50487b88028080d55f000498803c0968961000030808408002ab4afb088078080737f0014e881ca062b0c001c01e0b4003c19305c005a0808db5007bc0800204051400600624640022179808006208011ef00328c809a180002f1119c08032074c540120080189d00787480a0080019165715c83da0800f31005be8800408040250461a08006080ba55000324800683a738004408227dd00098080580800683041550827e904e2c022c67a6940024081087d00030c8030080116f0206048048082b6e500012c8002080191b00524080460875f40006049ba800380803367000b38802230374400aa0805dd30299e0800a08000e311af0c800208000e5044368801e080095f035494801c12197400021c11500192081437d0035cc8024,
  0x1c2a800360800443080071f003ef5013208000f102923881566175ec023a08006fb579c488020080374f00c8f880129525f4004019a46c003208000611fc040801005136000144580a80078080024b03f188803c023870010868a700031203c10400841731ec001208001df143e30806408000b3080034706be6900901e3af800144df0600078049b7000040804e2b007728802c62a47000100800dcd11fd90802c08008f901b59880161409f40102080052f038148802a08641cf00006c82ee08002f5009078803008003fd071088806c080026b027240804808090c5001650805a25878c000c080080500408c8008182e94005a0801f1b00076080b4080293f005ea8812a08011c5003a5c831a080078d4cb3b08010052170004808010f3396d80800806b530007c0a8ac800868ee17c002408003fd013d14800614b658001895ea38043208121b70001248016,
  0x80954b001b0c8006080031301413080780801a7d001bc080320809413007444802e0c9180022a0801633001fac811e080980500285080c607d634003208180000480472700198080134f001c4080c4124188005a13029c0012080003b08000e3339661001a082a7c100037480360a1d40002e08001cf00c1ec8038080007f080022d07e47d00100f43440002082987f000c10802808000c73bd00080aa0867cf700005c8016080062b00288081d4080f02f00031881face5bac002e03dc38015e0808ce30020d483ba0e32b8009c080052f0382a0803c7cf8e80010080688701b5588014080438d00e4208066b0c2240034062db4001e02abd0001894b6c0008408001b7d61e38802a08020510161dc806e02d1a80028029d48002a080c1bd000534806808274c70005ec8220086e8c7000024808c0b88b8b000004803402733c001408001250b74b4805e080263504eff0802008008cb1abb70801c,
  0x3cde9c0074080265905e24c82b61ff380001e3d09d40020090f903000044802e01c458000202738c002a08016390190308004c9523800a4089952d0001008024208388003636c2cc00fc080081509088c8064080015d080016703d7dd0060b2fb24000808010c1000e2c802808042e300e19c8110080094f0036ec80dc08003f500b8ec80e02bf1bc015435697c017c04d194029408bebc00e4031f7c0076475ba8002035e868002e0887017000084807208033eb008ce880060c1b5400ae080d44b0007508024c5fce80024080313904cda0801a0802f510004c480341579a400501beb8400700801da700089480440a5a7c00a80805917011cec806608007371ce86081f0084868f0000c0800e0e4b8c01c0080004703645c80660818e830000a881c413555000d808812e90000a0801207724c003c12e9d4001003a8b40054,
  0x8031c3014064807a08052e50038d881500a2f8801bcb74480026801d25000060802803059a54801a881210002804c4a000120a6e0c00361f7310000c54d2a80042adc154004e08001a300937880a4038a10019c35629800b008005511f4de8800a8d3ccc007808009fd6e06f48002c79af0009410f518006e08002ab3c215c80ae5cd3d0000608001370e941c801c09693c00247f974c001a0876945000050800a1e9ccc0008195664004c0535a4000608014d50045d8801408009a304af6080ee0280440128040834004c086d6f100012c808cd5e7ec005a033e5001a408000670f4df880dc08000d3c450908086080134527a6c48012061a2000068f679400460800fad006eb880c004f9980036372f3c00324cc798001c02c58000620822159000f1483d6201450001e,
  0x8a899700002880ea28bc2c007e0801e4f002968800a08001c901728c811609c9580004606e10027808001c108001c9018b21004c3203e8002c3b22d0005e96921c005608002f5007f288198092d2800d808000c10d1728803c050890020a030a34002208001afa7f598800608062d5000294804808000b504e27c809633a470004208038e1008094800608003b358740080600834ed30003c081ac37ff48003601daac000a06f738002401bf60002433ca3800381394a800fc08a0be300007081cc6af96803021931b4005808000df08001af03ff0d00a208005d10039608080080031d00a0a08004081f5d30005b8801a081cfdb00008c800a08a1b000300de6f000b40800a990148c8801a0809953000a1c80d81d009c0076081c6d50009488068081731b000fb8819808007cd02b59880360869d1500020c804608223d9000600803808093b3010270804608e774900003c803c,
  0x82076700014c80280800305006a14800c0da8ec00320800101019ac08010080106904b1e0801409440805d69aa57c01d245efe8000808027b90564388006080332b03bfd4805e0800a9f003db080f008009eb088a70805604037c0010087bbdb00012c8012043500000e1433d400120801b47002bc0805a019fb4002a0800a63004ac88030197828003a08000610800469037b8500180800f67011964800804b2e40034045e94001205e3f8000e01eb44000a08b4f430000a8815208136db001ad4849c08b078300006c8078080b599000984845810e73c002e229e3000620b9054001008008590595d480060a30200030daab40000e096b5c003002a904000cb2b65c002a2e75a80004447b70002a9f83dc000e080467900052080a008032350887a080a897eb10004e08012d100cfe4803034743c007a0805293000e60803c,
  0x8019b50014b880a80812f5b000258803c080095902b98080c8081a3050002308124451c68028806e028015c0421e0001a0801c8d003cbc80400813af30013bc8020279e440082080004f080010d03c7f900bc08000e308000e5012f51020ea6b4ec00a80807e79007fa480260800b2903d1f88048148438002e01e174004a05ac28004c0fb760003ca4e99800540806869009780802008000290ceec0802e0800c5b67938c8002081de670001a080600d8b60016238621c0012081636d000208803601edb400c6094c40011e0c0e4c01b2080b0e90039a0803a90f18c00305b029c005401d184004233b0a00450174000000802f7b000ae0800fb5005d448094080177b0026f48042033ac800020834255000104801c1dcdb400e01198e400423cce78002808000b506eaa880540808441007290801e055b3c00020a6f0210000108012,
  0x80026ba9ed24800c08001af029434802402e9b400766028800074080a3e1006b78801c08003371eace0800c3142380030033588002612abec0004092cf4002608002e701f1d8806aaa856c005a0c99c000660800815012ad4817a19ce00004808010bb0b5ef0800808167410012a0800c053098000a0a3c14001e081245b0007f880081702e8006608000b50231a480725984c8004608039eb00f57c80123934c8012e080029331488482b20801615001f78840e67ecdc00f6080044f3155c0800c0800e210303b8803a020cac007e0800047080009d0bae8940560809995004024801e08025f70005f080b4080a1b70023c8801c8143500018080ec51000180809c0808e2500da88800e08022f701a224801008121eb002f3480180800b9900273c800c08058c7000b4c801808005fb0031148038080052f0075ac802e5d6fd8000805e0b8004c080205f00cd208042081b8db0000b4802a,
  0x800b1b002358809c08007c90691e0802a080ecdd000aec80265ef88000640800089717618803091cba8002c082a49700040080580823b0f0002d0804801adc000020d8ca40096080136d004f7080103347d0006808008dd007ca08022574d1c003649ff50008a59fb8c004a0800cb50aaff880b211c72400d4080078d0dc544805e07608001141bb9e801080802821021be8835c08005770b3ff0811a480bfc003a043f68006601b77400a201eb5800d8038d4800e048f298000a082a9850000fc809e0801b730080988018080c4a5009fe8805407bec000de0803d850006a480a245f5c0000a0801a230018fc801208001a30ca2d880c8081c79f0005c8800a0800f535f4894802a16cc50005a10ea2c000835ca8c002808001370dc71c8036042f3000260c3633f0000048228023a4c00e2080034716c290803008000c70135908482,
  0x21ac8001e3969240144081f859000f0c807a07c550001c2f1be80114080012557723080140800f070b88c882160800db7002e9c816804a7dc00fc7487ec000a02f0a000420800e3528a94c805416dff400920805fe300073080ee0237cc0084080061f00b07c80c60800067031fe08006120c0c0014081ea0d000af4800a1500a800c8da3638016608e0a4001a08019ab0011188024032980004008012d1067800805615572c0186140228004e0800e87003284800a1922e8001e080060700a4ac800cc5dc84001a080e8690002308004080fe7b0001988054026be00098b7287006cc1c88d800049be8f000120800bcf0c4dac803e0848dbb000130802ec1bd440078080229f01d0c480140803445010784804608000e3080031d01383100202182f0002a08004fd080059f00349d00040a6fc0b00000c80020637900076080d9b5004e548006,
  0x80049d0f4900813e0803023008f54812adc54b0050404939800960801e0b00132c80e02dc52400220803b450017588006168c9c00681db8dc003c498bec004806703c00100800ae50016448044080022d24da0c805e0624f0000208034c9009824809c1b5ecc000c086ea11000134808a08005650083188054042ee0003008001f3047740802439a6b800600e26e8003a080a1ab000234805a080ae05002f70805a0ad351700000c80800803fbf000514800c080077309796c806408014b1001524805a0802fa5005718800c0aee10030645abcc021e0800277006838803a0800083b7189c8002072790004e08077f3000284805208032b30059108008080432700086080fc9959a80046b4102c003008072fd00597c803e035fc0002a4a594c024c080c4570005b4819808009714976d4800410155c00243217bc000e47636800840800269080033b03b7510004,
  0x29f400044086517d00026880ac08004c10448e0805a08010f300102c802c081c5dd000cac801c0802f6f0296c4803e0801c2d0053e0824a08005b300632480c20838b6f0004288030081756d0009c88028170bf8000607521c0032b8e6b8001e08e5640052080a5e9000168801808014cb0c3318801808004a34b31f880180806209023fb8806208018850a10a480340802fd100e34c801a5ed518001e0806ef9000b14801e096aafb000020807c085a265000048806008003fb237c78805033b428011208012cd003e4c8350080137b01e67c81de080033d23d1c881b0080f341001e7880680803d1b000f088018085932d000038800c083eb3f0000508012bfd73400042a88a4000c080ea6d00417c800808000a7080017f03b945001208055970024b8803ac52a64005608065c5004d6880b408076b70024d08036771efc0082080c655000120800c080143301a658801e08d93c000e08007f7121e50803602f63c0010080004f080040f0b0d3d0032,
  0xa8e880096080013913332c8008c3f74c0012084eac3000118805edd817c007e080cf6500519080fe081c0510008cc8180d43114002809da34000201ec80005e1cae740096295c08009c08000890497a0802c3867e800100803dab000bb880900fb3b800260804f7500325c81ba080049310b85884640800313064f408036080058f005b24803009fefc006c080f06b000b0c802208010f1009af8804e0800f5b00e40c80300801a21018444801808024af007af4804208007f74312088056080254b0167bc81320800737985288822008037a903b9b8800e0801345002564800a0800a49009918801a01d5dc000a08003a100eee0800608246b50006cc80a205b230007e407ba4000e042c28005a03335c0028080806500027c801e02602800121f746c001427fbb400162211c00012021534002c0f0a0c002ec4ff6805f00c5a080064,
  0xbce46c011e1e5d6002ca08009491957ec81aa080098519720881320800029080003d0ef04d00300a998a900000c80149030740016080022d054ba080322a58b400520800fd945ee3880208ecbe8001c08052ff0086a080080801cb502e8b080540d8718002408001754d9360801e080134300e77c801c07fdf400b06be03400060802b4f024e00800c080024b0b26a88048bc1dd8009a035394003e0806cf5010a18800c0800ad90ba4d08012080059307a42c81362049000044081f325000ce885ce0802209025b24809c02e7ac00260d862800180801e0b00801880667c4fa400b2080384700feb8801208000a3031bb480201f6aec001e26fa38007608003a1080050900b70d000803152c000a083a069000228805002daa80010080df37001998805a08c3395000024804208000e921165080200800cc70e3cf0804e10b4040018080022300caf481800800eb735b7bc800c322a440022,
  0x206a3c004416744c005803e79c00bc08063b30015dc8108080024107981c80820804d29002220830c080013702788882780800923001a4882862896140020080b9a700169c801cc53334002a439980000203502c004e08015250bc4a08042034324004603f5d0005c084158d0000c88018080214f0012288022080062b01497c800608001f700f3a8804e852864006e054260000630d73c011803b76c00e608004d58b87a88174080341302765081b608008e1096af48090c2da34037207afc0000a0800db70045e48012080332f03466880420800a6701ee7c8002080025f9ca400804e89d034001008005290078cc805408160970007d4800603411000c626f58c003808051a300055480240800851018154801c0800713004e6c80600801c2d004b8480020800167278530800a9dcfec00125daab8002052e92800460803aa903a41c80d208010a5078ac88206,
  0x4d490002008003f5013db0801c0718680078084122d000078802c3129700418080008906cd80817405fe68002c0802197046cc08004c329e800242dddd0001454e1e8003c080260f002c308084040da80018363098002e1fe6cc001418293c003005b5640036080017500aaa88024080028300aa8080480e4a700022085e8050001bc800e0809efb0001d080342fb188003008003c78cf2688078080016704f878807209b10c006208072e3002030804e0800e5d4246b480180489ec001c08002b30ccccc805012a64c017a0807dbf0021b882ac08011c506484080581f1490000c0806f3d005f8880a808003a9b4ceb881b2052e1c01bc0cb56c01247a342400c60804f87003768801e0601ec002010c4bc002a0836b810003c8802a2c0284000a03b64000740230c8000c0801bd7003a40802e080236300090c8060,
  0x8131ed00123481125f42e8015208069d30002cc80100812077001434800e174158001c01db5000260695cc000a08001072a4bf0801408043bd00aa98801608004eb088fa4800e080038b02c4808046080100f0433bc8176221b48022804f9e800a008001391573688030c42eb8005c0ae56000340b80980074076a30003608509c000a08020e30032d080d808169cf0028e08024080e7170001988054026df0007201f85400440533cc044a080058f00eb3080be080029531cbcc801a97cb4000a0080165524e400809008000df01a0a08032080403f00190c802e2ec1a000420802e01004344801e0800b470529e0802c0800dc95f76c8801ec8ecb4006a0b30880030035b680006081cc9d00014480ba358158004e08017330009e4803c0302c400c86c0ba4007e0803199002948804e2ebebc03ac0800af100270c808024f4dc000a,
  0x6cba80005424ce1800280801f490015a880aa08005b3009bfc802e0801bbf00d338802453499000ea080042503ff9c80b008001853f014c821c3a8bbc011a0808c0b000d9084f20802b3100091c8016080002908000c715fea1001830a470002403de78001e08001c9015504802aac6c98003e080ff4900077c803a0820f8003e027e8c00300c499c001c080ce65000f3c801e02dbb8001808001a310348880302f8d2800600f1de8000e08dc4a700001c81027c9b88019e039244001c1163ac00120924f000080800949c4438080700802b6d0367e080120805413002bbc81a04fd44401de08001190b088080120c92ac00080824acf0000a48010080993b004fbc801852e4440038078ca400300deb6c000a080229f0006a8802a05bbfc00365c2c98000e081a80d0020fc803a0805b670074b8810205727c00b6081f1dd0000c88366,
  0x8000df080010d017cf5006205a200001e093514001c08002f5008a0c804a096e9800184cab78000c0473b0000c08000e301aa9880160829a91000084800808009eb03415480345fdaa400240800be9001464803243eb08004e08021e5015514805e08001a5080028d01a1910038080e2d9003c80803c08303410001d8808408012730014008136bc68bc018e046ad800422d3574041a100640008a080006108000b310ba25000c0a84ac00464f9c0800680969980040079f98004e084f75700003c8104080b4b50003d480e408004eb0054bc800a0800511017808803c49f440000c0804043000ca8802a04d85c00240ec2ec007e080049d00b79080620a88b402e2167c1802c801fa28007e0803d7302985c8018c37b54001a100bb800240809073002890805830df20001208008cb20aa44800c080531d00b94c80243d6d0400b44c83fc001a,
  0x800d1300ed34801c080029504b864801208366f7000708804e05aaa4000e08002cf110c80800a099aab500000c80122797c8003602d51c005a023058002408011f50299a08014080874700b4c8801c24498000aa0202cc00160800101013b00803c02f50801b0064a580336080033d1c1604837808208310000cc804e08003051a5d10804e080017b05b6ec803809adcc00400800e27011fc4807a08000830800371086831000a18000057a744480080805d6d00040c801e25e89001080c8440000c0801a03007c58802401ac20000c080a1530019e8800c0800c250f2510801c0935c7100001880120814b4900030c803e30e498003a062bec00020800bb701f8a0801e08002a5009c1c800c08377090003048042ce3c180028051c480014040b50000c0806a3d000b98802a0810fd90006ac802e01ed9804da08123d90002f482760b4c1802d6081a2730001ec806e0802beb00c7a0802e,
  0x8640b8006ca1284000521a25e40012081f141000708802c080074b1982608010123900003e045fa4004602da38001a0800265bfc48c801e12a678010e0809acf000a84805431918c0082081a147000e40815c08013ed000f78840e118d4c0384081127f0002348014094a51100002c8138080e17f002cec800c07496c0030080094d002c9c807608068450024d8800c0801ec702e590801e1fc8cc000e792c38000a08001751117ec804e080003d080049d0d77d9000808003df0d69488004517ef0001808000c5364380808c02f048004c08001d3080035502211100080807ea70016c08048080452b004cd0800a077b2c000e14480000780800fb3001990804c080025f03a158801a82f6f4077412c13c01e689c170003008156910001f08010279ab0009808000c508002a5087fa1002a08381050004dc8028276594000c1f5fe400a875468c000808081c7000b2c8018,
  0x80020b0818a48058066a44001408008590038a481da0800805006ce080dc262c3800420352140008080006709beac8024080785900331c80043bb68c003608000b5738b28809868c728002408000ef1e68608214080036d10603880140800d0f004fd08070022c500044080c3cb001d088382099f8400d408021490056bc803439bd9c004e080b6ef0001388084080072708af90806808002ab0053e08028081a2bd000bd0800208011ab3d5e8c8034173034000c08006c5915a2c80800ea32c001e0800419437810809c11d7e8006408007bb00993080d408002230350488082032604005a2d00f0006e25538c0018489034009c08002d700b98c800408035d50217a4801e212a4800307725a804440800f290c570083420800c0b001cec8024083dd590001148044c65c5c000a0df218000808051890028788054080014b073e20806c184a18002a9620d4004e,
  0x66284001601e0000020106b4000100803f0b0004e0800c080a6f1000168800e0802ab9001214803a08008db001f3880380800a8b427d38800c08139910020308072958cfc009412fbac02ae3c240800601191980072080012508001cd016a0d00ca075d5000e60800de5026264826a1c7090000408003b9006138807409c4c000460800ac195fd8480840397ec00184e6fcc003c0a70040026591aa800a60811fff000c24805a041ce8010808068170009488002081c495000f948058082eead00053480020831c2d0003508028080047f0077a0800608000e3010fa4804e297df8005c153740001e0804a5700710c804ea5ddc8007e080685d00091481a20800611021018800c02a4b001ee15c4fc01d208032cb00ccf0809c080012504acb880a401e7100040036db00002080032b04d60c808a080004708001bb034109002e02bddc00ce080006b257380802a,
  0x5589800160855e4002a244308006e41e9c400287d3e14003c08484510000cc801e0801afb055d588018050268002a5d6a7400a8080150500273c80d40800223080037701a5050018080016101f03c828602bf200356082eaa500007c81daaed0c0004801b710002a080a11b000d1c8118085a10f000174804805d9fc004e0800017735480800208071330087f4800ab174b8001402b640003a2042c400089eed14005a08b00110000288028264738002c06b36000243efeb800ac080035508003cb0117c1000c0843c630000a880300800a970510d8800c080006703267080060803bd702808c802608005fb315d4880880a49b801a408012b5199c8081f2080b91d0088bc829a502488005c02f2100048086c6af0000e080300805281000640811208000ef12794482ccc1d0a4001208090430009e0800a08012fd0036b4800c080690d003cb4801e08001074d5d288026,
  0x80940900dba8801e0811a25002ab480f2100001f08000290c717900fa0b97e401ee21b6980466080c1ff0012fc8066080001d261fc080128e5e0400440816a810011548046021498001a0800bb9218d8c800a0fad40000e081260d00059c80be323aa8001ad3429c0132080063d50c21080b40c7f88000c08026350014b080160800859075f9c807804b8dc00440471ac0016086e6230000c0801434c31801140800a6701a590805804a640000602c73c000816dc2400100803fcd00633c800c355f5c00082d9b6c005208006d90070f8802008019c7000db8803408016e5188190807208709b70000e481d004a51c012a08033b9004128806c0800ae702cd60807e1a229c001208006d30036c0857e080134f00195480360b2a68004208001b10094cc80fc080cdf7001414802201b2e80012067d6400142f2a0c001c080042d00f6cc806801b82c0006,
  0x6a8e700140080a07900055080e4894b3800a60cacbc000e08000ad080018506c1c1008415b82801205ff4e800d808102290030b8805a080096b068fbc8082061b30009c8a5a48001808047bf00874881b60dfe0c002a242928001a0803cd100f01480a808031a9031a2c8088089dca5000024804a020b40002e0814fe7000114801e0807e6b00277880323e24ec006cc7936c00822306580006815f6400149a136c007008002230079a48186080931f00115884ee0ec42c000c07bb8c001808002d703fc7c809603336800484187c800307c6858000413518000200806b2d00034080460807e05000edc813a080a8370092c080400803af303f9c080424ac28c001e0800653020a00804a0540ac000606d96000160800e8735bd1c8026392d8800280800841002d48800e3e01ec00b208006ad00f16880027a620400a6,
  0x8986801ca1ab7a4024c08100b70019dc8096124580001805c7d00064066b28005ab9aeac00da217ae0001c08db6d1000078801808001f30120188014b0d53000064bdf8400166b16180020080348b0084e88040cead68002a080011b0115bc8018022cd4006e082a0fb000908802e08000ef080011923c905000208074dd012578801c080036d00d3e08002034b1c0016080024102a150801a082e7350000dc80522d2178002a02be9c00c61fa7d8000808389930001b8806608001c107352c808802b524021c022e24010e02bb780360080002b4283b880120823c5f00102c802a0dc7400038032b700018063260004208035bd006994801631ecf0006805ffe0001e0801b83003f04801c02fafc001a05f00800420801d530010dc805a5315c0004c0800083080009d1484590078436f98016a081f99f000724803a,
  0x80036d0235b4804e01caa800366d39e400307d92cc00709db0b400243312b400ae08015113758288134080040f00c67080cc1f5f28003a48e904002408117050006e4802c08154ed0019fc80c4080027702c9dc828e08034d304a580806042c9c000505bace0001632e0ec001e3c25f800200c0bd800b4047f30001e083cead0000448190080006b08002cf02205d01fa5a7c40002422eed800220bb8cc000202daf0004608017e1008a84802a08017d5001ad0835c0aa15dd000008807e03940c004808279a10009ec80a2081a1a90011d880340800a21068fa080560800d3d0088cc80647e3bdc0008081535500055c8022081f3030002b8802602c95c00ac080e125000354804408005e70027c4800a08007c904e8b8802a081258d0008dc813e080266900ecb882422bcccc002a081605b000230802202124c002615bf2000160807dcb002f4c810e,
  0xacb6d0016c13cff8000203afdc00b40800b510147ec8024,
]

theorem S0 : RSFrame.seg 52999634000000 52999634997596 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000451454010115454115500015514500155551411551514514514110415414505514514504554514514404555514554550515515514514414515555554514554515555514511555515555555554555515555554555555554555154555555514551554555455415514115555555515555554551555515551554555555514555451554515515555554555554555555554515515555555554515555515515551515555555555555555545515554555555554515555554555555555555555555555555555555555555514551555515555515555555555555554555554555555515555555555555515555555555555555555555555555555555554555555555555555555555555555555555554555555554555555555555554555555555555555515555555555555555555555555554555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999633991808 0x0 D0 7551 = true := by decide +kernel

theorem F : RSFrame.finOK 52999634000000 52999635000000 52999634997596 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000451454010115454115500015514500155551411551514514514110415414505514514504554514514404555514554550515515514514414515555554514554515555514511555515555555554555515555554555555554555154555555514551554555455415514115555555515555554551555515551554555555514555451554515515555554555554555555554515515555555554515555515515551515555555555555555545515554555555554515555554555555555555555555555555555555555555514551555515555515555555555555554555554555555515555555555555515555555555555555555555555555555555554555555555555555555555555555555555554555555554555555555555554555555555555555515555555555555555555555555554555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999634 * 1000000 ≤ n → n < 52999635 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999634000000 52999633991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999634 <= b) (hhi : b < 52999635) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999634 52999635 RSData.cov b hb hlo hhi
