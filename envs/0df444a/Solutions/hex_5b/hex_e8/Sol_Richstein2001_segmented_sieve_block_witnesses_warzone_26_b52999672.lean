-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999672
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:31.116081+00:00
-- url     : https://prove2.me/submissions/5b299379-25ef-47b2-a2d1-1ddc2fdfb5b7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999672. Every even n in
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
  0x94a6c007204fcd0032207332c0086080009701e980816008071f5017340804a335f8400400800713a05f24802c02dfa4002408007514d747c8064038cc4019208059f50005a0801408004eb0354f8805e057624002608042d30196d080243a46080052081eab50007bc800801fa2400a0080016f080026501da3d001e080691700094880c0080066504db98800e080014b0189dc802e02b9800050086ce0010e0800d3d00d2dc831808029c300559c81cc080013301542c80a84f617c006c080a5d300e5bc808c0804f750022cc80540b821c002a08153550028c0807e0800fa7048d3c801808048b9010ec4800a3cdf80002c075b3800ae06632c0012052af80076d337ac001e0802fdd001c8080780803bad01521080020819c3d00178480184b211c001e08068450069208024089b480004080b4dd0009f080120814c2d00098480300803f410308f480e6080017f00988094c4,
  0x8001b1080062f009935010808001c12e0ba481f80858a6f00005c80720800d6918b3b0804c5047080002080838f00071c805803c5340078080521f02c4b4801e022938000c0801039003a20801e0800e2100747c80540801f0f0159848006085ee670000f0802a0bab640024081651300024c802a0809aff004ec0806e08023bf06c4e48442050be0002001fc6000060801945036e24800408009eb00197480921e4a98002a04b8d4005ecaada800080542a8000a0d874400b008007ed006ebc8064080370302175c828a197ac800061531ac0012080181d0a3d48808a080004774287c808236cbd000360800eef00dadc804a1aa55000402df030007815bf40006008013bb003600802a5bdc7c00840800f0b0034a480c00800959b559fc8038081f5c1000f8c80d2080103f12de508124080235102ac1880380802a130014d88060082c3db0008c8800408003b95e6350801a6bf8540054,
  0x81634300213081202476b00020080280d03427080a8080007f080030506de21005a0312a4000c08000dfa1a7e48058389154006c05fd540042089a63d00001880140962a570000208036322f4c000c092eb6900001480460800aa9011670800e7ccb4c001e1402e8001c085e00004230cb34000e3942a0003c08020ff0034b8849804f10801ae098693b00002482780802b7b010144801e0800581002990800a0801ba700477c800215581800168e19f400382ab80400181ca6e4003608003b3091160804ca0ccf8006008003df3fc078808a082470900066c801a080021d44bfc0802e080009d02a15c80300dc74c003c5ca7d400205609b400180803901001da480120da2180016080b46b0008c480620d1638005805a438004e0a074c002a08032ed04837881e2093424013808000bf0205dc808a086f2000b42b49d80012,
  0x242280002a13899c00e4080110b00dd9480260803805006a188012128704000a132f60001e0800095024bf480382ec18c007cbe1e74001e0800e7531c20080240801d21152ce88050080055d024ff880ea01c54c006a0800773003e7081140800223008fe88014080052f060d6080b40801fe100df48805e03311401dc08f4f0900001480702096f400b6199d4802e2ab983c00823118b0000c583908000e04366c0084080009d6b4b44801e08026cb007fa8801c26bf80003e0807e7d0002448022027cc0000803c1f0000616b154004015bb74002a05b41001081be640004a2a05b40058080f7310006cc8014080307900f334801608006ad01f00880124edf2c009e08d218004608028d9000dbc8018080016117c9ac80bc080dcb5000e24807c0e75640032082f1b50000b880400c7ed80036addb0402ee,
  0xd755880016081a35d00021c8054a0dd24000eaf49c800467c9f14015608002594fcef0800e0826a3d000544801c0800167db8c64807e023220000e1e17bc001e08108ad0016d8806a950b5c00380800c5f00af54803003560c00281196ac001a0800c2f0518e0802a08015f7001504800429dbc4004a080028194123080cc021e78003008002ab021ef88190121e4803cc0800de709a080824003e400015808012410080b08028080223902e500800804cbd0006629599400340802e2d008fc4802c0800191066884803c080699701e69480060804717006b60800408199370001f8801e037944001802f73c0038080207d0012dc806a5c1e88005003ca88001e66523c0036080420500862080040800ceb016818805a7ccfbc001408002dd049aec81c02172e4024877f01403a808354fb00049c8076080013979629080147f6af80004,
  0x8026150a11a880840801ee309f2a0804e080074ba2c02481f20802dd300a920801808016ed0e8b9080148861a8000a4a55fc0012080335f000c308078080036d6697208036447d4400140800d87123434806008010f30022c4803408001150de6b48038d45234000c08277c100024480e80818d57000414819802010c00082f440c019208020b1031cb8807808033d3002ff8822808004a9006ad8811428d2c0004202357c004001e2dc00020210e8005208013c304df7c8056080eaad0010e8807c080285d02e8908062092fcc000a084edc100025880201872280012080722500238c800a08016cf0032a080a20801223000dec805abbb07800300820b97000078812208566290001f4803a08000e50ecfd080d436a358009a080038b04b51c80f60800035080031d04acb900200fba88005208066b500375c80323bb60003a6c0c7140060080fe5700063c803c1ac49c0036089610017c,
  0x80143b0409408066bb8a5400a608006cdb5b288804404fb200016097be40030080016701116c80ba11586002a80495d0003a5e664400260516d0005a08036d100beb480ca4ec918028844d79801e80a5d88000608016eb245aec80180805c2f02c69c802a0800907001fb8803a080068561953c8002080d46300172080840801d7d0009c8804c08005bf005f40805408002ab082f08802609c6f5d0000148022aada08002608043f903b0e48064045d740060121584003e0881fe3000028800401aeb00008cd3220002a0800977015d648028a9083c00540834e490006b48024b0ec7400320a5008007e0805b1f007b348028080289f0444e4800c77a8c4003c06209400269c5680003a0855fd90001bc82cc1d9f9c00ee02b4880110261ef800f60872f6b0000dc81200e8fc400162653e000142525d80028,
  0x80083f015d5c804256a2880012026c94004e15ea78001e080035b00ea2480120802ccf000b8880c801b388009a0348fc001e086e0f90001c8801e080078b29d624801a080098f03b40880c40814233000cc0810808003cb076dd08228253aa0001404f94800400800a1300cca8800617fa8400141382ec0040080024b062d2480122a0ba0001a0803929022fe4804c091d317000024801409cd3c003008009c7001a148006be3300008805ccd0004a0339d400ea080095f05a268800a039e3401160801093002f08809a08011c5147144846408001f303e66c807209dced300000882b81a0a080048052468001c080d3eb000db08014116c48002e0803a4b000ccc80540801a931070dc800208001e70217008034080127d111c18803201aa9400340800565082224802408031d501d8bc80621c3940007010b8a0006608029d500584480060346f800a4,
  0x801b91000ef080161264d4001433fd9c00e80802abb01ef6c80060807ce5003420801808001190221d080386161c00060081d813001a0080720855b37000044802a0800d2b03225880d201ec1c0046130128001e46cf4400260800e9b001c30804c0805d170030d8809008013d90f268880dec63f540098080025f080039703182d00dc08003cb0046a48294080018d0300cc81a4080289707c224809e2dffc8001e66d924009a5ccec8006e080139d00d2d480060853cb300019080300c8510003c2b01c800220803a1f0015e4803808000c51150f4808e14da98003c08000650bb3508072080312d0026dc80420802033001ab880201f04a8002e0800287723fb4802c12de7c018c08000b30b48548078130cdc02f40800305004c8480f608008f50051b88270080534b0283a8807e0751fc001c2a8b14000c082e8f70000b4801e08002510217508068019ea000180805921001ab0800a,
  0x56107c002e1a7b1000540800b1b73a808808a0801459008154846208009710146d080804a2c10003a080060d0058d4800808051f701558480040800985008c7c801a08001670576b08064ae8d4800de019f1401027637b8014a1f0ecc000e12e84800d01a8308004a0805c0b007bf480182434240046080a105000cd8805c08470e100019080183985400090099d393000020802a08004cf0c2efc806c0800fd313d0cc802a080146b004ba0806c080560f00b0d8817ed6313400205314cc003c039a0c028862429c006c04319c0040080035f0ac44c802408002091bfccc800e080022304e3988010080089b0398b8802a080032b3398ac803c0801e2b00e5ec80fc4fd7fc00060b413800480802be709328880e66050cc047e08132eb001680802679db94008e29d7680002258af40006277a380004053a00001e0806cfd0003e4801a,
  0x800fd10054548018060e040032bd7fe800340804bdd0168f080480805c3302d660808c080335b007bf880240802197003280808e0ea9fc01e2080073719fba0804208044ab000c5c804208007798be988805e09538bf00000c801808079c900152480440811eed00071c8034d3c9ec001e06df8000480804ad5000bd080ae0802c7709a44c800614a198000808001070d20b8802e9e682c000608007095e34d0805408003fb0256388054080648d00e940801e08006b91312748032bde960001206331c006608007db003eb0832204b84c01d008035ef015b24802e08046b1001d70800e180000b3db9c480fa08006cd039420807a0803a5105585c810e0e1b9000a84f028000060800da3302a948058080d9ff001e9c8014081afbf000c8c801e23b16000a07e52e000480ee7100060039990004a08017cb0029e480301766d400464cc5900030080002f6a4af080a8088c26d000060801a,
  0x802a2500584c803a080006108000bf031531003206e3e4005a0800757010a9880285943d800020c067c0046080085d35a0a8800808000a3080038b07ec09006c08007130a22b080d608033730755dc80120802329097f8083c008030d708cd00812c08058f102a798844a143f34001e11b188003e07995400100803b110029dc80a20a8c7800020e9abc00288fa2ac0012080058100d98080080800be90105d0801e08000fb080063d01a72d0006826fe8005a0802c390012bc80c626ec48001c080adff0055508002aecae4000a0821b9f0005b8805c080001d09fc20809608022a300f0c480bed5cc78000818ca780042080051100c6f480d8080276d03ae3481d4080062f003e2480f608006d305dda083fc099da8012619b01400161087500008080834d0002e08070058e000024025878007a08879c0010094087900000c800608005cf2ae8c8807808040f700a0f88006950b140018,
  0x8033ad02752c805e0800fbb015b88800208015d71c86dc800608031090015b8809a0a81440024080009584e25c803c0800b4701cb24801408004453c986c8012badf18008803148800243a3b3000080802fab004480803c210f6800340803aa5001860806e05152c017a080afd50001f0801e148ce4005208003fb00af50800e08046d50065fc803c323ca400288921340062080dff30009c8801007f458000c08002572cb9b0801e0802c2f003cb4800c22f5fc005a0800b892916188062085e8d10001cc8028080007f3a21a4806e11f2d8009a02562c06260304e8000c08001373d478080360846bdf000044802e08021730064c8800e6b2f64000a080040f005718801a08016392e480c804808001cd00a22c808208000c50f114080200800b8d043e8080ba08017c900373c8082081309f0027d8808c167a1000ca08d45c0012080e7df000348802a0800445009a8c80022cd1a0001e,
  0x85d39100003c802a67fdd000020803401001ad4802215d878000208006ad09bd348046080531d004b78801e08339f10003fc80180801b9d040674801e080078d0560d080140835a6d0000588006c9bfbc000c0806fd3012e5c802e0800b5db13dc8800208003c7216b14802a08013c3282650808808015410bb74080b4080413b0031c8802008163750001188022080b6b3000b4c802601ad5800420875c5f00002c81b03a5674025208012c1001580805408006c508d62880960800d3f00472480522bafe8002a146d0c000808001f70800241020ddd0094080271700141c820c080150502a7b4809637d1680006159d94002e0800223028dd080420d4364000e0802b7b002b1080880802a9d047d6080021ba894006a01a538002489af000006080ebc0002080058f00395080760718a400444858ac00460800125080067f00f5d1003608079cd0001d480661214280030647bc800a20fe4cc0590,
  0x81baaf0002588036de20dc001a0803db50007a880460463d4001808006ad111474807e080059935ab108032080456102867c80ae033970012a099dec00120606a8004808004c1005da8808a0816a77000f3c803208033fd00b3b0803025add0004c080d57700121880181b358800503ef81800400804a5d0123788056083bff30000a48048097edc001808005bf005fbc8616033990001a08072ef0020d4806a08136070006a880a408060df001280800a0800233140b14802408022910064ec8006431b3800200808d9b0004a8803c3dff60001c71eff801260800b2d0cde3c809eb5c12000120807f1301700c8012080acbd0019d8800c0bd7400016024abc000808002dd5bda4c800a08013190ce4f08050080008b02585080760635f400380bf3d19000004806a08002b30067208018093c2cb000030801a43590402445def1c021c08057af003c3c80860801fe70108d08466,
  0x80036d18e3a4803a99fdc8001e30a2fc00a205296800620817585001a3c80100800f29006e94804a027e90002408019ab000bf8807c2a9b1000c0080ca5b001d10806e03e8dc004870702c015648ab68038808009890040c8803c14a3900024080f3d1000558803808001df0b0108801e080259d000e248028080244d0080ac800e0800d8d73c7f0800a080005908000a70665ad00540801a4d0008dc81f40c22dc002a150d88000a08178a30006cc809608008c3002e6880123ba0fc000c080137b002094801ecd6860004a07d15c00120803e11050fa880640b33a0008a19e27c00980227fc005a0801169004a18808a825f8c001608017bf003498805c080224f000a7080060806023019e4c800a08078830078f0806208063eb0007ac85b8028bc40010342624003cc15bdc003608019330051d8800c080025100a080801208002e3034cd48050099ff4003a,
  0x8023830c61c08144080e8a50052d8803c0245c0002e080486b001e24800e08021350030b880240804e19000380802e0802add035de48006082156300007880840800ab50025508050080002506cdd080105bfe3000f245cb6c006c08dcc4021401faf401e801f24c0004484764002408005abcccb4c80e00279dc00ac02de0403bc0808687000d0c8018080aed1002a8c80280d03d40012083013700028880386f8e280034100000d7b4440803008001fd00fa20800e4fc4bc004e09de68007659cd54003204ede800660318bc000a0800cc7082ed88044107ef000220800cbb1b58748032080063d07bba8801608227ff0004a4826ac211c8030008004a30163c8801408019a901ac20800a07cb3c001403cc94003a0801d4b0bb470803809728000a80808f9900341080824604ac006e080006b0483b0807808aaa3b000020800650cda4000c,
  0x80014b00f63c80b0080083308008e900256d0028081736b0000b4803005d564004208003df00ad58807201f5b4001808000c7080035f055aad002a0801025212520805408003b3089568803208003f1012104815a080010f08002ef023ee101d0081abff0001008096046cfc00660800167011378819813dde8002a0806c2b00b2ac801c0ab628900000c802a159ca800e602ceac00340c58ec00300281f400120800133024b4080567a6bb4001008027ef007314803c03d4dc0072b75c88003666fe4c001815f9cc004201eee8008c0810d1100346080520803ad500120c80b60800e1d047ff082100800265094cf0803403c108001a0819085000c14804c029304006808018d10029148070080162500a44c800e080358d0055d0802e2aeff4008a0800059080008371fdc140982d81b0039a08a30b5000054803e080cfa90004a08004080080501eb5880181562e800060471b4006810000650bafd48006,
  0x8001f70ab800817208277c300006c82d208072a300662880120801b3700aed4802a0813f030029008028080a231000b1080120805d67007464800c1de9d40054081b1330009fc80180a994400140802239004dec800c02719400240800a13133b34803a08008e9050e20802a0829dd90001a482de080060d17569080240800dcd77d008805408001610144a0801206aeac004608017e900117080de0cf03c0090080009703bcdc80e608015d7005468801e0806155014954802e0800829001e90803008001fd04d3d0805605cd940046080004f08009230316f903bc046c60001208009eb0055e480120801ca500b5b88004057db00036080003505bd648060306aa4000e083c0590001e88006020b040108080159b05122c80d6080033b00f9c0802a08072c700027c807e0801741018e708044775be8005e09431d700000c80080824b65000154806629c3f000d23b95cc001608021af015c008062081131d00022c804e10000178aff208022,
  0x801b6b1c3398805a0fc35400720f05400594059448003208106c900071c802a060be000ac0803aa9058c0880506498c8001e8bfe2c00240840429000064803a372570001a081370b001e7c8042082a8db0000c88028082a839000078801408001d306af4080480622700084080262900cfc8804c0800779004290801208406a300024c800e080038f014b30805a080011900dcf480780800bcf0020b4800602e5a000160803d3f02018480fc15c33c0152973ad80018240058015006f8d8016c1c3d70005408000a702c118808647434400d09ced0c005a0869d1500016881440800115080028707fe6101b60260f400080801f3900b6bc803c08001eb19e7f4800c08031210259c48006863608001e081e71f000454804006f95400124c3c680032080df010001f4801204906000b80bcb5000620830a4f0006a4806c081731700016c80e2080402b0007b081e8,
  0x8004a902ed54804c08000a33b772c80320803b89020b78804c08126ef0000f0805a05bd4c00780d1664000c08023330049a480080567ac00300836bb10006c4800a0804417053970800e20ebac001c041eec005408000e91c39a48012030810009208006f1003914801608142190001e0802a36285c017c080122300ceec8168080017508007db00c5ed01c008005170a4c0482420802cad02588082ee089323500001c80c40800d0100492c801e83e3e0001a04bb5400120801ddb09e60880be0928b2700000c803c08023dd02f604801e0800313d81578805408003f101b7508008080a1b7008b60801ebc8f0400582e6434002a080020b015ae0801e2a34ec00140800b9b012b9c802a76d918001c23d390000c0819b3d001698802608004cdd1dcc4800a41dd6800020341b400fc087f75900012480220803b5300fe288018080274d0fa878801a43424c004808dc66f000014800c0802e37022bac806a,
  0x74e6900048154c6000a8080019908e5d080160801c4502e074804e20e158003c0802573003390800808001b700a600806008242ef000740803608035bd03d294802e98d978006008001330226c8801207877400c2155a70033c2fd39800e80329280066028d1c01040c73ff5000004803c080a3210003a4824a300000736c5b8800c3b29b0002a0914d1b000024801408011270013fc803023d19400e4082f7d9000a64807c1227fc001e6807480018080d8fb000d0880426530ac001817ebe4000c0839f1f0004ec8044bdc91c0036081aaf10000b880340801c2b05b26080061cd61c002a03a440007408368bf00015880360802da90014e48370080136903f23480e6080004304f6c0805ad23cd4001608114010016e080180801b370042f080aa13c0b400100800b6f001f4480c608000ef158c10809e08002a10f076c81200800d0f0015ec813008008dd157bb48038,
  0xfd8cc004e0efd18003c08055b10007b08042079a1c0150080098900819c80144a905c00123627a000160858d6f0000b4805a870000003004caa001a408001bb0229c88020784718003608000c126342c80300e23cc00c408016a90028bc809208000430800167118b210178083985700069082340be03800080802719000bd8801004195800ae0631ec0014081f00d0004dc80ba273b6000240800e5d0017f88012080285d0041bc80880800e5707806c80020800df30028a0804e6141a4002e089ab1d000018800e08019ab0050e4802a2a0008001e08158ed002d8c80660800ac1004ed08010080a459000510803e080024b00c4048022085b6e500003080080802065001ac080700807895000360814aa7baf403f6080010f080013d0da221002c0800827001d68802e08193790004bc80500cd45c002a0801e2b024158801e51a61c0156b9a77001b0082b500006082e74005a,
  0x1033a8003433d2f00014080843b000958805a0d4f2c003a08007133294c08012c3e4b40020da67f4003603bef0005a08008f50022f480540802b3d00a26480ca080024115d38081e032f6400068087a2db00011081e4081b4d9000dc884d4080004f045180801e12225c0014081c9ab00031c8024190b2c0054031d84004608027b30a57208008115130001003ae900032070f6400228acfa8006e1ed2a40012080289f044318803608035770009a4804e088f423000040806a080092b00aca48054020754003008000c79dc4ac8030081aa6700068480aa25a410006a080078d002a3c800e02b940002a7fc7cc0048080569b0087f48228085b0f30000448088080084102619c81520de6c80034180000b89535082780801885002b008132082629f0003648048080059f006eb48048080807700020c80a00800445088d04803c0f762c001436fcc4001c,
  0x80045515b7e4807a01ea0000520246b400240801885000a74800c68e50c000e080015d00b62080280802da9002c7080961420740086083cb0b0000588054b6ecd0000c0829af50006f8830c04ef80040c08007cf0509888002080062b00280c801c08027af002b5c80ea080093500487880720800a81007d04802c0202b400b41c52cc00420846517000110800a080281300444c803c08005c900315c802425b6e4004e08001d33e3940801204653c002a080009708004cd0297d900ba08050770266f48018024564003209145a7000040801c08004d51530d8800873109800600509a800420809faf000e24807208000471beb7080e20803e290038f483ea0802fdd000cd8839608000a708000c556672500320803865006338801c080094d0026d08024073278001408039e5027e0080300806ff1001e20802a07a374001e051b50003c022f1800ea01a254001808032b7020a64802e0800dc71170488020,
  0x1efb7800064883cc005814de4c002a1252f8001808034d3000768805431b840002041828000ae195afc02e608027a70008e881da07b09c01c8024fcc00a424ae2c0004080b98d002064800c08004cf00b25c805c333464001e04091801c2080260f00300480660b61c8005e080095f001c8c8018082e6b100051c800808002e30320b48016080134f0219c0800c0821fc10004f8802c0f5630008212df8c0038a4995c001221b9f8002e0bbe240074080003b08000430fa25d059208000670800265057991004408023ad0018988010080021d6e35f88012055cd4000c0802e0300d794800601c3e000080800175dde1f08130080bd71001d70807808000496e1a8080620800ddb02e054801cc4c1dc00d80c4704005ac8016000380800407007df0800c080006103e1c88030dbe36800d009037800500805675011678804208064930004548040,
  0x85431f00002c801608216f70006308032080020b0523ac805a0810061003628802e6879b40066080015b00e070811a124494062aaed7b80024080b41300bc4080148a8fc80072080232901bc2c8096561c080024080e6950064c080246a38e800760d608c003001f19400203647fc001008002590364ec806e08007bb00245080ac0589f8000e080037101613c801808000ef19fafc8066080032b064f00800a5c619c000e0801d63005c5080c42c0088006208042e302dc7c837208019150d8d6081fe080018501f14480160802b8d020478803008007d320a0a880080659f8000416f50000060dd3dc00020299f00022081e2bf00048c807e0829b090004b0800c19450800260adffc0016080010f01b1e08024a81c380066080025f06dbb4804823e9ec00840214ec00a808095810002dc8002080803f004360818078aca000160809c2b0001a48026,
  0x8175a3002124801e0801b4704c500805c089e443000028800a045a7400a208012b907f3b080fc209598001a28d5ac00e4c80d14000a03fd98003e08004a90800959003305005a17b3a8000a0782940054667d4c000608002b30177f080120a8526f00000c8066080009704b00080200c9c40000a0392940038080e6cb001a8480428c7718039c342b8002b83ba9b00040080d2b30038d08054373ba80062080a41d0002e4805e0cde1800180829ff5000108802c1819a0003a125304001e08009ef22ecf08018080010d03c60080263de6140042026dd00034080051502cbc880f008572800029a9e5c0006066ae8000601dcd400100800abd0538a48012080aaab0007988110080009701af18804801a61800340800f070632d080300801f990045f080d256a9cc002602a760004e08052c30021f480ac08004450115448098,
  0x801d69001cb0800c055fc800140511d000280800bcb002760804816851000382b6a20000418d8a800240800cf78d4b3080560807b4f003424801e080119b003aa8803a08051e301c0bc8020927b5c00100801d89006144803608002dd00a968819a081714100086c839c05364402f4080e6e300104c801018449400180801ebb181c74810e0800eed0588a8807e087a06b0000b4801208096a7003498803603c48c001a0974f8000406b9a000060811f3900084c804a08002bd008d80803c0800097080028d0a0539004c3daaf0000608009a90a6e54801e04c368001a080ab710001cc801608013430093488024080006b08001cd0604810024019e18005602fddc009409289cb00000c802c08017a500475c802808020e70065ac8026086bac50000508124546fd800264d6e940288a8ae3401da408bf803640800029067890804408001c10407d8801e0822bef0012dc800408049b500162c8024,
  0x8000c1080026906278100ca0802db3052e84805408080210002048054050e140008081ac150002e48016831360009e0806b9f00049c808e4cbe88009692a294000c0808af1001b3c80380801faf01697c80120800191009e50804c0805dd300067881520c7db401180accef700000c812801ba3401a8c653940048080186700a13481ca0806f6500f200808e0804ea10006fc80600d25dc0048080016720be3c8002080db00018601a20002423ed180010080042720c088804a1209c4001e735c88006a2f970c0020b03104001605bf38001e0800295053e2c80080807c49000ee480520800aed70f7288032080026900c61c81b408002d7031bb481701f6b640360232f24002e0800683002bb0802c080d0ab004978804225e23c0010c85ac4001a076700001808031c7024eb0807808024dd01ece080909173c000fc080215f01790880b2026dfc005a,
  0x800d21001c20801e08048130347c4802608006df03e018801608000710a46648206080046905ebe0815a08003ad0198cc804e08000df080019107b9f100d804de2000180bc37002e208008590059c4802008081a7000374800c08608e30000c48004210924006e0359b000043a35a8000635e44c004a0812c1d002608804e082d74f0000dc8076082480f00024080200817ca1001400802a0dd384005ab18288007008f0095000018807408008f534c51081da080175d000bb482520823add000178805e0595d400085078b4003a0d6d280084080023b512bb080300803e0f00a3b08024080632f000d3880420800e1700bcac80200a9b94006a82e870000e028aec00e4204b4402c801f07400840a45c0300000c801a10a360000c08058d30104d8800a27bf040002249670004229af04005a080130d006dd8802a08023f900ecd480c0ba4964004c080281b02664c81a6,
  0x8002c508006cd00b319001e40b91c00120801139000cf8802ac4bc9400b2080003d086880803608017330047c480300800737021fcc801e0800e5d02ad988050654b08004606fdbc004808003b9023b5c800e0802fcf021ce080d832533002980456c001ce08000830c1d04800208039b30011e0804c0800f7f0dbdc88074a6de6000061a3dbc002a133dc0000608f62fb00005c802808000f1080040f01203d004808006df05553c80c608175490000a881760834bad000094813602ac300150080269f004890800c71a7c8003c0f12c0004a7c916c000a08000f1162d38802c0491c00016080dff3000474800803326c00180800ce500a34c808403d9fc00060800f3100424081c20833b0b00071c80b808009f700933c805059d22c0132097d12d000028811a0804f6d008414806009708b100002c80543bd22c001cd0fc8c002a080017f3b05e0801265a5f400d2080bef9000348803c,
  0x8c1ec000c0593e400180821cd3000964805e080223103cbd0800631d6f4003c080055d0b7a14801a08003779aad08809a080062b83829c802c61db9c001e039eb0004c03dcc8001e0801e4f001df4806e08006f1005560819808017e1017ad080287c3ce001ac331058002802398801200825295000a68834a080035f080043f0090c5001e38cf980030148f2800ca08b627300003c801405aa3c006c080023b07bff4801008003df00a0a4800e03b708006a080011b01260c800608a4933000078803c0800de7042ae0802008039a70174e0803c9563d8000609161c000a08005f3755c58801a186764003a080314b0146a0804e080065b005e7480e4036e64023008003f504790c802e080854f000480805008000c70620e0801208006bb02fc0c804e1dea2000f004aec002a6080011b080031d081f0500160803bd7007ff8801e04446c002a080013702bc9880326d0354001e,
  0x7f2cc00120278b800240801b5909432080180800283657510805a1cbc9c0024062754002c04672c0046080220300a4d0803c0314b8007e09eee5500000c800c2571b4005a38eb90018e08300c04c008015c102e9d4800e080043f10a5788052d3110c001429fbe400184daf8c00060819201000370805e9774b400ea02a0c00036241f5c002006ea7400047112ac00420805d19005dd88036084b1e70001ec80201bced40036237a10005408002f918e8588010080d2f100301880740833eab00014080a00818049001e00801405b568000a08020630a3f5c80202fa6640052265da0000e447374003406cc3c006e0800233a43f8080be78288c0032080006104682083182983700364082598d000078800c08002bd00d23080440d15d8001ed4047c0052020c28009c01fad0006e,
  0x85d0c0066080878500bc688012080f0a90020ec800608221b10003688034284100000c16d298009608007610449dc807e22134000069d419c0054096a2bb000024803c2bee4c00d8083306100048c816414871400dc26d7d400260800fe902f638803c08047e1006f2081ae080004705dcfc821e7d6158002802230800080800683057bd8802808005990800623002bc9001e73e5940014256fdc000c080fb3f0016e480665705b000240800167012da8816c01fbf000aa0807bc700065c800a080150b170508801408008051c9ba0804c046c6800180e10a800064744440002080061188e938806c0ff1f00010080020901785080321cd23c012a08005cf0b5c38859c0805eaf0132a080b408348ef0000e880720800a570024ac80100896689000114805c08005030413fc800a17bc68005008014b108e6e881e084a32800182b1798000a038b2c003c,
  0x1e589400e208057af0088b081e60803c010048248420080922f000564802c93c96400782deecc001c080164f001404803008016e511c5ec804a034a90000a08002937e5d0c802608003cb0800419005591002a08047dd001a748018a0ee8c005a08092bf0035a8801008b7997000018801208018a70012548014080beb70004e48052027be80068080ea6d0004488036080481900a3c4804608001cd09f6c0802a0801efd00089480084782d400fc0800d4f001b14803008b454002497a69c0066211330003c08a1417000028805a8a72940012164de0009025bd000030080509302b66080281eb4f002f6080007f080018d04e22d01600811543004d1c8066080089b005c288026080fe050002bc804608001b116f800805408000251de488808c08000b5acdfc081d441544800fc08003fd03db20801c08027c5061c6880120804e370070448002379340008e08002bd023e8c80ce08067e5001018814858c6f8004a,
  0x8000c708006110174e50014080541102c9d4803c0818dc900157c805a0a08e8001c08090fd007950812e03d3c4007c02d9fc003601ed5000420d62b400120801471000d6880560812dbb0006dc80d2080244d004b88804009e448003e080021d3d2cd4803a80023801565103b40006080153d000ff0805c9d80f8002a6a9bac003c084d5bb000074802802172c001408211870004cc80368654d8000c082ac7d0005f0801c03169800500e19f8002a5b7ffc082c080041b0369b4800c9a998c001a0800455537320800405146800064e404400840837ca500045c801a0800f4f0241f0803408011c306f1f8806204bddc002e1052580006081cd1100137480320802f6f000e388048081ddbb000278804e080f89f00017c8066b54920001c080006b08001c148b689002c0800b03037b10803c65e1f8005e0971c41000024811a0801615020b988054080080f0225c08026,
  0x56f12c04260804d59015b0883d801be78001c4982a0002a080001710e06c805001bd240004083ff55000054801a620bf0002401be68001208003f100397c808e0868909000168804408022a301a62080040340c8002a1e8a3c001e08006d30220c8801e0a9346700000c8030080112d0198e4800808003d710140480220624d80042080007f0e88b4801208b2037000030806807c120001020fe80001808014b110da30807a6d222c00040ae60c007e7f26a800620414a4000608005e70c6e388004080634f00198080e408001a389776880e4080095f21d8f080f09f6b10002a01e29403480dd43c0008080095954e13483524f88e80014080095500725080420584b40012080059301b4a8801e0800e3b01439c8028084246700036c80204d0a4c00181ab75c00180828d350001b480600800c6d06811c801008001bb11fd0c802c080041b08005b3007bed0034,
  0x80060d002b50803c0803995009468806c080125f43afa080e40ab1f8003608ead3700006c8032080028d2729988024080016f052a80800a88be040044073ed4003c3534ac0072080babf000cc8801e2197f400880425940002039d780094080005377d450800e0886477000044800c198b1400420800af1003728807006ce88012ec656d400a60449d006d808001eb0f0ae08048080013d012870803c92a648001407a150001e080615b0039dc800408000bf1319048036057cc0001a0801a2300efa480060e09000082069504001e0808b5d004a4080080801db30037308052080102501f7dc801e0833abb000390804a1532b4000a08262390005b8805047f728000c0dfcf0002808350770001e0802a1fe63c006208027d1042068803008606d7000088802408015671f4660803008003fb00c500800accf3840026036e2000120a0b4c00b4,
  0x8000c1058d0480481dfcdc001e08000e508002bd05a1c9001203071400261379f800ca0357b4005008000f104624480720801867006aa080dc080008b14d558809e01da1c0006081d3650009e080ae0800dd34cf42480f619c04800465f25540024081cf0f0009cc805619679800ca9367a402b2c13aa001400d7f60022c080d4810006d8802c170e70002a0808c3b000e6c8004124914000c0c8424002a0803437003a68804426b4200082080094300a014804809255c004e0617100002080fccd002d2c817e0800e4b0d503080440663f800f605683c0006080e6750009d08024065f680054b58bc00018023f90008208ec70b000024801808010f100642c80660822ae9000090803209554c1000034824008019970098bc80400800425006e94808a08080ab00cb58827c083bc11000060812805a2500100080049d66bbb080483bea400048,
  0x11c5fc00760913a49000030800c0800c5f0040f8804a08004fd026864804803d9640018b9bfac001c73e9b400660800e170011a081c80800a1f00b130804a02986c001c0800d2b029fdc802a0878c4f00009080440800d01248188808e643cec0042080fa3f005208807a0801efd0950148456137138031e072434003a394cf800860c3ef23000004803a2a3438000c08026ef017ee080620987fd3000014808427ebf40066258088000413fbc0002a0800bfb00279c802a716388004208116b900011480140e373400160803c6506b940800805d8b0004688c9d40066080065b0023288048080023308002e3041449000c084f6e500039080185b6c80001802883000ce0383e4002a08003590d02a08030080279b003d00820e2e125c00cc04a0dc002a080037103031880feddccec006c04127c040e81f268000408001f7091e008006,
  0x81d15900015c808cad69440034d5ad04019208000ef05ddc8820608005cb5d8fa48012081780d0002c880280807d8f000498800e09b34af00001c8010801b4c000e0808465005fe080a82007b000ee0ad634025a0800b1b001f4081a8adc13000081ac960000661987c006a0800943011b8080680801511000b50807004b690002a0a8cd7700000c804208004c703e2c880b008001f7511478802e08001eb0edfe4800e080016f028f6080102ae400006c17aa680056080285101bf74802e08001a308001a5009ba100720805b01010adc80ba13738800261683dc0006080642b000a70801e08004c1057d94805401cb7c012470a10c058a1cd470000a7b7d1c00147ea8f4000a080055716cb60801a080538300cbbc807c6aa8a400900bff9400aa9a79c0000a080012500e304801a080811900119880240803199000bb0804208002570fc47c80040276840014,
  0x800755a24f74806e45c9e80198080013d773b4881368aa674002a08002d7006e58801208003f1080048b009dbd004e080006707a988800697572c003c0807f5b004194807408001910c8ce4800c19667c0012080076d15dc4080b408013ff009178808e080cbff00015c807a080b6d7005ff884500833cad000098801016ca58004a46e67c000c2556d40082080013908002330235c900267f52bc000a085b949000048800e080289703bfe4805a0b49680058096708001812ead800080800509013b08802416c9f0002808f760000c0803e870016f8808414358000de080118300bcdc80aa082390006a0802f8301b2c483f60cf270003202a524003c0801c3d0093a48018db8a74008408053f3016594802a08009a900a978804c0725d0001e080044506d3ec80360800a930029288008080139f001b088016081884100044480600869c6500008480146c18040040b3c4e40024,
  0x3bccc007c0a2474002608018fd055750806654502c008a08017270b9450803c08007130b72f88508080184d0025f8804e08022250078fc80020800313046258808a089fb5700004480be12712800ce08001b7047d34807219fbc8000c12cc80001208394330000ec804804b9ec007c08005110075fc805a080119b4cb2a0804208a593b00003c805c0801087006d7c80100823939000504804208000ad027e40803c09368f100001880ea085675f0000cc804a030560001c02c53800500800b8900d4f8807c3b07f001a05b649002aa0814cff000234825408008f95cfb248126327628001208001253135448036027fc800060800fbb0d99cc800a0811a4d0009d8802a0801d5d041cf480120c08a0009808086d1003d30816e080d3a5000124800c47cc3c002808000e90800377032c1d001201fc38001e080061159a6cc802a0818283001ab880500800dfd67491880040804e19004b908036c3f4d40018,
  0x69c300054080024b03a608802608004b107c65481840a6fa4029c08d498300004c807e3fe48000101195e000180800c11004d10800e0543f400b808016c303b16c800c063cb4006c0993c9f00000c80de76c5a801ac0800097080009d4f6ca1001008001b70800517008881003608005a70032ac8008081e0c004e080abb90003b8804208080bd00cf4c80242a2efc000c080ce7d00268c802a1d11d0009c040ad80064080016702dc30844a081fae300129c80b40810c69000354800201e730005a0842619000064801e084c40b000140803c0922baf000028800a759f54002003575c005816317c000c4a2dac003008000710281f483a20740b800140804751001ae08018029650001203b17400240806b8700056c80400961cfb00000c800201a6c0000a080009708003a101e7a5004208010850190c8803608182e100014480a4c06acc003c13cf1c00227286280062,
  0x8004eb7c5420805019b2c0003c0507580012083c1e10000f4802272ebe00012083d6930004ec80360801b9102181080300802c2f017c708044d0e2d8011a08021490aac8c81e62a432800ca0810b5f000ce4803208001750a4bf080363b41640010a8ab9c000c03e3ac00120800095080020b02cad9022a22b56c02ca080033d08004e10061c100fc0800c5b06add88022080097100a3448012ad72a000126b33ac002a0860d6700010880146b08c0002e0802bbd0070ec80245d01140036080008308000950933310098080059300370080ea225674004e080b7950019d0804208000ef222334804608002ab06b8808018c2be9000e4084eb80050335f6800280800059033c48800c2707800048080f3050008108134a2a2c8002808006c5002a78800204c42400b2080156701179080921a896c00fc0a018cf000014801229a7d000168b2b1c001eb2edc8003c,
  0x8044f9027d90801c507948002acb2704000608001bb00aed8803209f5ac100001480720800d1f019570804c08001e72080c880320800f6b002ecc801c0801c3d0101ac803608003a1008fd0807408fe90500003880fc0800427049f708172081a9510013ec802601bc400066080567501589c8036081374b0008d8800a080016102e5e4805411ddbc005a0800fd11cbc7880546faad00474080010104e3a882244cbbc00012aa2de400160872d0000e081afe30016c4804624b1a8001a080079f003d54801808030950013fc800a081aa4d00051080ba3bdd8c00260808a490014b080520af08c00bc080954b000a0c80060803dab001048809017b38800280801fe10b63b880480811351000438806e080008907510c80541c2d64009a08032990040508002023d3400548240bc009a01a490039e08788a100013c808a059980006a03e4b4001870eb4c003e1288000010,
  0x807edf0078b480860803be300abe88018080022323d8c8800a01a214002408008410a69448044269d4400ac082e92100009c80a403de7c002e1388e800080889c2d00003881009c79c800140808885000dd0810e191f5c04da08018c71e46008144080092f005be8801c080021d0fa44080244d3268004208c7645000024801e5920c8001e0801b05001cbc801a0803bb9008f98801808c638f0000388004080003508005950494710056b635f400220800445014760805a3840fc006008021970045b48012080142f0a60388024080068500e1c080200800be903868080a2053dc4002e39a1a0005408026ad003ee8801e0800329ce9a0c80245858dc00480800bf57c10dc813e7a158800380800ab50306b8803c08002c508007550086c1009a5412b4002a080051b0044e8805403e19000bc08016a902c408802a57046c0022081ecc7000180805c33aa18022e4afbc402704a3ca400de,
  0x19ecc00900800eb701c914806603c0d8000e2f4904007e0823b0f000130802405b2e800480800acf10008880523579cc007208000b3b7d110803c08698d1000108805a0802ccb0032ac80c08d93fc007a08007eb01ae70806603d90402b80c3d340118166df400802e6994002a126d30001608089450135fc801a08002570099d0801e3bc5b400707be88c004e485268004a0801ead02dfac803008009ad012afc81ae12d158010408022f7003ca08106080cb03000324801a081385f002ae0804c0800cf7023178806e080aceb000bbc800a0801b9d002958800e42fa64002208069430207a8808c080082936896080520814c450001448006080050909e4308086069394015008099310009ec80be237558022a399d34022068a0fc00ea080230b0571e080200800419acae6080420800fd11311f4800c049ea4003c04b4ac0046080243d0ad4c0804e,
  0x80dab3002358803808008239af4d88042080621d00094c80040263c400260801ea108be40801c07447800480a9428003c02bb00003008023590a42e08072080006b080007126f7550194d7addc02da0b9e2000a41a7fc800887ec378033013bbe80026080a3d500061c800c161d64004608000c5080020905518900240dcf5000661ef444007808002835877fc80200839cc001208033a1071f30802a0805a5b0018a4801e0820e0d000d408046083a7e3000414819a024e80013e08043ed003fec802a080011b0378b0803023ddf0000603b6bc005208003a906306080503800002d07000c01c08031ff01dfe88158024f58024c1e5780001c08019c711548880ae20df9c0084092c22900000c80780d7e14021808006c5003124803a05373000143fc1580066080010704a34480700801dd70015fc800202f5b8005e0801a7d00b28c806002c01c0054,
  0x80010f413508807a4d2984002207320000241017d8003e0810421000b5c806008009f5006104802e080002b0b6e208024080062f3e32f88002082ed1d0001348012165fd0005e6c80c4001a5afdc0002a08000b308000bf03d88d00100800f7f032a24803e3bb73000cc080095503c4e881a2080014bcd8c0c8146078d28023408006c5013a0080ba08008f503480480180802b9700703c80967956b0001202e32400be0eff10001e080144d0697bc8012646830000c080009d0aa7a880485996e800b0080ac2700a598805208002d71db80c8054080067f00483c801408005d13b2fb4800608057af00089880ac08016eb016b9080d20800a3d266ae480d4080a88f005eb48184061fec02a60800b15053d90803230e9a4001e08022e500d430801c0801ec516d148807a080050b00508c825224f440004208031610008fc805a24209800ae7935f400d60f42000036080184900219c8006,
  0x62c64001211b8a8001e080021d02cf1c8066080009d08b650801208000d31b6c6c806808034910054d48066080166900a030806c163da800a204936c03b4081f9510014fc82ce08016ed1185f0800808003a902fb40801008352000147edc78000601a57c00b80fc5c400382571dc0004098521f00000c8008048ff40118080395b00fd7480969a597800300804919006a68803642e70c008a08005a7041b08802001aa3800224fdab40014477dfc007ed2b410001e20b61c000a026f40001e027fe4001a07f210002808000ad080013902418100180804a810010b080ae081add700183c80ce1711b8005408fa385000010806a08005817c017c8032cead48010c080003d08008f504dd61021008001f3578dc08020080008903e000803402737800c801d8e80418080121d004f68803c080cb59000720801a08005b30a0c0c806011b154009a,
  0x8029f3025bcc80062e28e800900801cb508f928802408011d10909f0803c2c6a18000223b39c010808ae287000044804c53bd9404c4072b3c003a0800a7f04e030801e0515dc001817e704003e080277f01b488801008c9959000078800c08001a5009e10805008047c30004d0805261e96c001408011fb00a7d4801cca34f4001a08098b100932880480694d800163a6d340020111a54001e0800c0712a3a0800a87eb5c006008005fb98dd5c80d428539400068485580082082379700006c81a01de6dc005895d27c00d2095b80000802d3700156080648d00058481a413f1ec02d0080f667000554802813e774009e1d0470019003bd30006208058d300d4cc801608015290012c08050149f60003c080032902a008801c08000ad05ab10803c08002c54f3db880a208011f500146480620802395017650807c09b9e1d000018804e,
  0xf8464002a151148003408046d50064208024080018d0337c8805408076b7001e9080960804ed1003a1482cc24290c000408e17c0024099414002c0802e9d004cb4801008013eb00e42480384d3bc4000a87912000180900d35000030807209e7fc001a01df7800727cae1c000c01a074005e08003e50067e08020080003b0703a0851c0ac51ed00000880c007e8d8000c030d10003a89691c004421ef74005402278c00fc08017770009a48022084845b000210801a03ee240012499d680030224e58003a18422400060800a8167de0880420800f673d325480500ad5fc004896c3bc00288d6e64001e3f97c8007e2d1d34000c2556fc00d22fb200002c1fe308004c1a6490000c0802fdb04ad48802608094690001cc8052359e38003e2c86cc000a026478008a,
  0x8002f908007b5006705003605c0c8000a0486cc000e7487f8000a3aa00400509d723c00241e4874000a081034f000138800c06f90000e40817671000948801a08005570b2204800a0800df303bbb0802c0fe87800220a46a8700000c8042080051b018810803c785718003e080006d4403a480a20803ffd000808801209b6cad0000148012082b6f3000070800a0832e39000174813a081403500072880ee08cd840072081565b0017888168bca4c8017c02a14002bc0800e751bc70880080800805795f88804c51e8e0002c086ac8006c08001190315b08028ccdda0004e0800e270136ec800e0908c8009408000290675c080665c895c00440801f85000adc807c1000047714174801a080018d025940801245f12400240801da50c8ac4804208003f11e785081fc0801ab9019ba8821602c54400382d41cc00361abb5000765911a4000c06ac8c0038,
  0xc9aff8000802ea18000a08001f70303cc800e08001190352a8804e78142c0070080e1f70002f4803c01ae5c00f847cf6c000c752a140012ca90d8007008012b900418881220803ca70013f48402463cf00276080ba29005f148058083560300014480360356b8001e08013bb00c7a480202fc5cc004e51a990009c06cce80028c086e8001409992000a007b4e0000c08001bb0ac788802a0fc054002008000b50295ac804e050158001c08000e93782a080e4029ad800aa08011c333c8fc800c136834003405025c002408002e3183bf480ce083cc1d00016080725671340046302a30000c240c48002a080071f038d54801a0ab250005e080fb470005f485c00bcf65300000481ea0801369003d80801e081543f0000fc806c0800407080061f005bd5003808051cb004e4c802210d2c8001e08013c3001bcc80321b7238002a,
  0x36b14003a08028ed0e1d80805a080c8e7002d2483260875671000080825802eb5000420800fb507d17c801c080114500156c8024088d0650000e4800808005b3012c04803c01bd5400468a85f80062ae75f4012008016390800148082686010001e0800053080005908751d003e150dd80078080013950462880160800bb90165cc801408057ef0012c4800a03dda00074094cb802a0080050b003a48803408002811bbb50800c1b07c8000e080275301563480105ad0a40030080007f08000f10217ed000608001858e2f30807408161210009288088082e967000078800c0800139d18ec0804e06282c00320b02c000f0080048174806083280802a73002d3080020bfdec0064080156b21ef1c801e0e0808004808006410f9a6881640807ded009050818c0e0348010001bcd8002a080321d000e34800c01d55c000e08e44b5000010804069495000e40807e7d0037c880440749c00004,
  0x802221000a14818612e148007a0801b55005ef4812a323e800014080089b003e08806c100001fd3bb80802e080831b009da4816401f41404960800c610134d080140808927000368801008039af0236b880149a9ac0001609860fd00000c805c08387d30001fc80b41c89bc005e083adb70006d8801a0801625035024801c07292400560574a0000408020ff010b4880481033680006080031313f86c802a04cff80026080be5b00132480e40801147011d7c801e08026290062d881c608006f1009924818c01ea5c01bc0819df300009c803ebaecc0009c081b9190004d8814e028fd4001e08079a3000cf0800808039fb012a6080ca55fe0c00a424550c00600802e2501a3e4805e08007c9007a28801e4884e40002082b517000118800caa5b70004c0800043d54ea8808608001fd00ca0c80ba0a0e6801e601b99400a0080417b00569480244c87a4007208009ef01a1608056,
  0x401740000c028b58004c0be5f00020192a10000c036ae8001e08006bb00397c80b201b9d8002608004b1080050300ab7d000c080d7830028f48046080204d0116588006080061708006fd0033e5002c60a214002a57629001320800f0b0272cc807008257bd00018c8008080263509b71c805a01cb880036080092f001f648046080063d0067b08068080667d0002e0805e25082400120bb440000c080a5a3005658803e0801343015a84801208009fd0087688064080187f0014408044080080f034918844e8edf9401e6138270009608002a15d57cc802c0810c3d000404802a0836193000218801061cb78000e0802fc3010f64803608002bd0c8c5080a60800e1700393c8122084b1d500004080280800fd31247d0804208001df058764806c04695c00986ec1d40012bdf940007008007f70655e0800e11e474000a080bcab001b90801a080564b00157c80587c5504001a03372800e2,
  0x800de7073740800c0799c8003c080009708005a7029a91009607bc3c002c080673f01c36c800a03c288004a08002dd00f01c801001e24c0158114d54005a0801a7d00088080a20308a40030080232f006904805e11d4e0006008065a1001b6080d214972400020801a2d0bb198800a043a1c00840a6ae9300000c8008039364009003079400ba080a65d0016a8817222a934001808003b9049614807858b92401461000025bc3888822837389800f008004bd006ef880280802e3300526880380802011001a9880222a7dc4003c083fa0100009c801a08033eb0007b8805e08009710080f480200e0c1400c40800bb7005604806e080071f064d98801c0800e3b2a0c308018071640007e08024df002bec813808066eb00459c801e1044d8000801b5c8001e08002f9010f24801e6efef00016d076f403de041b6802a01809780008163438000c,
  0xc145cc016e0815b230006b080100801b6b0028b08050080065300fc108006089ef4003401f1dc002a2fa9d8015201e43401a44fea7c006608002e37f7e1080220803a270006b480240803491000d8c80060800419a5ead880c6080836500dfec801a0805bd501e0088058080028700fdf880c008003599528a880b003275801f207f7b400220803ec90018c0801e26ba64007ec21f48000e022ff400c00801b7f0037cc809a0800ad90674b8805408004eb091e30801e2f05a4001a0801471014620800c084a483000118801e083264700076c809a1422180018023d180006080015b08002ab02ea4d000608004271e20d080ae080a2790016ec81f4811e7c0196081c0370001e0800c080027700bcb88006334d94001e8f1f00002c01f6b8004e0ee4440070080269f011c7c83980d4914004e3160a0000c16022800123ab07400760802d1d0028f8803c,
  0x80092500e8948036a5b858001808000c703c9b88006081f9010000748040149b440002076c78006c08001c905530080a6056fdc01f808018c70bd8f480960800eb93ba91882ca081223900108c8008080143300215c80c00800e4b12816480164ca9b80024453300003c0811b13000168801e08007090e39f4802602ae00003c080e81b0044388042513a0c00a008007cf04677c80cc08004cd00ba0c80140814be700013c8028063b4c00500bd604008413f90c008a7fb4e800ae080031d02fa1480240a0324007e0800f4300c718804e11f0b4004881a35400360ecbc0001e080092b81772480520800283060ae0800e0803ec30346b4805a0800da300209080b20800e27008f6481fa0802231001d78809a080028d071b2c80b40800a81006fe4801457512c0006080d2a3003b0880f4180000d3465008030080132719bae0801e080015b010f2c809808230cf000614808e080161b0eaca88116,
  0x8000d3c948c0803008002bd168a20802a0800119080016f022ca500201fdc9c003a2cd378003e118dcc0016080040fa90ad0800e08000a7043174805408741c00be03c930000616bc6c005a080963500621082d204557401ec0800577005e64803a08000e30173408048082e2710000908060046bf00002080118315d3e4800a0800869019398800c0805a77010d4080140800827060c3880340810900050268c30003c08001eb0299a880a6080026b01fb6c803c083f0e50000b481a60e0d9800d008003b903c07881520802b6f03869c800a1485f000183ebb00009e53cd5c0076080036dc801d880fc0800089747a2080540805747001de8827e0296ec000a080156500f498803e034e8c0042080574d02e568801641acb400bc08036af00f6f480120812d25000ca080283ccf90006008009050f7410801403878801c60810d8900027c80ba109d28008c256a300006,
  0x1c014000300a7760002a08001390800191153ad500560800cf105b2e0803408004e113c06880200802ecd00059880300824d310001b88078081ec9b00066880300808d41008cd880541df6e0003a08002e324df7480b608002950ed68084200800c9d027f40806a3f4e240044085d8ab000034808809311402520be830003221dcc4000c66467c00540800e9b001654802208006fb0495a88008080016f011828800a080006d080009d07f0bd000c1000013080007155a2d501701127540048097960f00002c80460c7050003e08ccbd500002c801006fb94002c08001f70410ec80180802429001a4480160805a1101a7c080b4080d2a700052885360801b23004c1c805a14fc38001c08000610283808008208a5000160800b8d6ce52c80060800acf4855c8801a13be840036457f88005208000250c0e04804808016af00720c81ac1f48ac0106198900003002d5a000b6883624000c0a50ac002e,
  0xb822470000048048081ad0700039480960800f7f11ac20801808025e10029f0801e903cac002a09ede00072080b22d0002a480820800115016038808a13f47c005c08005d10306dc8072169168002a49a8cc00c6543e48000a08366402b237647000cc1c6338002603bca401da08003f5077458824a1f0b6c001208003cb08004270149a10090080031319e0008014054e080010080048102cc58801a080194900559c8018080314300920c801008009fd5ef6748042072330002c054a58004ec2140c004e08000c10452e0803409986df00001880266ea1cc003c180c7c013e108d1801e408000654efdb080c65b5324019e3713b8017c0801051004f708012080413f008c74807e0459d0020a02e43c007c030a2c00262c2af8001e08041bd0006dc800a7ec61800029a1be40012081e4c10001008010073da00090,
  0x800e350026a8800a084ef0d00006c804a328d8000347a2f38014a057a4400ea08001cd08006b9011a91001a088d74000c042c94001009ad26900000c80a4556b74002a0802f5100956886041b2460009008002cf00858080c208006534b0a94802e82d3a0000e1c6e04006008005fb03d564800a743130001441cd88002e0813c9700045c80320806f8500f1a88054080006d0f5ae0800a08017cb00a464805608111670043a080280800593002b508036080326b00242480484fc4dc005008d2b69000014808416c6f400100804e050160ec8054074a24001e0801bd7005808802a08034d304728c801a0bbb2000220800dcd004b54805a08025cf079e1884142147400414080120d001b788042080028702cc4c80060800b510028f880120800e6b043524803208005ab03d480800a08000b5080011906c775005a08002830163388008080098f032848803c0f39d0001c08008db14c2988002080273507cc7c800c,
  0x3bdf8017e9087b4025a01edb8013603cd1400b0080061700a604819808003f1005a948054080467900acf4805808009a3954f8480120805e3101d070805008005f3037670807202473c00100800943033aec8024d2eb44005a08032cb014a90802601febc0052080017f08003c703a921009055ec000078080fb93000ed0806008002d76ca5f080300bf730000c08006a179270880f8080bd1700099881ba08005ad016f14802c0811197000cec800a0854e8007208004eb0083c4801a7841300046030d140128b018440040168ef4002c0800883048cbc80a601cb90005a08050a100185480b00801e2f00925c81780802a9d0236f480e608008c308ab60800a0800cfb1c5a5c81ce021d50002402728800e015ad680034519900001a08031c702ad3c80120ef7c80034029040004a48ec6c006008071c300c38c8118940b9c001808009236cb5a48032,
  0x8004a301566c800e084e1e50000808010050fa0006e083d597000104803a03d6b0000c0800827056478800c080d5ef0002a0805008005cfd96940801c037ed800142fc7e000120c54d4002a25ff58003c0930d0001c08112cf004d88800611f964002ca18924017408004cd018b148118ba97bc01628ecea8048c044220001806453000c00803635026b5080080824493000160802a08022bd000c2c802208067030023e88056102e54003c221e1c004008000170d635c802410d58c00aa0800f25096d28803c080c51b000a90800608786f5000154802a08063d900335080100800029080052f093db100721a31240038087024f00003480a20824b9f0007a8801e088c840064049a34002c0802a65000a2480942d0dec00c808004d50689ec816808a56c001008038e1051ccc801808dc3c001ab4d3d0004c9a86a800600800047080006d1471990050,
  0x554d8000a092403900003c80089a8bcc0004085f4df000264803e080063d022700802808000a308001f709d9510042080314b0305348066080113900372080206d4c60001c0801fff0c13f88006b677ec001e080069d14ade0802a0800edb33ffcc80320800335194768805289edf4001408006f103a2c480be05052000de0899fb90000248690080008b08002b30cfbc5001a3207d00118080047f140be08002039d7c002e154e00003e7bd1e4001e0876217000118800c500c5000c406b4d8001402bd80003408006d95fae88800c0801a6904a70080b40800611006138802697e44c00900618bc000a0a696800086167f800dc08002cf02aab0802008033830005b0805e2fde64004ac069400058080685d0004b080ea0801b370267e48306080010708835080fe082114900010c81140800095080037703efb50052b98188031e080438d000ad4801a080017f07260880060810ae90043948028,
  0x80dd89001334802a1ee890017211ef5c01ee0800503a72c70803c049f5800240801163158030800431ed3800560805a770093dc804c050d84000eacc298003a02022c001e080da3f0001c8801e08001392520fc802a0806d73005b9881e608008c305a564801e08057b5011ee0826c08067df00188880124e1e9400409b1f8400980800493084b2c802e086ac67000168803c080269f007da080e008013d500cce083a60a9824002008030ef0846ac801e0931e800040808edb000b708038080018d0263e080362d31940010080062309e8a48012083012b0002108006192264002c06cb2c000407230c003008023c901863c800e08186b30011c8803009e85800160806781015b64801e026c40001a0802197001aa483900528d403ea0800277010c7880460800665a5324c808a08c5980008168ed800588db4780096080c4a5002964805c08001df02ec0c8096,
  0x8001e718946c801208004092bcb288004081a3bd00012080020801253002dac801c2195c40012080064d002940800e62ba54004e05a6c8009ca51eb0002a723bd4003076516c00221359d8007e9f8b7400c0092bbc00a41058b4004610c308005408000a30ca7a080d84d0190002608061570023bc804e089af8005a01bfbc00decc266802ee084a6750001b4802a41aad8004ea63a44004c08003b966915c808c08005d15daa8c8048b01f4401f2080004308002dd0507c9002e024804000601fe00004e081f62700017480986ef35c004608079390050288026080017503788c8010080024b7617248030080096b1a99dc800628000030800097c22f31006822a200006a810c3c00d43f262c00ca144a5000600e86b0010408063b3000d18801eb41f4c002e02c190001ed86c8401941eecbc0144,
  0x8003fb336120805408b8865000018801408024430cd0708024080274d03a3b880640800071775b00802a0803833015ad480020806f17002e88801203485c001208000df39fb2080ca0810dff00087c80020800607048158806002ded8003608000ef17b084807e08005290cbb608192020b6c003408251e70001bc801475446c00a008051a300537c80fe08000b30800959014031047a08c48c005a0800db712a4d880760806faf0085ec803c56643c00128d9780003c0805411002418801e08010030350ac800e080735b000d108088080011b08003b9014461000208869c300001c802a08001c9830758803601a1a4000c03ae1c006406cad400300803f0d01a8bc801808d71400200711dc007e080010d036970807c04903801400800eb901d378805e080010d2c565c80d408020ab0072748316080254f055488824c0800133080017f00ea9100063a4a54006c02ea3400140800851c3f3f480c60800e170a32c880280800829b10dc8806e,
  0xe7354030e0305c8000a0801ad500584480ba0800b9b01a31080f001d79000506d493001241e6e58000c224010001a12a4e400820deeb8000e09b944001c0561cc001a0200b000ac08000df01fab880081fd2480090080340f0064d88046ae255c00440519dc001c082e5b900087c80de4b4b0000fed319e4010267330003c60800119057a5480ca0801f7b0049208198080062f003a50801a080a001006544802208077210003a8800c080006b080013306342100c2027acc001e52a660004c82fde8000c4cd2b00014090778002a08044bf000b84805402c1f4001e0807eeb001af08048087140002208003290050f48012b960e80048080c433000468803cac2cf00108081f4d50005408048080004fb2dc708044083dc150003b8800a08001b70f5c4c803801ccc4002e0802903047928802608cd40500002c808e,
  0x8017b305c1c080aa0800eed006b6c82920800f310aa478838008047290099b8807c0800d3f016a708014d81a68000a0800ad90a317c800602c328001208019a307cc1480da087784f00019080b808015c50018c0800e083044f0000ec80061eb2180030021fb8003a08013af3cdf5c800808010af04f8f480180c88dc006402e014008a08018e5000f788078198d6800784757e800080806c5f011d98800408005296514b080aa0800f29230f44806a0804ed700e5f8801e0f13bc00d808043250009b48086080a0790075b0838e75153c000208001e77dd610801e0802af1000eec80b8080092b0b8314806e08004450163888130c41538008c286990004608014b119d4b4800253d5e00036b19ecc0036358ca8000c02e810003408115270001c88006080010f0c25bc806e1df9e00034080b2a900511882061e3d8400d608018df009c0080080800595c075b080281c52a00066,
  0xb281dc000a0801d7d00be98801808004bd064e78807e080024b45db9c805c0801aff00ad5c800c0800dff007d848048080652f0064f48082100001308000952ec3c9022408005a700973080b4080552b0024288010080027739e59880c20801db30009a480160f1db8018e0732ec001ccbbe0c002a0807b3b002910801a08157c300039480340d569c0020a99744004808006d906a88c801c11352c00620810dc5000a7881ba0660fc004453d7fc01020804973001eb882e8080819d00783881860be904006c080804100d69c802207a8b0006008000171a17b080503ad63000040822ca5000108801e080161500f15c802406651c002a08017bf015f3080440801bf703789880160800397cabd4480b41e46bc00203a103c001c04524c00060802813002bb08032080017b080017f02239d002a1291480012080201b00164c801605e5d800f0304ff800080313b8000a080f07900069c80a2,
  0x803ec9009084806206e678009c02cd1000068422c400820800649057f608024083ec80072080017f080034704a16d01029a8f9000e60808d5f00041c81f60801c4b052b1881e8415808001c11751000540800e2f055d8880120802069004adc802a7f28700014184f7800c4080144d008160806208cd081000094803ca2793c00840823f090000dc80282e48d4003208007cd04a5d880640800dd50041a0800e0801471023524802e0802275010c98807808002ab0800337029839003095389800020805c39009b3c80400809bcb000ad4815e6cd6d800180899a01000058804008001990157c8802a2aaadc000e0ee0d8005e0a839c018e01d9200288080277302cf5082b8082f6410001a080822f334c001259e218003c0800829d77d80805a06d7c4004208096cb000fd8803e0800241db527c805808024430148ec8078056934002c5dc7c400700802c5700267c802c,
  0x17821c0028080582700af2c804a7ad1e800120418840040285eac0018080025f5a1d7c800e0803ec3015038800a0587c4003c10b7140006088a0cb000030806605724c00d404118c003a080055d0830b880443067a000f01a39000072083d33f000074876e0800dc7152bc0801008009ad15dce0803c080032b00a938801208006d30025a480240800595003e348018080047f00915c800208e148001c0527d00038b142a000100801df512bc4080322546bc0022a4b6f800061e78b40012080857b0018488072080083300243c809e080064d2fd578803c08313c9000050803a081b5930004a4800e21f14000100812bed00222080361076dc00660802e2500235880260801c13003a94815647fc30005e08006fd61041c808408000fb04239c803203d0b8002a2ccbdc004c037dc400660811f89000e10802a0246cc00020801ce11847688046,
  0x25bd8015e7b8f440124085817500003c802a080c739000ab080207b9bf0000608000610755bc80940800647035cac80740803bb7001afc807208008690a859080060809bcf0007f480b4080020b007e34811855374c03b01682b4000a0422580068080ffc70013a880160800c07005bd4800808039910004ac80780867ced000214802865dffc001e080036d046a1080261c88ec00183764fc006a0dbd80008408e650d0000188038080062f075478800608009ef004784806401ec84003604a0b801260752ac001e084364f000540809e080588d0008d48070766a94003208008cb0f2a40801c0800517035b388012081a6b900192c800e08011f50221388094080ada50005a080500800c3100208080360800f6b0019fc833a03b2e001d0080548f00670083c0c3a8800028080298f0d9bf08008077720002808007cd0b34f08024080040f015948803c0800071576a50800287ff8c00a8,
  0x90d3cc00240800c9100e834801208003d101203880066b53ac004608000e90e2b008050070e2000962289ac00520800095ba49b0806ea1930c001e0acbe8007c2f9580000608001cf0625d4808a0c0960002008001eb00f460803691b06400b20803983011250806e026a9400944f734c0008057ee400180815db1000e6c80780811e8700109c803007150c006c0800199080022d0852c500840e8c9c0046089b2870000f08020080329f00223083c60800b8d0ad90c805202d1e0003008005037bdf80807808032ed00093080020e6dac0064080ac570014dc821e050c98000608013df01d38c802a080223902fdc880040800b9300c660806c8e420800a80800065080022302fd790116afd224005e0800557041610803c080ae490001c8803008039bf00c558801e08004931029e480360265b0002608057a1005444800c980da400780802cb7073b14803605b2500064,
  0x96360003008013bb02fdc080e605ed3c0034080e3c50000fc801a040268001208026530057ec80160800cc704f3f8802a21ee44002a0474600072061d1c0014081970f0007f48088080985100a7ac803808000e9080010163ab8d000408001f308006d300ae0d000679c5c00104a757380094083490006005151000ae2c418c002432aabc00148e4f0c02a42088fc022a08038ff003de880e4a1f9e001ba47fab40012080358d026268806008003290b22188050023eb800ba1a5ef4001202d0b0005a08020c3003604808e022440004e0800755471a8c800c0800b1b11541c80600801c81001a7c802a071b68000801e578006c066f70007c7b95b8002605fbcc002a117388010236408400769540780024032ac001e008013ff048180840e08016eb0009b4809c08004550095f4800c08004fd04194c8008,
  0xf80d0006608010850112a4807e0801181171c18802c085b8910001d08046030924010a04fab0013608000a708002dd02ab35001e4a72e800f223ea84002e080003538afa8802c064630001c130e48006e224c14012605dd1001a20854640048080254f0c057c804208219a7000258802008085db001148800603946400220b6ec80006080e71f00188480020800949006568801c12df80001808040db04d7f080204052f001960801e3d011724800c1bc83400bc01aa7c002a08015670e3600808e08d0fc006208009a30084a08006b7358c004608008bf008478802c0802225010c90804e035264003a080051505c5208140082899f000ee084aa024a8400b2080b7f500313880980321380016b47b3c003c198fb4005409905c700000c802a080028300f348802c63b6c0005824f3f000b00706d0000608024c500098c8082,
  0x8003d701bb348014083ef41000154801c0800d3d0018fc80b60800043117ce0800a080bb9d00038480840800d0377ec2c80620841c4b0005008004348eb803b4080071f003f3080022538a4004608065210015008050080109d013ae0803c080d5350002d8802e0804273003d2c800c76d01c00980298ac029e03aa2800b40215a000687717f0009a04a7e400c808016f700106480b4022004001c0903b8f00003c802a02011800069b8c5c0002080012500c698801208015f7004bc4800c0815eb3001324805a080119b003fe880160dfc2c00120d333800bc0803ec900241080542a40d800e40645a00522bfef0400d621bcd0001a15d80400902b012c000a081ab4b000c78800c08043a50004b0805a243d4400080830ed70002d4802808001b11faed4801e08a2c2f000060800c0810be50007f8802c047150004e08004ff0062a4804c080181300150c8036,
  0x3207c00063d4040000608003c78092ec80a20802d9d0033f0812c08008db005fe880a204c5e400500b740400540adfec0004084f38b000084806006189c007a04de9000540ccce8004c08001070aec90802a0701940038097754001008389810000e4802408008dd40a4fc8030080146b0e7474803e08232c700089881440800665963a00812c08031ff001168846808004a31362c881560591c40058080812f0043148006082ee25000270800c08000658db238801415f950002a080e9a10005d4801c0800a6f0030848030084ecdd00036c80360229680002080336b02f90c80220819fd5000450800693f84c003c11b26c001eb9acf001160c90d4001008005c9002f348018080464501ac048030080856d00030c804e081e15d0001388020041168000c70d900002e0810cb70008c4803e0800cb50072888004180000708000e32d74a1005a77679c004e0800b510a74308012,
  0x8013450254e080640315d80054088d431000030822e08002510104f4826a5e038000c208012310d814c81cc05868c008a5c9af0001e080048b5e9d348012080002f0800119057991003e13da34001042f174002c26c29c005a080113900a7d88042080352d000c04800c26ec9c00640b519400201a538400d2077f00008404aa58004c080af6d0032a0802a03e3f4005008008f900d3dc80d2081494b000188804c080013333ff3080e614c35c00782da1b4004c0800cc77b08ac803c084bb470000e480440801a3f007bec801eb0dda0001e0801e0b020144801e082f3e900038880060d5e0c001608005d5025710800e03c56c00289b730c005608d3dc5000028805a0830989000064801e080039775e3d880540800d8d098cc0810208059f5002e1c83d2082f8570000c8802a0568ac003408031610008dc806c0805345002154800808038dd0162c4807c3b78f40018,
  0x705fc0012080004f080049d03f93100908f6910006008286f10000f0800e86ec9c0010081f8a9000474804e09af9c500001880200816e2b00048880460809a25003264803c3c7ecc00c808008e90049fc803c082044900166c802208010a321fa38804ed56e640020023fd400060800ab50ce90080587ee5b0001ac61dcc00b8200000797b00c8020080013d06f28480520802b3f00a8d8804408003c700dac08256080014b00cf9c80aa1eddc0001008019a90614a0856008002ef0b64e0805a0802b6f032a8c80180803853002fec801c0801cf3003c9c8012080132d020b20800208002a5014b34805208007370c4458801808003358db358800c0824fe30000f080bc03bb18000401a7f0000c096df8007807e468002608630c008e0213c0006824f350002a0e7cac0106536310003008001b7105090802c092548000a0800e5903ad34801e080061f1b724880244df9400050,
  0x807187006a70805406abb800040800dc70bf52080200581e0005a02023c009a080164f0014b8801408009d90024b080167989840014080174121b6b48118080b82b001dc4802a080d1030004f8807e088d48d0000cc81d60800e6b015bf0834c1833d80008325a78000a080060d013e0c804e3b3178002a4fef84000e0803a0305028880820271d4005608f99dd000028812634e93400cc080006505830c8126080035901805880b40800503012bc0801c093198004e08001e72845a480060836f5f0004e0806e70b484004e0803e1d003a2881900801d3f017ec8800c15ad7000080800b470020e0800c021628000a08023bf0020f4803008010af2e4d24801e08002e700bd78802408031430018f080420802a2f009c0c8096882ba00242080033d006f3482f4024b14016808005170084f481002a627c00120801afb1ea38080120804c2d02916c804408013d5013f04800c2710b40034,
  0x80024b080055100aaa90088a3009800725e227c009008001f338b17c80142c735c00064fa270001e161954005e08003ad01d7d8803e0d60c402bc080017f080038b00d2b501e2080026501c060801c0dbfd8000c08000259bd6f081020802263006e64801e0800a39b0a27080c008168c50001508038080fa2100062082a406adb8003808008dd05615880a0080297502df78801808bed80032080018d02ee348072081f5fd000130801e080a6990066ac8046032da8000e04426c001c08010fd000e4c807a08000430cb7e0800a01b93c009608069e50164a0801a0800841012d9c8016080004f080016f116ac1003e0348340006080071300564880a2080101f043b3480400410c400ba869e8005e80800527005c10805c06acb80072099b3c0016262398008613fd5400640801a2300180c80080856cf5000044805a080465d03f190806008ca10002a0800c07025b3480280807295000ce4800e,
  0xa337e0002a08e12dd00001c803a08010bb0036188042080ed9500042c803208003b90705508016080010d396a5c81260811d8300424880144ef49000221f4f94003c080047f030dbc83e46b3acc0108080014b023ebc80203d214c0084080012501c7e4802a084009f0001a08196081104d00038480fc0801edd00f68480120d5a98004a080083304db04802408003f50380548018082dc550000748006b692c0003c0870aa7000028802a98b15c000a970020003808000d308ccf0801898dc40001e080010f023d748046080d42f0001f8806208003a908521480e413b4cc003605e28000dc09f658b00001881b80800b8d07b3e8801008bf1bf000018800e0802d890ba224805208068d1010d288014259b7000a004aeb000320818d3d000b7481a812e58c00c008034910042cc80bc08001eb2c28bc80f004f8dc01800c0693f00000480a2080300d001840803a2ccdb4003c08353fb000354803e,
  0x6f2a20005a08003770053d4803c08229e100008c802802826c0014078ab40094087bdf700002480140800503175cfc804c11b44c00302d896400320800829080270806c03eb48012c08059750012208076069a74006e05004800a26e99fc021408075770163bc804e08011d129b710807a0801345028f7c820a087a20700014881f007b6d800e4080617901e060801403ab5800280c2a18002c01bf70001608000714f48d48060080032b00873c802c083a2e90000c480640801a691e58ec801e08030910075488018070ea8004a7dfdc40024080a59d001a748066080a5530005f0801215176c00700800977002bd481e01fd754007a060178011e0801e0b00501c801408129070004348336080232900192880d60eaf3c004481a294016e08000bf080016107d64900a2051b6c00160806cc700562880b4080014b04c8c08006080b069000e3480020569500048,
  0x6712000120a9d5c006c08991730000dc83a0080a5970025d4847004f0dc007c08755c90000248020080473900238c8046080003b080026b07cb01002602c2dc00185a76b4000a032430000808002a10060e0803008021b5032800800408133cd0000d88032081763b0005cc80764fe4f8000c08099f1001830803e1081c4000405f8140002080314b000ed880c00ccf280082080128f06969c8012080092b28fe60805c0800bb7899de88012080103903ffd4800cdc9f3c0064080037702e2b4807a1bb29000720808c810003dc801e0800ce30042b083120847cf30000f483a2096278000496efa0002a1b6bc400329dbd1800160a48c8f00000c802a080032b00b0e88024080008b08000e30259e100140800d0f12c20880be080f7f10021fc800cc715ec005a0811939000db08254080052f0086c880100801247013788803808007e100570880ae08019990012dc800a080064702437880546b29e00020,
  0x80a1e300149480080804d830102ac81920946d00118080062f03fae080201a4b60043c064c98023008d50800ea5df7f40048080b5bb003ac4801e0a1a85300000880240801e4f175ca08028080031d08004090091510012080078b029c7c800c08003b30111fc801208023530009f08002080177b00a9248012a6b178000a081ffab0002ac800c0814e87000294801e0815d130001e0803208000b30800185046605009608005f30153b08004080031337ad1880060a51a4003e385c400058081f42f0000f08194080082300233884f686ebcc00f00800b3f00681c81580651ac005a0802e03003038807e080312d05554480040816949000144801e689058000e080020b00736c805208101590004c880427d1c8400300800c4100170480020800503016c10802a180d54002e08000e508002f90178210032081d6f900038c80483f4cc4000c08007cf63ae7c800a0800025080a00801213b29400b408021d702f2ec800c0800095160194803e,
  0x82dc4d0000748078209b7c001608001f30800265088ad100560800b5708627c805e32d348040eb7ec34019806776400180235bc00540800ffb0b89a4803c086f8170000fc802c08047290008bc806608002e700c3988006080048b01be54804e8ef3c0000c080017b00ae38801c08a330001a081d2ed00011c8004080f03500183c8024337d1c000608004bd08e620803e0331dc000c3b765c000413401c00d4046ab4000408013f91021d4801a29d6a000d0b4a2c001404bae4003547441b801e401d55002d608605cb00003c808a0800b29011b508024ae6eb8002c08001338e987080061c7b940022082ec130001208038991a9000421336ac00040800335459ef4805063dbec004c08004a301abbc8030ddd1d4005607a060002808000a778963080360558cc000208006c501aea0802208969cd0000e4800826fbf40064,
  0x8000d303b4208052080421f000d74808a0f1428010e0800dd506129c818605f28000c60801ca30024e4803c0f1ddc008412843c000808001a3031094800c11579c00363816a00018100008305317080ae07f744000cbb04440028080349d05a954801a0871d7f0000c8801208114bb002f84809a1097a000b407d0e800600d6ba800560800d3f01103c8102037b98011e08727c006805d97c012ca3ff24002ab54210046e0c02b40016083abbb0000788018080020b486bb8809c080028d011b20800204703c00280801ab100813c801a1e36c80022080380506263480080800409005c6c801c04dde4001e08004a3186f9080aa0661940108080d6850077b4800ac519d800300801db30026e8800c080010d08002d70b21a1000210f6c4003a092df210000188060177f4801aa0801a0300635481040803ebf000784801008005ad005dfc8020,
  0x80004f080006b073861007e080daf5000a8c8018080039704adcc805a0821a0900018080fe08db8a100001c809c080f02f00257c80ea3bb47800ac0d0f20002a08003a90dcfbc804811807402fc12d37c00a2082ca3700050080be080b735000ec48096080236b0062e88020080062b05ed78800a01c5b4005a0d1670006008000f11c19d0801a3dd44400120315c800100b9b08003604d574007808dbb33000024803e1ecd40011408080db001a18821a0808ff9001044800c08039bb03ca8c8036080156b00126080d206b1cc00680be25c00b42a41540016080321d095ad880f003ef580014080008907819082ca024bec003c080009d08000d31b79dd009008016af013994805208025f700168080900800b1b06e9a0802c43d068002808008e1001968804a08002bd00bbb4801c08108f5000564802a0801ad5009f1880088aae08002a08001b1025e4480e208000b5054d50817408004430353b88014,
  0x80e8c002632947000de0f548c004e080023b07988880160806803000a44800608008591e03008060080090703bdc080363ba5f40006080094f003e2880620c3c5c022c080134513a274804a0802ce10007b8817e01c4dc013e01ab20010231c73401ac080f377002a5c8060488774001c080dfb7004cbc803209db380046095c9cd0000248008080004305da0c803008003970c8194801601eb4000440800c077afe78809a01a22c0014080145900286c80340af3bc002608042830017088060080161500b3988130080059500565880da4dbf0c007609160801c4080006d401aa0814408098dd001958816e02290c000a08001a3641dd8803e59d3a400c050f33c000a1c7c28001e081cac3001c8c80720487c8003c080018501f4408042073bfc005447549400de0899b800207bab2800a2079c54004e1344c800ac,
  0x8077f300023480380817deb00022480a6bfb020009608000df0402b4806e080b7ef0008d8804ec009d4002a51adc802104a34c802580886e8019808032cf04adf8801c08003ad1811d0802a348ce4000c08002e703d614800c080f9a90037ec80300804b3b003b348048080486d0065ac80600869a8d00003c802a0800cb30148f880420d35fc001408a830b0000348070080028303c1a4803c08003cb134fac80020800be10828e0803a080033708003d101cd0500660800923009360803008003590133808152085bf7b0002b4809c06bf2400040801e3d00186c80180800e8f00bf4c8020085c1af000034804008005cb01b384804a0800cf71059f88042080635f018824802e06b1d8007808036e900bb9882541beae00144080560f0038c8825801d1e80150082051300048880300802a6d004ac8801e4f2c7c00520533b800300803c9704ace88054079980004e0801433015324800e0843f0700009880100800a6f0106088066,
  0xc34f4003a080260b000cc0800c080055701ab388054080010104a280805408125db002bf8803c2720a0000c1d365800861868bc004c033a7400323484c0000621857c0034080011b08003ad031dc500602b431c0006080008302e50080120802e37014b44800c12abe40008080b993004b1c801e43a018000a7e729c0048032094009c086d6c005010f57c002a08005770307b8812c0803ae10012b08132087fa8700001c8546d718e0002e08194f50018cc80262a3788004c0800c5f11c220801e08008e9001ddc809603e6b800560248e40024bb96e4000a02ba700002080018dcf01dc801c08000890376a4804e0af1e8003e0800167080050900f26d001c097465300000c80600ccdec004e082504f0003188012080012501c9bc80020802c6903c9a0800c08010790066988028083f11b0000d8800e01c88c00102ae214001e080025901b5408012,
  0x12cf28014e093e34035a080684b000d6880b60800469283d1480a81f17f4001608058ff0017a0804208004b11605e4801804a58c001a0800fa700c418800a03e72400181fa13c00860674d800c4080013908c16081762e051c00180800c9107d65c802e07cba8006809c89800b43b1e9000300801aad003a7080ca0800755003744809e08001cf008fc0802a0cb12fb0000048012092a6800540805f47007360803c92d868002808c7d805a60806d7302045480722c7e58001808005d1003fa8800c080002910ad60808008072cd00e62080283875d0003c04f2480020080358d076e58806601ff9c0030080295d0a92a480d00800175061d7c81b802cdac0004088707100002480020800f4f0fe8908022080296900bcdc803254eaf8005a088d42b0000ac80160800119081a38800e0800d0310f1148036080051b3d00008018080016f014e9083784d2ba00216,
  0x56aa800122698ec009c17391c003c087bb270000e481e2083cdc70000a08210034600000c8813c800229bdd44004e03a6c8002485d640009c080b377008f8881201487e8002601bbfc000404dc94004208001e701c8908014080080fb963d880c64f661c00be0800125642b4080d8080004f08001193b3011406008413fb0000f080442638e8007e065ffc0028a11f540060075e04003e080688701a84082b8096f83d0000108154080570b019a8881220800c25019ccc80061b6068002408000c5a798108022080083f00230480c608169fd000240800608000c70d452c8020023e24001608013eb006438803205152400a0080277300462c809203ec0000ea08e7e8f00005c8226342de0001e0804a0300c444800c08008f500cce480180804b2500cf84800208001f3042ec8807c0c7b6000600803eb90014a0802c0442b800780acd980060,
  0x8000490a4cb8830e1c5a040034082f5070000848012bec380000c0800b1502b158800608001910800233085c15000c0801aad09dc5c80262e8cb8005a08001cf0107d480a812fd3400360800e7d003b18802a0800455006854803c165ac4007c6f1e9c001450042c002403535c001c1c8024000c08112f9000354802c0803a0300383c801608000c70800425047b8100a80802bbd01bed081040806c73001ad88370812c58000c080006b080010d052351000e1302ac00a608003b926ab88807204a9dc009c080039705dc3c80300801565005a24800e1c9a900006243c640082080f11b000ba0807e0804b850114fc8242495be0003c080052f017c6880120c2e84002a5486b000420809fc7005bfc802808012292617ec807e3c28200006a65b1c0014088be290001048022080015b01d9b88026cc959c004c081f34b00036c8014096a8ed00002c8072439ca80066080013d080074f00ef5500fa,
  0x80b96300097480ca08012fd16734080263479fc000a080006543e36080140541280018080142f15c8f8801c0800ceb0bbbf0801208037f30005dc802607a360002e08039af000bac800ea8c8c80016080013302376c801808003710049bc803623eda0006e16bc1c005e07ff9800081ea3e800580818ccd000288808c0804111004ed0801608035710012fc81da080a8b50002108300080202d0052b0815c34f6980068274718001e073484003608006790696a0802a11cd94001808496190002148022080046900667880f21f104400b208023c501f4d08018080d6e10025208042080014b00e88c8078081260d000684800c02630400082766ec0016080d94f00160880260800fa1001fb48054081b82f00095c80160803edb000918803208006f70833a4802408006a1494f6c802a060c28004808006850092c8800608010fd0032148094080015b3f098481a6080a7fb000f28845a132ffc0006,
  0x8017770659d0801a0800f9540adbc802a027e18000c08000b508002bd04abd1000624917c00480813e0d000544802a2094200076083134b00054c806e0809cbb00116880ac080091d71a2408128080134301bcb081240c42d8001a08003a905804c80480800d210010f4801803129400100e0e5c003c08000e93da61c8044080029501632480467b1488000608007c9002334803801e67c00580808e7500054c80c0080013900f4ec81d60844cb100023081b00800f0d07b310826808018b90ea180801e082a7df000054802c0806bff000d9c800c51e27c0018080026b3532dc802413f17400941bfe1c000c080148d0010ec80320801709001ef8807260ee340034080187f04c4dc80b4040b3c003c08015430fcfe4802c0807ced0009a4802e080ca9d000168800e082b76500057480580777fc00960e71e00114090457f000018805c080041bc9ef008144411b7802da083226f00077483d4080c07f0028048024,
  0x8000e30800223017bd900521c448400de08016192912e8800e07d894005eae43b0000208029d7008b3c81c010184400e6080004f042a0082740800517008a4880fc40d22000ce080157f0e62c480064651580040080163903e4d880540821d55000e70802a06da7c003c08002e31a9db4808a09a89000de05cb74000625d028000e0803199001a448006845f80000c0800551003ba880300973afb0000288012450d6400a208000490be9608090089db5b000080805e05afe4002008000e9029be4806c0a403c0034080142f000dd480860aef1ed000008816c361b6000960801f910a7f0482e8081b97f0007748038080177b00101c800c082dcef0006048030056d7c008808005c9225fe4804263aa88003208223f90005b4835219c260002c077fc8000a080006d23ccdc801a08003f500bcc08046035bec002a08010510035a0806209ce6d700001480b406a39c0022,
  0x26a53002ac080045d00443882be08000c708000fb01a7d500340b286c005c074b64007e05168000ee1bb1e400600800dd300264c801e0739c8003208000a701f9fc804c080720700021c802608011d7006f20802a03f8a4001c72ca8c0014086e7f500007480420801ca50191988010080085d008c2880863304f40148878874014ac54dc800a29b3db4003c0800061026f648014080e5750061dc806411675401c808011fb1b9f5482580867d5d00003c817a0964f2f000018803c08004cd4f0980800e080188f058ce4809c2c75ec001e08025d90028d0800c0802831007d78801c0800a8500396080020e10dc002a1544f800520530c4001a0809d2d0002308096058084006608141d9000188800c0800373480ce0805a0806e0301197480240277f4003c08005ab15953c803a080092b1549f880ec0800b9900d7e0806008000e5137fe0801207577c007868229400a2,
  0x2c66800d2035c54040808009711f0a2c80a0080062f0062ac80c2080d700058080028708008db0059410038086acfd000070800c0801237259798806608062510002ec80107800e4002a080715d01c3688062cb9b7c001e023a58001604d01c000c082f4bf0004a480320807885001e10804643d184003c08014990017c480780870a8100015c803008008dd01fb6c802a8c29f800849800a0006c080010701e2e881c408009a90034c0800408001af08003f100b7d9002a080c575002cc4802a08055c900105080060a05e7d00000c800e15d348002e082ae8f0004bc803c08002830a257c805a080047f00882080fc08010bb037758824c0800313005e50805a081e475001134800c0800fa700f384804e080010192e728801408000a7015ac080100896a0003608088850004d4806ebc2b280060051128005408e490b00001080f40803a2700ad588050080150b001d18803cb01650001e0800a8555916c80308bf22c0072,
  0x80047f051b3080125c9bb4000a08017ff02f7a8801a0802225005b1c80968b4198001e9402c4019e0775c0027008002510800347012fa1006408010af0b7a688024271170003e082325100076c80041caff4000e15b9b0004208084a90090048010cc52a400020801e4f01c4488034a0e66000a80851d9100009080480803d190612c0805008003b3044f608030080011934c6c0802a0825a4700010c802208470ab000468807408014e7000f40805e08003df421f7480aa41a4d0004608008211a05ec81b808125e7001bd480060484580040513fa8014608002bd02c64483640bfc940012159c30003c058368006234e6c400361922680042087203b0000348048128fcc00540800133bfe184811e080007108001c90591f10086044a74001c0800a750043ec80e4084685300030c803008039a101989c802a0800d3d001d10801e14913c000c0868b3f000024806608009550d215080a4,
  0xc7a610000c037c08003202ceac0052080022300d470801a9e815407decfbbe0006e08757af00003480601ed1bc000608000a3482bb88024079630000abb784400660802bf303021080080809fdf0062c0807631dafc0006080fc61002ec88024021480009008002bd01f5608054080002f080024b0b24b90038080118d0d68688018032dc80018080b40d000358802e01fd0400480801f85002ea4803ca6ffa4000808011fb1946248010080089f7137cc8054080894d001c748036080032b0a1340803e08003290064fc8012170c600012080074f00c47c80180bf08c005a08041b700644880760ca164044a0800dc700c0a881e2081b40700019c802408003f100aaa480101b15b4002c080184d01d86481f65685d800f008003e50d85b880200801e6d03bc78806a0800f4f010404801ea1bf680002093477100001480182f350c006a6737700044080008b08001f70ffcb9000c,
  0x43b90006c0800623092388800c01e900003213f2c400a008001f70caf2c800c790ddc000601d178000ca7f820007a15a6ac005a0a86cdb000008801229f854007e080065b015a88804c080099b7a19c080e44fa32800120834961000744801208035770086d0804a080102502324c800a0eab8800c635ad2c001e08007c900b7c080bc0806e17002818857c034eb0001c08626870000788014036a1000041e4d28001808002c503c3a8801e08029830103bc802c086c3c00120807b19000c80805820f8b0000c0801ab900afc880bc0846a030004c0821c0805ad30110188010080048b04a8688026a185ac00660988d000300800101328b708016080070906630c803c08009f5004584808a08002570e1a6880ba06daf4000612e11800080a62e19000008804612a80c0044730474003608027e30a3cb8806401a76000140802a8b0505d88004,
  0x2a3858003c5d9f90000601abbc0008884ffc003403ae6c002c3b314c0024080080f00c1fc806c3690dc00488a44cc003637e148001c08002a1206040806202579c00be1beb800020080abaf0001c081060287dc00ae484e4800ec0800511213200829e01b4ec000808036f702bd84833009323c00880819f7b0000cc804e0800e9b001ae880060801ef7015ffc80361ce5700026106abc002269bee000260803a15004054803a08030a3001fe08032081ffe10002e4801243e2c800a60800e75008d6c800608001e711fd00806ec52664004e4c5458001001c6c8005a0cee2c0024080018508001eb0d2b7d00f8080021d0128d4826e100002f51f7208152080a37900328481140e5b1c02d60800977b66f48802a4b3e54005a0800dcd001160800c089bc5f000088802e080132d00300c80180806e750050ac806c082f3d500009c805a,
  0x801d9f000d9c80341ccf440056b082e00016074364003008000672506d480b608039a1000548800a0804a45002214801426f56400160803a1f0141c08032080fe2f0013ac805814d294039e0803b890183708400d43d9000b6557894002e0800f073a3d88800e535bf4003009f85c002e080009d0c57308068086016f00010080300804729029360809405d558005c16ef40004808025cf02a41080162da704000e2305b8002ed3de140014041854002e080040f071c28801804e4680014080042502c6308058063000006c6fc228001e0801f1b00d6ec80620828f790003b88688080154113bf78802a66651c00248d9e340042187d580024080003d08001250df11100b408000e313b70880c008c77d700001880600800493080055d0032e90006054b4c0008067d74002e1903b00038080060d08007610025a100305d6140009604b7540016,
  0x1e7980044093653100002080660802065002d74800408001f30c3f9c80140866f4700014c8046094b517000018802c080028d0b45c08082087ae4900006c80d4081a0cf0005fc80d00807f190003e4822422031c0058080077940df7c800e080619d01aaa0807e080109d07057c80420cad2000b40800bcf01d42880f408000e9060b1081d647bc040084082cecd00006480540807cd5004c1c80240a63240016a875c0000208006f1269014804609fb700054080ea2f003fa880720fc0b40012049200009811d29000e808004c70bd300802c080011b08001a501271900c002da78005a09a165f00001481180801025024144809008039950521dc806208000e5016fa082c4027da803b4033f1000164f958400180802203018abc80300804511000a748006084b845000048805c02bcf000300f641000245250c800040fe6400050031a2000223a059c00120a8f480002,
  0x3f0cfc0020082a47900058c8082848af0006c0800c95009228800205af14000c0bfeb81000004806c139dcc005a0802ccb00b8108366080138b0197bc8126086018009a0800c5f01fb5480ae0801597013db880240800935015e408066081610b0000b48008030cec000c16ddd4000a2a0af8009e08012c10041d4814e0800acf0017a0803c08000a708000ef05a91900260804fff001784802267c5d8000ea5a63c006a17e8d8001208013f93cba848006034518002c080009506d960806008106d90007608010080017f49248080c6080710500246c8056081079900014880b808af8a30000488056092064f00002c80d60ca6800008080146b23fc30809a1e9dd400308823e401d608001ebaf313080a203560c0058084ec0b0000848008080775d005bcc83ac08005bf1b7efc803c0801f0100639c806e0800301040880801e48dd0c00400ced6c005aaa0df0004240a0c40072,
  0x8150a7001660801208623cb00005c801e105380000a0b5f7400440592f400660801d0902fd38806cbae140001201bb240024053be4000408000252d4cecc02c32e91c001608267670001088008080151f31208880a86fb2d801900801b41048be88648072c48004a07652c0012120e80002a95aa0c000c5884fc0078081fe3d0009d4801808021950fbd64803c080039708006bb005805004c0800fe9003bf48024080374500a884802a08002813db078803205d94c001c0837840032783638001602b26c007808002510141e4801a0801567000ef8800c08325750000a08018080524300367080be54602404f203c2d000a201bb4c003002a0e4002073be9c00ba0890e6f0000388096080026901e5ec80d2081f6a50002488046083c96700057c8048057d8c01101b7f3400c003955400040800a990f357c80420800239a288e08036,
  0x8042f10337508080539470017808001c100db008002080bd170008d480300807e9d010d5480520809241005118800c2506e0001a04381c008e080010f018330800c0806b59000d0880140a5471300001080fc1f3ec8001e08010910086e480180800c7700244c80100803979001e6c8018083355700005480061c40100050022550004682efb4000e081fe790005a8800c08017b30217f0800a03968400120e60e800a48a99d00012080d2a300094c802808003f5006144809e5e1b00005e08001075d06cc801a0800329080037300ba71007e080046318acdc82920800b290016b0839e080099b00e9a4800c08008ad019514804808080950006ec8006080337f038c0080d20a5614000c0806dcd0045ec81f6080d2fd003fa8801208000f10f927c80780801a930eaf9c8054029b5c00069a96b0003653d8040012080004308004cf05340100320802e0d04e20c803a08007eb0525a8800c0815355000150809608001cf00d7048002,
  0x8c66800182f47d800460329f400080fa5a4008e080df85002010802c08820800520808c9900038480480801613011d5480440800301305a348058081fd690002dc803657efa000020858d8700010c80041e36cc003c080259f008e14805a2a5478002a0814a4f000b0484500c035401aa02ce2002a60bdd8c000e03326800166babf40012080032b036d6880560e3dac00360865bb5000070800c08008c312d8c880540cce9000fc0802a5f076868801e08015f700ae748034080872b00ae8480262edc18000c080ea35005f30801e080161b07642c80d80e7f8c002208299ad0004e0800c08027c501927880866c364c0040145a040008081c8e900026c8070537324002a02a4f8002c4f22e0005a080715d00b3a4802a08004fd29eca883be08001eb00a9bc81d6082bf270000d080520ba4140044ad557c005208011e703d8608018,
  0x20abcc007c08035a101590c80660d70e8004e202fbc0026080074f045b008066080035b60e47c800a903ba000200984a000180804859047a108004082dbf30001c88080084fe950001b8803a032d6c00380800aed00847480100805e85002454800c982764001e12063000320801543058b04806a0802c0900172880320800be9027154818a0802479018720805608004fd2e2c5c80360809539000968804295d1dc000a4d5d70002008003ad02c15080340800a8b003d98802a14348400060807f8d010ab8802a842a3c0012080004fc839d080540800089080010f13750900080804307002e5880c408008e100f5d0803c0eb4e80084080f9710000f0854875286000ee9722dc00620800b2300ab80802a080067928ea4c801c05ab4c00029a15f00012082664500039480fa0807f390003d8801e51cf24005a180a08001a0803e650186bc804c080325d006c0c802a08eb780008,
  0x51faec007a0801613001c7080d2080d82b0010f4800a14a2580366977dcc02ba080051700da68804c08007799d200080080801381002ff080240369680022020b44005c082214005e08025f903f690801e11930400500816c390016048022145d10007a039e84002206d5a8003c4cba20000e835f6c003408018710dc98c80500523340144079e1c000a0803ae1017220802c56d48800340800d2b0e0fa080ec0801cc90bfc48805ad33d4402be060788033a080709100f4bc806803493c00460a69f8000247564c001c03bae4004e08000c117d9f0800c08010fd00238880300801e4f0007f880d208051d300b1e480124def50001a081e4d90001e4802e080013d08003370637e10054080ec6f001698803208264d700098c8012080042d0638f0804208e858900002c8004080079d07c41c81404c4a04001c047b44003c08159ad00021c8044,
  0x80001f0f2e1880041a484000243fa278002089327800600207f8000608028130073cc800608006533b5060803608001e70114ec802206d3b0052408fa2d100005880d6081cfe5000d14801a0732680036084735d0004dc803c37edfc004208016e50075208010080061f393000804e51321c002008013ff0929b480be0800c8300d458801e08003732b3e3c8002088f91d000038801c1000025b93610c116099cf4005408454a50001948016193410007408063d90003e880784424d800225117f40008085e5190000748028080010f027bac806c080050371e404810e0fa8c000c60f7d9400aa08003972d6f2081920800e955febdc833c080cfb500013c80160800649006018801e08070ab019884802c08012530ff8e4801204762000341f1898003605ee3c004208b1b23000048805a9cf0fc00aa0800b9301c40081bc080154908b8c88042089ccaf0000ac802e08000f100fca88012,
  0x85eefb000038803c08008c300958080480311f0002808016bd0014a080300b04c0015808265270003b0808808000130ee3808054082ce490000a8801e080019111526c801a08006ad0335d881064826dc001e0805957001c20803208000ad35a46c805218e2f8001e01ea5c00080800293063d6c800a08033cb0282a880f0080f69b002238817a080067f0048cc80480cf3b400140800edb3e2b6483f0036dfc013008072190005f4807408003fb1e3d6c802808006bb010e6c800c07deec00501c037c0054dac59c002808514bd00006c8062080025f0225408138120490013e072c3400480805135004544801c080a8c700096c806e0e1e90002e0205740020080089f0ad2dc80700a4839f00000c800608007cf0782e8805a08001a5048144806002c85c00183c305400240a6f8c01140249b402a061e87c00c00808b090009fc80fe0776f800400819f7f0006488008,
  0x1cbcc001e12f648008408006d9166d40804e081230b00207c808408017e9011904800e5b9180007c0809e81002b0880a2080188f0168b480545124cc00242108f4003e238a68007808005e7002b2880420801d7b00088c800c080006764dcb48004080350900216c802c087a58d000074802245da88008a08994cf00003c8086080467900ab88818a1bfd5c0042080358f01d4f0803608a246f00005480aa091a86b000010828218c0a401f6022a400002080202d02e5ac801008009fd01181480200586840052a241e8000804bb98005808011f52934488224080495501723081080802c2f005de08028080cdd3004590800c08016930e023880060296940018080543b00357c80146966d4003002c51c004c0a3069b00000c809c0830ac000608009550061f8802c0509c0036008001bb026e008324227758000a0a06acb00000c800c724dac00240804a0f0068c48026,
  0x45f23400a203aa88003608018ad003114807a08012bf00264880a001e438013808001cd08008e900a5a9017a39d44c03d808008f50ed414801208000a308001153146410014083059b00038880300e8648002a0806fbb00703c800a05e1100030080010d08001af00e971003606d6ec0026080cfa9000998808a030e6c001ec007d8003008003fd2305a880180e65b800ba03a0240024080f4bd00013c80c40801a4d01845c80321abc100058080235904200080e624fa24017e0800097034f088018080017b012078803202366c00720cee40002e159534001a0801a03001c70801e0800d8d005bf48094080025918be8c803c0800f9507e2f4804208000650800233050b5100bc080006d08000f106746900b408063b3002ed082a608004931207b4820a3a5350000608013873f741480040800359057fb4804e02346000c80c46d000ca08001df01a334800804ae0c001c08002b30f2f04801a0800107055e40805e,
  0x8074b1000608802804ea68001a080064d0326e48004132e04000c0dbc0c0060be9e8404dc38701c01980800d4f141bb4801008116b3000534804244ac48000e080594d00158c80ae138f500058080037333ebe081c403ae2800285a8568000c20f070000e21f51400100800683031eb4802408004cf2d1a7c80266911e00010082dd73000180806008003ad0f294080260800acf01eefc80220800089080013305abd1000c0329e8003c180000b45aaa0800830c4f0007e1bac5400e2080ddf50009908614bdf44801260ad1dc00241a47940022080061706b25080180adbe000380766d0001208003c7008a4c8046056e80001e5ffdb400500800f5b001f94806a3c55b00074080122b004b0880ae1edeec00520805395000528801408001e73c9ec0800a080438b001824803ca6e924000e0a96407000008810e080d2f100013480d0,
  0x21040400ac9495cc0030081a26f00159c876a08003d15bc0c08022063f0c00080e8c64000c0829fa10004e4800a08001330800463021cc10044027e78001c3921000014042928000c04a2c0000c025958003c9c6590005e08001df016f2c8068080179b030b5c800a08000b31e18f0806040d1f0001e0804c2d00afbc80ecd0fcac00d00875d6700006c804e08005b31f2480803208f50c007c0800757004cec80080c6bcc002e6b1e2800324bfb1400785165a4004c6c4344039e08029bf005ff081da04f75c008808099490022748026080114733f380800a1dd5dc002a0801e2b002058804eb9c37c0002bf7958000a022efc00a2080824f0003608026080ee190069dc827a0800ef92452e0800e42b4c40042080e80f00254080182bf0300016080035f05c01c806c719304001a29bb88002808012cd0580388008,
  0x5dbcc4008002993c003a09a008000c0816c490000f0802602cb04000c72ca7c001608a63030000c081140faa5800420add0c0056ce0798007002ea58002441fc40002a1cad54001440b1cc0004080013908001a5011e5d009c082d3ef0000b4800c098d60100000c803c179214000c08002bd0cd02c801829cf1c002a0800977058cc880300805d7900055880e02acb080178080357b00157886a8080014b058f688012d6fa4c0014043abc005e4a85f000060801bef000dd4802c163a74004608006bb007e00806829a430002444f948004c0808fc90110d0801808059db00f36080a408003fb0050a880060800aab3cbfd4804208001cd19f6b88048297758007808008c30366f88024076a8000480820af10010908058080026516e0c08002080da9f001d9c8040080089b53a15c801408180d70010e480540825a750001c4802a036ad80066,
  0x79df34006c080049d0f5c94800208103cd0005c0803c08444800120371cc004e0800b3f0d55a880240821bd500124080580207f00020080215b000e30802e98b94402c00802e3300254c8244081259f002cac8206080024b967a608012080337900463c800a0800fe92222e880320800ab50026d4808e08001e7a67bf8802a08007730afa4c808c1e362c0036080112d01c5b08052081e5890000b4803c080363707d5148002080095f001b50808a080ca690001cc803a14ccb8008cce08f0000c523618000a5a1284006208003776342208004080134300136880081be1580064080052f2fdb40800ecf066400222cb620005608039a1003a54803036da7404f808005e70034cc829402148400900804a8f0006148010099807900000c803808002770516bc8016080029511b3208084beabc80018ac34e8004a1bd684002805379c003892db540046080084103ae188036,
  0x1b0774008002e36c00a00800bcb00327c80864b1ad8024a05a5c401a48d204c001e025b000006080038f1456bc800e1846b800341e4fb00032084d2a300008c801801e69400f63ad27001f20800761003a648142084be7500007880543bc76000080806c050006d0801c08019491e3d68803608001f7080025f025e3d00ec080062f4a243c800408028d9001ee4804e08000e3193ad080300801981000a5080120800f0d00456c802a0800ad9252d08802c03d280003c01c6e8013c082f5000480800065034500800c095a5490000188008024b780006080057701ee5c80ac135c5400260800557113af881bc0438100154768fd8001e0800101080010f031fd50056080078b04eb20803433448800180801a870009788012080016f0800407018b7d00a8080020997629c806208393df0002f080e894f98000c65b137c004a08005bf0048e0800607a7bc01060805beb0004388156,
  0xab05c00e8082139d000dd4803006d98c001e0801445003498800e080dd0f00037c803008011a1003fd480b208517df00013881324a5ddc002c03ab8c00549fd78c004603580800240278a0001a8412ec003c19999c001e080074f180488804cc3456001701627c0003c546e9800341a81a0002a08041bf018abc806027b5d400240b481c00262dd148016008001e7080078b0076f901523b777c00120800d0301bad083c004e07000fc086f75b0000e8800a080015101842c801208077f3003c0080480803a6d0048f080124cacac00148963cc00040808af500177c800e08016a900bb00802e02721c00740858a4005206d9c8012e08ccb7500005c802e3bcd600008590630000a08016ed001164801e080050b0b820080320800aa9001e7c805e080109d0c036080440805db9000de8805e08000530550bc8050b52b84004c,
  0x1e53400cc04614c0320086fca100007c80ac24b0f40056080091d0023c8803408018a7126fc0819201c74c00ce080025f04bc8080a20801acf0053e481d20802b3f08809880021d8b5c002a0581c00028498f300026080a5a70002bc801201d08000100800af131ffe0800808761000e2080059f11e47c80361975e0000c2376d80006081120d003da4805a08005510057a8802c0d26b004660800185080019104e96d000e08031d505fa3880600b5ce800ac0800f31044b50806e086a2a900002c8024c5e90c001008064090252e4805a1db248000607c9d4002002a44c007e080244d0087b0800c080f91d000118803c08032b3061c60803a0827fc50007ec800605eda000380d6b50004608021af0fe4fc802a08004630630f0800c080137b3f94c8805608013c306edd48046082500005a080962f0010a480c008044fb000444845e0800059d8a13080ac08003730067c8810a,
  0x87e17500015084ec1313280002082bcb7000124800407394400360803d7b00720080560f097c00361e3788002a01c21c00a601ace8003c0820bc70000f0804e0807af50030e480a408d764017a8b8b48001e0802ce10031248090081a4530000f48036159530001008025d90394b0801e0db4bc002c309e3c00520800fb5023c5880180804fbb0094f8802c0800f172ade50809c06da68003a329db401be08149170002c883a809d688006408000b3080013713e9f100060609b400848abe2c004e0801b9100b9a080480ab7500014042b3800e808002f5014ef880360820a2900057c809c7a532c009e08197bd0005f880340800065084e10801a022dbc008208009f706f5b880444f91f000480800ce301324080220c22bc009208010af327ff88022c2ba1c002601a6d80048084fa2d000058801c31bd800044028208003a,
  0x6bd88010835a20801f208237830006f481268635e8002e4ca34c02a8ba8e340096100003d0b239080120800a7b0090bc80a00a5c9c001a0801981017a38800a07f734009001d58c001a089197500011080220688a400540883cc3000024804e05b338000e7fe99400106860dc00360800dbd083c40812c0a8e28002408022a3002ee0800895d6d0000408099410085c8802008001eb08002a5058c59001e0807d59000944803a1c387800c006226803f00998580074d31f90007008000130d02f0801e08018f523f1cc802008137b90021ec801e039ad8000c176320002213a3c400b40800b6f001e8480ba04b90001b2081f65700007c805a080107909581880401de24800260290cc0018202ae4001010af040044081196f00010c801e080440b0069f880240812d9d0014c08042080033501de0c80280800a1f0f2ea481ce,
  0x98ced1000024807e0314e8003602db1c021c080009508000a7078f25020c1fb7640088080076d013c1482e459e6dc004e053848003c08009430059f08028992ee0002a08001515a14f4804209a4e8000e02ac64000408002814011fc8014c31124000a511f9800200965780030080047f0055d8803c0802d4307e1708100089d129000030801a080433302614c80340800bf500e2bc801e080094d297fd8801a26656c0036c39d48001205f1a400d20802c9f002210812a01ca4c023602a950011e1c3a7c00441646d4004606c00000780801567008fd080a429e77801d2080031d06524480ea11c7f0004403ae5800ca0ad1a2900000c809e2d6ba8008e0800d690022a4808a0493680026080033d07389480040f483c006e26ff78000c08024bb002780809a132d2c003c0801d1b000ccc800c0802135020e2c80da,
  0x8025cd00bc288024080187f013290800c0801297010a88801e08038c901116c80c02631cc008c080358100d13c802208000b508000bf06330100366be23c0042093930007e08000ef040d34805a03f06000bc080dc49003e18812a08009050052bc812e4ee7c800460c56040066080009508000b30fdce1001a080006b047eb4804008020ff011dfc8054082dd3300027c80502476fc0018080a1c3000c148052235bf000cc2f8f08006e08827c003c0803fad0018bc8354080007108001cf35940500180800269683e8480040a0e2c100000c80ae08010c10029e8809e0800f4705161c80d0080268108e3ec819a348e78009008010b10059a8803409345000080800377a7ec408012080dccf000dac8028080b9a10016bc802c0800b9300a774812a06c96000141608b800a0080a597000b58802008c2c89000068805808000a706fa98802a02baf4004a08008ef10912080060801aa70036d4801208004c73ba67080880800925c7a0a08006,
  0x800e71074d1c8022080d4b1000558806e331c94000c41acf4001c09e25c00c829299c00e80801093008c1c82b2cb3898048638388c006e04b100001c0800281a50f78801208013d904aa6c8024084e73d0000e48012080031d059dd8808c085460002e3aec6c003805536c0022021150002008004c1135650800c166af8004c08001cf02aa20800e0583ac0046b064d8001408012fd03a4f0800a08072c700cd2c8008080377f008c8c801801ca3c0030b57f9c004e179300004e0800e09006ea480781a902404c8085385b0000f4806c08018d90078dc806c0cd3f1d0000048066086b2b7000118801c0800053080018502e051002c0800c31016cb8804236765400161312f800183c31c801620802141000f2480381ea534001c42d91400600801223000d448060080e5cf000174803c24342c0096080526d01daa88038080041b0200088040,
  0x80d9450006d8800c08001bb00b52080622b5b0c001031c3d4009c0800b9b18a9ec80260850909000188804c080028100b8e08168ba339002fc080bce1000458800a080065b083de4808a08021e900c210804421cf38007e0802e97014f5480b26b6538003812b428002ea11294001a21b6c8001808016c301eea8803048f5c800160801a4d03a8fc80064491c0004a653cb4001c15cc240038080ca5b0043848042042080001008014a11e50a0805008001372b3cc0801c084912f0000a8805001c23800780804a7d000c2880c008019db002cd885b20282d400160803a67000bb88012b39fc4004208017951065c0800e0803a4b05c41c80400d371c0038b783e400f60800a8527717880cc01e9d00024080801500a5988018890e7800160800067782f94803005e5e4003e08204a700073080041f92180018044388003c0ef2800032,
  0x80440b005d0c8018083783100015c8026031cd80010080017f08009350094f9000e080179f001b0480ca037c9800240800bc309e52080120800751010c44806825c53400160809d61000180805008263e10000e0803c08006d9009f2880420808f69000604800407ed44005008004a90070fc801c080076d006c9c8096080a42300667880122e8f2400144b7f9400360804be90018a08018229af00090313c70008808000250acec0803c0dda48019408000c701f0608082082899f0003b4806c080ae67000a1482a20801003004c00840e1179ec001c534c24004a080004908001a361be69001e083ded300005c801005670c000e0800035056060801208008c3019fe4801c08012fd063aec80a208004eb0a35008008080b8cd0027b08040063030004a732914005470e434000a0804f07031620801208013ff021a5c803e0aef80001e6086240006080010d751988805e24f774000205285801c0,
  0x23fc4002a0849d800600830d97000168800e0806cfd01003c84cc83a60c0030c25074004a9317b0003a090b1c005a0379980014082c0110005c080160807d8f00333c8008133654004603d4580008082552f0002a8800a08015410b98d480200391c400120800d8542fb30805808058ab000540801408003ad008f088040080016101ea3880020833d9100007c8064062cf400565d2aa0001c142e480158080376102ace881000801087138d08821e080010f0cce84814208002bd0055f881b05a964800720b640c005608002d700e36880423198040082080038b004b00804e08012b90080c4805008060df00ecbc808408d094f000014800c4b9ecc001c080111501f5cc800e331270004c08005815dcac8803c0800053080025102f1c100f808014d50172d082200800f43316b3080140800cf10c03888016033a8c0036080b387000b108194080064700ddd880fc08111970000d082fe,
  0x80137b008ac0800c0800ddb0011b880306ac45800b602c4bc00660801ef7065d50801c989ef8005606be3c0004048f0c006e1cab48004806c38800ea6fe95400520801b4705d0c082c601f87400c0081dc21000eb4800a077d60004808021c101e6f0806016ac1000360804b0703c0fc80120808ddf0005408044080052953ea0880469485f4000c0804531000774805a0804d29000c60805008001f7046e408232c4ac7c001a01dc68005414f68000400efd0000183580b0007445ec480066080cdd300314c8040a3cc2c0018080003d080028d0836f5010e03a350004803ad40005c9e47b80028080602f001cf880025668fc0060080142f02c9fc802aaeee60002a080043f03dc94809a0805dc7001d288048080002f075eb880c8128888003008233d50006f8813008001b70090788122d2c76c013208012d10189508022,
  0x2c25a800508806d80094134b50001e03723c00240800595029a0c8006030a8000cc08013af0263e8801408147e30007c0805a0801cc9082bdc804c09a907500000c809c080044912b04c804a080f9b90022a880643016e0018e100002f1cd06c818c080da050013cc80dc080326f000b34807a0800097018b00805408143cb001048804208019ab182d4c812a05da80000ec1142c000c0803a150057a4806c08018c103fe54801c01e74400980802653014044803c08018fd002a2c802808002e3017904800c081c2a300152480600814665000bf480aa0800ae5032f78804608a294300003c811a08000df054c7880140801f67009c10801608002a50d2054800e03efc8011e10268404e80800ffb00341c81ea080028d2529488002330b0c00060885141000088801608058b5030c3c802608001255178808018296db000481af240001201abb400780e9dec000a2e6b78005a0800f290811bc8012,
  0x80017b02c9d0800e111f8c00ac2f925c00140b4e24000c2169bc0016080399b0007b0802c08000e906abc880220d2b1c006c09432c006e080518f0004608030080283f002b40807008007db013920803c08000fb0ee9f88032085b7401ba080246b00f1b0803c036648004e08002a500a10480860801d3f01073080a60800713008e4480445b334c007c080aa4d009abc813407ff94001e08003fd00460080ca081714005a6efaa8002a25eda4000e108c98005425b9200138080b71d0031d080885bde20006e0415b4003a0425100158055660020a03215c00220802ce30184c88060031ea800380d6da8001c9e98e00006037b9c003c08017b900c4bc800608009d9072510808a080031d050c7c802a289e4800d4086259f000040806008003d115a10081c608197330002348020080032b01c6fc80b8393aec00f6,
  0x80b1b30004b4807e0800017080010d47c2a100640803ffd00fbb88032080042d0444bc808e0cf978000c0804b0d0264c08038080085103ccd0801e24ad74003c261c2c015c1531fc001008043ed000dbc808a080006b08005b302871100440807907001d388048aad608003a0b84ac0032087ed9d00014080220802bf30035dc801e081595b0000c080f608001bb06219c80a2080151100a7708302434134021c080321d027734810e0801b250047c880063cb38c0024086bb0d0000ec801002c484005a08005db02ad50802a3bdf840006080036d0080d0803e142864004023a0cc004208000490ba9f0802c5f9578009c08004430442a0800c0943a80064080002508003e5293f41007e03f84c00062d5bc8005408015c500f930800e0cb2fc002e0ae46800420801e4d000804800e08421cd00038880480803ebf02c1c882ac05845003be0802b3d0564cc808c0808f3f011fd4801008341950001ec8006,
  0xc7e304001c08787a900008481640888bd9000034821c3cfbb4004008040f9000c3c8018080de610002dc804208061870032e8806e08013bb001f3c8018080138102264c8034c612e400420800c073bcf40801402fe1800460803a6d045bdc8102084583300010880562746b4001008002cf0800779009895002c3d44dc025e11262801ce26db240148084a2df0000b4804e087e2e7000060803c0804fa90068b8801401cdc00232080089b361dac804e08ff40000e0646dc0016056f28001a09fbb4005a08016e5002030809440c368000206d90c00125f32c0000aa91574002a03f8b8000808e7a8d000038809608046390006d4802220c74800265f173400401dca0c0186234c0002300800e9b0015a0842408001190a1118801455223000544b5e28005e080e79100018c805608063eb0004a0800a039da400186b75dc0020,
  0x8003d100f550801208033ad05ee9480224a96b8002408000290800061447a81006008030850006c0801808525d7000150802a080524b02da1480984edcb40058080161900e8bc8438080009d01890c800c08412af0000cc800808078250044d4802a4d88d0002e058884000208003cb0095b0801cad4588003c0808509013c20803808013450388d080044f00c8003c08002e73d9ef08038080016f51ad0080360800e5740dc2c80061ab448001808005ab00e96880fa080177b00e07c803208005cb647e0082e008012970d59c080140803a5101d5e8800a1ba0a40012208c2000080232300004289e78005408000a7091560802408043a9019db8804a0801279003794802408019c70026e4809c08003373a9d3c8108080979300018480dc97b894015808003df0d312c800a080085346777880ea9a3cbc0098081950100212c813e03fe3800520805855000414801248ba3000201723f00004547b480002,
  0x80ee4f001c388044080025100fbe0803c08009f5006b08802a04e15400940a664400680284a40058080152b01389c8038080b1f5000f448126080109108f470808808038d5000a2080782e6a70007801d94000fe32714c0246090ac4500003882a68e0c3400420800d85004c48802e08004a900894c8062693178001208465c004601c368002a0800f170033b4800208bfdaf0000408046080132704497c802c0800cb50032a480285909c400360803833013e6080e4080022300b478801201b39c0072080263b02bb308006233d0c00361bb98800060800b47010fbc80020800b5d05e17880ea08063d9015bec813e080076100353880c02cfff80028080033b25ada880240fea6000480800a6f001e30803c08024df0311e881820e24ec01d2074c1001b6079134006e0800aab01ffd8806c080f6050059b080840804963000458800c0974faf000010802408000f108006c5010659003c,
  0x7a5600003c080732100e28880060801c73193a5c80ac08017d5067a04802607eb080012080c9530001dc80520806c350002d080022b1854000a080366d0010f8809e0a648c001e08018c119a780800a2a55bc000208002090800407010649001c08206d1000690802649f9b4008e100001fba1e18802c08008150147b0806008ba97100005080284999e000661ad9e400145613f400d823c23c006003cc64009004468400460800a1309b9d0803e0800c831b5bfc80180804dd7004a14807c08003d7921d44802cc7681c00962bcaf8002a0802735000bbc803ace862000b602abb400a6080021d211a8880440802d6502b76080ba0b87ec0010081123700326481160800463004de080e219a784002408020e70259a4805008018670018c4809008004550f4a5c800a976c800260080de0b0009408120080e287001b8080a01997400180083260f0000c080380801517000b908034,
  0x80856300e5a080160800503018234800e142c78000a0800a4901ade480060d6878000e6d426c002808976c004202a2b8006c225bd0004e7b807c01220800aa908d13082260800d81067aac800c08007db017d0c806608001d30f756081760801d71025fb485400800dc903ac9c802e080187f001a58800c080006502760080204cf640000a080116f01baa480022edf78002803f8880006080172302be6c800e080148d0284f0800408017a5001fc8803c0801625000e7080060800a1f198b04802675813800de0fa8ec001e027b20005eb4f2040032052ac00052081254b0029f4812c080413500102c80480801a03000b648060080026547f094800e080130d00369880783e2f2801360800c11008184852e5ebea0014a1c87a40050080166f001e44805409658400069e2f1800060e61c400240800e9b0051048054080760300943c801c08002f50d3fbc8002,
  0x80026b0bf754802002af1c00dc63e0340206b62030030608001c100803c812a0800617083a90800e296494002206cf90002a022efc00a8081b671001ac480380806cf50020d480540800eef16b9ac800c84e20c00760893d99000030803214446400b80809e3b000f24802a02fbf800122210f400129ad580002c0800a7f7cf65880b425afc000040400c80024080082701d2b0803c08b41790000188050082554d000148803c05cba0001e08278270000ac802808029e30137948248080512300482c818608001b108005bf0094a90564040070002a08029d7003c1480280834b40018d68ffc0012080055701873880620aa5dc00340247a4000218d208001c080016f14cf7080060800347079b0c805a08006850062d08048092040003610dc64001a0803af30042e0802a080f1fd00054480100930951000024800208001e701a5188004365be00080,
  0x95b485000014801802096c0004025df400181229f4001a0b25c43000008804c080013704e9c080b40800aa90e9aa8802c30ee00000cbb44280066d827ec002a0772a80042161854008208001e708bec08068080058f01ea30801c201eb8005c0800805014a80800a080044533a71c805a4cb40801220800a8549531c807808298f70003a4800a0583b00030084dced0001b0804e0808fab003174808a3c9ae0000c1a9e38000c01d9d0002001e1300036266564006a0daa30027c036d0801ec294a2000380debf00078193180002e0805f5d003744800808045e300128c805a081b415000e208048033850007c0800fa111abb8801802a25800140a0b80005a02b5f4003c08000656539e4804208ef9c300001080105ddb9000061cb89400d40344ec004208016cf023858802e080260f000f0c8054,
  0x46f3800561e09ec01d43f3814006608003a11e8db880283320e8000e0814ea50015c480181cab04000608026c30467208004086adb1000048800e0803f410004f4807608006a3021cf0802a550cec0048080042d00ce6480600200940014037e74005e0800425017e988018049d28004808042f10007f8800e04e10400a80892cd100004c8382bfc95801b008001c992602882dc080d04f00660080ba0800a75cfb28c801208003b3005478808408074e100d020800e0804e9b001ce4809cae4084001804636400120800a31d1ef78801e08043a9000374800a08032090030a880da0c736c0018080259d00658c8018ad7094000c0803413021cdc802208ed31d00001880440800fb500319080064daf4c0066080005908000fb252629001208043bd00dfdc80700c5544026aa5da40001a0828849000dc4801e20a4d00046270e7c0170080018d519c748366080201b1635688012,
  0x8036350054a8800608001af08003fd009175005445402c007a08001390b515083100827dff000450806e188ec4000c08000e308001df01fb450004081e45d0008f480b008026cb003fac80760784f801080d75f800380808e8006609bdebb000014816837b3c400de08039eb000650802a0c0c1c003a08169030001f880c008da4d100001880240800a5703426080a4029af8000608fb9ed0000148034090295900002480a21a8e600014301fb800427de7cc016603250801f80cc438009e0813e8b0007e4801608011050063f08024443fe8007e93306c0038080453100d8f480360610f0000408018f50015a8800e0803b7b03f1dc8114ccd21c00820805615020a60835603f524000c01c144002808026350b9c34801498b6fc002808000e908961c806e0800a9f0073d880289116e8002408080d70100e0805c0be73800a60e3de4012289da580178,
  0x800fa112d05c801208001c904d940806c38fda800ec08007cd940a3081f008008f5285c3081f408029050e2478803662d67400fa0800337015d98802c08021fb0331708006062c840064126edc004e0346e0003e080015b1bfff480720800a6302eb40808e0800655007b8480660ecf88003c719be0001208042b500ea9c803c081cc1b000474800808a13c007c080012500cce480484d75640068080387105069c82e608510eb0002d080ea08000c10cd6d4800e5b4de00018b5c0f0001e33e644002a0b7fa0001208214d300016480580b087400c808003b38d7dcc80ee088b600038618a90003a0816e050009cc801e12c9000146068b04008803518401ca0784f0002a0c2ce150000048100c96e7c00020b7097300000880120804df9010b1c805408035410095e480ba0803e81002828800a080015d0ce61c811008127210019fc80a608002e74320a88090,
  0x800047080008903ba15006608ca93d000080801808002090800335034791007c08000b5016428815e0801c8d0020fc8052084acd500010881a042d49800de08003e500443c80461d8fb0006e06074c000a0803bcb012780800208005c901ef5c8010080179f001284802cd2e624002208003130800329008c41010446658800220800cb92589e4802a082839f0000608090150000001a1a4a1c001c14f994001208098a7000c30802a080036d007c44806008028970006e4813284d098008c3a39600276093ab400ae081810100230880b408022ed000e9080705831d0006e08001010a4eac80ea1991600144026968017422097000461b36cc0012080008308000b301c0810086083607f00007c8030080059508007270037dd001c22e5c4002a01d808004808003711276c880302b996800840c15f0000808007d3087c80800a03d6bc00120b8d2800020827275000ba480160807705000498805a,
  0x800527b33ff880660420c400120a1c980064073d70003c080033b0162d880c0080089f007548824e0802c69081ee4808a201cc8008e08007f700251480121c7f280098080107b0021c881066ebd64006e4c8550006408002874e6eb880241000095546b40804e08013f9004e6c812808000f103185c804e0804369000388804e080010708005db015be5004878a13c007802879c002a0800683349bc8803a080064d00633c80020918500132080188501d3e4801608006853cabc081c20812bed0025d481b0080166f130e6c835a08004c70276a88062138fbc001208449410002c08006080f02b0002fc803c0800dfd00d0248006056b30004e0800df3567cac802e4908a800a40801aad04b47080901085900064080099b001d58806c0800377bc6f108018080198100288080240800b2d087168803e050aac004605b9b0006e08044170018a4803c178294002a08005bf0bfa3880c40800043080010f062701025a,
  0x32544001a5a281000460b3f7c00f001fa6400326bdd00002e0871c7b00003c8012080b01500018080a20818f4900083480485b4c7c000823515400960800f0b02c51080901197b005b00b487000080815ba10021a080165abb440048057f540030080fb2d000474805c080394d01ea1c802e045b700002083fc6d0000dc8094023f3400421e7b00003c080013d0627a8802c0822b97000430800c08007090295b8802808074fb000ac8806e4144fc005eaffa100176024efc000c08005fb95ffec801e01d6f0007c08008338aaa88803c095b800038080074f1cb790800c8e5ed8007e08000d30f7004805203adb8001402c83003c0080033d62fe30802a07d60c0034411804002603ab08000c08000e920bd50804608024170028ec801a08001611404b080585d56a0011c6fa508001608769c300009c801a,
  0x802fb300b47486e27b0a980018027d38001a081c4ab0000dc803a08005030a59f080200712f0005a099e36100001480220805d130068b88008080fa07001c58802a0805a1300070c803a0800a1300f4e0800c1e00480092a3235c005e0800e2101a6e88008080999b00017880420801e89000a54800408013c300b8a4805a0841d9b0004c88024459db00068030380002e0a476c0020072a9c005a0803d9100d7f08040027bd0006009c9f0000e0801b73044b8480180801dc500c0d480060802d4306767880d05c0a480084080363b01bdb0815207b00400d00800d7971a17480902b32cc02cc35058400580801bd1033bf48032080401b0033a0823ea86aa4006604ced800c21a104c007c0903d4100005480200800fbb00c61c8036080481d004550801e080648d01267c802208003350a99b0805c080690b003118802208046d30009e4804a0800ed5038b60800c17cba80022,
  0xb2564002a0800683047450803c080026559c798800a0859a4d0000b48026037928001e0a5344005e031140004268745c025e0805273000600811c0b12c8058c065eb0000c084d0fb000078802c08079d90007c08018577d50002a127e7400181699ac001ca49e2c00020801ddb007e70803a08005fb080067f00474d000808002f90168dc801e103d30005808053b9007f20804a08004cd00525480243560fc004802fc24000a08000c71591e0801ec39ccc003c080c437005d0c8026080163d003e2080de08010e700b4dc8022080007f08000ef1f5d21007208681e5000084805008006530354748052080055174ba58803e08009c7008ecc801202b138003498a81000380281c0000a077094000c08005270666fc806c089fac000e080018500cd6080340805437023fe88018050088002aae888c00ccbe155c003c08149530000fc809c6096540170,
  0x17b1040002080e1ad0007d8804e08008692b4bf4813e0801c09034f308004b8ae38001237931400080800edb2350b4808208000e349f2f080620266fc04da3f7a7801ceddf77400824d5f3800240825ce100027080180800d8d020ac0800c0804c210009188014090700003a0bac54000c08068ed012474801e08075eb000af8801e0868599000054809e08002ab01d8c080100806dcf000420801802fcd0000808001b77b7fa0801647526c0006033ac8000e080035f33328c802e035e500054083429b0000a8803e020dd40096145a200078080c5950003b083b208005090094d4801808001f701cdac804a0802e6f003478802a08e9f9900001480ae08001fd080033701ce89025c029ee0002c0801a6b000ea880de08014cb06151480d0080222b01c0748008080021d2ce624808a083817f000068800420c700000c0800d817d5548803608007eb019ddc80320bbc2800160801c2b0119f48044,
  0x28e380096069adc022e080153d0af940857c08008db0186e880480de718003a03a68c001ea5b808003c18e1f0004808a000000608020e30afadc8008084453100014c80160809c23002d78800e0dc024004008004a9055c8c808445ba3c0032080d0690002308052080029301161c80140bac44007808032ad00ec14802e73a8c8001e05bf740092080b8f70001e8802e08001252d6e6480442b9c7c0036405a5800e47fd96000700800137030e4080840801f0d02daf880900803463060a98803c69a02000140800e2f005cd8807009f0d800fc08017a505652083a80800a8500279082161cb8c400980809c010005fc802808007c303a9d4801a0a1bd0001e388e34003608d7e8b0000388004322740000e0802983038dbc800a0801b91003090808c448ef8008e080419301959c8050037f0c006a086c9c500007880c80800815082e388016,
  0x6eb3800fc10f1d0009e08009070d51f48078080039700e0bc802408001d301384c80240801af300e1dc800408011fb041a0c805463ad7c001e080009704840880420809cd900018c8008281a740012082960b000af0801801be00006c0805381005a08834004b37800e603ed3402d408015672d450c816a080013d161f208046080086925eaa4800e4251e8001008040f90172c8803c0f9f60000208072cb000dc4800c0800ce304238c801c02769c002a1a7a0800060800a61019e2480fc01fca400080800119015004806cd6552c0018d9ccc400120802ba304959880b808136f9001ea88032053b1c007606dc08005c08006471510c0801007dfa00084020bc8001e5a0c24003031f68c00a80d6e9c003814572400220a65a8000e08001cf058cfc800a0800bfb0f5ce8802a080a28b000ad480309f96e4002408000a7080045d02a9850002,
  0x8388bd0000c08056090abf900001c8022665af001465139f400244528b4006a08001990fcaf8801e080139d00c33c8230080260f0c96bc80305654840036080a1e30013c0800c03cd18005e04220400020800b89129b48817e0a3ad1f00000c824608016190cc660802408006fd03d158804a080dbc700025c810c08c870b00006c81560800be90033c0815808000ef1f2d308010078570001e167f6400380917109000014800c08007790b5b4c80820802fed0369a88006027744010e080142f01998080020802bfd00170c802a09e2a8003c10c130003c4a4938002a08002ef02a4ac803c08000c10216f4805e3d2030003281a87c00d80803bf5046024809c0802da1001b44857a08247910011108014080a27d003a288058080020bd0c668806603128400e608001f314f300801c08007f70098588026080058100772c802e08006fb00252080180800a7f1005f0800e0804ac5002af4801c080024b00db24808a,
  0x80015d080022d06c2510054080042d0461f880280af90800301748e800da2bb0c40174080156b0b35848046088f5ff00009080260b048c002a080094900c7d0800a7964940006d2e3700038266f80001002bb60002a08001bb01cb54821853365c01260800ab500b350802e0e151c0006080024b009d68800e0803e0f001ba48016197b20000e04265c000a01fad0001e09ab00900000c808c080adc004c0800a9f001eb481fe080b4770007088234424560006e080025f03ac6c803a185bb000960c2904005c17ab8c005e088bf0000e08000f10266cc808808214ed00042c80aa085102b0001f08046082e79500060c8098080038f01e8fc821408029d7000e7c80560552e00006213b0c00a60801ebb002c88803c0815aeb0000f0803008039e5032010802008005db2160b0801e08009850044d4807c74d744005409efd3f00000c80cc57228c001e,
  0x8001f30092a88034080007f0da9d0802050c29000d2039bb400480800a610053b4801208025010006f8801608007e122ce54800e030790003608011fb082f6c8010405c9c00420809725009300800e08450250002148070080ba410001a4801e03b718007208016ed001b0c84a40813fff0000e4815e093868b00002080b408090af0045c8809c080031d0a5ac0802e0818e8f000114801208043f100084080560810601001dfc806a080281b0006c0800e0885a1d0000ac806a50601000745d2de8006c082ec15000310807001b7b0003e080380b0033948088dc2ec4001a081a0b9001f10801c0a4ec8003c080bb69000e408002091c39500004483240810f6100103c802e080422f00ba788024080036d0154508066082e349000054801a082751d000a7080720820825000d3c80066824e000520800cc703fa5c8036080774b014d30803c08003f1043cf88018080271700931880360800c6101f50c803c05a0e400c0080007f186bc4810a,
  0x8148010011a08194387c880010080112d001908806c08000894e32408060080030550f40080687e7e100046091ecc005601e44802aa01de5c0032116fc00040080202900dec0806801bf10004221b404002e0801d7b07f1708012081280b0000fc806e0952f0016c08034bb00b148800c0314a0001e4c6614008c080405d00347c8006aca6c0013e01e6d4002e08c70ed00004880560808c390001cc82d40800071096054801a5d16a0001298023c00be080013301f14080363f7644012e0807a27003748800a15d4f400440800cb903634c801c0800d2d007314802a08127bd0001b0804408016eb085ef88066a40a340060474194000c080195100adfc80460802417068358806c08008ef05b74080d20800b29057dd482360801223002830823e080058f00815480026a7a7000ca0573cc0026080422900131081e404bfa800cc080202700bfd0808c,
  0x8011f510594c85460a1e10009409c33b700001880260805b010011e4800408b82a7000024804a0800f4d00e4e0806a0833895000144802608010f3135340802808067c10034b0802a08358fd0000cc803001ff1400060814bff00027080320bca1c001e080015d27d430800407e22800a81de9f8008c080d9a50006e0801c083fca10000d880381540d800b808132eb0001988158029a0800120806d3f01a32481a40800f6b016544800a08030550008e880180802a9d022c3880180802a730356b880240802f570006308024080058f2ccbf8834a0854af30000748132c8e49001aa08885cb000034808a0603b8000a080071f00a50c8062080f70f003250805808000bf08004a301e181001808006fd00ae908006080049d2163b4800c66392400620fd018005a02e24c0034080580d00e84480260815ccd0001008010,
]

theorem S0 : RSFrame.seg 52999672000000 52999672997570 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014510400004414014500104504010010510505551414104551544554515550515515555554155555455515455514555554554511554415515555414555555545455555555555555555555555551455555555555555555555555555555555555555555555555555555555555554555555555455555555551555555455555555555555555555555555555555555555555555551555555555551515555555555555555555555555555555555555555455555555555555455555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999671991808 0x0 D0 7981 = true := by decide +kernel

theorem F : RSFrame.finOK 52999672000000 52999673000000 52999672997570 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014510400004414014500104504010010510505551414104551544554515550515515555554155555455515455514555554554511554415515555414555555545455555555555555555555555551455555555555555555555555555555555555555555555555555555555555554555555555455555555551555555455555555555555555555555555555555555555555555551555555555551515555555555555555555555555555555555555555455555555555555455555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999672 * 1000000 ≤ n → n < 52999673 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999672000000 52999671991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999672 <= b) (hhi : b < 52999673) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999672 52999673 RSData.cov b hb hlo hhi
