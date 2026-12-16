-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999650
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:45.783621+00:00
-- url     : https://prove2.me/submissions/d9d5c2fa-5487-494c-a553-202aad0ac35f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999650. Every even n in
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
  0x1d79a000b208000670de144803802e65400060dd1800022080485900222c80320e56b80058108168000808001c18602188034080298f0a719080140811989000e788006116f14009c0800bb701f42c8042085b9c100014080220969edd00000c801a0b9de8001e080166f010e14801c033bac005c085a5c0022080f5470001c8805003b8d804fc08001d3407f4080020807bef003bbc84620386180022069324001e1561080020081237f0000c880049f7cb000a408114070000f880340800551072600800224f70400060804541006bb080340900d8002008008ef0135588028640a58005a08002b3015e4c8032080e705003d60800a04cc2c000607344000200801b3705c080800a0806ebf001194806e080047f24fd10801808001bb01562080540abb48000a080229100ed9c802c04b7dc001e04de70001040e810009012c3f0156c,
  0x26e9e0003008002ef041b808020080035f004c40805a08075bb0001f4806c08005d10036a4801e0baa2800040975f0003e2d476c0136026208003c08003f507d250801a0800097080019905c1d50004080b53f0002ac80625e8790000cd75b38075c080031309f64080161ead34001e08654cb000258802008002bd1316c8801e0809c67000b84801e02efa0002a08005e700744480040442bc001a58bf50002e080059f059754810e0803c010057a8801e33e6f40012091ad8d0000488024080038f0800529005971004a080085f14717c8018086697d0000bc8012083b5c100011880460800115015054805408277e10002f480440337f400060803b9f006dc0802208001a507c6d4806c083019f000a8c8030084783900009c802c7a3d2c000c2f9e34009c080755f004574802a1f0d9800340805903019020806cd27cc801c80800b7b104fb883ba08005cb029dcc8078080f2ed00015c805622c4d80084,
  0x7c415400561131b8003c032f50000a2df99c003201ea780076080e16d00170480020800035172d98801c25f9b000e0080043f006350800c08452e9000448807e9a892c004e92d220004c08030d70071b8800e46a80400a20808cad00066880de17007401c204e988021408000a7080020903a2c10120139b0000d40802b9700111880180366f8003c0800133080052f01961100820e7714000c080015b29f8ec80cc0ba95400ba051c480050577bc8001c08002e305e3b0807408019b101d97880940a33200008770dd000181b9460004c0800af30147a8804a0483f400940801025000ef4805008004ff0037e4811e28e69000cc20ad380474088f0bf0000308170080038b00b450800a28cecc023a0800ffd001518800205e2bc0046085009f0000488002080630d017e84800a08081bb0047a0801a19c2c4000c0829903000b14803a,
  0x801a4d0372e8801205a3ac00047d6364014a080045d32ad68800e04bf4400040800bcb00b6dc8002080134305f38080060808ab5000adc809a0af74000780803d330532b082421f54e4006c08045ef02a044820a08090730012e08064080020925312880020423bc00588e2684002a080992900033080180a97a00042080169300ae54800e39cac0002e080263506294c803c07ed5c001e988bf0008c0800ed50581788022080017f064e6c80aa6c7580018a0802831001f4480080bed5c006607a410002e08018fd002cac801a246200000a1b69fc004a080d081000ba88226080072702678484500a8269b00000c809c080026b08005bf0070ed00a480cfd40042024da8001008061e1007ea8805008023c501fe08801802a68800161c41840054082fe0f00024c801a080006d080013915851100220801aa7000f24804e08003fb0800511004411001e12981c0096080b951004848802a,
  0x800097080010117f081401808501b90002f0802205fa6c0024080125f010a34801e8a3eb80036023ea400121fbfa8000e08199930000c480187bbb4c002e080005308002ef0911d101020b2b3c00081ca50c001c08001c918300c801808ac10b00002481020823fd10000f0806e0808fb300aa1481b60ddf4801080af8c8008e08001a308001a502ba65001eaddc600032080655700067481d4080474d02bfc48066081ab2d001868803ab76c9c0020993de4031c080051101a8ec802a0dc6080020041d58001c5cd6f0002a0803e650018cc800e0d9a20001e080a0390008b4800411990400060803edb0033f0800c02866800de098a0c002a080788b0075488030080004f2284c880421408ec014402040c010a04bd5801d8080183504495880080503a800160802d4300189c80a408064f9011e1c8004038de400661955a00026bca3940036,
  0x803d0d00996c806e0f0680002a8e4554006408001b708387480e007a98c002408011a100cea4801e0344e000123703c4002e4e816000140428f800040805d17009f3080a20ae54c002c080025f48befc81f2065a500034125ec805b40800aa9aad9a08022080070901152c8024080062b00242480080745e40030083c30b0003ac801608766030000a8800c0805c4d029b208060080ecc30001e0807208b6b0d00008480240297fc000c080d8ad001c74805a036078002030e9780010080229f0511f8800c081af7b000e70800608022630629648018080074f838ee4802603a318002202532c00300801999001614803e78f1580004023400000c08df45700007880269cc1cc002e2c8d40003008007273044a0804e08000b5135aec80440800c410283548034087fbc700003c811c080153d2c948c826208008050036a88012d8c384018e2844e800cc,
  0x56704004282b7400016080858700594c8032437ab0001e87670c004608009f50326b8802608006cd171794804095a2ac000c08028c1000d8c8018471c0c000208000490800053097091003423c80800120800b5d3c855c8048021a2c008a08005291807e0802013fa200024083b8450003b882ac080125f3be24081aa08156050018ac800c080022304b1f4800a0800355008ac0802004028000480805507001c30805e0801d89002afc805608058a90005f88166085094d00006c801e023e80006608002ab00a8cc801a0800065080018d10e28100225e7c9400420802f41000ac881c20800089080026901b24d0438216b64004ed86d380018080004308001990c54790020657e78006408357ef0006f0808c080cac3000238801c0886200026080047f0430e4807657952800140812ea70002c0802e08006c57baa7c801a080074f0309d0801ed61dd40004086724f00009c80140804ad5013714809a06d5f0005a,
  0x73728004a086265d00005c80ba0801fff0ac0408006080c09b00017c807c05cde401fe080504500ef4081280800185014ff080162e6974000605dee800023c305c00180cd02630000048012356a200034351138003202668400060809a7500020880180806c77003e4880c40a16d00068080006105830081de8c7804006608001bb5c0fb8804a08133f70017bc817e080ba790008e8846808080f500efb880ae1605cc00080800557080074b00490d0054723884001e08bb3f7000038802202b9d40020a4ca2c00649c255c00140803fd3000e74800cd0bb9c004e08018b90037a080586c3c30001a0819fb10000ac800455fc5c00240ddae400081b8bac00ca091238b00001881fa93e504002a4ca0800006080040f04bc748096080159b00137880c408026290063c0805608057c5009a9c80ac2dcb1c051e0809737000380801c08001cd5404988002,
  0x835a710006bc800c0800d8b065134803a0802795002e3880240505200042864b940008046714008408063f5003ca480040800989009144808618f3100196080056567e4d480200802d4904a3bc8016080026b3e5b7880f20800b93001eac80e2051bd0006e06eadc00580801da500192c803e0801b4f0327588078080021d01fa188058088cc7d00004880740804f2d000620803a08006df02fd0c809809328400120a513c500000880340803f67006a50808076ccf0000a094257300000c80120804b65025968800c080f4450002a0807a06073c019e03031001c608004eb00defc80300d0584003c05c79c00a887af740066029e500012a5bae4003e08021411171f08018052fa00036080290503101c8028046fec003c083b58100054c81440800557002fc483de08023ef000f18800c0800af30247b080080801cb705c48080060800e6b001754808e08007d30e1ca880b60800b7b00f97c8052,
  0x8003d7008470803408000c508000e904a1d9004a0312c4000a084a2030002a080c00800a9f003de0814c08002770122d880de08024fb04fc24800a082bdcb000498801204a4e4000c08038570114e48116188bd0037801cca0005e46ee7c000e9624e800345aea600086080127900954480360b47b4f000008800c06aa9000340804e4f002268801e083dfdf000054806c0800bb9914fc4805438c40c004208005a738da38805a04365c00c8053bc4003a08016f92949f0800ca1bb48003608007cd02784c80360802c570645c08014121a180010b4aba8000e0848d150001ac80e8353ff4008a0801ba7017388805460933000840804f25031b18815e0b7947b000004804c08001f301575c80081adb5c0006163498000a057a2c0012080015b03bb2080bc080065b3ee1f880e4030ce00070080e9ef006180814a08006cd05bc5c81ce080025752ce30801ea1fd0c0050,
  0x484f4003a080051b0127b0800c08005113e4978804a08003d703bee480040b649c00383e6f6c00100807dcb000b04800e0809fdf0002b0802e08fed2f00003c80260803091022688807e0849213000044804e05a35000dc0801b250117a881640363b004bc0800449c1ec8880be0801cb7004b3c800c07185c001208004ff0094208032036b8c000c91716400520d4700000683a9b4000c0800a39102024801e08001fdce2aa0806226591c014e064bc00042081a0cf0006548020081254b001c1c802a1614b8002e024a2c00300805b3d000624803808095e30001e480ae0896d7300002080ac080079d02497880c0081d680242060cd401741182f4019208005cf020668803008026650b2648801c08d360008a07ae74003c01ea2c00320b55500010080157f0074d080bac6951c004e3f4c80000c0800409003b88801e01a1e4003e,
  0x8040910073a080c060aca0026209600c01b808005ab3c64e4804c080008301d76c8006080157d30a7b880080801d21012928802a080a3090096ac8036024d48007e080019908003fd00d0b50004087db3300014480140802a6b02d9f48112080008908003550250690038047e880016080b65900120c800e08005bf0bed5080dc08011c3000e2880180aa088003879fa08004c0805d4f000f00802ccd8dd80004080003b391260803608047dd00bd6c80560804b1f026cf8802466bbc0000608058df000514801c0800e3500a23c8096031f5000ea020244001e0800c0b007ec0879e08223c004808033ad055c5c80363e4a0800de043c740018080d75700195c800e0801ca300128080102951a0002c080224f0051988036080148d001eec801208019fd004498801e0d46fc006408001e72660c48036080019901d0588006086d9e100012c800208088850064a88024624d30002ab76fec003608019490031308006,
  0x8108ad00046080543ed868007647d0cc00140802287003a7c804c080353b004104801e080416500fbd0800e5da22c00880800bcf003e648018334d1c00441d85bc00acc133440030c4e7bc000c0800ce525bd748042080020b02f8988128083a46f0000e880ba0381bc002208003d700add08006118b54004805bee4007808003a100e16c8128028b34002e08002ef0097088008080077900cba880880d78f800f00826cef000228844408006a300a5f080c6080214f003e048002080e75300244080340802e25001f388014ae7ff000300800355007030804e45876400c45079b400728a8fe800140807879010be080040771480008086d9c9000028803408000a708002411b61e10092080038b08007cd004bed007c0800fef08a74481c80812605000a5c801a0809caf0023c0801c1b5688001a080719500691c8022080114717049080120453e40008080050900a39c8042151f48009c,
  0x801d410015cc80960800115038ec88036164c94002c0800259721184800c0802b97051644808208c7a80116082d4af0004ac808e16eae0000e08002ef092b84803a0818805001290819a08004b1203f9c815408009070052a4837208000bf049470810a0800035150874c00407ee1c001a08004630800655005c8100220c186c000608024f700609080ae3abfb40024aba2fc0032080121f0013d8800a0e874c00440808bbb001b7c80360811cbd0001a08030080007102cec0802a08053f3000d6480420802fdb000bc8805a037da4004c0882b41000024803c08052e5000c24805a8dacb0000609ad94002a08002230b571080380803ba5014c208054117a5800100803afd005dd8802c08000a3025780806008000d3013cc08022080009d08000f11350fd016a0cfde802100805a0d002098815c08003a9276b90824608002391d707480942485ec000c0aa3dc004e063498008a08033c100402c801e0c1698005c,
  0x80076d004be0803001a9c001e0048c80002408af65b00003880220b3afc004e02311800480800d5514fef880aa86ec6c004205c11000fa0800be900f24c8098338434019e01ee30005e2dc5ac0006080028d01d3288096396e64002c821efc004608003d705a0a880146628f0005a0222bc000403027c002a080187f185b808024a754b8008c02602000c60801915000b24809a1054e00152068e0c027402307c00ce02f63800104946e8001208038d701065c8072a9c6b0006010245000068cfc04007256ce20002c086f5d7000038811e106f74032c080142101dccc806601d738000a105eac0032a94350002e08001f70800265033c6d003e022fd8003c02a620002808032e903a2f0800201df2c003a0c67c8006e080089f003dcc800c08023f9090d4c8058,
  0x806cc700047c80120803cdf00eb30809408044bd02d7f8803008007d300feb88032080550d020e0c8016331008055415d310003602606c00cc080aa39000a248210080038b080093500422d003002f0b4002208e5b4f00001880240c3ea0005a39c1ec004808005f30a77248050057b8400403362f4001e080b7d10051008090209ca0002006a5e0001c080164512dff88006184e540012020ce800aa100003d0a03cc801c080267b0dc97481acd395f4012c08010a3003cd4829a138c28000a160884001e08004e10073f8801408028df000670802e080015d033fcc800c08016f9002e7480561a20f001d2382a4c02c6080020b08006df00b60100607d6cc0000c044f18002e0800c61003384800608042290132c0800608263a1000d5c800c08014710061a4803e0abca000122be35c00460802d9d027d5080840325680068082c1590005a8807c0800e171c0aa08200,
  0x72c61c00280800dcd002274805a080150b01afb8804e08011811c9e0c82d00841b7900009c85ac08029210338c480cc08001cf36d68c800e08002f531091080a2080edfb003d548048098c54000c65bf640010080c56f00012c8026080010d00f9b8801eb2e80c0016080009508001f304dfd10078196fe000208c87200010531780000650f1b4006e080056500975880361452dc00062a0a60003006df4000484657f0006c0800fa7017b28803c5329a0001008016bd0023408036071cc4003e2477d8009a26b35c073208009890189c08050080a585009a6080040800af1003a688062080102501922c800602dbd800160802089066a44804426a6940040100003596b1848092082f15500017080040801127002898802008005f30613a880041d83e0002c06f3b8001e06191c001c0801997037adc80180564240024080914500099c808c08005b30041b48018,
  0x8cb1ad000094804ea00b38001c080004919d700801208000592c6c34801a08005952655388064049e60008c525e380006080214f0105a480160809f8f00dfb08032080c2cf000634802e0d84b0000e2db9bc0048039a84001cddbdac000806a5f4000c0808bff0133b4802a0800f950056b08042080139f00f514802a0809ba70017188052080018530b5a480060218b8012005851800480809d6100f708807adb71ec029408171df00160c84980807e71002ad480480235640016957f3000440338d80016080006d08000c706540d0030cf3e4c00360bb1100018a4c2e0008408059750224e880440800d79003190802a08010f1243efc80ea080c24d000ae88006080a4210036ec80662d1990001c0801a5100f258806c080023923ea4080020803a27001e148034080035b04773c80120802135006f90802008016f7000f708010084225300009080380818cb90013a080300806fb5006b008012,
  0x805bc900b3e080c4080144500ca0880e6080025f0e338c8234598f8400960805e690068188076022f14004224bd48001e080108718b73c803e080c4bb0014f0807c2907d8035008000830449988174245210001c11a618002a08008e100f3548012056a60004211cba4002a3c2c8800bc6daff00084615788024c0d4e3000241f0508003605ba7400160800f5b01a130804808001a3074e8080627f4eb4001c08017cb00ac1480364309f8001a080ba7f007e4c80420807beb017c2080240800b8d0189e8809a08024d90a1ebc8006024108005a080451300873c8036cdb67800120a2f8cd00000c80420800119080064901f9b1002c02d3f80042080004f05c35c80dc08090430001bc8050080035f08003ad00d2f5011e1c1460029a74bb0c01ce07ca7002b4038b4800be01d7fc0008093325f00001c8030461a2c000c0800e2f08a8e48048,
  0x802c0903fed0804e3551f400ae0afae801b884174800420800241008b7c803c080382107b074800a100001f522f48c05408004bd08361080381106e000161c82340026028138002a62beac0082080001f0e673080260289dc000a1c983000667086cc011c08005516ea9a4803c3148e4002e08009eb001d88806e080224f1258f480040a494c001e080041901db988038080092500449880f4080018504a82080740c9748001219cbec00600800161080023901675503a0213f0c033e01a488002e05b32c001a0809f370001e880222c1e04007a08007eb02fb7080820800f430201fc800e080b4c1006290800a080026b00cc6c809c08028bb0a422c808c08001bb02fb8480940800f2950784c804a08024fb0011f0805a01c22c00280e6ebc00265ff140000c0800e096291588030080013308003f100d139001c51cb70002a028dac00082bae3c0006,
  0x811fec001808016db02739c8152096fa0007c227d1800240804a8f02c2e0808408000b3035fb88012c12474007a0800119068f00816608071f500137480f0080001d080012544cb2d01a40806949004e84800210000353b3b88803c1461100034081d34100088880680807ea7008198803c8ac020000a13f4040014080e84b00027480064688a8000a11c61c001801bd740002080410b0055f080b8082c7b90007e0805a03236401a0036754041e01b1500060b5ec30003202452c0012080bb4f000748802408008dd0036a08024050ac8001808016bd0414f88054080723b000e00800a08050350181ec80181f623c0012080020901e61880181fdbf8000804fbf8000c1081400058085f64100009080c80844a4700010080d00814cd1002b20800c6f92b800265f828c004e806e60015a08021af0217ec8080490d2401c2083501d0005f881fc,
  0x7756e0005008006071d08008040d69080007e181f5c001804997400a208002ab0397b08026044b6c005e032a18004203d524005c083b6c9000104800c08073c10192ec8016036ca8009e0869cc012a2c26f800b61a11c400ac083acc900006c80084e8354003408043f1000594807e08000bf191f4080120800d0f001e6c81bc5969ac0092080003b0800373045e010004639bb8002a080194911f304801e073a88003804b02801083adfc80366110c5c0024080148d00a42480580812d1900417c804a08205b1000a10810e08e30c00240811c230000ec801608000a708001df02580100de019eb4001408003a9006ea480ac080096b00564c801808008bf013104805a08015cd00dda080241298b8001e080d08100015c809e0802897050ba0826408036f700ecc88072080010108003a10198bd0022080006d08000890aeed1002a0801ab90028a4801808003fd0b46fc8036080018d00d7408006,
  0x86ffdf000028816006904800020b6cbc00060801df900165880120c949c001846637c00480806fcb00055c8012080163309f5f080420801a93016084802a672f2800128b38c400060836f370003c8800608057a100035c8040a429bc00cc1b7fbc01fe0801b6500388880e6080d4a5000ae483c001d13400040807c1b00e01c801e080a3fd0014888042b4bc7c000e02d298003c02dec0005808145bd0000f0806e08390a90001f4813076b93c001a080010d0506e0801208004494331448060080016f265cac80820899f5500001880140934ff9000010804e52e37c000c08017cb00c554802e48eb80000803cad000526e922c00de14a630003c0812eb10001f8803008000b3083fb880440bbbb001ec0814aad000de88210086234d00008881e60815b57000964818608001cf04e9e080040808dd90001f8800c08047c303da40800c031ae8001408002cf007b808070,
  0x944c40032ca01d8013c939300000c080025f2f28a8802c343b5000103e283000c00800061080020b33ac51031e080085161f0448270080b821003c9c81263db1c801b851da08001e080166f056c14802208002a506e9288050080efc30027b8800c080a5a3003e20800605b8c4000407e96c00b002948c004e080ac6300065080462fbac4000602344800140800071080010d02f59100040800acf0198d8805601d05400242a32bc0022080622100b070800e0800035075f4c801008003a100933c800650caa800500800a3d04b3e8800c08083cb00167080d208024670015dc800a25e2b8000201fdbc006415683400320800b93001678805a2c18e400be0807d330003d88014319d300280088158f00015080e40803ba5005778839608067e50007bc8036080035b00e610804208007e15f33f48030083a5a900017480b408001f31b0744800608030df0025c8801a09068c001e,
  0xbbeec7000004804e080010d027da8812c08000c74b69a080280a70d0004e0805435003a44801409027d500005c80960299e000222d651c005a080227f1220e8800c0e8830016805c0400456080de830047c48050080c31300037c805a08005cfaf20408058080637d026670801a0296b4000a1ce978001e080177b0059f48020041d5c00706645e4001e2f74500032080151f01ef44810e07499000f00923bdb000010800a9c5664009e04e700002808001fd01725080664e570c007e0812811004548804a9127e4002a1d20000004080007f0800373061549009007db380150080232900c858807a08000b501ad4c80d6048e8800d206ea5400c60800f07035e9880bc0800cb9012c5082520802f6f000694803609a120007e0ab1f400040b4f24006e08070cf0002008034d43118000e0619fc00900800115228514802a080006b06a1a88016,
  0x21f34004e08019b5004a3080281c8840005c0800bdd471d28801e0800b51490c64800a08209ff000078803c08000e308001c1184d41001e05ae4c013e08267ef00058881820850aa9000034800a29403000f803590002a408002d70a8fd8810e021d7400144c6bbc002a0803a630024e0800c027ba800be3e62bc008008110e10001f4800a588b58003c080142f001e008020cc9dc0004608036f7017a6c806c080097701b8dc802a0363d80006080d427002c7c80c20a85f8004c1b3a20000e95066c000c486f8c00180233b400703c972c02300804a810012ac819c0cdb3c048e1c5e68000608007eb0496fc80280800d010067ec80120800cf7012948802608001df08003970253b500120800dcd00f14880540800ef9001ff080462d98640048080079f08b374801808005a700a14c800ec78098001008021d70194e880060819c550013d4812c84bc940008,
  0x80006b19428c80060800af100e538806e08002e308004550187f5009a08000d308001b705161900742f21f0004687ac4400bc0805bf3000c7c807c1d59ec00025de77003241bfb38019c080fe2f00087080a20b136c0008080bd190021ac800c080c7fd003254800608002ab0059c8800c0811545003d40805209fc3c008401c77c001a6595a000701a5b0000f269bdbc003c08029e3002264816e5cd938001c080033d0051f0802a9713dc0012094e8d9000018801a03fbb400e4080029311225c8102080efad0002a880160b978400020803749000e78805e08021490c6fb48042080a4270021a8804e02d2040024080063d0023c480d208001d3041ca0804809d8f0029c080020b018f28806608510410003ac80e412cc34015a08023ef0036908024080263f000ca88068080127d000d28802e0803f650006cc8036080fa07002e508018080058103c600800e08004197b7a5c8142082171f0002a0801a,
  0x8013df2a29c080480803ed7003bf0803002e45000280800329005a00804e080259f001cec800c35dfcc002a020bc8012e60358400cc08007f721af4c84380ac99c006608013c30068d88036524c14001c0ac01400240c1fec00ea083b3230001088006080002b0cdbe4806e0800e1d001660802e0817c1700135c8080080758b000854818608112990002d8802a084a1c10000c4803a081db21001830800c0806c8f000738801e088e75f0000cc80620c6f2800660832f770004f4807602cee000205002a00064549e88000604a13c00720804111004f9880145c7e00003a0eaaa400660b19c0002601c2940276cf1a7802500800eed15091880060e022c003c047d2400680738040112020af00074c6e6c800180b2fffb00000880160800bfb0263f4809045c1140086080029308003f50074010084080093500dc788064960ff000ae,
  0x80011508002e7015e51001611d0fc001a0800b93060fb08004368fb800207799d8000a02a7bc001a081784300032080ca0804165009b1c8032052df8004e092a2b30000148070080b44300027c80c60ca9e0002c809de800d008006d3039df8823a02345400141d800c000c71cf6c005419621401868aa94000e2080112d04a37c807e6f900000140800b3f00174880300800463044c3880ae43c2bc00d0080078b2372c4806e0801459065720808e0800f4f0013a4804e0506b800200792c800060804efb003d6481fe0800a3d0ff1608070c45540002a62934c008c0854329000034806a082c1bb00018080840815d1b000438802c334ea000880d42b0002a13134c000608b7c3b000030814a080019102a99c805008148ff0001fc809062014401d2080016f03c01881320a0501300000c8036080215f0014b8804a0320bc006c08003f500feec801e,
  0x80018503801080780c8c40007a0801bd10425b4801e72785000960801de1053af481a8091a5bd00002480320a42c6f0000108004080026500cac8801e08018b900225c803c8140a4003208001cd00af70802e024c9c0246080202d0008e8822a0d1cec01900801f9901b8ac80c80804c7f00106c80301f901c000a0870af9000090806e11d38c0076184818004e08043570018e4800208002a50c89388102650ec400662d1928005843c068000c08001b71097d080620800e09002aa4804808384430000dc803c23c314003a08077a7017eb0805a080085f353cc480060800665a2dad0801e08149a500147c801e08062d500088880060808e5100650480200800239217e5c80240f0a4c0042086843b0000e08058080172300b7f0816408030fd012ab881ec2e441002b008004bd2122b081680808ddf00daa0806668570400480800ddb002c0480120800509008160802008014d5007420808408001cd8fade88024,
  0x8086c300051c80a8091d94001e251f4000c008179ed000fc08134021f280012c9647c00be034f08003c0800089080009533054100b639f60401781344b4005003fe2c04380295dc01745c40f4000aaf4f88000208011c30a5ecc804c82034400140862ba5000044800c4f7a7c0066a3f310000a08003f514565c803805321c0022083295f00031880300803e0902aeb8804808005b3003a68801405e9f0004c0814e8b000d38800208a64c002212e3d0008a082581700036c804202f0b800f03d6c0800b60fc8b4007008009556d2534804415fbe4000c01c544001c080096b03e9f480de0804969000b58807e2360dc00f61132b002d85e56800052080014b036c3c811c029dac00425421e000d608000fb08002b3033aed0020080357102cccc80b8080015d08001cf058ecd0056082383f0001188012ac2fbc0022,
  0x1c8e00005a0333ec00460807d8d0003c0807201c614002c7469b401062feab803f0080dae70042a88020080003b0615f88036039ee400d208054350111c88022095d0c0006235f0800b4080040f01ca10808c2d82d8007c08602db000180802a080009508000bf14292d000c93906c007e0804115000648805c8906200030080025101cd00801e08004a302a05c806a0800b8d07257080120868a0d00009c8048246d5c002c081c3b50001dc8042081f6070001a08006080b04700148c8066080569b007c18807808604d5000038812408000c145e0d08288080060d005f4083bc0842b650001a880180b499d3000008801c08116c30014a080267d2124006004e7cc001808119e70001ac800604cc18005408002b302039080240800a210029788028ac129800142d56b0003a0808d410002ac807e080016708004810141c1003202cc24006608ca1cb000050801c06517800024b20e40004,
  0x83f3c4003e112f30018413f3f8009e0da15c002808005c900621c805404854c000208001eb039f50804e10816c004c100003b2062d480de05be00006c364b7802300802a5500b3688114080100335cf60802208037a9001b0c800e08000d35aff40803005afa0011208011f502889c801e27408000560802a6b01192c800c0b2154004c01dfdc003c54c3fc00a40ace4c01fc9d812c01ee03b870002e080063d002634801808003df0483fc801a08008e1056950803c0840f800160801051004374802a020268000609b94c0054080365902460c801e080064dbde088804408129430001a08280080031d0262e080f2085628b00004c800408073df0003e480385ff9b4002e08049730006188014080a10b0089808028080159b2e6cb0808c08408fb00011880820865b1300003c80a8080013308005ad01358500360800dc9001fc8817c0800c5f0277a080240f67a8000c,
  0x80055708005d1004485006608007e10097d08042024dcc00c035ec24004008095cf00492c8036027780000e08003f519096480123d43c00004083e25d000108802408015911abcb0804a0800c5b01ad2c809c0456dc0022035b20003206019c0028028d640062080049343cf78802a08001f300848c80060fd408002a0802d9d004bd48024080d51f00011c800c0828b53000064806c1c1c0c0016080283100429080140800905010748802808001cd08003fd024d3900141b9ef0048a0a391400de2a0d200056080949f0011e4800c08001b108003a102848d0066080102100667080ae79f0dc02d0bd75d400480802195010054801e0800c0b0110f880be08029bf01ac34802c13b664000a0bd36000060800f47010734809608000fb1b28f880660813faf001fbc8002020458000409a2f0004a080081509895c802a0800eb700153880220800db700ec1c81746cf78c006e0800bb7006fe080fa,
  0xbb9fd4001a0826f8f0000a080040800bb7008a788018058488003208006fd101e24805a0825c81000c50808808003d100d8008014086a495000088803a08004a90ed174807e08029ed0362e88014083c421000440800606b9bc010c1e8a3c0092101fd800fc08001eb074900837e57768403f61c02580004080984100c8d0801e08008a500a83c800c0802777025ac4805008f1ac000408008593bdfb4801a0801d871c20e0810808050c900d9f0807208270c100098c80165dd8c00018080059305c370802008070ff0014508004080089f01cfc88042080476f00666c805c08000c12fa13c80de033e3000a680ac3c0030d627a4000c0818aa30001a4802043c7ec005202791800900802bcd000558818c08002ef005850805a0800da300d8fc805604aab000f454c0d8002403ba60033608007790047dc8026080047f52b1d8817ea7955c0038080dd9b0006ac807e60e9c00042,
  0x9cee800620809f6d001934807808026ef010654807008108d90054cc80560802a7301eb1883707595b8018e02f1f4018001e40c0024080009d0511b480ae0f3a28002a3442e40022080783d000ea0800c0223f8003c08000fb080013706d291005c0c3188001c10bc600044080946d003878801620ecd4004e0815d25000630800e0802351001dcc80100304140068363d6c00600800df3003554802a08018c721a75080a0080005904e39080666503dc0042080064d002820805a08062410024848050080065311200481ba06c6d8023a080003b080011995667d03360801369021be88014031a500010080145906a17080240804bbf01e798803c0811737004f5080380802303005000801e080089f03e42c803c08001b106a144807633e220002a0801e951513148002021118007e05bf64000601e100001e208fe4005a10d050005ea15fec002a168f000036,
  0x5e8bb0006408002f900a6f8807e2c720403ec0823d83000d3c8168082738900019c8018583eec000a080022dc50ac080020809f7d002e94803a0801ba7022458800c51c330001a09f59c00900800cf708108c8004a1dc0c00482a8dfc001e080138b312798801e080080f00d94480de0802d1f0057f0815e080187f02729c81ea0800059619380806c080af2b0023288002077954000c2a377c0022080007f08a8e8803c082f6950000908018080081501a7608060080398303402080ce094880100002c839408008f917cc94802c08feea500005c805a07dbd000241f4cf8000a023fdc0014040de4000a2336880036092d0c0026080059300fec0803477f4a8009208004cd024f048076052a88004805e6c80008080020b064568802808000ad08001012a2749002008020c50011a8809408000435308508002080114700229c80ae096428100001080fa0854dbb0002c48060080038f0535d48162,
  0x802501014afc801a0804417003620804e0232b4002a08006ad0026b0838a080050b998414810808249f10002ec802867b5f4000e1710a00024080fc79000b3880b208008710071dc802688e3e800c0080044f071fa8808a7e7084004e9cec980004080030504deb0804e08000df08f55c803c2d1fa4001802262c0026080006b1fc460801c080062b004d58803002a7f80090080a7b90001c881320217d4009608002930065888050081e4a30000b881f808333df00005881ba0800d210012b480c2080aa570002908052285a1400900801247008e14800e08001f7187cf08022102d8c00260829d230000a0806c66cdd8004028e888003c080032929e77080020806d270027d480360628a000a022a220002a497ba4014c2a101c010208013bb002210800a080001d1ae8fc808a082098001e622824005a084b03d000048816a080b4e30020bc802804068c0062,
  0xcfae78001401c64000be049a7c005408c032b000024803602f130039011ac90000698556c0012080004f3d2f60801a04a41400100800e090032dc80020806ef301f3188048035dc801a40808c8900083081c6057204016e45c7f800681e63980018100006106e6d8808a09c3db3000014804e38dcc80024249130001e080892700443c803a0800b2d001aa0801a0551b4008e0276f0003e08004690251bc803c04350400e203037801bc08002d700a3e0801a19acfc000a08038710010f8804a0801b31003f748024375e6c001e5270c0000c02af58005a2a513400123a1e10002e71496c004208001cd080026500be5100501017b00054080d8f5001e8880180354b8002408009890e149080365d859c003c5a61ac000c08261cd00008c8046080001715fb5880120837f2100050480362b35780042,
  0x1b7f58002208bddc001e09972fd000018803c050010000208006fb01c19c80ee04ac7000025fb43c006608051f50091c0801e08008410051948006080277f000808807208591c10002cc801c042cfc002a080015b0800359017c8900080801951003368803c046a000030aa0060002e08084af010cbc801e0801615263718801a036fec001c080005308006410334a500380812a51000de4803008047e100136481e0085e3f700004c83e40c316c019ecf5368006c2499b0016808003ad1c0520801c08001cd012f7880020836d690002bc800496fdec00268eb650001c93c588001808032e907b9d8800608001bb01dcf4801e0807c37007da0801e08b93650000b4803079206c001e0800d3d001c3880cebddb74006a20e9c8000c080013dbbfa40809c02e0980024080092f1ad540800607524c002a08048a10016e0805a08020c5000ffc806208018fd1813e880160800bfb01bd74802a,
  0x80669500024c80c608000290a66f8808a0808c8100078c807201c5300012080006708001b103d195006e361c300040080826f0009f080bc0800f0b001af8806008068c501a3a88040080c1e7000d0880921e48a400ac084b48700012c800e080e23d000ec0823a08006df0022cc82b60800a316409e0805c0809f9100147881ec1625f00028031c800008080023304f5b0804608002f5025cec803c0802af1063a74802c0802543093194802808a954013e02fef8010a168ecc006603b4e800120802cdb00083c801601dbc8005a0801d7507b084801261af40006896ff7000120800737004a7480520817275000a6880440832d010000a08016350ae400a208002513e787080560742fc006c081c8e9000124801608002e30087008030080092b007920800c080a28b0016f8800e9af43c009a0eeab8006641afb4006204736801e40807aed0028e0853a83c5d4008c1c96ac0036,
  0x80037100c3788320c2bd48007008000c108000d38d5809000c0800f6b0702c0801a62771c0028080534500972c80360800f6717823080122cc514003c0ef724007802070c002a08012d105f6d080fe08005bf02347c80185c2a14008e09563dd00001880620804bbf00463481240810fd900156c804e8eef0000080b21b0001c0800ce500166880540a4af00008024400003c025238000a13a66400200800d030030dc803a5dcb4000480800b7b01a2b080b4085c68003830ed9800900d0418003c08008e90136c0814808001bb00a7d0800208575a1000134805221fa3800c80800b8d02ff78811411c650001e21a28c006c0a55fc025ea3760000e20b0f0400260800d2b00775080706fba30000c08015671f6a2880200800dc7003f388180260a6800a0565ae8001e0800f47231474800e08041770009a0801c1450c8002a,
  0x1737cc00021f1d10012a080240b015384800294a64800060801b730045c480040820fbd000a2c80260800ae7005558802a02333c006abff8b000325893b401fe046eb000b401b6e8010808001b13ccbd880101ba3c80078120e5800180f00d800060800133074d248054128a24009e08018d7179338834873d70800120803d9700044c803408047cb01026c8012080096b02410880980820aa90002c8811a08001cf080024b01a2e5001c3b9cac004e08000e54a9f70801e1e3da4006c083488b0005ac803c081280b0000e480320805f7700a7c08082a6a28c00540801edd042cb4800c0993483000024804e080042501926080505921c0001608017cb0052d48038080004708000491e305d005e8b4f8800182aa4580018080017508001c90808c9000608002393ca38c80b60800fd311cab0801e080020bb3351c80760827a6d00058880480f5e38005408578cf0001508042090f9c005a,
  0x803e870022bc800211cba0000407990800725a2ab4002448369c002408005bf012b4c801471ab9c001e049480010c08003f503ffd88002080611b002c2481482fb02c012e18e22801f80801e13003b78805a5c393c00041ec2ac002023a604001608352000ba08edda900006c800c100001d3653948030080862f00036c803c7635240018080080502fff4802401ef2400560800b11003ce881000800a67002058804a08030df001dcc82b2080011b016960809008016b50a79c08028080026900e9108032ac3d240064743a6c005c0802c0f000b2c80ca0800679091cc8800608010a309d41c801e22bcf0000c08001eb01150880d4134d1003b208066b500a9a4800649ff8000180800e750779108066080103d0069b480323ac5a00052080325903135c801e082db2d000540802608008db00670c801e0806467001388801c081075d000d808032080205f0035cc8004,
  0x9371b500001081aa0c60f010000048066084511b00005082c40802d1f000e1880fc08001cd085b1082160c7f1590000048010080144500ac4480300fcbc400421b59a00018080509302c850800cce632800020800b8d045e748016081f4bd000a088006080b11f00102c80360800a7f3bd4508006063eac0018080057700471c8060023ba4001e085b39d00007880480261a8001e258a5c006608001510458a0802408000950800425039379003e3521bc007e0801b9d0009208100047be0001e03f3e40012070500005c2af218001203d454000a0ebdd0009c080154902fe38824e06637c02a003fd04003a08154b7002838805402a9600012085617900003c809e080443b000680801e0214ac00520804aef0023a080120837399000444809201e62801080324e8004c01d0d0005a080b3a5004fa480620806dcd0008a880120422fc000a08000e3618000804e,
  0x800469014a008072080150526469c80260e1fd000126f5324001608002e7080033b01308100625f11940028080a6cf00551480a20800ac101b67880bc0800355080047f009d310226080023b010644806e0805aa10082288018080042d007958801097b37800140e411000340800581008928801e0826aeb00014480a20800257ac91e8805a03ed9c0038868f6c00de3999b8001c0818fdf0013b08030080263f026730815e0806fa3003b4483de08008db339598802808001752ea9b8803614a0fc002a080075103d2a8803c08bfca5000090800808000c103bda080a057a020029adba53c000e08102f500107080167d2df4000e0800a499615288010080092b006a98803614dbf400f6080187d05265080620801feb0d8704800c03b914000a081746b00066080ae0800935002934801ad38d70002408011812daf28803a032e44000c170cdc001e0648c000204c7c800138048fb00030,
  0x5c4180234100000d675ff0802c0802c57001b28800a0802ccb00cd2c800e0803d1b000628801e0800c5b005a04803008ea163000014800a0800d7904981883d40800b470acdf08004083cbcb0005b880cc08002efa0bc30801808187c3000d808026060784003008566570000d4800c030fd4008462d56c007e05c1f8004009927cd000018800238a3dc003c08010fd0038ec80c42c388c006c072f540020080066501014480a272a64800c046a9a800820b26a40018085fbd5000114800c45135c0072080023b058f388032cfa114000608007e1015248801c080006702a480801a0b6624004604a9400006080ea3500297c801e037c0800306f01680056414cd4007c0839f5900041481a00a70cc002219f71002ea0a3b040022082b80700013880360803a03065dcc8132082cf45000108805c080759d002d50800a080283d04da6c8002080c6130004e8801c,
  0x2eed7c001c081c41500108c800608000b510d310806647c46c003208000b301586080161b2d8400480801a2f0f033c80180803d03009c3c802c0814c750001e480420801ca50364a88084080028d05f2d08004070d8800740622a0000a035afc00080819171000374809c08000f103b6d480060800581009358806675d55c000c0816c43000e548022081e757001a108038080033500466080d0080065502dd8080500801933018aa084440922969000038820808037a9006738814001b3f8003a038e44002a55dd00001801d310005c08d069f00002880700837c6d000048800613368c0014a3d1d400a00803af300050480540801fbb0b3ebc8008519334006408954400840803c0101ef54801a08008bf00227880481098e8001212535c006628287800760945d090000248014080028d040bc48016085c18f000078803208009fd477b74808a02ce9000340386580168,
  0xc256c00e42fb714000a34690800543c1530000615336c00080802d89001e4c8006ae7cd8002e0874aa100003c805408006f70a6d7c801e2cbb78004e0dbe940014080501b0066ac802a1713b000540801c8b028af880ac0681f0003c08006df031a88812c18f9c0000e06853c006a080040f00d4d081f2080003d09fc6c845208062830002d8805a09a3fc0058080015108004c700ea3d00c012ac44003682dec80042b6ed04005008034c9000b24800a63f3c00038614770004e0802f6f000efc80ea04fde000340800449060e88804208006d3005e74804e0816dc50003a88014080b5690005308018020b00001208019b12433bc803a2d9e88000202d6a4000a56a9f0003c08d6ed1000078801208009c7d9a58c800608002770063488018080028d5554c880aa7dc26c00d6623a78026a080078b003e9483ea05f670003e,
  0x81a97b0007ec80600805da9008964803c08000350683dc809c0ce3c4004a0800c5b00913081121f9b3c018608008050031808084034878000e080013705e70c804c0800125262f14800e7ea5c8016c084ea0900003080a208009551eb8ec80b6082ca490003e0822c08003fb0227e880680d7548006c080f42b0037a080f008006d90035c080c008001af008a40801e087d417000034800c096850300001c80100800e6b016f44803c100a0400320801e7114915080b80805723000c0080aa0801615078a04804608265b5000360804208016af018b648026021e50009008009851c253081002be750002c1308b8007008005cf0147d8808aba9aec000811b5340016082f73100031881e601a37c04640b321c0066080ceed00146880580801a050dd5c8801a2a251c003c08046c90012148060080c509000284801e0809a13003fb08024080f563002918801601cd640032080050900b18881a202c40c0020,
  0x20351400cc080121d013aac801e0810c9f000198801a515644000cdbb0d4004e082888b0003708016080006d023de48006080e17f00013880247ae5f00018080b417008c40806608035a107f404803008059d10063b4807a080096b066ee0803a0813ad700141c8068080229d009fdc800a08012530409388030935d7800a8080003b05776883ae0802303048c9c84403e12e4000c2b4e04000a1f6cb0004a111f74001e080002f0eb4c0803c080085f0046b88082a5ca8c000608044ab009678800c7177e0003e08039b3001a9c807e2c43b80078080018571bb28800408028bb033ed0801e0812ac70008c4804a080011528b320800a080bae3002b44802c08079d90161b480240803acd02741c80ac133cec000e0802cad0084e88028080115f2218c8808c0800199080026501fb11000603d93c0022083c6cd000600802c0818e4500018880421a0a64001c08007554034ac802404ea2c0042585ba00036,
  0x1c6c800ec0817b5d00049080360ccf94009c080404500cde480a211e5680004086bbdb000120800608000f1015e648008080585d02059c80ae080744101bc08800a080f781002304800208019450455f08004080008b02e69880021270b400402737a4006007d424008a080050b009e1080d43c2e18008a080388f02c8f48022023c7000622886740334080007107bda482de0870177000128800408016e526b5c08006bf7c6c005a080b93b000600800e24bf84009a080f241001a70806c08002dd049368805a126a7400301ca7540048081fefb001554801808007cf5b9f44802408012310f4614800e81efe0009607db84000608002ab011878805408073c10004c08030037ae002220802b9900209c82943fe9140306219778004c080006b6325b0803808beef7000020806c1a6e58000c0808159013130800a0860a9100005480c614a750000c08043e1002d488006,
  0x1941b400180800a211117bc8072184a28001408000bf08003fb01870100c4080026bb25288804e0813d47000714800201a198001c080109d120ea0805001a00000c60801f67000f14807006c3e400d40808d5f00388c80f40806cc7005754802a0807879000a50801808015430013808038342dd0010c04f2d8018208058c7011b5482881fb95c01d813803c002408061cd00056480b40802239006c84800cad6a0c00326fe3f80030c4e8980018027338002e516fe4001e080048b005460802602398400f4204a8c00300c8334003c08113b7003ad4808cb90b04000c3a283c006c082da81000064803c1f1f6c00720201b0004078fc9000840800a490b4258804808023f30b3c888210080149f001d88824c08004b10af0e082840803e090046a8803c028a60004c080550d008aa88014878120000c082bf0100011880180800089057ce88058,
  0x801af300b318801801f808008807aef8000c080263b09759080900861307000090804408281c30001d880340e64c00060080007f0800565040b01000208176b90002b480ee0806db1001860810208025bd000e648158118204004c081d00f000534806e0800df3359ed8803cc56c8000548ffdf8001608007f7156d448006081f8fd0001e0809808112610008308010034d700066080163d004fec80a821d074013808171e50001a482580f6b94004a080305900088080400812a01000c00800e0850f3900002c803408028490418a48012080e903001a2880261366cc007808006550a346c8064360984004a63d840003c0802303006b98800a06c48c004a080029308fd20805a02017400ac08000b30f6504813a085ada900016080be02232c008608003a100551881420800aa9587244814c040c64001618549000080841c95000040806a07e7ec00680802f270330bc827cdd4dc40034,
  0x5b984400046974dc000c92cf1c00122377f80044080032903abb0800c080010d0d07488060085c059000238809a18456c006014808c0138080392901953c8050080023300ccec828c080bee7000414812208002230833c8803c01c120007808320830009708060033550000603efec004609406150000188038080a44d00020881080812d73000ff8801008000b5027858804e7fe0fc001e13f3e0015e080db43005a5c812c080224f00317c800a90e53800560c7e2c001c084f41d00008480240800b0300d5b4803808001d30a19ec801c08000bf05b92c803e14b598002e08084130131dc8018080030517facc807e080098f061da0805408053150358f880240800035044070807808001a50800223016bc10030a69fe000b00e7200032ea7340c00c80810d53000904802204e6900020080d9f7000e5080d80800b2d0492a080ae5b439c004008003a91e423c800e08210a10001588060,
  0x8002cf073704800c1c0b9c00721e9c4800260349b4001c08004c100e5ec80668c80680026069ba4005e08001bb028530801a081337900058c802a08010f10599a8802a0803637009c6480a0086746b00018c828e01a148007408408f50000b0801c0801147094158807a048154003008005cf077adc80487f5284003a080015d08002dd00ea0102120caf3c006608015f7000b30806a0800481080050b004705015e080040f00758080e4167ca800b8080035b033e58800608016191d019c804208025cf000768808a0560dc006e0800ffb003fc880c6083523d0004248084080485b001424801092712c00aa08009e336b5408028024f30004a081352f000db4804608002cfb401b08024403f38005cb261f000703e9d3000380be400002208001cf009a5c802a01de080024ab3420003602e764011cb1023c00fa043db8016a2eb88c0064080006b080033b07ad3d0008,
  0x80035900844880200582b80060080015b021ef880280800e0905c328800e08016af00353c80400815163000624800c080022307fecc80720822829001230802408018c70057a88080180000d74a7188132080481300e57c8220080edfb000a7480060885aa500004880b015b5a8010e08002c504a11483a0356ab401280d75fc00306596b4001c0819a4d0000b4808403ee440026756ca0000a0802f75001b6c802c08002e7008f3c8028080028d00e304804a080006b0720d0c06003983000360805c47004294802202aae0001208003b39284348084037c140012080007f69c7b080aa08b5c400dc080a223002274814003898c013608002e706448880e008035330191d8805818b4a8001e0edffc0006065ca0001a0800b290022dc802408022db0c38d480be054948009808000d3147a88800a143ae4016a47ddf0008a735c3403000800185013a74800408008050cdb0c8018,
  0x4e930002c242788009a08007270045e480b6d56e48000c080116f1a7e60801c81c798003e080096b00d61c802a080319f0006988030496d18002e1ef7d4001e0801f01002be080a208fd54013e096de0008c265208000c18a3d0000a0800c3100f7bc807208028d501e1c8802401d5b000787eaa4000180366300044082607d00008880f00800a75507bd8829e0804c0f0003e480e40801aff0f201c823c08020470012ec800a06b2080026216e5c002a1d5058000607d6fc000408004ff003654806611dc48000659f04c001414251c00300801c99005e0c80c04f4494002a08ed900016080574d01d2ec801a0800ce50622f0803c0800de70110a881861249cc00f0ceb9cc005e08002b3022e3080061596cc002c06b1dc0054108b6c00042b368c00560804207001850802e0915e4004e,
  0xd8d728001e52857c000e08003e506e0b0804c1ffde800080833dd500017880a608392db0000cc81d680a9b001c81a6c0002040802635033ce8809ab0c394008cb960fc004208008cb021098800408038dd0445e080120daf940038080119b01829c8084cb59e4004e0800f4f3dae88807c060cf0002a04586400622008580078095a28001208024c50017d4803a080082904be70814008000c10536f0802e0800d1f2dbb8c8012080013d5666d0804208003df0281ac800c9491ac005a0393000002080220300be54803a05e218001408007092342e0802a080154100234481541402a401aa41061004282db0c0005213884c000608001eb014370801401f798003c0805aef000b90806c7263f8006008fe79b00005880ba086a2dd00008c801e08036310075f8800a0a394400201681e4001c01e21c001e08044a10009608078,
  0x862e130000288022080010f01158c80080c66ca500000480302f731c0030081fa2d0000a4800414f55c00ba025428003e0802e19048f44804e080f2f90001f08048081d1c10000a0803c212938000c23a6b000b4072c38001622593c018c080bbc900056480540802e57000aec800e3e84e000480801d5d0039d0800c01b8f80006356f3c000a04342800320803b810015dc802401ed9c00821aed88012202e0dc007e01d308037808025f9000868800c08001b100c760800a080247900af8c804a0803e11000bf88046089b44001408030e500089c8022080020b02a60080200805ddd0125c0805a0803401073f6480581f2f6c002c028984001008006fd0347dc80660f73c800a208004a985cbe480f808005db0187048018080153d10447c8094080a577005664800621d380019e094b6c000c4194b400aa088fe80022080a86d00942c8006,
  0x3fe7c00180802ab9002124809c08003fb0b217c800e080ae8b005c4880241826f002884c60c0045c06455800100800c5b13a2f8800608004250076d4803e080038f008c2080100808ed30009c0807208001c1094ddc800208043cf013d18801e83eaec0064080fbb100327c80780818049000a2c80600841b070000b4803e10000475b6298801e02747c00160801a11187740800e0801c45001474802e08075e500238880540d72e0002ab9ce2c001e742c5000780800067042720800e0420ac0036694b580010084ee8000e1080d4002202a768000cd8c6000044080044f004dc88010cc0be8009654b4cc0074080bfad00048480e20afc8005640802ee7008d188294084a23f0000f0804e080078d2e84ec801e080160f002a48806604bce400020801ab1006aa880240801aff0035e0801655c224004408230d10000d480100800bf500d554800e02f5f0000c,
  0x20e17c0002086d555000038801c08000c50a09e0804419f078002a0800fbb10e74c81240b763c00ae081c6bb000720807a0ca59403cc65c70400100824d3100006c803808278c000a0811fed000450800e3160c40154080199307764c800c03ee2c005a0540600002080098500f3bc80243583dc0022071970003208ac1630000d4812a0800233045948802c08000c73158c0802208045050046a480860949e5100001080a6d0ebf4008608bfc8100006880dc517ce000389f36d000047f381801ca08000e50fc134805802bfbc0092080d9b500158080100261600030113400000c081a74700016883ea36032400020810f1b00247080300926205000010801c8a2b680008080469d0157288006057f4c001808001f30572a48022023fb8006e25b79c003a1d38c8007a1313e4025edd94f8009a08004c1009684800c,
  0x6a76c400080822a1d0006748010081af6500045c80b408000f10b95ec80060604500018080025904e600801a0915dc005e08005b305403080b008077d501423082640800419004e8881ae080594b001df4803e053630002e01f3ec005c039244001c0800f5905c634802a080003d080036d1384b1008406ce8800180800eef009918803608003710071dc800608000ad068340803c080b1bf0004f8807ec979ec00ce2bd1d0025808001d3c4cc008018080134500ef50807c08006d902ca488006039c84001402c5fc00060801bef099598805208002ef3ae8f4810a08000f1080041b0500210264027bc801ea0800a970b2674801802e1040042080015108004eb011df1000206f3d4006408001a3028d94800c08040b1000414808a08003970358c880440800a93023f50804656b40400620806be1006ac0800a080031d0099cc805c080064715c6c48034080038f02841c800c08002f50e567480c804f49c009663f33800ee,
  0x8019990073508014082de6b0002f8803408003fb005e80801e0984ced00000c8024081b973000abc80660800a9f05b77080441e1958000c08016f701de7080480805cc30016008076080011901110c817c080143b0015a480ac080052f47fd548008097cda1000014803408009590076748066080049d0a87808032080046900335c801209f28a5000008801608047ed02a00c8008080006108002390b213d00780802cdb00c0f4808e14b7d0003817d2c001fc20e3f802fa2038d4013a08006fb007160803608072d9012d1c807c080064d066084800808017410077ec803608014330c0a00800a08002a5007efc8006080259307e72080620801625002464804c06b25c02ca19b21000066ce124008a052770001208009c735666480260803afd02f420801e01dffc001808237190005cc815c01cebc01988d4dec000608020890dc9008090837e6000248d94580040039f1800360800fa744c6c4801e0b1090004e,
  0x8007eb40c08080380a65d000040800097080016f037639005a07d01c005c0808b070073b4800a0bf0b8004458a600005a08009ad04dc5480825239f8014c031d3001da0803dc9004c0c802810a5bc0024080015b08002a5044fad003e03bf18000a081d5d50000e4800208007370fea7080b2087174010a080838f0055e880661e7a4401fe084c7f300005080184de6a00004080079d0bc3588036041a0c00fc534da4004208000590800167076891000e08004cf1524dc800a0807a69002ac0801e0562a4001a080067901adb08094080671900523880420588840026383ff802da08008050599dc80126aef00003208000df0354bc8016497b5000140801b4f009968800608006f7042c64800a080a1ad0072a880d27feeac007e059148049a081b89f001c1c80120802ea50540108084054698008408006a3010960801c1c2dc8002608301e10000dc8012080018d08005ad0179990034,
  0x8035dd0032b4801c15cf3c002a218dd8003ca735500036051204007e08001250146b880024b65b40006494b18004008000e5017118807e08004eb640bb4800e26e78000840804f63000d78801c3156c000120206ac01e80803df300254c80c406588c00360815f850004f8806e082112d00064480c0080a2430002e483c008001cd0231a48108084122d00005c801c08005a7003414809209a44a3000010803613985c00280800cbb001a94800c08166db0000e4804e080229d0245a080b6201164002861f494002c0d3c7c005208011a7013308805a15cd2c01a608ddb800c672589400300808fd500031c802e08012311192e08042080311900bacc802a08003d7014838802006a49800820804bcb01cfa48030080581501ccec80660942acf0000188078af3338006008743cb0000788026080101f100c5484501993ac009408d5f4006c07adcc001e,
  0x54e180174184190002e0800577850e6c808c08001f304342c80825fbba800ae0800223008d9c80740281a4008e23797801d40487b00062069b8c00be05caf0034e0839f4005062974400040801a2d000fe4805408003550f98dc801440c28c001c20010c002634bb6800066f1eec004006b0dc001439aedc013c0800b15001c44800e827ed0000c08024b5000ed88046077484006e08007e109ca90802a08014e7003c0481900800d850e6afc812e0229a000f43a1118007a42151c05526e5ae0001208002d701cf3480280800653002ae48002080006104caf8800c569a70003a08002cfae27548038080042d08004b1006335000c080015d01129c800437e39c00265a8300002a9aa5dc003c0840aa70004848010080b46b00a01480261122280070080002b32df488012081ab9d000774802a0802225017d90806e,
  0x74866c007208012b90b8118803c1d9bc00058115ad0021608025d9008604843408000830bbae480300800d3d0ff9148006081270d000c10801e088992d0000c4802e08052730142088084080ea11001890800208008f553be64800608015c1077f6080340819d170000a880560904bf3000044800a080011502512880840807aa1003ed0802a08504850002c4803008004b100c77480200218b4000c1cfb34002210ff200038080023901495080a80d7ba00064090f90300001880fc084bdc7000060805a080cc8b00054c863e34b790000a08784c00388e65c4005e0c94b00008733ca0002aa607e4000a080d48d000df880020801b6b14768c80c4080010108002870a61950014080247d09a48480160807ed3000288804404cdb0003a080eadf00018c80600805f4701cfbc800810d3a400420801655011de8803c08006b908c450801001cd70002408009e3130f388018109d580042080944b010e3c803e,
  0x321140012081173b004eb080460802ed30687b480060920e090000188006086f7cd0000248030098be5d00000c805608113390026e0802e080082302da4480800814ced0027bc80de0808321001598804078fdc8001e0800ce3015d148006080711500024080384e36d0001c0800cbb006d08805a26c79c0056044b28004070d658006e946c94007011cc7c0084081013b0017dc806c1d6ab4005a08085a30002588008080130d0895d880ac080e15900078084c40800737551c488052a95fe4000608001d3048f188024080055d010b0080067d15f40048080375d00068480080802ba9004bdc80640803d7b03da048054080b6db0021cc808c08005ad0cdcf48030080128f0339c480120375280016080010100f5f4809c01ef54003c08001cf013b24802c086b65300004c80a60800d690a141881141feae0004a08001eb056fd4802a2f0a580030080144d002c98800c03ee40000c08018d90220a88006,
  0x1cf0000340d3f98005408187b7000210803e400aec001c08003b9004224809c1958c4023608019a91130c8830408001af04ae5080020801a3f000b6c8042d96b88003c2316d000e469f0080040069f18000661233c007408162d900034c801008112250008ac803c08000b303591c8044386794004608001e7165888800602043c003008040a9026d9c802a080f223002b08802c03d390005a0820e610006d480901cd224010e0800449008ce0808808023ad013cb0807a080281b07c2f48478061a040018079c2c0014080170f00115480e80800bb9025b84808001d32400f037de7c000c0c8bcc000c0804f2d00061c80300823a430002e48028083d08500003c80986ba55c002e09ff68100001880060801dc513746c80300800fad0089dc807e6eaab00036209fc4002608005955f37c8804e67dca40016080085d1a4ff081a60368b40048,
  0x843ed3000050808e0a121f700000c8084080038b1b627c84e0080dded004dc480121e8958008615397c001c0843fcf00006c801e08c3b8009c08072c7003810800c08003a16a16e8803e08003ad1332f4802408a79c005e080002f057d9880200800c0b00a1a8803c5435c000180305f0000c0803383006ce880640800d2d02be3080260804c0f03f7348004047c1c003e0809d2d000220812622305400b40804087000af4800cb095dc00121a917000461b9fe4002a0800287058e30807a03f35c021401e7a400f80801f4908d0ec8186082d68016e0819b170003a4816e080023301e4c0801c08011a105a85880060827f4000c080029510bb34805c88321c0012083d3800281a1558000204f5dc00280bcb14002a0818e5900015080188252a000900e7fc00030080016f080017500b2210032416c0c022803b494007042aa640026,
  0x8002f908003590226a5002c080c6b900016c801e0800f0d00c4308028c3900000260800223007094801c0a93d4008c06e1ac0070118f8c0018080a8c7009abc8032731f500054080002b21fb08805e0801b65016dac801208005b35c11388018193cf80014670690001e085544007608002e304fd28800208025cf000ea4802402416c001208004490369b8808e080b9f9001fa480620801da500090885c40800b8d1a5b5080420800107055244800a3f1b7800186b83f8001a080020941e13c8046b5cf98003e0603d4003a04ed68001e08089b300120c80620801f7b01c658808e9c9ce4002a05a918000809f80801f2083e8bb000094800ccaf4cc003c0801bc50008d4801208058f90303808034913188001202c874001e2bbe8800320800cf14e6044800c6e63ec00760231f00054080bd410015d880a8192cd800ea0801eef00d86c801a,
  0x8003a94adbdc801809744c0096080131900118880440800f071292b0803c0800989ad5228802a08045c701d2b4804208000a34f874080041bd63800420800bcf0e823c805a0801625084000807e10a13c00260807807000458824c08005ad3db3a086060800c31002a8c802e0599280032080e639001444800c080032b004eac800408000d301284c804a08001195a36e0802401e8a800760812f8300159c8024081129100054c802405c754000608000f12ba610802c0804bb30005088030873d88007808e6a89000038800604826c000a0601680024080080f339fc080240803821009df8800c08008e90024608038037fd0005e022b6c00605b5f6c000608039eb001e48801808002ab3fda58806608022850019148036080baf10015008042083cd010003848090080081500791480e40809941009714804809baf5500000c87866acea80002068df4001001f80c000e114818000a080242907d52c8060,
  0x1c4f40104611b84004c068574012e08003d1004b0881d2080a5dd000204805c2adc1c00360497b0005808000c78ae8e0804208490c008402277c015e094c0e7000028837c040860006e182dd4003012343c000a599070009e3136f400700800d850024cc80020803367000df08042ad0a4c00066b1a60000a0814cf500170480180802fe7001e6c8006080332b0015f0804e1417bc0038081e92f0009d4807e0805d0500f838809a065d6c000638104800060800d8b43eaa48030080139d05acb4806e080020b0946c0824a0830dc02842fc134014208054370088e080a8042e7000d802dea0000805ae300058080009508004bd051ae1003c080020b0af1b880180800e3500d578800808001c9390c588094080046303660080185ec2f0000e0421540004aa487c0014a6cc84002a080a55b0006b080240805e27008728803a,
  0x8024d707188c80960927c9100004881aa05e58403f20808a790005b080a6080056501863c80a208001df04ee40802408012730019988072182484001a080007f2ee2608042080d7d100821c800603f890001e0801625011f448016081dd970001c8801a485e34012608042d30032a88010080084100a18880140800c730522e08040ac13a0002408001bb7d4e888024080077924b6d08044108f5800600800d85005ee881000ef3e800803e5a9801e60800dd50034c483fc70987c02500800071035d54801e08000531ff7e8800c2ab3d0004201e0cc00548a7494002009698b300001c8006081517f002ff8801c386160001a02860c006a080057707a238800802be28004c0800aab0018908008c9a7e0008408007c3066ba8802260000c00a208006170f915080a20800d2d03a5e480060801639003b40809c130c98000e62efdc000608c12d3000020801c08013f9321fd8802a,
  0x8012d1303c848104097d7400940802a1d00357c800e57c0f800f010274800287ec1980084083a0000061378ec000c08046b1007644803e0803853004d60800a98adbc009008003f15be624802a0ea2b8002666278c00b808b3f5700005480740800b8900296c819609ea18006e6b24a4030c04ebd40198080016708001a513367d00120809e3b00064080780800c5b12fd9080520801247003aa4805696b380001630c12c00120803acd000cf0803c080df3d00049880020c7c0400540800b2304852c8060089420d00008c801c0812c6b001e848072080d397004cb0800c0800223007428809c0809497002b2080540800bf5260f888054080125f04b7b0802c01acc80052041784003c0675cc001208000e52223a8805a080a22f00444c80420800b1506f8408036208644007a080b4c70016a0804c04a9e800662c2a9400081215c4000a08011810068888012,
  0x803b710078cc80300808bf7000c6c801208008bf0835088018080867d0067c8803c081f69d0000c08008080f5fb001c708220079ad000cc0800397039d38819e080007f02c904804408198af00017c8048156254003c080125f0022cc80160828a390000608032d0c4cc013c40ed2c02d054162c002670fc18002824c1f8004a081d9f50002b4804c032724005405d324001408404770000a48066021d00000a027684001a080007f08001d3028439001c080044307188080020c1c6400d208001cf080020b0b010900a80803835011e4880d25548b400c00804db300305c818a08005cb006a508014080683f00036881000802231001e7880124ab02c0042080079d0a6c8080c602e8e400e6085aedb00008881d402a08001f8633050009008001fd2326f0800ac4a9f40006102990004e26f07c00ba0800e1d00d740801a075a8400469133800054094eea9000018802a,
  0x800f471a6824801e082d5db00029080161ee3f40062080ac15007160803008001515dbec0807c1f1ce80006080013d08001cd00d5fd0012083182f0002e8802a08002f9005c1c805a080010d058110800e080d4c500092c80100803c01000f3c806e02f0f8002808006110ecdd8818808006cd03e7e880c605c60c004608000610af50080180800c833d5990800608004c7222dec80da44695000ba0c56ec00a60dc410009608001c10502bc818e1083880036562f04000a19cc08003e08500f300005c80040a2bc4003e081af030000c88022080063d0bc2ec818608002956070388158584d38009619f5a40022080157d001008800c0808c8100810080302e6e600008088d16900005080223e685c0054b86b840128051934007208068390007f080f6089e38f00001c81c208000e591b10081200800b2d00a240800a083a1ad0003b480120a3cc801221bf0bc009a0763b00012,
  0x30060001812c15000320aa00c003a17a6d800c0080013708004a3030eb900240800c070174f080182a7e60002608009ef02623c814e02632800720800377129aec806e080095913716880040521d0009e1197ac005e11dc18005009c953b000008806a0295a400680808c170009ac8064080059f039804803c08005152a0b648314085e45f00014c80c0062adc025608000a7093420807408038d500a2b88046080c6a900264c80f60826a950001808012080095505d0b4805a043ab8000c080dd57000510800e080028116301c8006058dd80018029f38000cc57e20006c0210b8000c062cf0000c032b78003a4e31bc00080f6eec000c1c10740016080135d3b1990801417a398008808021e500088880c80d25a802980f0138013408787e5000050818401b588016403f820010c6a46280134080001d7b7960802a,
  0x65726800400cb3e80014bd8a100016092f7c00440872463000074805e08010390a5f6080146e5dd800280851fc10000d8805a0803139008a3c8002058370000608054eb00051480340371c40020047294026a08007bb4b356880fc02c090001e08001157e3854803a080094f001ec0801e07e5c400b44e20ac0012080269f000f7880146cd450032e0803217007fa48068080273501cc6c8036775a7800ee08119e700012c802a080a243001a88801e082feaf000114802630ef8000e8091ef4b000030803c0800aab907c3880200b0555100000880641a84d0000e353f6c00340804b490013ec80200805ad30005bc801208838490000c880be0815997002f1c80080d580c0100028344002c07513c01cc08067850006b4805008030bf00160c807c0892d8f0000248092029f5003300800dfd081350804259f81c007808000b30caae4804e180000d99ca6080a0,
  0x8018070023e48052daf160057208b6ac0120080415901990c801c08f65e100003c808a0f9870001408006650045b88082080464500306c80381c6b7c00040b8a64004208055e70005b880ec1ed07000300804859028750803c0430180064230bb000245f1e88003056fb6800240a0ce0000663fb3400380538f400640412bc0096426b7001a4063768002c2014f000180cfaa0004005b3200008080006b2936508034086420700013880bc08075e5000730803a93cdd40038082b1770004848028080721100ed5486e02554e40006080092f72e93080701c455000300d51b00014081a2af0002088034080036d031aa0806e0800c6100f934804208006fd3670c0804c081c9d9000eb8805401a700000208230c00040cc59400420808e6300d8908066572bd4004405080c006c01d02c0006,
  0x80034700fb10809208017950b228c801cb55e4c002c0807f6d011ad4804216ee9800b4080059f1c7290804c080028704fea883020803eef0015dc80766840d8018e08043e703b434802808fa84003c0809257003804801408001eb08002dd026a35002266fe88000e08db95500002c8018080025f02cf3c801004911c00962894a0008c0cd74800f00801fb500164881089b52380172100002f080006530027d0020047a440346080035f126b88800c2045700018080100f0038a0800ca2460800780800dfd0124f8804e08028bb0778ec80b0059b8400d808178cd000104800c2d7d9c004c08001a308003970251c5006e027c20000408020c5001638803e0807cf70003a48022050328000c08001013e23808084079308006e050b1c01d8080043f0ef19c800608000fb080010f4d742100085298d000520803167006e648020a60db4002eafdb50004a02c96c0030080f2ff0007e4806c,
  0x8001d308002f503bdb1001c4ca928003c061f80001801f410007208189dd00009c80f0080b7cb000aa480540804f49001524803e08003ad6133d8806a02790c002c11b61c00120a3215f0000088010080004308000c7477c19002408058ab014010801408040610016b880240808cc5001cc0807008080ab000720803c080161318ece880120b115c002a0800dff0052b08014080531501e4b880280801777000a08804e07173c00a8129924021808020b907753c82162ba7b00034053e080030a7d918001809b9fa1000018802a081b00b0000848018274c74001a57f20000220800d8d005694800c128d9c000c6f4a4c0120081097f000ce481b6080003d08005810a52a1003236feb40042080ca09000658801c0800ddb59a3c08012080022d0808a4805408014e31dc394806e08018a71f8cf880e21c299c00aa0806e15000a00800c0808bdb0063c88028ad6148001e08fc940092085c0050000b880c4,
  0x8016250844688062095c19300001c8010083018b000084803203da3000040800257247b18800c3e7ab00014080b14d006338802885b768006e080037301a7d4800a08016d9024a68803008133d9003978800c13b690001231458c01740800515004b3c819e0803e65000af8852e08001f309f024808c501acc00185b789c00102f1c3c000c6b5bb4001a0804bdf001e0880240802383009d90800a0800727005e2c800e080065b011aa0807c072468000804bb68005208032a7018ef4808c01e87400280801d3903420c801a102b68005408010b100173080fa04548c006287aca800220939e400186fae8401640804be5001a8480280802e1f00093c80180a02540084080041900a35c810402ae54003c1a953c000c0808023000c1483a804e9ec01e0449c44007c64a5d400200812ea7000e14805e080f1e7000a9880b6080421f00643c80de,
  0x814e670001b080140800d03002c988018062578004c0800935002c40807eaa5a64006e0800dff38c9f88036080076100b2e4804602361000080801387009fe0801c0800503a01fb880c808000616907a8810608003970103d48542ce8b0801a808044d70210188074cc18d00052092d73b00003c801808002f50302c4806e080dac30014e0803008761f500004080940801e2b11ef68800c024780000608001d3023acc802c080045508007e1003575007808009ad0513d48010080158f028aac80140808cf3000b8c80c00a1c840018082a8b30007dc801e080178d010cd880a6028d3400780803f400360bded0001808000e90d90e08050080881b004480833608003f1934b1c8070080006b08bf44805c01f49c00d60722d00158080011b080024b06ac610174a444e8000a08028750440f4809e59211800340800acf6e1a80806e08077e900cd84804c553f5c00c88d8b3c0064080c64000c0800277007d4c8012,
  0x7cb048003c08018d11ccda0803c08006fb0035b8800c39def0004a0bafd15000004810ecfabe001bc081417d000ef8801608002651ffe54801801e0840018080109327948c8008084853b00008c80820800c5b2f14f880021622b400060762b8001008013430259c8809040060800360801b37001d04802608c500005808037c9003c9080540ac128001e0802d61002484802608016c3039260810e0801b0500175c8054080392300853c804018743400ae080e18900228080aa0800971001bdc84b0080bb1f00268c802408011c3134c2c802208044ab0324c080600256800066b2d4b40018541554001e2ca8b80042078294000c05d0cc0008080ba07002d14801c0800d694c529480b02c0c8c0004086d49500006c8098bdd7240004aa26a4001e5643d80042080085f00297c80181f710c0060080da7700288c8018080004708000e90984e5005456b62c0006,
  0x80011b0800463027ef9001076a088005434200001045fe018017e57243c031a01da6801d8189408003c080095f649ce080e0084c94f0003a08006080d7ad002a4480be445368004a0802e3f0135a48010031e84000c0800223011c7c805a08027e3011e08804e0800283035034802a0e1b5800260459ac003c08027d1000c94805a08007cf7c141080300821d490012b0802208064c100456c8002080d9ff0001d88046080059511e08c803c01c89c002622a07800c02cc2a80042081297f0006f4800c080069d05131c80ca080a7c90014b88018145338087206872c0052080cc19000450800c0811e4b0015a88012080a4ed0009fc801a652760003608006b918385c800a08001d311d8a080066e57ac009c08004ebc677f480084fe0ec0028c65ed400140ef8b4002e034338000e0c94f400120802a4f012598801e08d7ac0016469770003c,
  0x8015650024b480740d8adc00280806da5002e148002080035f12c5f0804653c15400200880cad00013c8028080658f00051c801e080211300c3d8800c0429600060080018525c9208054080001d0d4bf8800608006fb003c3c809010605c000e01a7b00066080029508003cb01e85d002a0800b290c1f30801c058638001edd08ec00620603b80018082d1f700005880289ab138003209974c003a0800fe90099c08066b6dda400060801459144bb8801e51690c001e0852501000030807ed10ba403c6d58568044ad8b1b40002080001f0b5f9080724a4964000a0803d850025c8803808012b91f1378802208043a9000d8c80080c52f7b0000048012349db000de08000c5080024b01292d0046b4b7a800380581680010049518004218c48c00149cd3e400360806d5d000f80806a08033f1001284803c854b5c000e08001f7072bf8806008009eb004f888048,
  0x6c2f000721435dc0042080144d0035988028267ac8001e02d03c0018034a7c0018080527302af24807a08005f318d5088028080043f003e58805408010210a4a308026087c8e300005c8012080025100c080801e08027b902b5ac800c28284401de25a0d0030c0836dab00007880c602dabc022208750c50000a8804a08068570011fc802811d7a400b008007d32972448024080008b710c3c8186080098503d310800a08043ed0057e4800208205bd00026880300e31980028080051111956880261eabec001eb52e200046080558500951c801a1357a000045667a800960448ec006e085a8bf0001f0802808020c3019080803e08048ef0007e480047a388c000808001df017974803a6ac908003c0800071203a0080e008005ab0163c085fa25e614000408024050273b4801808015bb220884802008002591c10bc804c08001250220748030b74dc4000c47dd4400fc,
  0xa1f03c001e0801ebb0137b0803c0815aab000538806c088c789000020803008024cb02f4408012a771e4006008011470044cc801c0800db7006024801e080049d264fd8804202eecc005c1b8ce40012027a48007008006a1009b2880080ae5a80010af6de8001405c8d00040080051703ff9080f229fedc009608007cd06c5c08018080341b079eb081440821617000278807c0805a0d014bb0804e0800d8d015c84801e08102f5004308801e047acc000e0813bdf0009a080460864f9d000054809e3f9cb80174081693f000c7080220ac02c00421293d80266098a6401e4043efc004201edb0000c081ac690009d88036093c5400384f3774007c080040901b45c803014591400080800a630135c4800a082ba030001e080e6080ae4f000154807c08000fb0578f4811c0815b410001dc804608015970cc22880680804639008f0880060801ec7000f1c8028040374003e,
  0x81059d000ae4806cdc68c40040080296500183c8050080d43300079c800a080208916792880140800a9900344080300808639003460802e01a844000c3a5f0c00a208004190636d8803e0805da30002ec804c30a41c014a080018d06e28080200834400460080281301f98081be0809809000524803408030950005dc803c0800a7f01a5a48002080202d000c20804e08016ed002ef4801ed5f548003c080ef2f000eb08012080085100892480b40800d810034cc8034381ef400120800503009d38805008004cf00cba88106172f14007a08020b1000c88804c0805dfd004c808060b1dbc00012a9fb9c001208010bb40a178801e01f6bc002a0811fb300019880060933e0d00000c801a082899f0003f8801c080035f006570804e0801c8b0014648050080015b1e8534801e08169490002f8806601e45400ac595bcc00c607633805f608002a100e62480460428d0003e080074f001fcc80463e09b8000e,
  0x8004a9007274805e081e4c10004e0801a080031d01bddc800a082fb0d000078804a0803551001e5c80460801da50f6fa880080809caf0001d88010080038b0308888050174c08000c08fb10003a080a3c001e0801ab11859a080fc08003010339788032080387101d86c80760802cff03178881440802fb3002f70808c12fa8801200801a110f87c880341113300230073d9001000800cc70c4f5082b408027c5001748802208002e73f8ab4802c064bdc000c38f414000c155d940012080036d00a528800a08003e5140c1c80180fbd3c001808002950dbec4800c08009ad4c7cdc800e0923500102063bcc000a08067310003a88044080048b1a5c70802a3438940006035470002e34c5fc005a08009a3796f2081f20806a750056dc82f4555774024e3485d80046080c1e7000b4c800e09efb000782220a000120800af3001edc80400805f11002f04802c688d840018,
  0x7dadd8004c0835bf30001e080481e66f0017c55136801000808c5300fb28800689be3c0026087fcf700008080123e69440084c1adec002e15f588000c0800d874309e0809608005e705b284800208138010000d0804608118a30001ec810ec99d3802fa21776400440820635000ed4801e31dfb000e408001331c13f8803a13e66c000e0800097017d08808408048e5014170801c0801afb003ca8802001d1b8009c02c9c000b206fe4c023401e5c400560bb088002867fd88004a66fa04005a01cc100006b3b66400520800f4700bb808002084c3cd000404807e2e3a8000881e41100302068b4c0064020a9c0038aeed7c008a05f1a000ae600d040100080014b038f1c805c01bcec005e06d59000f008042e301281080440802f57011678800624839c002a08056ff010f188096,
  0xbfaf00008692000002a08001af080036d02020d00300800f290036ac808aa30b3800580805c2f00049883f2206464009c0801cc903c52c8042080363b0683f8806615443c007621fcf000aa08008bd16581480f0080045500cae4805a03a13800dcbba670000c08003b31eb538805a08020690026f4801408007513c4c9c80285aea54008c08058730008bc800a057ba0000608008dd001adc803c4e8a9c003c0a7793300000c8006089d4690000d880620cafbb50000048066080025f07b148803a03b8ec000c07bf3c00261345f00244080884300682883fe079f0c0006080696b00032080be08002830099fc8008080010f0684dc806401d58c000e229690009c01f588003c080008b4bca008052030cb4001e080017b037320805a08008050030848020080222b0007cc8012080006702b408803008005ad016e088016080134912e6ac803208077cf00057880042bedb0008c,
  0x815bb900011c81720211080018a1a048033208206f90002e4818615b4b8020201b9240006027b2800440ebe80000a455124001407444400180801237002f2480b40bd424004c080ceb700075c802c08010af03b954801c0382d4000c0801fa50065ac80440816a810028dc80580800a9700b40c80c008003b9098094803208000d30b5a90814a23044c007c035ed4004a1099f0005e0ea93c006002ae1c00c0084d70d00003c807a86e04000b208003b3031d9480c808005cf04561482520a9e58000408019930035a080b00e9ec001aadd6e0400160803f5900b94080500eea60006604a7bc0012080330700dc108138080f8a10020c0805e2053a4000c30d98c00ae50355000ea08001150516fc80b4056f1c006608000f1112a888036080ea7d0000fc8012068658005c1574c00082ce2ecc0096,
  0xb16fc023c093524001e0836fd900016080420801a35007da4804001d1fc007408173570015ec80e871ceec01d00cd6b400be08032d1007038802c51ff100048080075500da208016080136706bf64803805a964000c0805f7b00125c8012081eebd000968802203192c0020080102101f0b4801c071e2c009c037d9403ba080002f0800061159ae100260383ec004e0741e8000a0801bbf0014048084080427d000a148008080037103736c80060801af3002180800408005270047e880860800049080009d30b6bd003008000df017ee4805478b74c002402ddfc00fcd289d4003028ef4c008201be4000500d17e000960811813000104801c08065c5005f0480cc08045a3016d3480806614bc00ac03c084008a0802e57000d988018080136900cd68800e3f3dcc004608000535a92a080202de7e0000c080159b03d408801210a93c002a02e19000ba,
  0xdc93800ae0802ec3083334801e081eeb100063082609210100240714af0007808694a30001c0808808005d50041d08014558238006c53e870003a08018350077c48090080170f006264801a2f01e801c2080170911cf24817401a07400161c93b0006c0803899001a88804208302db000114802008190f70001548028080061f2bacdc8012479340007808002e7014010801e08008f9b56f14803808026c30050d4801c0805d55000a2c805a0800c9502a2e88020083693d000068801008017c900502880300800679005a18800687f4440024a1e884008a2bd970002acb6a2400480800d8d197a0c81c208093ef0008b881400800b89003628811e84dbe4001407c1e40016080220314a3488002668c3c00460800655014ef8815c08001f302dff08048080033d01e0c08048cdad90006e080092b141704802e080268f01e528802c080063d002d20801844c810001808000c50289c08076,
  0x80023300efc480a807f3740050080018508001a5098f8d0022098f8803320811299001fcc801e2ff008003aa11c540074a6a96c00ea0800aa900c668801e0802923025fc4830601ebf000e4080029546b1a8801e54778400160805c0f0003008030a532a000025e68ec000a08001370f85388032a9d6bc00420801091039ce0804601d634000c2eff2c00b4080150b001b6c80ae080043f016c0880560800c95125944806408003fb00eb8c803c343f1400e611a58000640c1908047c0806179015bc0800a08003e517ff7c800e137870001c0bd498002a08004c714c9dc80c8a883fc005238313000fe080062f36263c80f40800a132a6f6c8012080793f019398806c080042708004ff0049b100140806bdb005678804603042c000208012290f1978806c0916a00034d9f6980014080930000c08009ad001768800c2c9960003c0e35e80010,
  0xa67700162106644002608006df00cac083940803581001d5881b8442dc8002e08003d1003abc8140298234001e47e6f000d2080468104624c8006080007108000890353e1001c2128c800180a6de8002661736c001c080013d0c4cec8068684fec00d208000590ead008030389aa0000a080e663000744802a08c7480030080090702eba88014080046968b730801608048e501946480800800fef004574801e084a9030003e8801603281400a808006fd0061bc802010864c074208fe0800a40a5ac000400b0dc000020801ec100768480ac9109bc000c69894c008c63e26c006caa6c44000c0803b0300156480600480bc001e1b1a98003a08016ed00c09c801a08038c501bbe0802e08024bb00f9248018455fac0012073590000c0266e8006e080bbb100037c8006080076d6ec530801e080116f0013c4801c0803d9d001bcc80c0,
  0xa22ec0012080d76b000ba884920800e17043304802e091244b000018801808005c963ac38803c10bf600018080009d0948308012091081b00003c803c088971300003c802015dffc0156084cb31000068802402dfa0003421445800120800347016c74804e03205800020800e4b0041b4804e08003df014bd8802e081d18f0009e480540801fd300113480420800679004ad0805408005d54deea8811c09433002d60422ec02d6bc0438002e04b7bc004e08007b50601e0801e11867400200800e21006194809608018c703405880120801aad000f2c80b40800943001c648028080002508000b5065b2d0002080064d01d588803a0804193001cbc806067c73400563482a8001c08000fb048900807e6f9bc40018080035b00804c8020080d9d30001f480160873fc90001388012080afab00495c804807485c00148436c4004e08026d50580708028a325a000200803995006ce0801602b0140132,
  0x80429702fd3c802036a16c002a08018e513cac080402256c000b605d994000c080123101691c800a09bf79300001880240801ead10452080140804a57001028804008006cd00d848803cbd42c000bca54b2801620803419005a5c80c4080020903cfb4800c0935ea5000024801e08023c9000648801408039ef054e8080b4048bd800060941e400600816471001cc4802e140cd000727a6574000634ad00002a0831e0d00033c802410e80400780801e01100c748276424b480018080127106dea8803e05d404012a0833b1d0000d8816a080020901243c804e7d2088000c080014b080026b085601000408033f108947880181454e801220802eb1000e5c81743a49ec024c0800191070ad480062957f8002e3933b4001208089fb00de78803c080345704c500800603210c00860301e8003a0800af374205c803c081f31300012c803c48b19c003c3aad540050,
  0x12a884002c0808f830004f4808e080016f0800335044c4101340805a77000c38817808025bd0276d8841012cd8800520801391002724800208054710003a080a2a918c400540800bc301c0c4802e080611b0052c88030203bf8003c04f680009601b89400240baabc00b60805e31004e208040069060003808013452997d08030c787900036accb3401900801543024b4c800808018b9002224801601b2b800de08002776c36cc80a803fbac026c07974400fa0803f3b0005d0803e080035b00482c801c3596c4002631bd7000a008ceb001740804fff013518809c08bb57f00003080de0800083080018503f0fd00a408104a1000ebc8042204a18004601cee400260801b310008b0800c04e45800a83ab5a8000648dd2c00360800eb7003dd0803408003130dba38802a080022d00680480800800119c5cac4825c083c1730002ac80ec081c8af0003348294030f340064,
  0x7ece4005c0803259069ab480be08001077ecf488098034958017408004fd095f208010080001f08001cd0a26c10036080010f0213fc80920800aab1112f08198088e08d000080800a374bd40108080047f071c1c80420452580048083ad11000078804a08051f50003dc805e080257303bbf88006416124001a085c82700002880d00dcf38001408001af0ee8d0814e0744e401a005b1a400a00813b1d002034803c7cd3ac00720970b450000188008584ff80034080007f04530080620803b7b03b77c8066082bf670002f0835a0804bf7000d0c804608001513f75f080141ab3780126362a14004208047b100ce18803a08c16c001e46a298000208000e5d91d7c802a080371b0245b0805208015f7021fe480240800ae50058d4804e0983e80038080006712e498800aa0c50c0030019f74006c06d704008a0804a5d0039188066253794000c03ea2400120821a8d0000f0804e,
  0x639728003008068ff018ef88018019ef8004c081328f0001b080420804c8d008cf4802c28d014009a08009fd002040801e1d3664001208358570001e08002080411500093481022b739800286e05c8000e08182b10018f4808208001c1015fd8800e0829909000afc804c08008bd0c08ac8054038d84005a0804255003198800e080048b00e864801008013af0011ac80604de3bc001a03441801de911a9c02ae47f2300006080131902c8e4800a1acf70005c0c48f80010080888500aba880360800ed102d4d4806c0808d4100128480660bfaa8000c08009890308d08008080a625000ca0808a44f6ec00220802287001f3880ae080013908001a51c58dd006008090070008dc80a40813fcd00019481d208000891a55008006080c8a10029f4802605a808003408004452d12c0803223a76c00784167ac007224d238025e081681d00152c805a186c580054067f300022,
  0x427774002806c7ec00080800fe9000ea4805a08284ef000920803a060dec00ae08001eb2bb030803808004bd00fbe08036080869900020c816212db50004608005b3027c24803c065ed40048080017f016a1c807212d03800185f5db800ea31920c00500801813004444841808002b302da14812c0800f0762abc4806808000b30442ac80a8022f7c003001b7c4000a0800de7003e5880480801f97006648806208113bd0001f4801e08008bd020fa8801c3bd330001a0ca6f4005e0802113000c00803208003df00929c812608030fd0070f0801208dc34001201a04801360d8264000e17858000660802e6f003b0c801cdd8c740024427ecc005a080aa1700048080363f8fdc0006081b11f0017288072446bec012008030a300326482b426ff2c01b410f8b400383d7abc0058cab9540092082e2530000d080a2080033514a67c814a,
  0x80ae2b0002bc80a8083329f00075482040254d40046057f78003608023dd00206480b031019c000608003a90f370080484252d0000c0800dd500221880a803ace8009c08052db026ef0816e45e37400120dfe70010c48f558013a06e2c4012094e5a4001c08367010003fc80300ebb3c006858e3ac004c080882100302480969eb8d8001a0804d8d001d8c8018ccc36400100800bdd001f448012080a153000270801208ab34900003c802c0800aab027eb480280805111001224808c080015d0caa2c804001a2bc0054080ac1b004af480ec080028d049b1c82460803ca700064080d608000bf08001151933ed00c809817403dc5b4a6c00a80807e01000b0480485e39740014080041b1657b4802e08019db00640880c80810ec1001ca88018a83a48004608611f30000cc803c352ee40026412558001c060c6000180b1db0000c2f32980032,
  0x2d34f8008c08000d301e14080c60800b47003e0c810808002770167bc80120802acd005000800a08005fb47f34c801e084ba150002d0801811298000065e502400440800eef00be54801608050fb0003c0803c08000470800095096bb9003608059bd00060c805a080033b046788809c08000b501a13080120800ec300444c805a08000df03e298805008712802342e46b000122dc4f4013008005036de63c80f608000e90b9460804a08002870085548076080809500ace0801408001a508005cb0097a900280806e3b002ef880300803e0f00061880086ac388008e08435e300021c804a0800859066d1880464d59d4002c814d0c000a80f010005a08024dd0c9c5480f60800c9104daf081502917b002e80821b7b00018080ba08018711ed05c80080802a5f002f5c8046a406d00020a4a1f0005e04aab4001a080105100c1c08004107058002c392b6000429e5c9c00d02ad554007808009f700999c8008,
  0x8017b303630c800c083772900029480688056f40010080037105d084812c0800d0f00209481a40800b6501755c80bc081dd05000584800c0800d13045254800c06a1fc00600800d690598c4805e08001df062dd88026080004f07f4cc80120cea8800ae19acd4005a01ad58008811467800aa01ca7400ac080b1bf00369c82d808004cd00df4c80280890b090000cc800c0800d8b001e3c804e164058004a18fc940028080006b04164c801412e924012085cd0c008e080074fa562a08066080010106d9a480ec0807e7d009b3c8018080723b0007048036041720003c08000e5080010d437f49005e257b2c002008073ab00c17c803a0804e9b00901880321ca77c004606c0d8015e08228bb0004048030243ac401a2081b9c500049882660805e8b01549c80a04d6d6c000806223c0058cd3e84007809c26e300000c8020082763500071c8192127738004c08001c908004e1018211000c,
  0x801025206b8c80300802eeb008dfc808c0804efb00167c80780800b2344756c827c080010f080013d00e5b505b8091c4c0016119f8800060466a4000eabdd00001c3373f8003c0819559000510801202e5cc0032080357d02cc68807221c95c001e081af9b000178803a9cf06c0098b9a694002209bc4000240806511000b58800608004450bebcc803e8c8270000c08002590181a8804c142bc0003c08003b9044ef88048048588005c0811ef3002780805a08311fb00089c802808085f9002e5c80b008dd3e3000014801c050d9c000e0832e75000458804ed05c140072022778038e1e4ddc028e085d100038080006542ce20804c0df728006208012531889e48048080071f00634c806408008bd005d0c803e08001fd0aaf90801628766400140311bc005a08041f900a978808a8b9e74000c080185502e8f4804603c750001a08002413910fc801c,
  0xa83c0002c0800f0d004748802a733fc400180801d5300fc8c800c1cef4400842dc194000c3ad92400400804b31001974804a084564300003880120c42d4001c080373f01b4d480ce080034760a2e0801e6e446c005e08020ff007938805a27ac5c000e080b6b3000238803a1fa784003208000a73cd700800a08000fb07d58c805c15883400160807861003ee8803008004450b0c2880ec08000c733f5f0848a0809e5f000d5c804a080259d03d648831630d764000e080009708003df04d1a1008e08000470cf3b4800204274000523b904c00060800d0306a77080660bcb8c001e08038e1029ad8800c08197bd000390802c08175eb0015c880360800a8b03b584800608be70f00002080361886740046080009702f8988006139824006008012cd125b44804e080440900114080080835b4f00005080d24a7874001c130764003e08007cd011468802a089ad4b000044803a080139f3286b08036,
  0x80035b0073d48012026a48009808187210006f881980800607295018812029f0c80108082e205000088831862c0f80006083fd390000dc8070087fc2b000024801208028970009d880180802813014d18807e2c6424003c08005ab04eda4808404c70400ba0803ee70006a880020802239002f4480042acaa400180defcc000208001250800295013589003a030b1c003c0800dc7187584803608007cd028d40802a080fd7b000c3c80080360dc001e08000c7113ae08046036d14003c080017b08001cf00fc9d0050785674006608005c9002890806a08006bb036204802c080240b0011d48022679a40004a242b0c00a01238dc00ba08039ef029c888174080202908caf0802a01d78400202e5e0c00420819c2d000e38803c0816dc5000280814e080107b03189c84020a99200068080074f348c50803c04f7380064080038f008670802608018eb0201bc801e064bc8005808009770043f8806c,
  0x808c1d004ce4835a0801b25008f9882ac080b417003710806408480a9000048801a088f01d0000dc80ac080771b001584806c0800df305fd8480260802d07020c1880100201d80044080690b012e9080461ae3ec002a080028d0eaf30803c0cfd98001e06bebc00540804b250010ec8068080fe5700168480be1048f800069b69940020080006708000c5039405000a08000894fb438806208004ff03158c809c33400c01c03f1eb400ec0c328b100000480e20802c6900b1f080da1244bc0034080694f013f2c81dc1cd824027003fed4002e089d000012c3c3cc00180804601004494804208003d102b1e88096053de4001a124da80010080032b0173b8802601b16c001e088b20004606672c00481c131c006608000c708001cd02713900ba1749b4010a0801ead020750810c07cae80074082855300013080f608e2edd00001c800408013f3367b84800c08116fb000384800c,
  0x51d2c009e03719000220ac135300000c800801ca2c001c32eac4005a0cbf7000845c6808000c080283f00d05080741d3eb80046082cd110001a4803e0e73e000940265980536065764003008012c1001a3c8100024b04000e08a2ead000070803c113c78001c08000df09f420806802ed90006a0801f97063eac80485fcf7c000c14b6ec000808015410d5f7480a612b3b800242491b000182fd840001408a9067000058817477b4b000180836adb000580800408003b9007188803e0800d3f2e0004800414d8ac0062077c5000a8080229d0af960801228b1340082d05108001e656664004a0802e5b00702880640a18e0005cb613c80028a509a8002481de9000120802363007b54803c080ea71001764800e0810795000178810050749800240800907054270809c08011450017e8812e,
  0x5998b8005e140484005a418e780068080eb3100510880f408026690225c080da386cec002a0801625007e2880101de668002a080023b00b34c80d2d378e0003208036e9003a84836008056ff01692483240826b67000224807008077d500ab54800c080074b39dfd4803e0883a85000040803001d720001c08025430026e880120802d650005ac801808c207d000024801208149a5000e10801e0267b4005008019b105b7fc800a3ddc4000500800199513ce080b4080d74d0052a880b202bbe40002080cd97000410801603f0e4001407f76c006aa1dbe8002a047b4400082e1b54000a0edcf000500a8e500064080033b013c988020080059f01e0c88064080002b080010f51b1c1023c0bb68802fe14cbbc001a08017cb050d888270092098011a08343e500006480520b65e000260f02e400120807cf70002b0800a1236540006080585b0009f08012,
  0x82027b000ce883540800cb905a1c0809a080518900cb4c8084080033d07acc480081c6ba40046020928005a06b76c000c080091d017a84806e0801aff0071c080ac08029a700127880bc0800b3f0190f0801c08013690080588068129ab8000a08002d7020ebc801a143fe0006479f008000c0805b4b0012c080300698a0001e08001013fa794801408009a30050fc8022080055d007608801a08059ed00985c8028081725b0002048002080003d080014b08edf10028080096b00852084261435a400a28832f00068080024109f2008352080082398f124805c0801241080f5c802a0800a9f03a8b080100803ba5021030802c08017e905abf8801e080035f7f6204801221ba38001808000c5080015d0bc4b9005a08044a503038c80586cf5c4008a080006168f97080c20800139042064800603fac000227a29bc00320800d8100234880060801c8b0f33a4802a023288000a0805b49001bfc80301f8d4400680810661000c648006,
  0x3abec008408001c901c334801e080127116d2008076080164f01647c804e080050b3629b8817636169c05a00205ac001c0659dc001808016a90c86ac8006241c38008008032f90005a8800c07f940000c0872cc10001888010080050301daa88020650ba800a210a47c020a2ae350001c277128004418079000040800713213288803008010f300181880a80856719000168801e080009d40601480180808a41003e4c8026362140005a08007c37bea6480520801a7d163b48801808008cb1364e8802a264864000808058d5012dc4800408069e3000414808a35b6c800a4080043f01dad08022082529b000cb480065cd360001e131e44001e400098007e081c2a30001a4802a08038e301f4b880120800e1d3801e4801e08024050026e88014172ff00028219a8000660800fa3036294812c08a07a1000024803c0801c4b0a2624805a08cb08f000030800c080017f36124882d8,
  0x802cdb007b3c817c34fb7c0004092d067000024804e0b803800a20804e8b00464480a8080247f014244803e01c1c800285b2fd80008262438003408000c539da4080383e23100006081a219000934800608053ef0013d8803c0823833000140804008ac6450000c080562788dc0052080037708b95080562689240064080009708003730372fd003c3c5994001aae7250003c0801f0d03b558816c025e0000980450100054080ff6500033884c80ab4a7700000881f00800527006d68802607805c001037932c000c09395dd00003c803e0801c3d025388800c0a7c20006a10953c002a08139910000d8808c0315e0003007b70000a202140c00be080f7eb0006c08048087429f000090804e08002cf03e67c802614afc8003a0800c910a85dc800208000c704e9d0800a0804549011094801e497a00001208002871eea3c807808006fb28932c802008032ad00cf4480b4,
  0x8032cf0393e48206268640004208002390f735480a0100009d10c08c800c03305400026be2e0002e0239dc004a72f2b000645364a800f0b2e258000208000c708000df0cd1ed002e08005ab0056b8801e080035b00ee5c80660800611011d6080b608051e300058480242ec82c009a085a443000198801e080050910224c8132025b480050097bc6100002880ac0808d0b008ee0802408a73ef00004884ca0b8b5c020e081c73b000ac8803298937400ea08028d9004490803a040e24000208005039febb88006080e01d0005b4800a0801349001c98801248120c003e204478002a04046c001208003df00938080120883ad70000a4804c2d318c001e0800257015498803c080236b0b37f0803864a1e0006c0801471000d5881260aba8402fe08037df001980801e084b4d50001d48002080025907d3c08004cdaef800860800133016ba4802e07917001a408005f30166c880ea,
  0x80022300ef7c807813e75c01562bb4e002fc128b280016080d16b00030c806e08657370000a0825c08031670007988012080b7130018548038085472100002c801008005d51a70b4800845fa64003408022bd02b62c801a0823c51000118803a0c8b74001a08005ad00b8a0807e0800a67076fac800c0848bef0000a480d236ef680010046d58001808000c5175d58809c1d2da0000e08002e7080033500749d00060303380028043218003c08442e5000270801808604130000c0806008000c1080038b078181004a0a74ac02820800239b01bc88348284648005408011592c9290800a363204002c2e996c00a60b0328001a080204d0030bc803a514ad00012576ffc001208013d91c33f880060804cf10096848006183d50001816d34000185333d000a20800301112d1c807a080002b08001c91fea1900300808dd90004d882144a3c70000804f4c000840800f6b007c4881f6,
  0x8b9f1700008080109d9e60000c0803c430084a8800c0851e3900015080aa01c964000c080e7550007c4804608000a30227e8802659fe9c0016082cfa70000c0806c080031d082248803e18058c0006084ad4f0000a0809a426d5c004410c48c01d857c4a4006801a5ac02d68c4b4803480809a9d0040b880060bc0fc0004a10c7c0012081b09d000d50803208007b518272c800a08007d3013ba88030080078d03a548803037a8f800060823a890000e4815e01d5d0000abf77a4000e08047c3038380800a08021b501509c8084b468c400120800745041ac080780aa6100006d4a92400140812cf10013fc8036081070b001eb080820802ec107659c800e08008591b119080d008002a10125708044038218009a9f005400301e04ec001e0802c3908de288014342970005a1e850c00c60800a81001c90801e080293f006ee4800c0800d8b022ed48070,
  0xa7578c00047dd594000e0c4ac0002eaedc2c00020800c61347060805408016d3000e68802e39f3b404148dff9c030caa32a400147b4ab4001e08005992b3f28801e02552c00180802add00103c80223f7338001a065bb4000a0800be904df40800e0800a6392f6a48046086a3030000488198080025f59cfb8801204aba4005c08011fb0013c4803008579f50000ac80c058433c00120807bc7013b08800c0879b0002a0800ef901c424802a0806d2b000d88803c080028d0376f080220815f9b00324c800620a900000e01d7c400461c8288007a08001bba6408c800a08009a30548d080e608006a10dc2bc837c0c627c01021920a8024e0800649004754801608001251f5b408044080116f00ec18800c08448150004a080480208100006084776500017c80362f2a780046928dac001a83a38800300800d7942bc6881a8080047f0084788014,
  0x2bd4000724384a40030cfdd1c013e0800101080035b011d01014c44f67800ac07b690000803ad00002408014590077988010c7aa4800620e87540046072fa80170080031300d958819e0a93b4001c080019943e7a480481a772c00f80805bfd00118480d0080664100c33c80360805b2502d6a880140803cbf0174408018080023b08004c100a25100340810e1d000e88812e1a51b4006a812f88006e0ff574025002f79c006c05f0ac005408043a900273c805608059e90004f080de08000a311248480940c4974016e08532f30000308050038b10005488e178001e133c7c00240a2cf4009422a60401ca0806d27017d6881aed2b9dc00121d88d800420802da100ef6480380615bc002215b9d00194080420501d7c88042080de4f002764800412590400fc0800685004ca4802c01c61c003621d960007e,
  0x800a6745b550801e172e240084b247b4000c0850dc7000324812808004bd0045c4800cb86e6400300801d3901066c8030080df3300091c8034080413b001e3c806208005158e4b0080a2080783501039c8046080a83b000c3080c00805f5701a9d0806608008290218ac80b4518e8c036e080033b0c0aa080a608007f70b033480980800bf5001504805a08001911c6150801e080028308002e30346ad00160815511001488805a1525ec001e0800fa7014808803806c5f80046a6c02c005408001a508001cd0e0db5001a01de400018081f0a30004d0804608027b3000ccc801402ed2c008a12bb2800f44f206000a80801ecb0120f0814c06375802620858be30000fc80421b0210001407f05800120841eeb0002fc800c6f019400700800c9d0ddc7c80080ae07400b80806c9100d4f4801a03ab38001205629c0018059d7c00280b63f4005a080e567000420801a03b77401f6,
  0x827ac300011080d00800a7b72963080060801003005dcc801a0819489000850804c08226f10008e8811008002690218c88024080080f24023085d60d08dc000c0899bef00001c8018c0d0c4000a09dc4ef000018801a0e47f400420800b150138d080040476e800787f1208001e52f1f40054026bd400360800259080035b03499900021700a400a002274c000608023ad00acf8804e64a97c0200034f1c001c08002e303b54480727bdc80007e01fddc001a9ecdd000a60802b690089948002077e00001ec1385c00341c863c00780800b11247cd48026088cb3f000020806008041650009a0803408224e900016885ea080327b005b94802403a4e400540803335006b54801c084b4c700009c800c02d72c000e0438380022cb56d400e42beb3400c00fd7340014081e923000394802408020470040f48078082f89900011c80060803afd0019708010,
  0xdde5300068080632f00100080de08001df0094ac82dc08006df00c02c804c080130d03540c80608fa18c005a080008919f38080260a9db4003408079910001ec80541a8c44005c0800a97001b44801208005f30a6eb88004087e400060387780003622a0f4002a0800655061740805aa94f94003c0d3adc00cc080a75700bd84805a045e5800380bbe08010e0800047368f14802e08000b516e36080500804cf10178408072082fd4900009481bc80c41c002e080e621000c48802c0800aa90530908018080a4d50042808028080049d0076508048080b8c1002220800614c634005a4afa60023020af80004008004490db000823a0f89040108080175d0027b4803c0801777034a7c800e080289707c91880240af66000520816333000dd481b808006cd0077ec803a08007bb2a6fd8802c080064702e840804c08035d5054c488098080378d00cc3880a0040c68005c0a40000048,
  0x2462ac00860826a80082080caed001d0480600809f3b00042c82a80800b6f00731c801c082e4330001d4800602e8000018919a70000208002a52ef7b48018179b9c003c09b028100001c805408009d9b0b1e4806608026b30033b0807202bf04000c0800aed0177dc8054081f85f00014c804209dd7800180bfff800ba080004f05e81c80521bbdc0002a0803e330087cc80ba08002bd009c188450081396f00073880120a81b3100000c8078a3a72400600801763002f4c803808062fb0006ec81ea0800d8100174080ea4ff554000e42ab70004e0805ad3004c0480180d3aec007e5914d8001e080a27d007e2c800c1271ec00103f3b4c002c0800ce300f89c801e0b6c00008a08311590003d48082088920300007880a2080002f0707f481820f94a001240800ab5689b3880320803c6501b10c8036113158003a080268f0356dc806e2e3a080016069624001e,
  0x8a2b800481b2658001ac38c1400ac08063f5003bac809c0800463003e7c82a2c0d7e000c0028360001c08088670058088074196d8000ea08000bf4321ac801608002a1b84280806c0286c80042080082701c554825403db740072266ae800648d0c30008c08000bf079d48803660797c00be01bed0004e08001e701e7448062082b085000cb0802a0801867044df480820d11780152080033d033334802e08bd383000018809e01c054005808024291198ec82660809023005ce08064081ed0f0002288014052150009008160250005b080b806ba6000b008405fd0000808160080004f0800119390e41005c1c0c48000a08002a108002e3006e1d021804f7e4007c08790c0006177540006808001b1cc1bb080423331ac00480800a492f1e6c805e0802c59018ea080141f1c98000a180534003622c4580090031ff80026080721900026c82d4,
  0x80061f00280c80a83edc4400841bc07c006a08004a3043140801e08114dd000444807a081de150001908022080025f08237480180852c69000084806009916c9000024808c0800c7322e94c809403cef4000888bb8400780817e310001cc8054030ed40082080007f1453b0834208006d3002c6480020800de700165880045968e0007408003d14107f8801e08000fb00e95c800c032fd400e47f484c01560360700148080025100c8a08032080279b026ad4802a05031800160800f4304c32c804e0e2560003c1fbf780044019fa0001c08022a3017e98803c08e110003819cf00005a081cbc700145c8012088f0330000388058880c98000239eefc003403ceac003813b1cc0136029310005008002cf080059f00f731008a1792ac01f008003f508005c9006b050164084c0b1000424801e08001850293d880040903003000030800e0a1d1400402e53e4001e,
  0x820c8c001e08002234be5c8801a4c0f7c00040803ba50122c4804e08013d50029d0800c081279f0009188054081548b000ab080202b77d000a8cc49000408080de77001310821c0800cbb04bd48804608047a5009d448014080023b2f2e5c80cc080903100fbd480b4067de4001c4132d4001202c9e8000e08511f100004480d608000fb00ff60801459e0b8002a9798ac001208045d9002fc0800a08030a3092274800c10000134fd1fc8026ae52d800221023e4009c026cc40024080172700f6e480241074e4003c080d397002cc480782d66e40018080d5770019ec806831412c01421ea5f00492453ef400020800617012f8880341fdac0005a08008832888648042818b98001425f8a000120cb68f9000004803c08000fb041bdc807e08d655500003880a808069b301fc288088057b5800ba0b4a740012042f3000260800829a641a4800c,
  0x8041e701237c80520800fb5026328804e0800d3d00ef4c802a08022030ae8e8800c30eeb0001e08e1ecb000024809e0823a0b000098804e080df370008d48046080026b06027081ca0801619069bec816813448c001608003df00b22081260801ecb00b6f480381a255c0048080562300787c820a08c180023e08000d384225c8078080098910407c800e0800abd5d0d488106080017b0565148036574f80007e0809b2f01056c80320e68a000360803a5b00988c800c08002e313c414801208052eb000338807e082ccc000a080abf1001c68801a58b1b4001c0b3d54006608020330188d0803208001df033784806602f600005808001bb008f708084080004f080038f0d3e490102022a4c025a080012508001e7011f91007e0806ca1001abc814a3bf20002f408305450001e880407600c80036234dd4000c1684440132095b50002c08001df080032b0088d900b41565f0001e0c582a3000004802408044f900c38c8004,
  0x7a40c0038081b41500019c811208006ad09e6408014823a6800be0522e4003001c6ec008c08003291d1604803a056970010808005930074a080420aaafc007a08001a308004270258290012796b2c002aad5570003008046e502be7080165051f400500800107051e8c80182fe58c0126025168029e33c36c0042085cd950000a880140291a0002e20fbd40014178fcc00400809ce90010ec80260a84100046c714cc01220800959005a8080e8647f7000c608037450013bc800804757c003c0804b07034904801e0266600030080100303b20080340800259078ca880020800755003f9480780b976fd000004810e0800223080033503e07901a208044c9020454803e08014a1077168802825e678002a08009f50d8b0482cc080804100571c80307981f400462c7a20007408009f7140c188006077024003608020fb00484080225f676c0020,
  0xf33c00042080d50b0068f4804208329c50000488024161d900036080037313c38c806c15429c002601b76001bc54ecf800dcd13af000260800647003db481a2080008b08002770376e1001e01d22c0066080099b0337f8804808f166f0000188026080010f048434817208015b5008b68804e8af8f4000c5e2ad400080801b2308a5fc800c086354000c0802cdb00250c80180802f4d000bfc8046080391d019c68808c03829001360800301079d6483fc75b97c000c08005bf011904801e0800623008ef8800e089799300002c802e0970e000320a69b4000a0804d290004388014021ac0008220b5fc009610000bf0c8550810408005810a56b8800c19a630000cc97708008a0200a4003a080016105bb3080ea080092300345c8062033008003a08009490404ac80a40803f59007b748006371d10000408036310674b88038498dd8004e181ad40004,
  0xc4ca4000c029004000e0800c61011ed0805a081113500010c80421751d800162e652402dc08077350007ec80a8080be9300048c80441f758400e80892b3300009c807a01a678036a19113c016e042d0800060248c4000e080078b0317808012080098f06211c804210d1f8005a0807e550119fc80481e490c000c08002810800329030f9500124bd408000a0810bf5000384805a60a590006c08000e901cab8802a1eb0f4002c0800bfb030bb481006cba9c00e60c134001b60801241002af48130080118102f784809e081e39b0005c8809a07aff4000e08d2080016080f413000e4c801e080385f028c80800208002cf011f54803404bd2c001e0809cbb000b58801a08002dd11c7f48096080033d0e44588082d05f0c009e613e680106080003b08003d7159a1500d408005a70201c481fe080636700dc88803008028030515188004394f200026025b44000a,
  0x801471016d10802a40dd3c00de08020690114608066080015d3f036c8008a0f5d4000a05ecb0002008006d300a5d0803c028da800300422c8003a6a53240062080c7ff0002e0839008005bf07ee00800a082ab51000654814a2d1ba8002c080e4a9000100805808982f7000030804808001d3011f40805a5949b4001408052c3000b3c8012080163909eb4080065206dc004c13e024002c080085900739c805e01c998000621da3400aa0804e9b000f08802208001f349c314803c065f1c00023de24800907a53a80036d41db4006a4890d8036c080050b0032d0829a08001eb287544800204c2280052080006108000711d48ad0006050898000808006831a4f8880603218f800a89f9118018c021b50001608011f509ae84800209212cb00002080240800709369578802208010c10f1e6c80e6081fbb3000148809c4fa17000040320880042,
  0xac197c0006086dd3b0000d8802c080413300a1f081c8080cfd10016a080160584940030080092f040b54803c080022d01f3a4803c0809b63007c5c8014b8916c00160800da3006f9080300800e9b054a508006080394d0224c4805a0d5e1000420291e400260801127000d608420023c60001217f9ec000a0800fa3001038802a01ca9400384ec3ac002807a54400120800c4102b830802404b8b8005408005cf3c48c08002087c7d500008c80040bf64c003008003010132fc812208028610a9e10808a08001fd37ec7c801614a5d0000648d95c004208000fb141e40801e025fd4006e38b0880004080062306fde08006ad4c5400060803ab70005288066463b3c010a080018dd9dae882522546d400a6081d60b000198812e08253390000dc80ca08103a30031f882a8080e8e50005188006316624004018318c004e0800869079590801e08000c50b3f4c8012,
  0x800b5d003b10811008e730006c08001150105b88432ad6b0c0076035538000808004d50136288028a98eb800081b28b8008843156801dc080016108002dd01cd91003c02dc58000a08000350800139121435001e08013eb009ee8805c080738d002230800abe6adc006008074e10059dc803e20d82000300356c00040426840003008206350001e0800801bd7000d67a958c010a0807a7d001f10820a4c893401d41eaf240078080021d01b3bc8028083cad50002c48024023c0400ae04ad90006e08016f905711c805208046cf000a50806608034190007a4808c041dc400103e8f5c0024080052701d54480d808000df051414802a080089f0213608156080125f09fa14807e47f568002c6aea6000605a4420003c03d9780202170454002c08006c5044464811a0646b80156080393d003514814a08002f54e5498805a0804f9100deac8028,
  0x86b9030000ec80b4084c51900005c806a0801a211e6b58800210f4fc003a063600006e08000a308000b31e9c2d013e024a28002208002b30165b4800c080176300b814803c029394015e2d91e802fe1b1a34000c080018d1bcd2c80300806e89008f348014084ddc0004938b74001e19de68001e0c3e7c001e027cc0007401fa18001e080008903b59c803a1bdb780084081034f00456080660803db5011244808034f10c023e4336f8001a1adbb4006c51ebdc00361d2be0002408013ed000cc8810008008bd01ccf880e4041c1000080ad5c0014406b9f800cc08f6e2700002080be41b71c00c008008bf0dc26c8156038aa8001208043370016bc802a123f000026080e94002a080067903ab208016080051b3afa0480140b4b84001208020c5008bb8802a08016e1001024809a08006d36dd6a0804a20ee4c00ee,
  0x80016102be14801c080290304c05c804410511c00120802777000b208016081306900047480fc08055b70012e480240406bc00cc0801ce119fc74802a0800949033618801a080063d01cc3c801808064f1001a14805408062d50005e4802289dcd80080080020b080028303f3b904960895e99000084809e08307df000250804e0800c778d7714800a0827d630001e0803c0800e7d00115880120800a75006024800608023bf00b6888006080071f002cc4801408001cf0111ac80480802417015944800c08003f108008590055c500fa080006b8c6e38804e052f7400c0080035b048f9c817008029c3000844804e088d67f0000508018081564f0009a0802e037bcc004408016452813d4807e080314509fc8083842ec43800360c665d7000004812c756b2c00c4080025120040c80120800cf1055c38809c08065f30015308066080028705b374803c080319f01e6cc8008a9ae6c000a9fba48002a08000e90800397012265001e0c1bd800d401a93001d478845800ea,
  0x1381f80158080078d56e14880f0080036d00432881260aa9e4002e35dcf0006e0398ec00a237a0f001de0ad0f40048042f5400120817b7f0000c08042af605c001a289858010c1ddff00282197db4000c0e5c74001e080e7550023e8801e080398305b7c4801a0d1188000c0800cfb1134b080460803a670007bc80120800a9f068d60800e080170f0067cc801e08069710076a8806408004c17299c08236131024001008125ad0009e480625463d0001e033e0c0048baaabc006008010c1000fdc80280801147003bc480b60802f450008088094080045549e300837e03174c0062252d40004208007c301d74c802e08005e703f4e0804e0806a3700045c8030080560b00981c8002079de0007e053744000c03c2e4003a093a9800c80ab62800060345a4007c080d405000ad482ea0c27d00042080316d01c8a48054,
  0x8fd481000034805e080245f002478800c08000ad08000fb0497a100180801af300ddd080c6080023905a0e481b0a6c20c003602290800744f55f000f60267dc006631b7880034094bf0009208002f97727fc804e2c21f0008e0800f592dbc34804a73486000720800269076d24800c40aefc00400801a230126e481e0080040f33cf2481b6080024b0815b8808a0806b0f0182f4807208167ad00120080f8080a12900031080069ce33c0016080002f142968802607dc54005a025d180040051708001408027170d8070812a084282100003c8014081422700053c80309d9484002a0800265037f0080520800e1701695c81e6081417d000210801a0215440012065d0800c00aafe7100000880780d535801c23231dc004208007ebd618c080460809d970008ac801203c1b000248fff8800380800551444b988054080006d08004810951b10046cc464400720809007008c40809c,
  0x800d85006d74800827368c003c080016f1d31a4805e0800c7300eee08012080041b03c21c80a208000c11a8f9881fa08019150fc52481440367fc0064087646b000024820608009f51b0ff8800a08001f7076a348018080ca3700017480cc08008050056348018080138b001b3c803e087f4ff00016080468bc97400540809f890006b480680303ac00160802947003b70803008002c5128430800823bcc000400800ab50303c080380800f6b03575081ea080262700120c808008c8e6300007c8100039bf4007808c2861000054800608015c1001e008050bceee000280cbd900062211184005a080417700314880c0427f480118080003508000e9098d79004e07428c00502b0d0c017e288cf0003e094a76d00002c80280801b65002afc801e0582d800622947e4000c08279ad00021480a803175400ae3a7020004e08003b9007fdc81e6080046961256881421f59b40084080024174afb4805c,
  0x802b97000f00801e0802ec10a763480cc08007c91ebfac803013e59401b0080038b0251dc80a41ae8a40022082a385000360807e0259bc002c0868609000134800a142f68000628f674006608001671447e0801870569000240800bb7008a488068083de43000158801e79972c007e02a9e00034080047f8f58d88212175ec40006080bf33003c38800a0f6a5c008c0800aed00907c808408004cf181514803c18397c005e080060d3a1220816408012bf001478812c26200002764d3ce40016080239503d9f8802a0811173000234804e51afc80074027850001617c334005405ba1c00302b0dc4002406edb400420834f1b000150801e0ba924000808004bd05d93480b202e4a0002a0837e4100018c80ec08010a30039c481c8049dec004c5ca6fc007a08010f101ba1880100800167080044f01b4f90036231f9c007a0816d290000f8815a,
  0x8008db17382c80780800d3f0044dc801401a86c001e0803373000ea8805408004d500b9808006080127d262d9c802408047990030ac80d6080095f06a0808114080357102c17880021e8414003c08ec53f000034800c08000e9011d7c80c4080014bb2cd34801405738c003008349010005548054a03ed400a608008712244c080c0080dae7005640819a66969401f80800b5d03c8148022080079f112db881ee08663ef00013c802401b8cc000a034fe0001a1e0b740006080015b080016102de61001c0803925001038801e080011501283480140824715000254801079068c003c03117c009602b500013a080229f0229648252c5b4c800100801541051a988074080a8c70009e08022080008909c87c8078084d33b0000cc800c080532300c42c800801add4000413f88400420975973000018800608005a7003bdc803c08000b3080085301608d003c63375c001812395400180806f0d0009fc8038082650d00100c8016,
  0x80052f014ba0800a0803cdf0067bc811a080333500283884880329c800040800a310024c0800208001e70115948048734684005a0396b80016080a86d0016148014674b3c001063caa4003e099c6800345918a0000e21a094001e01db180054080357700cce08052b6f78401be2f968001a468b7a800580802275003768803c080006b28ad3080ae049e8400063db5b8001a0b92cc0024080043f015d2480160e1900000c0b785800da08005cf00c7cc805a105e8000fc080161b00a478801208009c71765fc800a037e9000121e021c00260d80a0005e0920dc006e621b980196080236b005d9c819a0993f8000641e01c00944b30cc0012488190004e0960540002029f900012025844001008059ff01cb6c80360800af1008040833608133810001a482a608697e10001988006,
  0x830391000278837c080018d66ee5080540800b6500be38802c082e5cd0000708022085a62500014480260800ec30599c08018082a7ff0003b0801e1099fc009a10fda0001801da30004201ffd4002a0800295700b48800cd18680002608000490ac4cc801e052cd8003c08034e1000c808054929158026808004276a3f3880de6e6304000208001c10159588024080013708001b10811010030080009748c32080420802501012ae4803a0347e8001e080a63d00b91c803e4247f0004e05ff0c00420412700016080072703159c8018099bdc00740800cbb0011bc806602584000641b85980048281688000608000f1020f1c801e293e20000e0c6cac0010080226300468c803c05e9d4003e080069d0058908030d09d5000700801d87002310809c08d957d000048821608010a3028d64813e100002b080006112d3b1004a08022ed01b394801208006fb00c188802e0ff624000e,
  0x8015bb085e9480360800cf10245788004080011908001b702a7e1000c06af68001e080008308001d3155f7d002c0801c4500724480180800e27430ab48010080017509936c804a0443f000a00308700038b1abe00022080017b042ccc801801f6d400aa08061790003b88498080f7804488f2ab8004208009ef04671c800208003e5ba311080340872799000048800e08000d302cfa48040081a3090002c48006081c1170000c08066b64c0c000e07bde80012080085d41899c802a08211c1000220801c9056e8000c08395cf0002108006080051106f66c801408178a30007948046080cce9002fd0808c0b754800820802a2f001e3c800c31e4a400020803ebf0067d8804e08006110471d4802820f2a4008a0dac28001208366c10002f480060801ce10f0dc88030080001d08000b53242590002082ae4b0004b480040801a690a4ebc8048cf518400b608000ad08000b30c0281002e0801d7108c99482ea29b6f0007608005150097bc80ce,
  0x80134f0064d4801808017f504c5fc803055e90c003e64cd90007e3f6a6400240801d87000c4c801e08002d74001908018080875b0004a0800c080035f21b038801e080030501525c80c6083380028cac1868026661f5ac0090843be400180796240034080c91f00036c813208000e503d680800808006ad00a45080e208022870038c4806c108e1c0012080024108002c501f9510020080021d0453708024040e880006061ff400420866e5d000118801808008410230d8801c0806661011af080420800acf00552c8042080048b010758801a08003ad021cdc80520801271003c90803c0802fed0840d880e408006a300753080660800e710019bc80920800dc920542081d202f66404f40806983000bec806c11f0bc0004ba123c001e13423800080852a9500017880169261e400240801c2b02a3b48012d2a770002c9787a8015c080060d6c14c08028080002b08004e108ff71006c0800ae7a1bd588002,
  0x130cfc00646002f40026080010d10c4c080060d1c3c002e15e958007403a610003004ecb0000a080111500134480a2752178001e043d64002a0800e5906b35880567fbd0c002299f1f80066080006d1ae41c801e08391850000908036088a979000024801e17a978000208009ad0255bc805804269c0042287250009608004a308004eb00b99500ea0800593043b30823a09422400d4080793f0003ac80d00aac09b00000c801a0800bfb4fea60804c571368014a0800a7b01019481c2367d100020082cce7000890803c732b1800060817ee10017a4801e080ae9d002590823e90f42c00260811c3f0001188028080031304acb8800c08000671da00080620800a850103248012817628002808002e708004d5006ac9000201db3c00280801445000c6c802a879ea0001a08013d50405bc804209ceeed0000088006081a08300123481de0932a0006018fae00162,
  0x8dc6d90000248020080015147eba4801270cf7000460800a8504aa3c801808000c708a5dc803c080065304d9c4801a09c1d800d208220030000ec802a08011a50f1f9080be0800d81084a44804a0941800022b9961c000c080986b001a0480bc34c25c00ae04c37002e604c17c009c08152b70000b480e008029750865ac808844145c03200800829061f1c8064080a32b008d54800210d9b000240803cb50006588022080133710aeec8006080022d00ab78803e08011390d9d148034432d5c00985d54740076080107900f8288006084588700018c8020082515f00008c800a0804445032d488018070368001445b4a0003008321f100034080340805e2d00088880301e4ff8002609c9577000014805838639400900800a93988a0480323ee1c801fe26da9c0372186248031e0690ec000a30cc480006080005903a89c802408069e50002c4802438ea64002c,
  0x83054b00006c80681ac21c0070080792500941480060800cf70014a0802c0edda80004080006d026d00802c08002f9040888802806d818008a08012bf0abc0c801e08086a50066a8802c64d0300096080552700cdf480fa08d926d0000308078a1a12000bc115358000608004434bdde4801e08004cd50e72080221749240024085eb490000cc801add8460001808027c1001d5080ba08018d70016fc80b234738800e408745030000f0802a080051701b8f4810208004ff00a488801e08f726100003c801e437880042616c56c022e04c6f8000808050e3002bb8801808fbad9000038801e080048b2c170c801002c19c000e9b5ea00048dd60900024148e08003601e55c00c6080018d05d7d0803a08021b300acbc803208caa0f00002880ea08002bd0077bc80cc77605c001008bdac00260480e0002e0444240050185954001e5958b8000a,
  0x80c149006b60807c080d3fd000318802608000f1080020b032b550036080d531002b10803a12ccb40044080772100080c809a455700001a2a71b4001e080028d006130803a02ddec001a0806a7b001dc880b80508c8003208210970002148052080032b041910825a1077ec000602ab90002207b21c00620273f8000a0806113000b04813e1ecb5800200801723008a988030571fa8018041cf38029eab7d34002004e9a400cc183eb40022080051b4da660800606af14001e04b828004a08000590800151312885009437170c00327a109800820800337080050900a9ed00ae1d7df800c803b348001c0801a21007b3080140753b800160800b470085ec80440363ec008408000e50dd6b480227de728002a12eae4005008004a90074cc835a0370c0004008001df008640803208008271c6b1c80a665163000e00a2d429000010815a,
  0xad13270000088064080173301dfa0805a080263f006b7c801a0747c800428db81c0012870fd0005a117124014208001e7080025101654902880cba78008a08a3a470000b4830c04e3cc00e008004a3b6bab4800678dd9000c03078b0000a080009508000b524ff6d000807c8940082bdc8880032080008916b764804608000c7051e28800c126720001a08002331e7654807e05ddf000042000003d84cc8803208412e100059c800c0eb12c00160800fe9011e80800208016eb0016cc802209cdc8005c080005924568080940863e8001823e098005c0806c9b000ad080ccd9fdd8000c08027af04d440809410ac58010a08002230815a4804e239bd800940805341003840810e082ad5d000d5c8348360a74006608008e1021c1880c00801b3100931881f40801a23018320807624eb5c003c08007ed06d05c801a0800c950212088054080269f007d20800604c8d4005a,
  0x800b3f001404800c080076136fef4802c08034d3004ff4802208035c30024a8804e08008a50501548002080c95300308880640236d000b4b1cb5804260657e4024e08020c5024e20805e0807c4900ae6c802a0285f0004a5cd7ac0036062a10005a3fdb8c007c6e48ac00301d6eec0018037aac00320822f5d000070802808002b328d0a0801a080061f172d84801608006f7132f0080967b5a6c0030080026908002f9009c5500140800923001bbc8028080013d3912b4802608003d13b3ff0800c135f88005208e4493000024804422f13c00f40800a13006474807e0df36800c80807ed3002378836445c15001c80a9860001a075724000a61636800980e0f78007608001f3011e2c803c083fc2f00012c803008003fd039f24804a2c6530000c01b2a800a611432400fc02bc2c00620800827031510803c0220d8001e138a1c002a,
  0x1bd4e8036e0c8714027c08019a900f3bc800408001fd022944800619ab80001a6e72cc001014a99c00120925f800e00812fc10000e880121b088c007008000e308003e5018505002608026f500368880120813ecb000cac800a0a32c00048d81ad000aa08000ad08003f10205950004082c69f00006c805a5f1c60001201a724003801c03c00160815d57000d2081940806cc7000e088004081b42b0020108506080049302c9e480048a033c004808566f900003c8014c92c3c003c0804e9b01e604804008001df09dfec8068080228501ac54808e08000a70ff780802a0802a4f08ddbc80020800337008ab8800408013ed16e8a08072710b8c00da08010a500b1f8804008637c10001f8806008007370053e8803208061c70009ec806601a1c8008e08047710019a4800e08047bf0404e080100357c0006e082009500038c809c43d3d4001e09052ef000050801e08000a30183948016034a88001e,
  0x2fd26400360801d1b06ed90802403052800c008033ad0072d8800e080a10b00016c803a19b558000c04f680005a0ad94c000e3800f00040080013303051080061eeacc003c01d9940054bfec8c00140800f4700285480101986b40024080a2310013d480060b191800de0800dd301500c802401a0c404bc08011a11c7eec80b40c1d7c005c2cb87c000a0c1488016a55466c00300800dcd010d1480460286f8024008015912cb4b8805cb0dc400070074be0002a1da8c400081d6714000c08002e3005774800406d284002c0815529000854800c080396b036f8c8054081c58b0001ac801e60efd8000608011f526281c8010080433900038480020803d79000f88802a081b2d5000de48006081d580036082b9070000948022080444b01a9588032080107b00b7c480240800e2f0863d4806008004d55305fc80ea080166f00afe88190,
  0x1d6fec009008103a300380c804007403400060800a8b019db8805a021bdc011008247400ae0803bcb00bc788184080281f05919082ee080004908002810341c50026bdbf7801660800aa900da1c8216084ceb30002708024082a4fd0000a8804208000e50ebd94803c20b6bc0044080ca9d000734802a168ad0001008000c102cb508002080103d0ac874801015b64c003811d394004608029ab05f79080a4080063d0099c8804209d264007633dbd800240800373043d1080200800287474190802a0f5fa40046363f900056080699700172484144799bc007e07262000c0083f0eb0000a0813e06305c002e687948002408003139aa1008012080c853005694805a0801393003c1880320e920c00b406ef84009a080179b0ea9d8802608007450df994809a28c758001e4cbc84000ec920f00018080a2bb00a8a0801e9c3c3400580807b35003d2c806c,
  0x931099000024801201b7e000840803fcd042618801a2c72d4002ac1a21002a40807baf0010f880f00805abb0003a8810a0855a0b0001fc800a080307101698080241641a8002a0814707000324805a0800a6103015080120899f400e008059d101dc44804608001f30096c0c006080e41700012c8066080adc3002c288002080018d8a2f5c806a0800b99142e90801405183800b4080003508000d305618100660800da301210c801c080254f01613480ae0801885001560805608512b70002bc802808007d305c6ac83a402f3bc0024213c2c005e1155d800e60e451403ac08219fb0005c48008080ebd500026c808a05a8f0000408006fb0e1378802a08c5fed000054801a08007c3282d00803c08223e70000c8803495f9a0000211488c007e08080ff000460805e0803aa9008db4803c11f21400380340e40084088461d00005c800a080088305b9e0800208006a3670a2c8010077c04001808010af075c54808c,
  0x983e4c001c08006f73e577c8006080283d001f508036080173312b3648054080300100c75c8026042310001608000d32f46b4805a0b00d000a20802d1d004df4800e07cc300004419598000803923800763317940024081f7b7000204802608004cf0191d8803ca3dc0001240889a9d00010883aa0873f6700007c80be08033fd0200b8802403b22000060804681000684804208001d3929cd080309fcb100038080371b015dc0805a08e1be300002c809408000350adc948008859abc001c17bcd400201d3a4401ba082ff800140807bef000d408046080010709cd8c804202583001a0081234d00239080a60800a3d998bbc8026032ba80006080169710a00c806a08e2d801ee080366d0069c481269613f002940801f49001738802a08025d9000e9c803c080636700530c800a0800a1f002c8880180800a850060a88008074f980006da964400ca08185e10006188072,
  0x80637d0003b0804c08013d502050880020f1334001001c284009c1ccefc001e8eec60000808179ed0008b0808205d9b400020e4d2800220807f8d000b3480502a994400a60805eb700b238801e081315d000fe4804a8229e80046089fd1500006c83842f2d4c0264081b7bd00021c80b60811fed000440804239419c002403ea34003678cb78004c08697bb000090801a3d861400040800851001ca4801a4e95800064049278006c05d8a0002a0e89a40008074fb4006408784c0006080033511db888014080004308001b14d8a81000a08019c715696c800e091f70003408004e102a558805008016bd0665f881b6080262900166480de0811f6f0030208216d55974043e04a7b8000a0fd494000e73a408003c392c50001008565150000f0808a080092f00a61480a2081883b0001688018081938b00202880060482c40014,
  0x8001df07f6bc800e08028df0090f88078a5a8b8006c080014b08002b300bc210018080033d021230800608018eb00418c80525c8800001a34d54c0370080147110ac0482360800a217e728080463cd0440042080013301bb708072080011905b71c800608002870cbe8080123823740002ae23d8001e03cab4001e0800f95000e608072080f7a5005ecc80be080024b11bf8080da08115eb0000f48024080016f0800257025dd5004c08008ad0026c4800808012cd09562c80a805279c00d608008690040e0800e21907400340800053115c748012222078000e0c6d840010080052906f0b480f20aef8800340312f0011408008cb2b23188140094f783000038802a01b83c00040805c330006fc8092043238019011a918003202f4a400222becc000320800de7025acc802e080007109240080c2082248700032c816208073e5002f68818a080078d18c684813408029ab0a265c801808017e1002254801e,
  0x8404210001cc800c483acc005a08001df0952a8800a08003f500444c8012083b9f90000f08342080179b005664818008043b500153c800e07205000241ba4480070080006d0390a8804408001190184608016a38fcc00020800eed3cd3d0803c0805eaf0023d8802a1b944c0112094c8001ee0e8b040088388bcc000208009fd03b83080480812a37000700806405bdb80008080062f121b2880460877d110000b4806686bb300048080022d07464080600800851c6b880806267fea400f40369b4007421a8bc00ea102ba80120082aa3d000118807208254150000ec812a072a20005a02559c0024080556f00159c81404a862402e8082518300023c80ee08008e1d5c078801806fc7800320803dab0073fc800408008dd00246c800c037014003c1fc9440036080587b006660801a08098c900995c80940801c8d0299ac80060800b9301432880f008001a31fb3d880ea,
  0x800a3103b5ec81a408001f31c104c818e1c3ed00354080a6bb0001b88048c51a18001208078770053fc80b8080a45700c7448072081295b000540800c08195a10025f880482c2698000c080050925f680803c365b680044313b80001e081131d0002d480c4100001dd5b6c4803c56556c0006080134f024af8800e02743c00de03bf6000223a18a400740814563000c1c8028087b49d00003c80264f6ad800360896e93000044803c263564019608018b9000d088108084f7fb0000a8808c080049300e0e0810c0802615037a2880c21000dc0324223024000a08e5d89000048802408003fd037560801806687000060810ca900023480c208097a5001a20804208000fb0145048012080015b00f3c8803006a3d8003a100001318929480022766e0003c080076170d348803a029a3c00d4084c20d00008c801c46572c00720809a8b0005708012045c540020082d69d000464806c,
  0x3340f00078080023301f72081b032b100072405b0680026b299e4001e08f5dc700001080100802ccf042e70803008004c14a00d0802a04f49400069941700032083962300053c8058080a65d003ce4803208002ef0057e880480237f8004015e5680024052080000208468b3000074801608013ff04ee1080122374440002080068500f818803a8b82f4001ed0d7d8003c0800eb90117008008178450003a6a8ec401e214a02801da7e237402980995f400862dc1180006080ff1d00073c803408004bd003f84802a94b000010e2af9e400ecb5351c011e081a16d000450806c0b2878004222d85c001a08006110050c0801c0957e5500001880260a24cc0070c138cc001a08003d1346ad8802a02e75c001c08235f700138c8002086d9f3000028804e080025927bd1480880800871002a0c804e062910013e,
  0x808ef70010ac801c08000ef08003df059c7d0194dc63f4009c1c690c001c080066500669c8054081263b0002dc804208000d36991088054081c637000150800c0802b5500c2b8800e8af59c00280cbc34000608177350000c0807e08006cd023dfc803c0800e75539bd4806e08006bb0307f0804e2869c4000c11cf9c0054409144004c08017d505e1648036080018d391bf080540800151080049d00dfc9001834a0b805b408000e9072d1083220803a0302c34c80180800c730061748002080d28b006478800c42c440000a0800e7d04098c80080801ad5002594803a0803dc901b3a8803e03e684001608b50000140801d5d000c38802e080753d01425c801e08001b706ef4080a408083570030c8801e023bfc00340801d6914d9cc801e08004e1191d4880120a18bc0008138ddc00365d2828002208007cd075564802a02b3e00026080063da87d2c804804b17c001e5e256800284154880014,
  0xa027000e4082241d000088806a291534002a0800dc9157020801e0f48e4006c08002f500d35c800e0a11973000010801608011d701481480321ccea00012080079d00692c80700fc0b4007e080004908000df0367e1001e080025f03d194806e48f788006c08174a1001550818c08058c700ab888150080055d08577880d001d688027803b998006405b86000b4081239d00025880de081ec0b0000fc8014d8bdac004635fa18006262efe400760802807003d98804808000297fda788020022478001e04d57c004261ef88000a170154000e08001150f2bb8805a0295ac004626143800429cd1c4004807a63400320800fb5000fa08018082e7001121a088c021e08005e701775081b625c74401ce080074503770880fc0803b9b001030801c08000110800125159259002a98c58c002002b6ac004009753ff00000c804a044e90001e,
  0x21f080190082f1410000a8808c,
]

theorem S0 : RSFrame.seg 52999650000000 52999650998600 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010151044100011050411500115410010141541415455110510504514411114501100414414054510504104451004550554511015114510514415155155551554411455554555555551451551455551555555555555555455455554550555554555555555554555455555555555455455554555555555555554555545455555555555555555555555555555451455551555555554555554555555555555555555554555555555555555515555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999649991808 0x0 D0 8088 = true := by decide +kernel

theorem F : RSFrame.finOK 52999650000000 52999651000000 52999650998600 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010151044100011050411500115410010141541415455110510504514411114501100414414054510504104451004550554511015114510514415155155551554411455554555555551451551455551555555555555555455455554550555554555555555554555455555555555455455554555555555555554555545455555555555555555555555555555451455551555555554555554555555555555555555554555555555555555515555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999650 * 1000000 ≤ n → n < 52999651 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999650000000 52999649991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999650 <= b) (hhi : b < 52999651) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999650 52999651 RSData.cov b hb hlo hhi
