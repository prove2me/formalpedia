-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065293
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:50:57.41948+00:00
-- url     : https://prove2.me/submissions/2f72d8a0-1696-452e-97b8-85e46088771b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065293. Every even n in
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
  0x8151cd000c6c801e0800bcb63cf90801208018d9063f54803208004e100aee8800a08019b5140c4c800652f668004a08004a900b7ec803401ad24008c08009e3003584810c086037300005480ec0800233ad7e44846e080042501a1888016086412d00003c8032080111500c3c880180859e73000058801c08008dda37fd080020b549c00b8080031d039da480060a9c5000440425780042080062f013f7c807e26ac68003608043bd0068fc804008017f501be34813e0c60c001160808777003f8c80dccc567c0020031984000a0803d2d010ab8800e086cbf3000044800a02a2b800240beb90001808066cd0035a0805601b01c00400469440006080044f0212288002aad9a4009c483ddc003c080035b1aefcc802843bdec0018057234002a0805d4101a1608030994d4000145025b8002a0806fcd0098d4802208003f5095e80817c042a4800522b686c1636,
  0x8077b30014b48064062cdc018005db7c0366409cb0005a08040bd01fc7481041fd39c0006080022306b0a8801c0808a4f008b50800e08079c900027480b4080e5850003c48006084147d00004080720d4614004808003fb364f3c8040082b69f00005480b68e8320016208059e3011fb4818a0800c0700cb8880860b04ac0028771e1c001e25d4f0001a080210d000724801e08000f1013e8080520765fc003c11ef2c00d44b6c2c00c6080063d00a910803408314b70002e880a2089a3c9000084800e0863185000068803419230000082f335000f40251b8009e08008f509167c832208000d3102ee880140804dfb0342a0800a0806cb3000c84802471eaac0018047e44003209f9b0012a08000c7145a648054028a4c001e0e34d80006080ac93004a4c8062083dd3b0003f8809c081cc810004d080300800823004c108028068280044008000ad30ac00800a,
  0x80114731f15080c608005ab5e750c81aad36c3001c808000d36d984080160951e9b00002480c60807969001d88801e080181307092c80b616fba00010d48d4000241a548800140800bdd9067f0800a03764400060800e751f6170820a08014b7337914805653e190002e0801d7502955c80083e20040010021d5c001e0801247092cb88054080131900e70081ec0808bdb002f8883200800b8d0045b8803a0800e090092dc802a080016719fc20800803203000061c8dcc002a08107530045b0800407ae98004a9a3e7400182816ec00660804aed010028805ec046a403f20805539018a18801660fc0c004e08003ad023d90804a675c5c000601c490002a4d3c6c00a80760640160a2e004017c27f434000a0800ffd00ea608030029640001a16d944002e080227f005af08018080bed9000a8080bc58a1580006054494000c,
  0x3fd2c000e1234d00010389cd0001e0510cc007801cd04002001c4140172082718d0000c0801e35be24000c08000ef14e2b4805a0384d803c804845800460802c6900054c817a33a2480014441b00001e09fd1c002808017e106363c802a080108707bd20802602905400780f6f2c0028958c740014074b6c006c08025930e381c80f408033c10046a481740806cc7003774804a035ff0002a02ddfc0018022c9c00580800445c2e4c4805052979c001e080143b123ca0804e08006530284ec800a080010d080020b01f771001808005d50ed9c080382963f000c0116a5000ba03af1c001e080193302452080d22c9924000a1e9078003e349414009608004e1a175c081ba0800649002c1c80660800be9005400800e070054000608438770003688004080376102d03080483d464000200873cc700010080a8,
  0x817a590001e48040c31b54000848d49c000c22becc001c080008308001a30233ad0030094eac300000c80389d675400180826d29000e8c802208004a900e2808006080010102aa7481405990e4002407af0c07060805a7f000ba080380800cb5001af0805a080060d02509c802e08001a304aee0800808001151ed09080b208000d35ec7ac80300800e3b01d3ac800e0803c1f0008908010080bd610001b08014025088001e8e1c0c002806666c00fe08019db012220802a56961400a02aec64000608071ef008ac080663780cc0002080033d27cb90805808006850b1b40804206051c019a080ceed000908813c0800713012c9080740806c290004d8800a1c37ac002c73c4d400960809a550003b08090570f5002200b72d000600808003006570815808002d708006f70091c100d8080f6890004708154100041b0058f880560801633004174807c0806da50002dc80560805b8700281880066406cc00a0,
  0x80060d080076d003149000a0806ca9002a54808c118f34007254636801bc01ee500502080a33100057c80920abd8800164c6df4000608018a7009f90802403796800300d87f8000208015110464b480221626c000320314440036080059f0a06f0805208a045f0000e4800608002394a7cc0804e08074dd001e9c805a23d3f0002a06228c00800ecefc009aadecc8006c28a190001e080003d1615d480aa042680002208022f704b5ac800e120760007e080139309a274803a080b435000db08024081a533000228802a0e1564001408005e711588c8022024be80038080564d00101881240741f00686089da0f00002c801c0c15fc00a407a29400040338f401921c54080002678a6c002a080026b14896080060818f4900010480120e5630000a0803079022a04800e081fbe5000e8080a094e9c0002403d93800aa,
  0x1a138001e4c62dc00100800427a97d9c801201aa7800686f37e8000a08001390162e4801434170400460800c25017af0800c08145df000108803c08003d70786c080600801c7315f900803202cfec0058097d22100000c800611f5e0001a0802b690010f48004081ba09000084801a082e48f000190805208006cd0af5cc80420808ee701264880383d1978002408006bb00541080a808009fd1cc04081080819895000710868208022a3000a4481a6075760000abe341c003009867c300000c804a080016708002090137f90010081e63d0004f8804808001997d98f8800e05225c000a100003b0753a8801e2bbf6c0032080099b001e88802408009d904fb5080180801e25039560805e08003370a04dc8092080007108001af48a90100120d7e04002436f35c003409b6f4005009f15b1000014800c0828e110001348096080243d00a148801208021b503b4d4808a09421000460811449000264804807abd401ee,
  0x2b974001206b9580012529e3c006808074a70015ec805a0802e33044360800a1e7adc000608000c14dfd0080540823b250000d880560803ee1050bf483dc767e2c000e0801a87001e68802e02e104000c0801afb0013ec8018080019101ac7c8044048034001208009070021e88012080340f00aa9c8010862a94000608006b975bef88008b7459800049e4ea000d2080033b52e924822201dc880032297a64005a08a1a00018045050036c180000d08000b511261901380483c801360801115110c4c813a1ae0a8002208009ad6116ac8024025a3400867afdb000fa01e06c003e08031ed00424080227a184c001208016af000d388008082f6d700011880040803c5b0534c0801a0800665024cac80280f2ea400665972d000061908cc00020800bc30ae6a0807c080010f00da588032080972b00b47c80a8080222b00f3bc82c2080696b0156f08524,
  0xd84f6800600802c2f006ee880c8080130701a9f881661c007400069652e0001e20c96400245d32f401146d770c0014080148d00295480120876e5f000088800c0801319048c1080a008702710000f082dc082855b0000a881dc0800685014ba080d6080b21f0053dc802404200c00060800337014e20802c0b139800660801517000c44801696ef700042080132d01e54c804808000d308001af0488dd00620801ad50620c88060206f18000408001d305c5b08002cf36a40096080008310ff40802a0a165c015aa0498802847c0d90001c032988001225692c001a193a60009aaac85c001401e2a40016080264b06b4188014878a7000300826b670000b08016338d6c00500800443060cd4811a080032b014ad0813c080004f0358c880f0092b68000208165410011e480b208000c51042b080b60800269007bd48012080015d00c340804203adb40028,
  0x800a93110718802608139970007e4802a0802273015058802803ff1800060801ff3009b1c800c0800fd301b15c801439c254000a76e738004e08f7e4001816752c00240833ca300006c801a0801505000b20801c353b68002a2139e4006e45a378000a01cd1c004208007cd78f960805008010790010408016960354001e315fa8004e080098f775704800806dab400340801c2b00407480140342ec003c03d6e4005e087f61500013880120800b570581ac803c08019c713e5c480260800313023780802808001cf08004a901923100180800119139b00807e082d3590001a4802a060e10007e15c7d4001e03d968016a4144ac00280452f4003c05a384029608036e9001cd080e405b83800ae2c68cc00c6080008b080057704b7010102868d14005e080007108001010a8b41003608045bb0196ec80500a052c004201f6700004ca090800f0,
  0x80044f12ea308048240de0001a02d52c010e19f1b0015608004fd0800529005a8d0492080010122ee80805a2af7c400280813a590000b48102040e78000280454400460802bf90304f8804a1eb744006409293fd000024805a08010a30421c8801208002ef01df648006071628003c080c5d70063f08006080115900c6b4804a46c750001608023ef00f7bc800c606fb4004e08103f90000f08018080a111004f80801a664e640012318c58000cceb3f00028080002f13fec0800c03c88800060800089127eb48006080314308571080120b9694000256c7b8000a051bac004e08206f90002e8803e0800c9d17e52c8046533df000125f11ec00020801aad004658802205cba4001e0800779004d28800e080092b002fb480a69334e000ce351c8c005462935c06720226e8038a0881fc500001c802208039790074a0804249c7c40012,
  0x31fc9c00420b7ab800820804b6d01d51480421671900012080595701c1ac804e04f290005a080015b080047f01abbd0012061128015e080440b00049482be0867e0001cd27cc8000c8007f0001e08d5f400cc09723c00bc08000e3080016702f9ed02580800bcb007c0c80e40819afb00166c805a14b1a8022e0704e400a6832170003608001378c6c6480380880ad100001c80220801d41079bf0800c030228002a08091bb000fe48006055ff8007e0204b4003c3b9244001202ebc0004808e5e5f0000308024080004703d518801e0802e7905c9f4815208311f30000b880d80800d2b00d50881c289b05401da080e90f0001a080040f4d280048100003d50fb08803c08005ab073b3080380800be91203e080ac77b09800500800cb50189b880960804cf3008b9480240fa4cc00040ea03c001208001e70307c88014081667b0024e0810c8e3e18000c,
  0x3ccc3800520231fc00128daef00020027f7000700804b250199508018817200002c080680300b038806a38415c0048080144d001914804e0803eff04351880242b42e00018a6b9f0002aad2974001208030b9038268808c08167930000e0802a0806607000c9480286d2d74003608012710d6a7080aebac59400b008007b500a6b48012074d700042d5fb8c000a0a8d0800200802da10a7c3880040800dab02e2f08134080c1490003b880d24e98bc026a081e96700019081c20873ac00520801ec1000e58831808004e100f198806c42ce40002008028bd000b808006080058f08007610039bd001c080028d24765c806035fba400064bc99000a2080006b0bf124801208b6c8003608627590000e48078088104002c15b7bc00101cd334000e05370800048f2830001e08000670414b4801a080380b001be08006536914006c,
  0x74ce90010e0801d09138a9c80161780f8003608129b5002b8c80500853cc500004c8016081f3a9000c308066d37acc0002081b6dd001ba0803a08b4f4001e07ef3000260806be1000b54805a02ce7000c6082caad000764800a046d10001a08068bd002b6c801008006553810e4800c0800e75007dac8012080eec1000780801808004c103cc908012080050900e6c4810a10002870621c886d80976fd700002880a00843ab1000168808a08034bb02478c8054083f39700009c8006082f4e3000420806e1d188c004208000350625008058c450f0003008000b509cf90812201a39c001223b628003caf3190003c0881afd000038800c0800b150f2a8080167d0ebc000c100004328f65c80721585c8000c8c49c000a408005bf0095688012039374003008008531dc1bc80d20477700016080259f00158480a20807b4f000a2080621ef83c00520456a800b008001f7080033501227903c0,
  0x2a6c740046080010d0168c0801a08016b500a99c804e0800e95020f50800607f124002e080003d0800043182929000c252e10006213ed04001608092f3003000802008027d100a1c0806a085ee2b00003c801808b0e27000054803608002b30800503006751003682013400240807ef70006fc80541cc3bc00c608010c103aae880180bb3380038120098078a0800067093f6c8134080478701f18c80100a2ccc00120800083080010d132dc90044080011501c480806c08000250800035206ff90004080011b0809a080143bd448004208085e100038c802a08008e118c9a080120473a4001e1441c0006a08015d71b117c80140a5ddc0010020184007a023b300012080045500422c805208026f5043d588024080049d0125a08018a7b1d000ba0d83b4008601efb000a80800c2f18ef208034080071fb88a98809e08000c10831448250054b34000822996c0022087d69b00010880e608027af003e9c8486,
  0x8086ef006718800607ac6c00100252fc004e08000bf083880802a0800be1005574804208001df109cf880c208057e5008ef4837e08014752985988234045d4000a60221ac006008007cd00ebbc802c03aeec003408006fb1b687c80180801ea100ed0c80540800aedadab948042080c56f0011e88018080f0cb000798805a0800a7b08c87480541e438c004831b71400420804d8101a65880d208001250100a4801208128e10001b0805a08000350886ec809804cb94000a0d38d8003208021490afb7c803c3664c4000a080586f010338800c080082911055080b0080157d0031908024b839d800280818af7000cd8803001e9a80006080094f913bcc8024088cbc006826417c0034080276d0011948008081c93d00032c800c02d4c400360550a8005406af3000a208030fb033914833608000a30676a0c0343eede8011c091940018608740c500004c80661b5828028e,
  0x8016c31c7154800e206ba8004c080027707c3808030080b1a9000360802a085371100003c804808004cd0800653003ec500b4157be4005c088435300004c80040801e4f00915c80060801231001fc880380800c5b0d5ea881f2216824041e820ff8001e080026558d4e4802401d19c000608025b1006f488014080cfa90004c080300801bc501a3e0824ca5e7b8008a080f52900098c8060080151f06a39481da08006cd034dc08016080167501127480120800d8101479080240d4478001a084834f0001548004803f4c004e08023030f21308050128210003a08001cf007ddc81fe4626c0007ad01734002e08010690feaf0800c08004b18676a880900832107000198801862b9c803980e36f800600800611272378802208255400de78a668000c0800b3f7f8c008020819c40002408006ad4aabc8801e2bb704001e398f0001f8080002f079370805808000c7099ea0801a440f9c0072,
  0x8006f70108a0804613389c00aa059480000447b308006c020760000c04cae800c0080059f02158880260808233000f74800a08000c7021648801208010730013ec803c080006b0349a480120e491800328641dc0016080101f00afc8805c0801acf063260803a080039701c7dc805004cc3400280820bc900092480140463ac001609140d7000018803c13485000140a0b8fb000008835a2800005cfc8fc85700804b130059e48028080471700246c80200806dcd009c34803a08058ff0119d0805c0202480022cb303400240801b230014ac800e080028d585b30800c0d518800220a308c0056081d6f30002a880ae47203c002843733400ccb4f0cc005a0808f150002108002444a1c00ae07a810001c1e181800b40ce37000424854b4003e08012734535308336080ae6b0007fc8006d6cd680016080040f153eac800c2539a40030,
  0x806079007b408082097c0bf00000c80ea0803d9d029718801e0830e6900054c803e0501d001120802ce900f7a4806004449c00c212a328005408016d320c6608058080092f0291308044715808001e1a5484002429b90c007e08bc717000028801e06244402b0084c1b90002ac803c0ff36c03260807b550002d8805408090c1007460802e08085ff00363c80600852ba300003c801801c92c0014080074f030cbc805a08002e301553880180a4248009a02b6440008c3a58c0064080015d038784800c85698c0002080158f03bde0804e0e0cd4002a08b4b0000408001c947f6e8809232d49c005e080023b863a48800220d7e40022080448f0084c080380802fdb00163080dc08013bb04cd8880fc79cc20005c19d4980028085ba800600802ba9000f78809e0982d2f00001c84aa0801ea10008a8825808479e70004a8806c24d9c0001e0807c67002a1c8012,
  0x981988034c2434e00144837588027808052450063b880300800277007408800a13adfc000808000950310c4803a08ed70009008006d9020610828209d3ca500000c8018081e04002a25fa58000c033390000201a80c00227d3028000e0811555001a8480123774680012080011b0156048042080614b0004008024026188001c08015d7011280805a169854002018e3a4014868481c004a08006fb00d41882880801e95002f0880760813d8d0000e4807a0ce4c8001608005a719dcf480660800c0704f68080681ab0f000181fda80009c080254300195881f0475728022408008530be5208024080089f00795880040800989001a10802409d313b000018801a08109670002ec8040542c0400ce0800115080024b0151490004083096d0000908048113fa000980805461000590801608008ef0c6aec8036080172700a188801a08019790017bc802e08005fb0027d88044,
  0x4c0c80066080002f080020b09ad9502fa0800bc3009f488048049de8000658aafc0062080035901958880060803afd0006bc802e0800f25002940806c08000f10c2b9880540800e6b0096c0806266de4c001c3ecafc002cb0ca640042082dd0d00008880540800a751f3cc08030080135d001360801e080664d0012d48054d5bfcc0136080016100edf0803208011d7137d5c802e080860f0004b08030083e42b000090800e080156b0633a482a608000e3080010f0334790544080064d1e090080cc1d0aa8003e6ed13400180ec6fc00040b1654006208447b3000050807c94bf4800cc0805e390047a080241c8168002657e624003404b174002c08122f900112c800a08111bf0002288090a8d548001a032efc00360a91b950000088016021954005a0800a6757d5a8802c1147000046083d77100009c80240b61cc0062080013d2aa4d880a8d52938000408abb0b000030808c,
  0x8002c50c2ef480063061d0027408003290fdf68804202b824002c080062302c824803a08013c32dc37880d42629f00048179a20002e024c0c0018021594018e0808dad00c6b8802869e0e8022201b48c005a06b5b000200801ad502bd908022cd08b400a81cbe04008c0803871001e7c801008024bb018abc81140802239000d2c808c080fdeb00046c803a08065210006f0803808744000840800047271168806c03eba00438119930002e0443c4003026364c005608055ed0147e88004080020b22aa0080320c1591b00000482c408006cd6776548016080136d003678801213a4fc00081e4d3c005208032f3070170802c2cc34800640825a65000150805008daf0018c0318f8011a025f04001c08000610558fcc0660804dcf000300804e080e4400120800257b3ba40805a08092ad0058bc830217fe2800345c3460006c,
  0x800f25006728801c080018501527080260801d41008e348010613e540024abf93c001e0805527004ec080bc0800d2d03e57880600800e5701a2188076049efc00c008920cb00002481344ee7a401e63075e800040800101027ea0803ed43dbc0028168fe40050852ebc0018082982500007c80520800035592860800e08000ef04119480a0080d5c70005c4806008039230003fc81160800c6d0beb08817408005cb1d1910802a137ca4001c08021c7058f5c820c40a5ac007c080341303798c81da5ec9e0008a08043bd000e4c805008035dd00a064802831ef84000c22019400564b696800a25670d4001c0822f3700018c80ae025c8000320800c95006c4c802e08014e3014f4080a234c524003e08009ef010c00801e08006d9015a4c803a08001fd00d11080680800293080035900bf8101de0ccbac0236a61e780156080508300175c80042fc79c00560804091000de8804e,
  0x8016d3000b5c80223540c0001a01efbc002408002bd31144c80460806a930016088020036518001c9ea0c00066080023b0c5c64801a01e1c0009a12abe4003218744802c40806f9d0069a0801608014450011c4806e08006d3002e8880ca4f109402a80652b402440803023002e8c8012022f6800e607045c0102089dd8f000028805412a090001e4eac940042080abc5007c10803c080f1ed001658801c0a45200024c7540800180800eed00118880180800b8940edc880960800a3d00744c801208009893adbf8807808001f300dbd8800e08308ad000524831e080094f00ac608336080016108002f500edf5005808013370017f4803808009070225d4800a08025ab001440800614505c008a08022ed05c0a0800208012df01b374801c327c540024042ad400480800509008304802a0800269080064d009a6900da0805705004204807c08029bf012c84802415050400d20801da50ac620805c,
  0x656b00018080742d017e008174080017b02813880227ce83400cc080134f02949c80146fd2bc0510504224000a600c60002a08006f700882c8018177bdc0042080035b0054d880140800cfb127c3080780800821006a4084ba064794002c06abac00042543640018082b8e3000054801e0af68000380801b83122e308024080562f00212880400800dc9673218806e0804d05000d6c807208046c7018578800608005030c965c801e0801b6b0b1ec080040806f3d002928801208021d700684c80780ba84c0054080164f017514801e18edc000b41df59800120803b0300d0bc806e31746801c210cc0401f20802f0900109082580800a3d01b1c080040800257008bc8807208003a902b26c80ea08001a5027000819808001c90b26b080e0272e9000121db9ac000a08011c50d14d8809c025fe00018080007f080008b023431001e0809de7008d6c801208001332f69d0802a08012bf0364a4805c,
  0x89dae1000034802419282c0018080260b00261480a0080457d000bac8098025b9400b2080091d00286881d608002b3206c248006c515800004080267b000b888014309cd000580827d250005a080a42cf2a8003a08004bd013cbc800808042890066bc8030081b00b0020fc802a6de3e000cc0800509008c98826a0809f370024dc805208098cf00711080f0b32e90002c0802a5500a1c8800c080326f0008c08058048810005a08169990006fc800252c858004008034bb0030188024080002b0aff50806e0800683004c7c808208026590031b0806e044f0c00c6080788300c538828e0d6bec0016080040f0ff600803203346c0268080009d01b60c80bc0801af3049504800a8c1240001e0c4c44001e08004c7689898802408003139c3a808072061e3c007a0800cb3001d3880660b7a9c020a88f948002e172e9c004827abfc00020813aad003988801c0325e00038,
  0x800eed14e7dc807408001af08002cf00a2ad00068dcdd000400655b0003e080443b00292c802a080357b00740080160b8c5c0060080081518827480804837b400540828a4700007c82920fd9f801740e5860004208047bf005f3480c00801d1b0fefc4804a08007370f5cd8802425288000280800b8d00a5f0813e0a95e403900803b210487ec803e080041b0083f880120800923002f44802a04e3a0004c0800257009e888002b78b6c0030764c5c003c0fbf74002808003f1009f3c8038022d140010080a43b0001a48014080263f00850c803c080546b000eec80040801f7507fd34800e0845c350002d880060232fc004e0aa060006c036038003408031c303e2208336a31ea40038291044000c0800595008404806c10b224001208090df00103080ac0deaf80008366f3800100800eb702b3088050082b6610001e8807208003b3269f8c8022047760006e,
  0x811bdf0005908006081c4410001f4801e1f0838007808001a30099e880ac0800043080078d047ee10048080034730dfb08018bdfea0001812cdb00032080061f006574801003e07c00a208011ef00868882820809b17001d6481280532c404ba946e60006029c0a00030087180002008010850127c08036080042700a4a480102dedb400260800815d11508807e0c1634001808006fb00700c81060459f00018064800000e08041110008ec8030080429100044c80160801a05002a4880060806f1f000864802a100000d4808288062080016f01f5ac806008dec5500002c80121ede7000340800565006918809608021f5059d0c80c20803023020c08809a082035d0015b481c408038a703fc5c80180d0ef4003c6c5a7c03d808001bb08005cf014abd01ba0801bd9015870805a180001d29426480143b45a4001834bd340004ae6fe400bc0949def000014800a080e7fb0002d0803c0802947004308802a,
  0x8176cb002184806808001678de36c80300801b7f0a1e84803c080166d000de480340800709002ff4803c0800acf002ba4803808016ed007594800c9c2e340084a07b0400180804445000f348006d08550004215ebcc005201c4280074055cc00052081724900288c8002080a080048080121d2a0f3884e636627400dc0804ce701ff14801e0803571001e18801e052ca4003c89c4540018087737d000054801410dad40042b397b8002a08023dd0565cc801e080017f080042700eb7900540806857000d008046080043f0ba0b48024765da403b6080014b3c244080be0800065058fd480a4a6fe3400dc080481300a59c8012d9a8e0004808006a1036030806008003fb024810803608127d30002c480060801b5902041880140800049080085d038ef10066080ae8b0051ec806606f9080396080011908002810ae76d0016080384703e640802401b46800620b73940010080bc5d004824801808039bb02a9fc801a,
  0x27b60003c0888bd90000388030080141b05f608817e10e0fc0032c149d80054080064900c6408046081f5470000e480fc08031990066e4800c0800e8f1c7afc8002080016f2059a080540c9fe8001608006110076d48054080007f0800185090abd00320806b2d000ec08012ca0c1c0082086337d0000a8801a0588ac00160816e9b000e8880e408017a501a1f080180803bb905f1c080f20831e2b0002b484380800d1300221c81442602c4001e08001c92cf2d8800408c76000120d9a1c001e080178d016bc0804e08098810061d48036b6db580048bddd88001a0420a401c00800f0b008f9480f60800f070edb88803208009f700256480a60800bcb0261d8804e729fcc00241e09cc001a02f440004607ec0c007208002390ffcf0803802332000280801f67001950802601be240196058248008a08502cd00015c8066080260b001ea8812008338e9000288815e12e8cc010c,
  0x98c54005a080259700dca8804e7b38e4001204139800ae08001850bb8c4805e175590002c08f69d1000038808e042bc401b208004070e6878804204daec010c09c4a400de080015d012000803203f79c0130080035f08004a300bbed021ebbd5000078080015b00ccb08018080036d03fda0802405b798001c08021590016e08042080006d068dcc805a080d59100031880720b6de4006e08002233f6638805a08010e7007f2480fa0800cc74692c0807208592c0044042964007801adc40034080002f0e39c4802a0801e2500bf2881e0040bd8009e0801a7d001ef4808408bf57900007480a0080013dc1254c803208001c9080067f00b501013002a0600174080094915ff18839008000590b2ed88038d85b8800040c25e0002409c7c8003c08006a300222080360cd944002008c8b40058080c3950013bc80b00800cf7079b34801889aaf400120801bd1104b908018,
  0x8079b7004c08801e18a9ec0006083c2590004b0801808002cf7b6fc080560ebb2c00fa300a2000f0a053c000e0081e76100098080101555e00014080177b000b18801222d654002208c89030000908098080150b110e6081c08656e001a0026c6000f071f300036608005b300ca248024080e1ef0001ac8012080045544eb088016057f9c004208000c10628688020db68c8006408004c10cd7108060080043f0800713006e7101100659f000040fdb48008a0a079c700000c802a1b384000c696a254004e02ef68001802b3f800780462180014166010006a08008ad2434d480360802653030f308060d696b0001e22e624008c08013ed03541c803a0800e87074d4880380816ed900014880dc01f56001aa0801a87046f1480e693c4c0007008013c30033608020080874700f16080a6080005908001331ae8fd0138080047f0049bc80a208099e500e7608032,
  0x8003cb007a50800a080e3390001d48398023b4c00640569ac00620800ac10238c0801801f5b00064cdc0380006080003b080029316202500300b08bc004208c8f71000018803008011a501690880bc59768001de15191400f20806859000fa0813608002cf004f74818646c2d80008455ac8003644e85c000a6a8108001a5f2c34001e0ff7480010080249b0dbb8880140806f61000260806a0806d4f00468c801e0806db70075308002341c2c002a1a88c80184081e757000150804808000b5554160804a089384d000094805a0f55a800c40354f0003215a7440004080166d00305480c81c6fac0130080044f87e2ec807e0802a5f02f8f88114258d5000c80811e2b000bc08082080058f21e154839e21ac000012034dec002a088525b0000288028080b13100043880500808e73000e38800c023980001e0803bff00970c80a63475680060,
  0x80095f9c9d2c80320800dab003c40802202840400060801d890077d080a4891398005202888400b40800ceb017ebc80440806c770017148052080574700843080320801e2f03c3d4817e081ebed001710824212e0bc00ae85e2500022080a42300036c8002076318000408002810058e080180464d0016408250b50005388054116140006a0365dc00ea080016f09d03880201a9cf8001c080006508000711bb761002c8e323800343202e0001e0800287006b4c809608006b901c698802c080e2cd0045a0811e080385702889c8152086b8e500004080ca082d1750000e4800e08017c9098650804014f4900024194748004808116db000ca880121563cc00860800db7684c688184080edbb004380824608001370a505480080804bbf00035c8012080007f0596c0805e031554000632abe8007a5e801c0138d7ba0c01980384dc00126a5ac00010080141b097f208008,
  0x80120d00e26880620801fff00bfbc811e056e080014129dc0041804b5d000d20800eb12c00ac809283838800040aaac00008080038b12ed50802208001e7080027700d315003208326d70001888004081cb3b000900803808010250048b0804604df7c02240ca64c011e0800119080035f03cd81019a024c14004808005650056a480360800209080062f009411006413d748002c08085b70038f080061ff18c0010080a6bb00396c8018084bab1000084800662fe0800de13bc24003e56a5f000ae0850c9b00004c81624db270002403edb805ce037dc40060ad56ec003c0800dc7006dec800e080391d00e5e88010080061f0ad958800c0815fa7002a00805a5393340012080571f0083b880140767000046080004946b2ac806c08002ef037f2c8002080103d0019288058080031d08005d5004c99017c362f3000780800b4701d50080060825a290000748006085d86b0002a8801e0b65940004,
  0x24e760006c08000ad018ee8801e17280c0012071da8005408021f102e800803c1f4a4800e461224003c808022e501ad7080fa080155f06957c800608069bb0034b0804a44f20c002a08026cb004178801c0800427114c30802090605000340800b1b00bb3880386d343800360800e2f0023d4800c0802a5f000694803cb310c400220800529006138803206d3c4006a6487800030021120000c091afaf0000188060255198013808046cf01ae08827e080008902fbfc8054080098f001e4c80220800fef0032108054080016700d3988014072020017a03af8400227c7da80078116b0800383ff2c8006608035bd000854803c066c34024c08003130ef2548054080d9a500022480042597f4003e180880005e08000c50a2d748012080082701026080480c843000562f4a04000a080002b0f53708012027084004a080175d00e7288058,
  0x9875240094080094f268e9c812e08001610a18d880400800a210047888090bb3c6800320866af700005c80e809c23400e4080006d30e3f4804a0ea608024c0800f5b10171080d6043ac400060860ed50000788066080078d0058ec8038080e54b00016c80340800071080008369210d00d40800a7b1021f4818c080a98500c5cc800a01e480000602d5c4002408043330026ac800ea33cf0005a080214f000a54843c08017bf16c31480546699fc003008005ab006edc801808011052dcbf4806028dc64004a080159712bac8801c0800283080033d01872100bc08000d30114688012a4eff4018a0216f0003e0800871021ab4809c0e446c02a0080009702b81c8006d73f30001e7d8dec00640800cb3064a4c807e1bfff000080800fad07e9e0802a33adbc000402ed1c002a0296d000900805fa10017d0807e089d78700003c809806934c00a8022b640372080093502e1b08028,
  0x422910009c5b30080002083ed1f000104802212ebb0001e043494000e08006fd384ef8803408000a730cc30801e21087c00c80800cb520379480d009f14400d408008bf05378c80360801279065410800608008db0024f4801608000710800161560869006e6a592c00a808001f36992a4828c81891c01dc0ff0c4000a043038000c1095f0009015b8b0000608039fb000474802608003e517619880229e919c001a08037c90180808040080166d14ca0080d4205df80370519fd80032082b77700023c801e08715f3000188807e080019909f844801e08006df011620803c04b6b8023808025f70817c880360800a97221bec803e09cbf000f01887d0015c0345b80024024410005408001bb098108810c0809b590013b080360b0a6c000603bf880008080074f001f888082080a0b500033c805c080089f01ad7480040821c3100039c803002e1040044,
  0x801f91030138804e08035dd00dcd48056083af3700013080184eaae000460891b400667c12f8002a019e3c00801b083c001c042594007a080023308c34880b40800101080013d03656101d4956c18015aa4163c0012080beb7000ea0800202080c00220820cd70008288048080b8550009d8803008006ad97a4d8848e0800239012af4807e0bf77001de021f3c009c754efc0030b3913c0032095878000a180d74003067a37c0044089b9ef00001c801e08089fb003320807e0805f1100050c805801f14c00240806b110152f480542fa4bc003c071fdc00080196f400160852b9700003081107ff2d0002e080037700f99c806e080cb630001188030082993b000b3880d8080380b003a28821608000530578548150081171d00040c80dc11631c005608007093706b880d0a20a980068080328d00708882aa9a451400060801445060d38800c,
  0x8056e7000eec80be080008b08000c108acf1041cb7f088021c0c6d0000460860c3d0000848008026cb4007683bb78001aa8cf94000a084e8110001508014936c58003c08008dd0030d0801008006fb0e5650804808002693a8a208042080177705676c804803a6ec00feb804b0000408001c10100c8805608028970142348040090e44b000054802008001d30083a4802a08003b90207e880480dca480046591e7c006008075fb000294800e08043a9000950823e080dc31000504827008023dd0036b4802a190620026c077af8027408002e300bfa080381fb4f000543abed8001c080045d08d81080122387340014081fa5f000c4c804809ab14002a081485b0031a0803a0df3a4002608000a765a460805e08000978da9a480080824e71000dac803a080023300a1a080b01aaec00150085de000540800f4f25eff8813e0217fc012a01c09800da0866cb900010c808e,
  0x6f08c001808007c94f2d9480040801bef009fe4803c04e5940024080ce47000114801e0800ef905a6c08036cc912c007a08000c7091f60802e08002bd1b948c80a2081ff19001140802006b600003c08046790325b8804008387b50001f8804801df88003610959c003608001750e6b20804a080463900043480a20559a800d26d295c006408028130574bc809c0800c5b00189c802a081825d0018f0800c080359b000a688030081708002632f6cc00ca080038b12e0288116080863f0009748036080061f01e7a0801c697b18009c395b5001800801979016890826c02d8a8003c3127a00010080469d025500802a019e2400f216b8a8016e586d9c01000800f4d0215f4809e0800ad9003010806a057384001e080010d0496e0803808168e3000fd0807e080189b01299480040817daf00123c80140803e3300083c802e08024f5027df8802c0800dbd001670805e080044f22f10480d4,
  0x7d0fac004408001a302465c80840ab46c01ae072fa801da08002410e1f84800608000298ca4688116088964700001c80340801ead004a64803c9ca71c000e0800859021da0801e18652c00240802e070155fc800408001eb049c44801e0fabd800c0080035522fe48850a0800eb103186c8014080015b08004490177dd004e0efa40000c0349b800040801b6b001920804e06a0d4004808011c33b8f7480082013940034072294001a01b23800040824f550000c0800603c8340050049444000cacd3b4001e17fb4000603deb00000a4aed34002004a6b4001808177d3001bac80600802b13000b54803608180110000d0802433b558004608002a500af1480369e7c9000260802f81001e74808a1d7a90000471a82800440813f550005e0821a058d7c004408032290090048108b3698404fe21aef800400709080032,
  0x806ffd006ab88004024ff0007e080033b90d134801808681f70001d4801403b7940018c16f94000632eea000880800115015bd080fc08002bd186978808c38230000609a5d40000609eb6c001e0966c8018614d66400fa0802441000678844c2d63e000cc0800449268868807203181400a608016970262088002078e2400464397e800300352f80048080006d1898b8801e080325d068394800e043840003c0242d8002e059b14004e080006727fb1080021caaac00780c96bc00e4086dab30000a4800a0800469253380800e0806e4501e194803008007cf00265c804608003770107e8804e0ed4bc00b602855000a80812eef0000e080c0080067f003ca08406082e2530003fc8032283b100070080116f06a1708006080147102b3ec805a0801eef0007b0804808000f1182400800e086974002408001cd127dd4800a0214f800ea,
  0x21aa40042083f28001a0229940036080aac900038881ae03909c00c2080305b004798808e0801c090155ac80380801c990101e4801208001cf0bf938802a555974045607c5880076080222500258c800610ab500030080058f0df7d08002889fac001208037a3006aa88076a7376c00c00c333c04520803ffd0004e88060080045504c6d88018023be80028a142e800480805c2f0061f8802608003d7089b1c802e0803afd0013e0801808005810044d08002080017508389c8016080107b034980801408027b306e798806c0800f7f1f3d80853e08001750bdc6c80d22b7b20003e6c6944004c0420cc0026087169b00010080aed5b35c001014fe5c003c86f76c020008002bd11bf8480d60802573000720801a080135d00166c8022048d68003c0fd710005408015972e3db88002082fa4100006480220802f450097808096031a6400bc0801b410062248012,
  0x80075707e8fc800a1dd498006c081b70001a08023dd0234d4801808001b7080033501021500dc05633403b6085e22500003880e20d5a440054080015b08002510a482d008a080052f6b65988030080e2bb000fa8805003ad78000a034bb4012e0800241006c9880463c3624001208006073a6ea8815607be94016a15e818000608003fd08005b3004475003c08009eb0de974803c091109b00001c805abd9f6800420f3d1c001e040e38005a05edec000a0801b3101fb90805a144fb4002408003a918edcc823c0802da10069ac80460897f000980801c131828c08088081c1bd00087083742b629800184e1888005e08167350015e48020111ac40058080654b019b248026080187d0033e080d608005ab03855c807208056ff00147080200801bd9144650800a0800c11001464806208014450057c88004080004f080008b059bb102a61f4ba40014082d4af0001cc801e06eb40004e20329c0004,
  0x82aa070002c080064fa7f4000a27f060000e0800c2501126c800a081762d001a70808c08000ad0800617017249006c080018500ce00807659a89401c4080037306a3ac8196bcfee001ec080083306dd58802a0800337010df4804e080629500eda880840803aa904c7d08008101a80003a080012500ed3c8090968e1400025bfcb800300802ec1010fa8802a4bfca4002803bc94003203ff8000607770400028187b30023a034b84009e9061c00048bdc3b000340ab828001a0802f51000fd4804208433bd0004f0800637c8dc0072024260005e3b47d402cc085518900025c807817aa7c00060800287175bb0838408034630011f880120b19dc000a13a490002005d890000408001cd01c4b8803c0800281ca7fd080065e2c0c00500801e6d167f9c801603a428009c0800133080039703a2c100020a6144017a0c65d80006,
  0x800a972e1a2480a405a04c0046092868002408004eb02988081ce04662c007a91da5001b606b74c001c080214f0152c4807209c4f15000018803e08314b30001e480e20802cdb006d38809008000611054688162080e08f001e8481fe0801741005088800c08182930002d08050080b867000230800a09450c00aa302de800221c81a40044080069d017edc80580803b5f000bf4803e0813163000250801207f4a40018061cb4001274ff38006608879af0000ec8012080683b015e9880a808004490b303883640805917005df0801808006fbcceb80808409d5127000018800e0f1f8400360832f590001d0804813b9e0004e4fa0d4001608010c93d8408803c0800c8900b8e080ce08009a3016bac801824adfc0010533d9c0098472a3c004208064db009f8081a413ffa8016218157400120802e9700785080280804513001e008036080102b004e3c801e08024af005d18808c,
  0x335144001e0ae920000c0896c070000f8801c0804357002a30802c08031730018288036080420500142480640809d010022bc807208052e50031e0804239ff0c000e08009c7002ec080580dd1300062af874c05a6447f80019e0804f810161e480700804969003264805a1dcc70005a033414002ca0a5e400780c109c004602a708007808000a3035da8802c08039830006a080180800107080022d01759100280800655013b60802608003b98c245480280800b89003ad4807a609710002a05e57c001e08170870019c0800a0800301016824800608096d30001e080480805cbd00813080e4080003b0c820880c608010fd003f6c80b6312a900040163110068c0800773546898803c1e104000a80217300022080040f1c19c48078c35fac0026063010000c080470f00afa880520801e7100b06480600807c490052bc800eafbd48001802a098004208245b90007b48004,
  0x800647003dd0804e9b6c8400940830a2b00027c803c08022e5004464814008001df080047f02347d00ae56b7f80660994b880010094098002a27669c00e494c6a400441334fc00060814be1001ad8801c78d05000083b6e600076080139324645c8032055bd00016080892d00030c800c41b05c00121157880018a93068009e07fc5400c60b9ff0012a0a7ca6900000c803e08002f5022f6080220623c4006c08001d309fe648014080236300070c8034039aa4004208011d100159080480800059080030505aba1001e0800e9b2a299480b0084cb650003448160a7108404fa0800481080056500afd100ee080289f067c2c800c260c94001e080732100bbe0806808271fd00011080220800aab016f5c80207d4274003c023714004608001c90909a8809c080021d0177f080360800251ae6e6480b00801241004394801e1a3858007c0800b8d01407080080800acf2129008012,
  0x80cabb000368829a661c040024080063dc57244804e040a9003a8080091d00346080909cf080022808394030000b0800602b00c00040d509c007e14a1e000480a2630001e0800c250090cc8084b8656c00120413280062080067f002abc8016082b963000198809210919c005e080035b0d0a288012080006b08001a50c588d00180e0dcc00ae64b3a80032080136d00a814800c401f140012076ee8000c080002f124d50803c0802e190202d8837008000490800095b41f6902d00800761488e3882304bdef8005e28ee7c0018266b74005608004fd00310080181f2850005a08a10e90000bc80180801d230188d480be036bd00008080002b0800061151b21007c56f328004a08010210018048034080020b11952c8156027540000c0802e3f000828802c1f259000160807087007b8480449c262c004808079b1002c9c8016411ba0004408006d30897388084,
  0x2d748003c6db3100012d1ecdc001c3373ec0014080e90b00011c8018cd5c64002a4702a80082acd10c006c0803079031314801a41aea8010608001c1080068300fdd5008cb9dee4002211fb50003c0806265019ff880ba0a7f1c002a03b9d0002411dd08002a0800b6f01ba44805c08008a50030f4806a078be80024536d000012080503500096c80d20d82b8005a0ef64c0042c8e800003608043af002e5c80420cef70004a08024d7001f3480a8d194bc03880806dc300c444810e080164f150c00803208018f5000db4800408026ef01803c803e08009070041c880040805da30007b080180840c21000060800628d43c00240811aa100021c808a25e738001a07157c0042083bacd000140802a01e5e4011e17f3d000de1883dc000c0804c79001e84801aba8b580022081fc1f000714801e08049730005588050,
  0x8033f100073080160800061510e7c809c080033d08003710062c50038094c0c300001c8036080e5cf0002f085a40803c1f001998808a02bc1400302d10ec0050048cf4004803ec74000a4211700002082f339000214805a0802dc5000788802e080044500f8c480740800c071aa05c801208011f5006bf0801c032b68001408009a9446ab08070b40f90009e4c500402d00800577524234806cb0db9c006408a1a7f0000cc8032047dd0001e080285d02332c8010633c5400da10930001c008009e300438080080800c6d07b2908136a32c2400842a5f1c00c608000c10b65b080fe0aea3c00ac08139270020ac801408018430010ac801008001070260ac80260804fcf00fd28800a080062309f8f48090c36ef400848923d400380814c9b0000dc809608000a303f2508028080007f7f7a60806203903402be08000efcd4f60c2b233d72c011808027770de1d480c6041700002c,
  0x60a1e000064471f4000c0805815000a6c80760802c7708421080360dff74004a0800a3d0025f0800a3ed84c000e0861e350000e0800a08056d500ea3c805ac1e1c8004808086cf00487880080df538002aad6e940006080011915fc9880d0a57f6800e00837f81000158800a04929c003c2229fc0008506dec00821315c8046471f7d0005e2b842c00682a447400460800a4959f29880e40802db5000a50806608009592fdc848050080add10005a480121e3b60005408106c90025d88042b12074008e2a1e1800aa8d5ad4003c08023f90981bc800a14869800500822a2f000c88801e08cbac003c03f5e400101c0b6c00920804c57018c20801808080e1001e708016080a02100ac4480980804be500034c80280d995c002002a2140010022bb400022a3860001699eff4007201ad300020,
  0x5cad8008c109cc0000409c786d000018803e080402b0082fc806a080002f1f46b8816208009e302042480360801357004ea880143fe330002208005e7005ff48006220bc0006606defc005cc8aea4000a01ac58004e0801c8d0088a48002080147513af48802e3df6ec000e01b130001c0801ef7024018819232691c03aa47162003f040000027927c4c060080112d02a640808a080023b006424803c2ff2dc0042080071308155080160800101080055d01cc8d001801f0bc003808454a500049c804e0800bdd005588807008000fb016c3880487e9ee8000c22b8400018080f277001a70808401d3580018030df8001e10260c001808002e70c1f44805605854000122b09cc00a80803c6b001874816008004430264cc800c08032cb0013d480448ac4e4002a08001e7014158803a0802d8900206480ba0803aa50084f0860e0804cf101036480963c27280024,
  0x24ab44001208005cb01355080a00800a310067508020770c900096080326301f52c803015022c000c021494002208004192c58488018082d34f000318800203a69c001e08001bb00d3b880542c7c50013c08008bf069078801e0805c330002948032081ac15000488803055dd0800100800a8b1e0fd8802607cc3c0106db6f600210080dfb700264084225ddff401b6080040f01133080b41e31e80010123be8000e0800469003934802806d41c001a0800dc701b068804008002a108002a50123a90036080531d000e7c805c0364f4000a0811827002a9080060bb404004a080038f00a03080120800fad0048ec801c94767c005401d214001422bae4004c047cac00962000007bee0608018613770001401b308010c092fa9f0000308098080277300458084ec103708003a08021c700234c803e091ad80046082a9400d8081e3530005dc8012,
  0x2e1bc0052d78aa000d205b17c005c83adf400540801d87004154803607e7f000a6081fac900095480de08002dd04db988080080006d0800119114c3900100802fdd000fa880d804bf780054062df00032bc28140064031f8c0302445a8003064bbf74006a08001671e1620800e0801c810bed44806a081fd410001b0801e063714001a0800095080090501f7c10064088c98003c0800035080019105460100500818235001ea0802a080cee30025f480300d915c003608213e3000ec0800a08016af02b404805a0800683002448801a0628f4010802ebd4008a03aae000de5d85e4002e080160f006d38800c9fa890003c0812cf700121880c6084cd9b0003fc802a0803eb900ec88808c0257800172080033d01869c80e402ff1c01da08003b30710a080720268d402ca059ef80066080100300110480080823419000284802a080122b268b9880280800fa3001f38801a,
  0x8015910232b8800a2dd02c00e6087c6b70000e8811208007eb008d6c801e0bec980056080006d9e248c80a808068590027bc80280da49c02be0800d690f6fc080e69d960c004e56bd38002401baf000fc02fc38019c02aea0000605f004004a0e7c40000a0804b43000c0c8006046ce000740caa3800ea080010f0152e480702b9d640002024a00004203d3ac000a08049b50265f8802a0801565000f3c804e08000d308000ef05e879003856ac68004604643400680803167064b1c802202446800d4080bd5f00044080b80808b0d00423080c80800e6b231640803c08021590062a880340c1f20024e0800d1f0935bc8426141aa800e4109a500046032c1c0026080b705007b38806450b230001e0800bb90130d48002361370008e0218ac001408000b508002ab03574d001624cf60002c0801c73000928809a0410f40008,
  0x44868c00120800de7021cd88014031cf00076081605b000ce4801e086cb8005408003010328e0806208011a736f6d48088041274014c0808b930006f4801ed05ea8000408004c1153bd0800808007bb005920807608007c90aa0dc80320333b000be71262c00dea409b8041c523ca0021a08007791920fc80241da66c00020800101080038f011121000a37763400542fdcb4002608005cb216a78801208016130938b480180801fe700380c810208104390006808024a33778002408007eb007b50806a153b6401a6537f70010c032118003608000e301b7a4800885577c001008698150000248002080006b0407688004080151f042f30827e08002b310db1c811808018c7005f1c803208182ed001e8080ee082737d00030c835a08048cd00075080060f5f4c002c3a8bec004250e8c800180800b0305c7e8803c0800a6788712080b808030fb06a4d0802414dac800b0,
  0x83f4610000d48004080745d00024c808408004a900378c8008080c029000134806004a35c0012285da8001c0803413000780800e45fd2400be0813af50021a8804e080518f00045c801e08044ad00a770801208001eb080030100dfd50012bcadf800180680b8001219035c000c0966b6b00000c804e080023b00a8c0800808006d306985080281ec96000480803f37025530801e08002cf0086c48048080683f00fccc80da1b6430009a08237d1000144800e08003fd003e0080c40f17b8004e08036d102028c822e080a3550016808002083d1f90002b4800a1438c8002a8fb5e4002603323802dc0809f430030b0819841236001c8142970006601a5cc005208053ff0007e08006083680900009c8054080f95f004c5c802aac9bd80074054650004e08016f70052dc8010080094902c7fc8036086988002431cc800140080188f06bf00800a08082330001bc804e6ba930002a,
  0x85698f0000e4802c10252c00900826e5700065c802a080026574fbf0806008d7e7500005081386ebb40000c08008e1002d0880ee855b34001a0312280028080023b006318800e345bcc00100806d0d003504802a080395b0008e8807a052e74061608d5b8003602192400180800a8504c47c80240818215001fec8072080e1290002708078080004704b4e0804a0beba05000004807009bdef500000c807208005cb0030d8800c0806fe900a2308008090bba100002080160800ab500486c800808070c70022ac801808003130800709008d95008e0800779005298801e08018ad0017f4803001a8d400de080017f014b8080860aaa740022ba7050005a0800fa107f884800814378c0036716f00001c08002a501543880200ac448005a0b789bf0000048082105c9000240cd848002004f4f8004605da8c00200802fa50070b4824c08033410005748042080078b002060833616862c039c,
  0x5f8dc003c08017c9004ab4803602aa40002851f2d0000629613c00541a73e4004e080a7c90001e080660830df700005480300800191986a8481020814bb7001fb08144080164f001848806e08082d5006ee48244d400c401c20802905009780816808053f30004508080b1017000840aa22ff00000880420464bc002a08005ab0992f0803008007571b5f50802a13e23c00300800e17037a2c80280806b5f01ee948002616fe800d0095478005c11e310002a083534d000044814208127f70012d880ba08121e10001a4801e08045110052f8809808019790419c8807608045d900b4b481ee0a1eb2d000010830a08002ab020a8481c812600c003e789b500076080026508004cf01a57500480800cfb32c10c8014098f19f0000148018080360702d2a4800a769ae8006c0811a7300117080de081215d000234804401b82c000a080062b033138801408002c50aae70804e0800c5b13c8c4800c0813a690000bc8160,
  0x801edd02dae080602f7960001e02780400684d3bb4000c02db8c000a08001cd0089b88014080148d01b880801c080625100e95880ce08cefc500001c801e0801e3d0d6d508066080232900bf2c8016080195b0f3198801a2c947c012680133803ac0d9b60006c0806781016b488032336ecc04da08020ab0ae890806008001510f33708010176f700012080166f00bebc80082422b400640801445003cb480145972d4004608008ad705c6080500805a7f020080800a09decc0008080128f0014a4804c080037302ea4c800e0f62d80028084622f0000d8803c8737e0000e0801d630898848006080118312132880280800dd500235880480800c2f001ba880de0203ac002a392e0800da08228c028614a76802b20800fbb5f540481a61793c8029208a63c001482fb44000608016e100c100800a0800edb004c7480427300c800320803983003ebc8030,
  0x11329c04e0080065300535c80fa080121f203af0800c0903a1d000018802008ac98000a4da474002c06d8040028080017501155c801a439d7800040801609000c60801402b70800346191d000440800fb3007a68805a0818b9f00022c802280bcb00026080013708b40c802208008c3002dc08014607b28004008003d7094c0880cc080217d005d00824c08013690156a882661848340358074f04007810f98c009808074b10005d48024d9336c005208387c70001e0802601a2f4002a4ce8c00046080229d003d2c80200ba59c0016454d88004e05022c00320297f800300819ecb000de8801c1f6830002c06fcb80096024154009c08363f10000448010022d7c000e1e4e68000a138a2c002a0803a03015270828808004bd55be4081aa0822895000264804a051b480006080296f000fd4809008001df08001fd00954501c6,
  0x423cd400f0081077d0005bc80a00809f530002dc801e0890451000030807e08ccaf700008480122f52f000481ad120002c034ad8004823dd1800b8150fd800260802861014644800a0800265242d78801408a73e7000080802a07460c008202f26800060c1b9c00326b93d8001209a7bc009a08000ef027720810203f87c009e080025f100a208130080078b0536408336080020902b1f4802c080044f0046c4802a0748d8002a09d34c025608032cf04120881020800d8100c5f4806061c11c00ba080238f001950800e08000f10afa0c80ae080067f168c688046a49db4003c0800419009dd48002080011b52e770801808001c900ac40804608004e10df7ac8008080016f01dffc801c080026528e7a4804a0a5ea800f001b098016e048904015c04858c006408003e501491c80200809a9100026c802283a13800080801229003898805a080fa99000d548078,
  0x801733001de08006026a34001e0800083080008b0b9bb9000a517b24002a08000e90a8a5082f40800b2d001a2880060802735000ef4804a93aa98002a080061f27ba64800a0802da90025808008080172300ecf08006082b3c30000a48018080027700df6c804850a85c005a67ca50002222b6b40008082fdf100068c800c0807dd50009ac8028073bfc000e08b15f9000068800c0811000004d51e1800261f3a54009c4492e400540801c4f0a61748010080023922fd0480a412242c02aa0f5c1000267f9fe40016080006d3f5c888242080d82500078483780805c05017aac808e146ad800300800d79049ea880540800a6f255c00802c01de58006a080128f0016a480420979500012080120d03836480180802d65001dac803e1422800018081609f000430811208023c5012d5c802aaea398001a100003d19f67c80e81e0fcc00206f0f8c00784fa74c039c,
  0x75754003c0406f40012a6638800300800a930a340880640802e33092d60800c0807b17002a18806008185ef000378800e04a4f4001008001f702f55c80f2080038f00962880540800c5f01f6c080b808006bb00b5508014a3526800be0269f400480800bb70141cc84a002cd640006080149906df1082dc080161b03c178804606a8840014080018555f414807e01fb980042080cdf10015bc802216992000240800bf504a2f88014080033d00b330801808008530aad80802aa56e8c001c080020b01a06480060800b57009be880360800f59016cd4803e08000f1019f0080644469e8003c080004308003050792c1000e0a20ec00040800d21003ccc80200802d07001cac803c0802ba5001e1480461db2a8001816ac2800380d95580048620b18003c234070002e08008dd0ce40c80425c3850038a2f1e1c03543c906c0008152b9c00525055600020,
  0x771f9c0068663e0c023e080269b01a76081be445924014e380cb800b408000430e62e080481dd390001e0805dfd0200c4801a3246a00064080452b000e8880140488500048080671f00f620802a080179b089354800608000170e0740805a0800119367b44804608000df0519008014254018003608017d502c5848036d07e00007e08007eb1e384480b80800dcd4c43c483e008009430126ec80be080249b057198800e08001f700f79c801c08002cf0065948014080244d01649c802809b9eb100000c80563b23a0000c08673cd00002880be24d52400c60803e810036c0806608179ed00030c803e0804ccd00702880281dbd2800020b6104003c6c8a1c00d81ff3c4022679f5900008084c9270003a080040804a4500c0488066080bb2d0003b4854e0c83f00064082085d001668811408000611734c0800201a4dc00460807105000a50802c67877800180800c77003e788042,
  0x1bee680498a6d088006c0807fcf0040808074b8ff18006c08019ed10364080064c0a84001e118ce8000c8b9160004808024dd0af310802e0800edb112adc80020860f250000508016081e88700024c80560b17a800480801c0907cad8800a08001afa797fc80a8084e6a90000548090129d44000c07811400740373ac000ca31f14011a028da80546159a34026a0894bd10000388006080075100c6ec8022080035f03a7e8804e081f3eb00012c801414245400160800d1f7054f8810208006bb00dfd4800cab3a5c0006080083f2019f080600ba21000b49113b80030080636d0002b88014080428501d5c08034082ff8003c08005770bfa60803008024c5002e8080420804bbb019eb480206bcca4001e95768000840a9499b00000880480af02eb000008801018c018018608a628b00003c8252081d197000eb8800e28342c000a080279b00a218807e,
  0x8018c10234ec805237dfd000480800029080028308dc010038080035b06f6d08084085d6590000b8802813b85800260c46e400220800f5900721880060800eef0138e4804a1158e800720ca20d3000004805a1a8e10007808002410800761006f8100340801529040998806c6decc0000e080023b0cff7480f608024af0121b8801608003554bed6c80020801ca5042b48802e080071fda7f848002080ac93000de8803c3220d000ac0b5a8803080804cfd002ae882f4080c5a70001a082100800d3f01e940801008032f307866080a20800089080011903000d000c0800e57002f348020092f1cd00001c801c08003c700de24805a691a880050080341b000728804228717c002401cb14005808f0dc000608041590015f080600800cb548de90805420ffe80014080023b027320800c0920a7b000028801e0800dc9015d248028373a3400140805aef00157c810e050de8000408000fb172950808a08001e7153f0c803c08968c300002483ae,
  0x82060b000a54800a080a10f000498803606a53c0066080856f00021082e471c498003c2879f000fa04c0ec01260803d33000cf080aa297cf400060801d3f006b90801c0800dab001968806615b2d40018230bd4002a08009551fa478812609459c03780e0bbc00320801367013d488058080041b231b588044091150002a0801f3900800c802a080b3870002488010142ea800020800d2b008b9c806409cedc001e02526003de01d8440032080373f0019008030085140300026080040cf25800080239d80012080adc300052c80c002141c000c0825baf0001c480640800943012d8c800208000e3080046301f0010012080df73003904801c084471f00003c804a08002a1007330801c080009d05a0d88048086b455000048807e04644c0032080049d007378800c0406300028080afbb002280805c31946800e207380c00de027f18049a077a7400f0,
  0x8004d50045388048080337908d848803c7e8cf0002a0805107000f2c80240311b40022080071302ec508324080ae610003d880020aa4ec0012080554f00484080040803805000d0880ce01fe5c00041c953c00060804fbb000e28800e1942fc000614fce000280800b5700a71080420800083283eb4802401e564007a09a39dd00001080420a30cc0006080733d008cc080061e94fc00160802e3700955884e00807b4f00025880080801df9074788805e08003e5072324810a08057a90037e8801809bd280066080006506bdc4801c08001b705324480020800e3b0029b0801008116b3004830805007ad5000343bdf7802a80802fa5000508801e0800b6f63014c802408693c008208019fd001650801a7a833c001edacfc0000604c66c000a04ede0000c080032b0048d880380803e63000d588048047108002a58c75400120800fb3013970805808008a575ea608032,
  0x449700080080103d0181f0802a09635cb00002c806a74f4d80066080022d0115bc801e050a000002ab7c6c006a06e748000208001df01a98c80042cb86c001803cd7400f008004ff004cd480360c47a000aab0717c00240c06c3300000480363b474800a8087a280090086ca8028808034810050f880280802a010045a881c80800ed10068e88042080997d00501c802408002771fb77482f008001e702eb3480846f7f240010b964b4002c1852dc0012021d48004ea0c72400280806079000474800208081bb00bca880b4029e70000a0802507000b4c808008012530079f4801ea427c0002a45371c00701cfa7c0054140bbc001e0800fd1008478806e2c6dc4006ab16be802e20833ec500060c800808003f101930c801e080c4570002a8803c099d900018b6f3c00064080ea350004f8804401a330006c,
  0x3679480078664f4801ec0800137010cc080400803b9b01d640808a08050a1006984800205597800cc08003b93dee908054240b18005808004a3008958801408000c59d6750805409992800100226c800020800095080010d28d38d005208000e9080064901fda1001a0816a2d000ab48030405e6c002a08021f100a348802808023c50037c8800c1803f000a8080040700a500827008006f1003ea0810a6ebf540040080796700024c80500622c4026a082ecb7000698810c01a400004a6dea6400880f7a1c005008029ed09c7ac80763c6c3000200800c0b23677080fa08008a500f21c800805f0ec003c144094010808001cf06c1548082084278700030080446065a8001608004493cc9e4805a080008908002571713d900020801675016ba4804c080085f02385c801e82c4400338080152b000d3083a075e250002608042cb0052e4800404965c00927313d8001801de28001c,
  0x9b11d8000a098ae1f00002480380812c95000124800a349170003c0817f4b000288800e1983dc017402cf24000c0802b6d0156d48016080321700f33082b2082ff9300009c84c2080240500178880300803cdf00043880d201ca34000e08059bd004b58804204faec0016080235302fb68805c2e8bc0001008001c1477de0808c0802363021728801e08004a900454c80a816b8d40006080113900ef30801e0e65e40024ceab440052080a6bb0006d8800808061870004d8801223fd7c001849ede4003c08261df0008bc807e04fa50000a080463d02508c80020600b8001208229f3000d9c805a08007c3017000802e33ea0c004401f2c4006408003b30ae60c80f001e75c03c208002839e98908012038bcc00520802a2f000c78802c456c70000a080a60d00015c80020802beb072178808a0c63440016c6559800eaaa9c1c00080800e870012648006,
  0x80188500c7e081f46b1988007608008690038f4806c080026b03204c801ac2954000941942f8001a795ddc00a02b2abc009008005f301bbf4806008001c100bb14823404eaa4004208002ab03a128804a35796400160805747000378813408187d900061081361203840008087a25d0001048012081b8cb001f70800611ba4400040802d890005c4800608003550c72f0803807e680002209ef3c700000c8032080e6e9000d8880ba0802e370005b4806610103803e8080cb03001d28803e080374f01696480b81d2e9c003c5ef35c013808004ff003ffc81f4084c40b00026c804007c5cc00864d4080000408001a500d7b8800c10bea000380800301013010803a67a27400423533b80074080020b02873080360805d1900047c808818207c002604e568001608002810f83f4802008004c1004c84804213982800420883fcb00011c808208003a14b2d3080a4,
  0x82d3cb00021480280802225000864809c2ea964003cc95cac00720f46f8004e08001df44eee4801208000250800139072b290072065064001208004bd013b30800865c4800036d8c61400280800455005f7c801e04354800c208003470244e4812c080a9fd0027bc80cc056c140594449224001c1fa904029608034190076e8804e34f1e4002809cf8400060dafd00038039da000040f0b58001201f68c00240803e09009954802c08bc8c9000034802e83c41800180801db30a85b8802a080280705378480360800685003768802a902acc00505c5c2400183bfe7c0010080142100594c803608144c10004c880e40ac590001e2726ac00484e903c006808058a900c164805a08018c113c9c080400801b9d01c2c080123c66e4000c01bedc00240814d5300264c8066080058f1c665080780800d2b46a280800808006d900583081a8,
  0x11c0b4019208003a107b51880f6068d1c00580f3c9c00500803b1b00235c802808001af0107c4802408000c108ec8c805a5e3c5000448de5b800103e7b88003808008bf0aaa88817212a83c0218c4c304007605d5280402067434002405d4bc0054979d1c0014080503f0333dc802e0801ba70196e0801e08000c70800397022d9500444a81cc002256cf58003202e4240028080135d04f35c80b00800c110013f48018080010100f28480705c4e7c004a0742a0000403de180062084d569000064801e0800ed5005488809008001cd00e6a880360827f310002848258086723500003481f80800f25006e54842a62f7d8009808000ad05ceb880400cef2800540807bb3001ec0802008098b9000a0080180801655003e5080040824f9b00067880061acdfc0056080f8270023f0803408000c70248b8804408003f14f5e20803008051a30028c080102865600032,
  0x80139f001094801808005e700cd0c804608000d35c919080b43dee58000e081089d00086c80280803e29059cc48308047c6c02c20808af5000d088014080480101132080100800a7f006cc0805c083543b0003c8801008000ad08000bfce60b90006080b1bf0008c4800ed841c000060ec6240058047d3c0042041b8003380800aab06d0708010080071f009bd08014065788004208006790080bc80360800097a3d8188078121e68005a036fd4000402d27c002008016d300176c8076100008b0a0e00800206298400b8080636700123c80b0081aa0700106c804e139cd000247c6868003ca9757000a6080096b02a63c801476504c002808001c108742c8042080003d292ea880660824ab50000cc8044080046913039481360ba5b80122105a54008a21203001e403edd8010a4255c401120802fe70a1d90801e01aba4004e08034550007f880181990080026,
  0x4bd1540004080f2b10021e480960883080086dac87c002e080001d080002914b8010054424308005053ba08004202131c00360408b80034080059503dce0807e1fc23c000e08018850104d88330080505302aff880ca0804897013bcc802a6ccc00001808002ef34a4f081741feca80456246864002c08b5f4001e08255190001488054080017b013d00809a086364f00009c800201d2d80006ab1454001e08004b12b22808018092930003005c0f0002808060bb0007e0800c44c478001e08062a50058ec80065409c00030156960000e0809a13000c64826e0611b802de081336900012480645ac1a4001e0800e21007ab8800208083350018c48004080043f3afc74806e080227f02fa40803079336000c6074be400ca08000e903d74080aa08077e1001c7c80161de1400074d39bb8004e08087dd00c32c81604e31440068,
  0xe358c016a080be0900187086160802fab0a2c548026082328d0000c8821608f644002e0800b030ec130800e08405bb0000ec801e08008f52c4c08804608000b53dbda4802c080210d001774805ad35b2000460817a13000d2c803e0800959005f788022081566100018c800845fc34000a109890002a080017504c254806e0806a91000b808024080742d0003e880526530ac004208004a36fab90800608331c300006c80060802cad0014288012080067902e014802c08005f306ea448024145dec00040224040042080139f2a8e98809201e6dc01aa08287c9000190800a280000308000ad8b77fd431a080069d016f8880640801b4102cbe0805a086dc210000e48006048120001e081772b0003fc805408018df0008f484a67d8d5000181585000022088bced0000e4800608005f30298508056080629b000b0c8046080052f017e988018080015b00bf88800e3f440c00247ad27400100a11fc000e08039ef00ab988006,
  0x25392c005008058df00056c812408000ef39522c82c004b45400600807219000434801208092150003e0800a5fa1ec005a2f665802602feb58012c0813ceb000dc0802a43eb24000a88b43800780801e4f03688880305c8cf8003032ee78001808007d3018a6881020808a5b0088a48030082ba0300087c80360800a3900247881280885919000088801608004cf096f3c80189bf21400320809aeb000bd88114080006708003d702c0b100d60800d13187b54824203af40001c0800655538e78800e0801297002c14801801c6f4021608017270024d081c208e93c01380b167400360204d000c4082e9210000d8802459a0600012080008308000a305bbb50018080dbf700375c805a340c680044834f50000401e2880024173b80003008000350800049055da1000206c8a400042daf74004e42c0a8003839d828000c30c730009aafb1a4006c,
  0xfb648008a08004ff01ebcc801e09d3280016080485b002c648062049c7801a2063c6c01b203d9100076080366b039e0480720800151023100800608004e17f199480542923ec00fe087d3990000d08034080002bcbf95881b00efe6801220800959067aa48078bc7ddc00be0801997004488811008013d501a768807e0800373242d7c80cc08058bd00f28c804e08004430048c8801608008ef0ff4d4809c0ee584006c65dd8c0032307af800520bd90c029c12acac00821a2f080048037a280020072e38002a075f8c001c0800ffd01266c803c08010c1009c84841609f8c800ba082d4d500016c800408000f12f92a4800224da380018b48e28004e080257302b4ec802e08000e503e820801808013570245d08056084c80700005c821408006ad33ee748036050610000611a6fc004a08011ef0032308012347a94002a023a080076,
  0x80003527766c80120c6c100040086c10000c08002232418d880cc080080fd9ffe0806802dfd001564dba8c00041588a400f60803dc902b6508042080a4ed000c6c802608365b3000160807c8e1ce80116080817d006d9c80f0184fac00a808006d30341ec83180d977400584550dc00320806221003f088010080900d007548800608001f704338c80c0080044f3bc03480307ca574002008007cf003efc800a08019fd070848802a0359dc00ae08022630058088014081c7fb0002b0800a084c63700005480420809bf9005e9882ee08042cb0126e4824cbc364c00140e4b84002e080020b078c00803808002935b05b0804c080a27d0016088068020488001c081359b0015f0806e080031d0868f48094080012500f744801808005cfa1ec5c8074314a34012603c6980054085bcd500026080720802e190005a480e4beeefc000a0b1c6000bc0858d350000e881ea22ca64000e,
  0x838a73000044802402731c0082080076149b678805001ecf801060a9f44008a08140d10027d8814008000fb0a0168814499abe000600805671001360804008005a70038a08056080244310255c8436812ad8005c080483d000b90803009845000460c8ebc00de0800071080017b0a5ac900180803ee70005b880180837cf1000198802a05d78c004a1ab1e0005808005cf0425708014083e5610001a8801008079cf003b58801e041454000e1fe1300016080092500efdc80060800125054a38803e080038b0057ec809c0805293001bac8390083dbd700053c802a685df0019208005e70ad2c480103691ec000caf6d940030080092300b25c802a1f15200002166e8c00a6043e9000020816529002b9c81000a8f84700000c810422f2ac0118aded0400c00801ec5090aec808c0893b4000408355d300009c80060806d5d014988804e08064430029c4802a08000650431e88122,
  0x2d1420019e6b17f403a679e8880012081716d0003fc800805cca4000607f9d80076080112703e99480420802653002ad880d20faddc0002080044f07d3c0804676875c001201c050001402e348002e080aa3b0030e480268ce84000960d64ec047406605c004c19f3bc00060f74e8002c08010bb0a1170802408001c16d8c988006081ac400943f14f4000603610800380216380058784878004218a7ac000608015cd05197880a2081f65700015c80485f4144008a024990028816ad0001b23141d400540805a2900344c800c080065b2b242480820b0a18002c044d80009005c860027a05a2c402cc080175d005254800a08004b172da40802c080048100360880100247080036080022d007efc802066d04c006408736c000e139a780034080eaeb0002d0800e,
  0x80002b08000c17940a10044019bf8000408003f500669080502c74d000300804d0f0007d0806c09bf48003c080489b005bc0800c08040b1058c78801e1432640046080189d049f20803008054910031808042023cdc0036080035b071c1080140801a7d01e128802a09480bd000014800a08003d133ea00801408006bb003b388046080026500623480cc0802ec105096480da0800b11009a0080060802f81006afc8066080b005000208819c08283e7000090820608003ad00c9a4805e0803383016cc88234082f8930000c08050b232e0005a0b932c000c08003290150f48064080026914948480b4bea33400f8270dfc002404ce1c00580800a9f0dec848032b78d5800880800edb022548800c08021af0aeab0805a0800b99924294801808000e5080023b0cd4dd02426d8fb8000c0842bc50000b0802809dfe000d808002e304a5b081102d94f000520802c8700e334800e0cdc90004008e470002614fbf40072,
  0x80060700a980807e164d54002c01c0dc00160800209140a00803208171430015048094aeb124005a080138b293ac0808c186868008802314802ae01d4d400360c5650006c08388db0001e8800a4e480c003c6749c4001e10000672402d080d20a0614004e080002b08003710548d10008053ba0000a08003d103f45c801e025590003e0a5a6402b0a7a3540200080043f53113c80ae08018c10016788012080317f003b6c80340848bb70001bc80440806cb300052c8094043ecc0072097a28004a0b986230000048052100001f0c6c00808a3bcc04000e30a7300010080094901b0f08042080016107239c818c9b7d8c00b6473648002e080247f0c7adc8020080f0350015a4803a8306b8001e20e2b400840800e2f002ae4805a08003d7019aa081ac01d90803d8080b41300657881360800dab0050f480080845e40040080032901b6b4807e,
  0x4d8120004c0800b233f2e38802a05235c00601555bc008c08365d70007ac8016080004f0537f0800c08002c52aaf9881400800a8106815880fa01fe6c001a90c7100016a4e2b4006e210098003c081ec59000190802a0802a010737248210080032b004754833419788c013808030a90006e48030089094003e147cc80006080c5d7000fc480060800ed100247080040819b790005e88068208838007008000df0897a8802408009c707c4708048080018d0377a080440efdf8001812c03800f608022e10f72c48064080065514373c8054089e4f1000024800e34cdf000de08007452861bc80cc0800cb301f7cc813c080143303a7dc82c007f69c00ee08017d5007848801409027e700002080fc08033fd01e59882740800287080033700a80100300b2f20004a65897c00e4080007103775c8042041440000a8cd39c00060870037000060803879211000400801c73007b308018,
  0x161370004e083f98900003c80120800815001f5080143a3d68002482ac600088a89b7000a403872800180801bf70841d88024080146b0059308042080047f2e929480e41678fc01ce02f1e8032408001374c7c6080d608150e3001104800208017ff0090b0801808001cd00d040805808004550047d0802a08008f901b29481985fd9b400068ca600000c08006ad0035e8804e08001330ef27480140803b2d06b86c81c8023824000a081406f000a808050080040f079a608030129680000a0802ddf04bda480a8080bc41001c5c8008089a7400165b00e0000e1548f4007e1294b8001c080220909c1b0802a0249b4005a08001512d9ee8806e08369050000dc80844c7a1c0076080019104990880c61fa73c00962385000444080160700313880180acd58007202b3d4004a08040bd001190800c08004e100afa8803c0803307082340804c080038f04d9b880a4,
  0x10000254084e0806c0811f7d0033a8804201b8c400b408eb3fd0000548006080a699003cf08026022dcc002a08002f51b96d0809aa8f4d4036208007e1002648800a1967ac002c01ddac005437e88c00460958ebd000018803c6a0560003c0809f3b00148880de08018070829748152081189d0016e881aad80ee400d20800133072af0812008001bb00a1b0801c228be80032080338302b19c80040691bc004e1015b0003c05d0d800083c5348001635b9bc001414b3b40034080a5e3000174801a1a9de800460f96b400b60926427000020800a08008bf093444803e08068690043f0802208014e71707e480d2025c98001e08021a100246c803c086c66700011483ba8f388001b619529400a215a2300206080246b000e9c80dc022f7400182edbbc000e08028d90dcf40802222ebdc001e042fc00050080009d01bf208028,
  0x80059f062a48805a0801517072ccc80620814021000a7080040800ceb03da88801408002dd0cb6c080102e19a000240dbc48002c080035b1657008010529260001833c630002a080fd9900030c803e080cf9d000da0803a080058103375c80f26d791802b80847957000098800c080038f04ba0085e8092b8330000108016080636d001f5c80060800287009fd8801802b5a80018081db3d0004c8800601eb94001e020cd0005003433000c408009052ec5488048022338002608416150001f4805a0802b33003958801c080079d040e60800c2622a800200801625002248800638720c006a10000e52345b8804e275724000c080023b02223c808a8f45a000f030108002540ee468000640f28c00b40cc961b000004801e0ac11800a023053800bc0821187000170817405d478032808025cd003bb8801a0b97dc00220219c0001405e958001c,
  0x4457800243bd670001c0800a7f0072a88032081ab330001b48036041318002813a0280038025048001e65eabc0042080535d000508802808004fd118e18801a080006b08032c805e08383f30001988050080799301214880360874dc00520800d1f036df8801e12e2ec00305d1ee40162080eb5b0005b880aa08d17c0064023e8c00620863f5900011882ce08223c02fa0800c95004038804a455854008a0862b43000040801008068110017a08014026f08005402e57000842df448007e080013308003fb00e27d004e08024cd002630800a06ad94009c11069400626c236000286c8fd0003808013af017fe080c4080700f00040880900808477002988803608174230023f4800c08000c708af6c81260814e67002088810e08084e3000204816a08000490800649054e990382227604017608081af00117880660d2f5c005a0f0a18000608001759e780c800a,
  0x814111000478801e0800d8b08cfd4801608004bd056610803c0929c1d0000188008a15648000c08001af3909d08030036d700096080035906ed9480060824551000128804609643b300000c805408021af0183548014034a2c01ba08004190beb48804e080512500951c802a080161b0177a8807208000df046524809882cc4c027635d158017a080468d00038c82700801ebb0c6d3c800a08046a9000b10806e145f1c0064ceafe400080800ddb00175c810608006d304b09080620800dd549f5d4805e0800a6705c6d08072143cf400020804253031768800c094c7a300001080420ad5dc00540923b0b00001c801007e47400780876e89000024804208002a504cd708006080546d015aa480aa08000df080028706d3d100462840c4009e08114a7001358805e08000532d3a8c800603d38000660a7e2c006c09a0a400785ba0ac005a08007c91931e8800c22e660022e08000e51358c48216139f3804d0,
  0x80035f02e77080020801ead0a5aac802808000ad060834802408003d7ad73548132080215f00d9b080540a38a80188089615d00002881269de4c403d0080010f08005170227f5003608008ad1340a0803c0819c130000a8806829ecd800180a9aa4b0000088028526c68003e02aa0c0018084eb9b00012480420bf31800542a304000a20461cc00180800a39155ec4801c08008ef04011c80780804c5700051c80320bb4c0011a080262700598c8076080260f085260808407978800420800593174bac800e080a40f001a78802e080280700f6548008043984001e0800c2f001d50807008003df003b10800ca40f28000806209800040801c45000840803c04d11800c84d6a28034605e134014c026fbc004620335800b43f2d60001804875000061f4cc40024080094f006234800e34ae0003b207f74c00a408167ef000374804c08001e7008d548002,
  0x80013301e5e0827a0801567012b1c805a351018037e08001fd009b3480147e2b84005a08005db0379a0803008004e10a3c0080184261d00018080401b0008608042103c8400180807bd30022fc8064187f8c000e0803d0d00f83880c003b608016208084830059fc805e080004708000a7057bb9001eaae0bc001e08010e7058650804e080008903f00c80a802b5b40164087ec310000f4803a8515c80014571b4000581f149000200a5ee93000010805a106d5400820329b8002a14877c007e08038c5000bb8809e0808a410001ac83100abc5e300000c80420806b390008588020159b6800840743e000480800a9f15c9b0801e03ea14000a0819c450009c0801e08000a31e7a7c8006080076d13cba8802a0ac6a40014083e91700019c803a08004a302d5288018080014b080016100b89900720804eb500e6c4805a9a4f40016e023c4c007404d2c4001208000c708000ef0196a90034,
  0x80010f1605a480280800d216b393481080ddab40038120acc003c2e5c440084080ed37001874803a4b486000140de608000ca35160005e0800a21052c44804408021dd013c8480960800b1b82105080280800871053a6080083b87b00066065ecc00700e71d403c86c3a4c012008024fb047eb481ec5cc32c001c080003b0a6a0480500802ddf0005b4800a08015370011d0806e0800f6700c0948160a18b24002a1a4360000611cd6c0008a386c4000a0802149025110801a080b5d50070c480180800469081cc4803408010850166d4803c080071f00585c80a2081903d000c48800607f26c00aa08005cb0a397880a008004bd0061688014080195108272080043acdb800600801093008f2880900801c2b02b78880a80816f0f001f6880120800355030bdc82d602ddf800b40801279004710800806332000060803c8900c3c4801608004eb10b28880540247800050,
  0xc767800188e5a48001008004cf058ae880120800287b0a9fc805008ec1c014208027770167108014080094f00a02880720b8b9400120800c41001240802e0712ec00e008057070133ac80ca08003d701bab082c608025d9027eec825c080001f08003c721ffb5002a0804f6700a84880bc080202d045b80816e08a5a070000448022080001d17d4e080600b38e00060080e323000d208014080097102a0f880282cafd800ea080217304e324806008786dd00003c801e2d1ab8002008007510250b880460d13ac00500ec72c005803f264002608008298668108048a8dea0004e12535c003c08005a7073fc4802a08034ff01cc78800a1a73540018ab7d94006c2225ac00a2081279f0020e8806c094800013e080022300846c8032611b6002440811b15000e8881260862b3100006c816e08000ef01f3b080960852c370001a48044841e1400de08005cf00280080220c4f74002c,
  0x8000b30833e0c006d48ab4004008062db000714809e081cbdf000968802a0906b5300001c805e080f1af0014e8800e0458a400120800b3f64c41880640800755565a408020662180011e0801b41001794802a0f48300386083cead00011c830c0804ab100151c801e080006b138bf0801008ba583000090800c080114700c738807208001cd2c70b480303ebd1c004e08057a90028c8800818f7d80010080357700049880120814ab3000324801a080478701d950815408007611000c880cc0800c07001b908044025508007c070110001e080263b0037a4806208029bf007f9080060806f1100545c800c0804a81042a7c80540955cc010c1a8f8c00ce08001750305f081da02968401e008489df00007c81ba08003770ad6588030028068004275e724001a866c50005a574c1c007c01cdac014408005db17277c824254fb78002208183650009b480122756700008080006708001cf0ea881003c,
  0x80118d02c604804a0800f67001b68803c080022300e050803a080098f011db4809e859360000c080370703e468800408000ad02e50080720809c01005f4c801a31ef080396901b4404020800da30577b880f0080066544999880246d52f0004c0810321001338801808002a5005c88806c080135d0053d08056756134007c0802ae300da04803c8aa98c003c0293040008081510f001f54801c0e043c003c4216a400380800223cad5248028126c240018506db4005a0800e57025278800208005f3004fc4801c08ce2af00002480487d166c003653ed40001843c5f0000602d20400620801b650019c080307acba0008224992400d4080279d010f6c8034082996f000a2c80e608010035681808196312d7401ce0803b71001b78803e0a405c001c1dd03c040201bf0000482ab7f0000e1288dc000608007eb003bd8801e240af40036,
  0x8000a703d428819e080005940a064c3f645b6d0035433a338000c0802e19000570801a08006bb1a62e48010081bfe300009c80180ef874003608001a301d400801e08004c7002fdc8008128144002a08000df0144e08096080630d00045480280a1bec00201bcc1c0042680f6000280da43000c80620c00040149940000e0814def000184805a08001d308007cd00ba51002408049030059a880ee080402101059c808402733c0008080109d002984805a77ae00000a0801159003bf480140802d650082ac8042d25cc000180906ac500001081e03fc47002500ed7500428b7b8600024080043f013f48804008024d70456a88006991ee40030080183700651c809608000bf0ba6008044080314b0971f8811208005770442a48030080002b08001f34f079500560801e4f11ac688096080fe8f0005d480060800443324ef080180800f95041f2080220803bb901718480300802b3f0006cc802a095ac450000188006,
  0xa4924000240660f8003a081f62500093c800c28475400b608001df00ce808012d76e64011822c19400c002ad7400301d4f0c000c08000d3021e7c801a0e9900001e08000a75bd234800608001f3009d18803a081e6490005f4800632af48006e06f38c003c08312710005bc80700800685007044803208013ed135ce0801e7e6fbc003c0800869060cac80be01df1000c00f4d70001e0800095039edc80c6080cc230009d8815204b494032a0551f0023408006230039c8817a0800cfb00e89480ae08000837cd068800a04c2e400d2080009508724080260453ac001c1cd2d4001e0800b9385d400800e080116f0326b48010776f64003c08027af01557c803e046990000a1add5c001a08009770024588004080007f0295808042080037104b9e4801e2a474000360800f0d0011ac803c910ee4006267c3e8001e0800185038b6c8082,
  0x8001a3155088800c0800025080007f08a0c100cc08a3780012080e44900246c80aa0808fc9004550803c0800aab10d7088028080698300a3f8801a1322740028080048bbd40a4801e048348002004bfc800460809a1300173480200846b7900004c804e0800e2147a68080303da32000060214dc0082080064910a9108384080337f001548808c080812f001610813628c194004e096a46b000018801221c03c00020802f450004c0804e07d474005a0802e79033b3083c40809e2300040880a408019db01ba6080064cd564009a080232f0184e080900fc3c000321337fc00460809749001fb0800208005ab9da0cc80366266e0004c08b13e90000188038080715f0004d8809408b78c50000908072590c34009e080112d02a530803a4e25a401040bb7b400600f07ac0046080131902fc28802c02b5b000d62a0804030e080d3930002d882260af56c0030080107b0830dc821e,
  0x83d68700015c816201a01000020801a23057b5c806c5effac002a02a9e0005a080aa39000154801815ae0400b40802e0d00050c8010080003b0800049094945001e08001c9048be8806208015cd0050ec805208002ab24045081800816d39000510853a0638640020090224001c037b0c003e4fbe98001840bb7800340c21f0000818298000040800d0f213af880620802fe70131b4805a08006f10055008004cdd5c8009c080033d0c51c080d2077d6c00e4080d9a500162c81449910d4000c63aa34004a0800a81004b2080040f3528000802dfc800360801d63072cc4801e0838f3f0001608072080358f000f1c800c0800c31077fec80f00800a6f00481c838e1641a800260ac604008e6d6500000e0802e5708f29c80640802a6b0091448008217e04000608003a92e3c008024080036d0053c8818c77b82003341b72180012127b6c001e,
  0x24dd400500800c95282adc804608099bf0004e080306dcec00030c199e0012e0af394000c08007cf069fec803a080477103f25880a21aad5c004e08008ef5ceb4881e20806c8f00079c80600801e2f0fee84802a08050a101c040800a1044540174080101f048d2c813e044a18024208053ff00094c80ac08729fd00002481c89cd89c003e01f9a0000c08044530387b8803a0a754400080d3e94008208664000f0080a3d50004e08254080021d18086880302705c80006080303b00c05c801808044d70006ec80760809d000080af7200024031ce8005a42cd6c003608001df080076d00a9a900faa4730c001a080109d00317080100393f0020609a99401062ce098019801b9a80048080c9890008e880540834a890001b0800e0800fef04fdcc8016080128f193548807a081d7fd00014c8094070e54007220d588006c456ed000de,
  0x5b8b48002e080009d070b0c803c081539b00012c804e08083e90059b880060fa2fc001a0800b23046f78800c02ab6000fa1df0f4019a6bc5b802da0806c9700294c83a84df154001e080204d0f1d5880560806b110034c48006a66a80001e080341b017c1480907b223c006c3a1a04002a08002e70e38a8800a13d19c006208265f90002e0801c2a4d88000e0871b0f0000a4801808052c300034c80061639f0000608006d32b74ec80720d742000287d8530002630e6bc0012080041b0119e0800aa9dcc40026081c8e9000980800684e7bc00823dd7f00026601234002a080025905fdd080b23ca56c0032039938001c081e5890000f081d60802ed3000604851608004cd2349b881480e2ab800300976c80056b9c14c001c0817a1d0000fc802a081de8500093080260e7614004203550000660f1e1400f4,
  0x39cdb4002a050140005a09b5029000014801209df48000c08006fd914a108022c027fc00064f9980002c080275301aeb8801e080302900f3ec8018080356500664c81505b1e9c024008016450737e483b8083d999000054807408018df00d2f48016080c655003318801203ab54001801b834002a080025718efd0800807412000ca8e863c006e0805d310003b08046064f7400780a3d34002c08203650013548022082b1d7000108808c02e1c0004c080016701ec18800208368ed00051480223f01e00008afc1500016081ab43001d34808c0a5e6c00a008004551bdb84819a0800f4d001dc880901a3938000a08023290032ac802a08001eb02b2f0856c080059505699881f604a754002608708000221b9ef4003c089af670000248002080060d98e4c080060820437001004808408008e90208e4803a1c8f18000208cdf9d00002c805208003770ba3f08014,
  0x8010b10028bc800608250eb000bb880360800bf51b8db48018080683f00f09c80a4080eae5000124804608012710b818880660a1cb3900000c800e08001f3013f70803c080043f005ba8810008001610df8a880aa080b7c000a19509000a4379bf801f0080030123c71884ce2efe540080080016f1f8454801e069d30002e065b8c003e386b48006c081b133000ce081600800053080007f0f5461002a0802069002ba4810e022e30000c080a187008c88801247673c0050193b1c001e1039b80006080a7290008148078071ec40006020cf0001e31583c0006057698001c04c290001e08005cb70a664801a092fa870000208022131c4c007818372c001a0800251127858808a08001333a0d8c803448969c00d8081fc270000b480c6040d4004386500700068154900004608032d100924c801ecac758001455e49000462538b40038,
  0x20ed8001c08001af08001bb02df61003e079f9c022e8a93e8003a0804c7f01782c819803485404a61e0868000630b39c009408f00400120800d550a44c0802a080d7cb004fd4800608005930392a0802a0bff0400846b454c00980881fc000608010bb00fde8802210c284007e4f927800680801979004148807e0802231119234804e080035f00e1e0802a080094f0ba07c802808000c138205c805c4bae1401aa986f300150080dbaf003190800a08000e9080015101dbbd071608047350012d0804c08005570143b8803c077580000802fdb0004c682fc800140a4138d000010801002e2900030296b5000060d06a4000e080a457001fa8806405b740000c080503f00094880123e490c00500817df10002b4802a080038b027a30801008017f50011d0800231e724002e081e72d0019b080186af9200024080a247000738802a0af08c0018,
  0x8017b3003f388450397e5800a20819f430010cc801637b8e800129928d4006208034d30005208034cc9408002a0814c630006e48026080038b080057700593900120c03f4005472283c00a60800017080013d2be001002417f808000608060ad000e4c80481f0f74008408005811bac2c801808003b9755afc802a0800283aa32508026764c54000c080247f0452a48016082141f000300801e08000c101e1ec80b00803eb90009bc80de08001df9f6898836a0802d7106789c83240800b650179f481040c5e927000004801608003b30290b88008080d5b90030b8806a08001c90550bc80300805e31002e8c80144580b40094080a59d000dd4803e08072c7000358801e0800dff001474803c24eee4001e6cfc380046080159700f594800816196c000c0802cff082624803c0808843000cac801e04f87000d204cb34002403fac4002254354000b0320da0000408401a7000048800c0251400014,
  0x815043001fb08002072344005809332b300000c804a080481d002a688094080004927fd80806c0a4a780054025500003008004e1003a20802a113304002608001c901b80080462cc34c00b60a433800ac490830003608000b5013b548014084afb900005c807e01c5a00018147dd0000434a4a8004e0800e715096dc80800801a170101a482dc978e8401ce0aefe8029e364b3c001eb5cc8001d608088eb0001dc800a08003cb8e80c0803c0803703008a7880260373fc0012677288000a06a08c000608007d3001db8804e080045d01196480269ef7500004080977f000a08800e0801fff027d7c80040800edb09618c801404a32c0076080365900573080120800f5b13dc04807a3e7a88000c5fc36000340801ebb003c18807e0800ed12e557c805008001eb00b20c805e080014b0e9820808a080067f00252c81c446771c0210084247b0000448066,
  0x80011b83d480801251d2e400200cb9a4002408054d1002d64801c0801a2f000ad4801e0800e091412a0804ada1aac004e0424f00034c128880042080510b00054c80360f3f1801faac45b400822ce860020a02a24c069c0816a810001d4803c0809947000cb4804e07878000020809e8700480480060808a23001510801008003d101797080141beb28003c080073727d430807e04a614003a22d64000020802501000e74803008817d900004c800c0801c990216ec809a08009770055b080180801e890241208020222c20001e031d4400363d74280064613fb000083ac2e0005808001a35f9970808c0801069003ef8801e080b59900085c801e040420000c026038001e059e64007e26f3f000d2080238f015de4803cbe679c05100800d030aaca482580d7494002e0878e80054080029300ba6080126456e40006,
  0xbd7910002a08decf700004c807810be24001805842c010608001f70348f08168ae9de000300ac500005608009f5005584802203ce7001c4099098003a06222c028e080cbd70001f8818e08052eb028e4c80e8057cb4014608219410000808070080004308000bf06e821005c027938000c02f3b00046080094d00e70c803c027c3c002c040b4c000c08021410f689c80766b0eb00014082cda1000158802e0800fd100f96c806e06aab001b40880245000168802602ee04002a6cb3a8002a207e6c003c64ac74001c0809f7300300c8264080014b08b20c84a4080052f005c94802c41c02400e2543288004a080236b0e32948024080e1350007e480160808b13005610801a08060650062cc801e4f64200034081f7ff0004388012395d540068080195b0e5abc803a08002ef08b0b080128616fc008608011ab308aa080160871d61000174805a,
  0x80000708001e758980100ae3a1b44011c036d640018080619d0019f4801208205bd000cf880700846183000048800605907c002c0b488c0024090764100004c817225a95800686ec5e8002e0801877000c24802a0800d2d003138801e02ed4c0036080051b00c780808a08017f5009f3c8014042f5c001608000a3095f288054080094f0032d080900800175011370814008032a7037f90806608034f1000544806068a1b400340803d3300624c82cc08015d700119c83a608cd4270000188006080033d19c71c801a0800dfd07184880120800199017e34804c080b7d100123c8066080003b0d40d08018080f3c1000300802c08174a1000e98800616befc0024060694003a082ab9b0002a080844db09800900800529013fc8806c080e2c900036080120801357001a0480fc0d046400bc03131c000a0800f170a8a98800e080f931000814808a4c8598002e0801aff000ccc801406074c000408080f50008f480e6,
  0x8152b7000e1c8020080028d007cdc81188ab25c015e19dac8005e080000d162d8cc01e0800f430033c0800210cdcc000c08002d7394364806a457350004a0800be9004b948030bc1a9c0066080191b0029f0802e04035c000c44d9b40012080061f002fb881ec08408fb0001e081b008027d108bd4081d60254bc00a8080051700a474803c0806bbf00411480f4080bd7100423c8060080010708001b706ed0d000201ed6000be083815f0000fc803847ec84003417f6c401ec08390770001148020810eec00c408008db06ad4c80200b48e400120dde2800121e316c0042080329905bba0800675e9b400280aaba400360800377036288806e080bfcf00978480900800329007a9c802a0318f80294080c115000aa0819808005d10489508016a6cee4000c25d2d40024050b8c0042067320006c050fe800420802231000b64803ccf0eac0066,
  0x8004452d9c088034081b7ed001d40803804a15001a204647c01ee0358f0011ec3563401102c9e6c01383d810c002408103a300086c804808004bd19a794802808096fb0001a4802a08006b9005dd8801a0a520c004009588c0012080010f130290805a08000c162ecec801208212cf0003d880c809fef802d4080004f02d900802002e4c0005450b9a800460801093033e948002080108701a158801683ff1c0060afeb4c021e17fa2003b80803f5f017df08030d05750000c0463680096c34044000602424000322314ac000a3822d800b60a1b455000014806608002e730a8108012088d889000064809a042b8800329ca1d4002e0802069031a8880da5074c4004c52935c000e6a20b00054193208013201b98c0082995a0000b408b33801880992c80034080229f0049e0801e,
  0x8db3880042086b9930000cc805a3048c0001a081d5b700112c80280801ab907b6cc8024080d7fb00297c801208013ff0134d0804228e69c0032081b011000ff8801c0395700062081fe3b00008c81305bcc740068500e6c004253387800100a2a08001808001a30a351880382aa558006675829c003c62bcc4001c1f6cec0080158fa4001602b11001b2080305500496480360801b4f00b20080400800f4703348080140abc29500000880849bcd70035808001c908004c10131a1003003ec4000660801d8715d7f48018a1b584010e0486a8029c08fa45f000010807e5d8e1c004608079b1014e988092083b09900005c800a5474d0002c064048002e0802b7b01554c800808007db4ef49c800a0245e801460800557004f84807c08016f700177c80380800151080078d01297d003611d998003c0a6780002e08002dd034a3480de19d7780020,
  0xae510002009f410001c068358013e08004a3009744804a083006d0003c880288a6d9800200803023000718802e080025903d20c80c815a9dc003613c300003003ffe0005a01c00400ee01d010001898ad2000b0080118d005780803a0800fa300b04c84522d2ab8002e791f9400301000035b27e8c806008009a31d94b48164080993b00823c81740800223046acc802a080467f0003f8802e08000970e45ac80360b232000c623be6c008a9e6880000e05699c01323800002080006174a8254004a15f9800140b46b000060234c4000c0300640046080018d080020b00b461002abeeb940008080067903607c800c08098830014fc805e080387d013e188066081396f00012c8050081edeb0001048058080085900366c8036080090700a56081860a3d5ab00000c80b60851a4300030880cc080555101891080ba2111d403d003cbf40084042ce4001e,
  0x80cc190009d08022019b3c004a0d224800960812c1f0002fc80120801a2d0e9bd8800a080064995a54c806c09fdc8d00000c803611a4b000082261e000ae080227f07884480ba02e13003100800425045cf082840800c5f03fd5880525c1b4c000e0866bcb000128801c08002510800773009691002a08001a308003730222b500d808002098c1b94804e08001370caf50803608bf605000024825a0801e49028790806a08005170c81cc800808007ed01a944803c09ec24000a79e6c0007e09a82400907a8a94001e08c3245000018801a06cba40060123dc4001e080011b08001df00e1290046080603701b6fc803208000e9080010d020289001208010c102848c806405cff4008c080244300064c811a08056b10093d0801c0823c803e00803ae1001838820808003f502d708802c0a0d500040080142100723080ba5a66b4003206a98800120802f050061b480643c1ee400980800a6f00d01c806c083c15100037c803a,
  0x80026b080098f0061b10062d485640076080012508004e101e901014008067c10008808240080033700f200801c552258005a080f1370009fc801408008f50280f4804c086c3e30000e480020802da10104f08016084962700009c823c08066310010dc830c080c7bd00098c800a054780006008000bf08000c753c641001208004fd32d99c8060082e1150002ac806c40410c000c05262c00300801ef7001aac800212a918003604989400044a4984006225d0f00018081b60009018a400003c080020b007528800a08024fb04ff2c802a0800a8b5689208050b3a8800016080c8a10020ac808008068170063748070239004002066aacc00540814813000afc801608004a93ad5e081bc3ca428023408017e9001380824608009f503ca8c8008080c4c900117480040801a05003fcc8042080db6b0030a88084080152901b03080c60816d3500011480d2080142f000c60815841c4500042207f3400040d860c007a,
  0x80d4b1000110802e0d50fc004e080050313d088803c08000950de78080de08045c7003534801208000c58bb7e0803c0805ae50004f8802a0802e3300567c803e0800a310035088078061e3800160800aa91218cc801208002650800419007459004802a9a800122a45240008080191b046ba48028080032902252480123c86a0003eb56724005a031d3001189ac68000362383d4002c6cf9c4002a01da8800220802ba5003b94802408020e3000ce4802c0802c8703bb1c807601987800020f245c000a2e4b80009008007db027360800c0800053080061f0371b900362d51fc00d81649dc00aa07b368007608020ff003f2484f2080017b0922c881400800dcd0bdea8804c08205570004b0809608071f5004c2c803208057130022608030022a000004080075100400880080474c8008408115eb002420802a08093b500973c8022585498002a1f665c006e1358a80034,
  0x80a7d700253c8010080ddf5000aec800208007550ba0e080160800cbb540b7c80021a3590002e0804bf101cb9c804e1d52d8001e02d2c4002453865c0006080c551000f78805008001010a2c8880308b3e58004808cc2fb000028812a0801e3d11184c804a08000ad020c908096085f81f00003480a001fca40302080061f0f2a408268080a3310018308018080004f08001190324c100483906f000143560180042080218511e9b4806cc08e6400d2080406d013138800c080021da930d0803a0800c9d36da04803608222730008d0800608003350116dc80c806a15c0022080d9ff000ab0802a107694001e0503a0002601f00c001c16a01c0012080099b002fe8803e0831940022080187f020a48804e08233d5000174807808000e5035964803e08006bb007e50804208001cfc76ab481208ffadc01380800049080042508f85505e8080056500481480642cc0dc000c082daa90000548042034f08002c,
  0x8008f5022404804abdab58002e281d54004208030a30050888026084703f0000a480460800761009930802023df100004b8f518001e080086916b3e480b00804a03000314802e08020a10c54908018ce0e80004a03400400b893e1cc007828d2bc0420080e369001cbc800e120d300034074e9800120800049080067906882d0066268bd800240a05f0007a9307e400343c9654003c08016ed007ca48006d26bd0006208880f7000074800c080038b2152b480040801eef0584f480440e7ddc001e0800bb7018f5880600801a2f0019e8803c900e9001780800125317be0818008005e7009d2080140228e8003608003fb2bb67c802a08016c303984880600884ec3000028803014cf78006a0804e1701260c80320801b3b0179e082bc080c1cd003e8882ee35dec40068080fa3f00023c81180277740032080025704b0b8802808018b3011e38802008010030101a8802a,
  0x1dd8800340b8830003e08075770003148028081857b000ccc802a0802353009450801a08001e73a9d3c801608003f502c31080981d414000245d0fe80004087864d000030804e08006f170752c80bc08058bd000f8c80640821bb3001464804808002bd0b9b8c816408175730002d4829e023b80047408003b3235458805608015f70753f4801801b8740004080187d07a22c80800d3e8c00400879543000054809008030c700081c802a0802f0b0099c0800261a93c000620f15000060803b53000d548022080003508001c9057ea1001e08004b10b99048020080016f08005c90116850012111f40001808017f502a7d0803a0808c89004c2c817689dd9000642e5e5800960f96cc000805ebbc000c4c7be400180800c83001f9c802a36a97000480805f65006100809cc5ced8002403c08002ca0800eed0022cc82faa23118005236fc240050090ebc012c08005cf094b348010,
  0x4d7cc00320804db1014318805a3fb1440004080c55f000cfc80242ae67c004e3e66e8007e8a353401b808000c108003e5019cf5006a033d6800320804d8d0004ac8130080402b00a164802c01a9bc003408717070000fc84160963f8500002882a603a1840072066d4800460207e400305226b400120dd088000c02ac60004443a0c80018080015b00a9a8805802ec98003e67549c002808002f90345b480060802db300ace0800e080094d00568c80760803f0d014e388110080260f0218488016080b2a9000fe4801e7941f00042021624000818b98c00cc08bcc40076080009d06cc78800c0802c4101a0a0801a084d6870001dc80540b00840160080047f34fc8c8144082b87d0009b480ea05de2803fe0346240022080826f009738801413fa80004008059b1018900805c03a418015008014e305b658808aa49194001e,
  0x806a750037c8801e08004432f7bdc80b4634a340036b57a78001e08284b1000ad480ba2000005455088802a0801b6b00ba6c800207e6b0000a0217740038080868700b144810808062c0054105a1c001e08586cf00006880a65c89a4001a03ecd8008293957c002a08006d321be80802009d0c0001c0801915002448801294a46c00081e4e6400d808023c900179c80f6532e8800a2080cd63002c448094082ea9300030c802aace828000608006ad2720dc800c08000f10ddf04822404787c008e0801b4f034e90856c080067fc05bd8802408b36170000b0800a083715d00009c80501c383400040208d4005408017e9005cf480260b1ee0000a080b7a900738c800c030e640002023ad00072bb8814007208000c70d13488094080004f101d00803011a96000020800b9b2663bc8040477564006809dda4000a0807f61005c888006,
  0x428278000c326e00002a20c32400467b3c60000c1132c800060c8b2c002008036f700061480c002893c00580288cc002608000e3397c408066674f14011808029e909113480080801837119d748076038358002c08044a5000530811808001c90156c083c808124b100023080ee080007f94413c804808012b3002bd481ec8ecc740014139edc005808000fb080010d019885005a0800301085f20804a111acc00e4141a6c00dcaafb5c00300820a4d000c6c800808002c5007c84808e0805fa1000b4080480d8cf0003e08050fb00539c80360336e800540800ab51f232080600801fa5019ca0801e022bec000666abf8006408007c900fdb080c60cbb44010a08001c976dc9082f4080031d208178832e08000f1080014b085d95001e0800907003c9080420831009000054801802679c00681378cc00b408037f10039a4808a767f500030080024bacd6b08034,
  0x241258001e080026b03746c801e0800f29005b00803c0be058011201c6a40392080006d0a5f4080a80801f6717fed0803408000c504d1d880a202c49c010e0b9d18000601bc24001e08000ef02d5a0805431c1e80206b6410400dc02b89c006e08ada80012030d040018058f24002e080007f08000fb0589f900a412ab20001008024f5079680801408034010549e8803c77c0e0000408005d51165f880260803a4b00457c8016082e8c1000060801e17d9fc013208026270029408036046a1c00ec080152b1002d482747312a4002414495400080800f31002194801c35396400e021829c01960800125319db88066d9b2f4007a0224d80030085918007e081561f00239c816c081001b0000e4814008012bf0f87c4817457be0c01a8770d0c002a080135d2eaa1880180811d11000108803c0b9d30001a03695c0012,
  0x80044f01d64080320d5134000ac04188002a0934c1100000c80541f2d14001e0992d0001e082170d001434802a08015c1069780800c045828001e39dd64002a080443b002658804a080071303b914802e1787b8006c0803f3d048a5080b05883d000180804a8f005080800a0803059000e7c808404b90c004a14179000ac080041946651883420263ac0006056ce80020080d3eb000ce8803a04ead400960800c73002b9880801b9968004608002570bf27480720876cb7000198820a0808215001524808c080233500a1ec8040080004377d75c80c20800fa70849c880120801bd1079bbc80dc081a23d00012c80aa0801cc900abb880580200b800e6282f8c0024022c24006003145c001e566788001e0800a310018c480041a811c0032ce8370009c0800fd3003728800c082266d000080801c06e6b8000c485cd000200800829002bf0803c,
  0x5c8840002a18264400a02c973c001408125050000dc803005a214000a08005170f15f080a20801a2d00120c801408019a300409c800a728df00020023b70004c01d4d800aa080919d0031548028080359b0135b4802008079d500489480460800773003228802005120800600800a21a22698800c08573a30000508016044e8c000208053f5000f80802203f90c000c0802417089c4c806c58e024000c080227501fa0480c6032dd801507148b8004a08059e30004548450080291103a9ac803409b889100000c80060801e070032a0802a08177b300027c80c809177401ce0801583002b608270ce5d00000c03d6a8000c0d4a10003c08000bf02e32880100899b71000018801e080065b01848c804808001d31bd08c8030040b0c000608040250105008072080033d007d1c804a508af8001208004a961d6548004080e0350008f4803008b67c100009c800602f4300018,
  0x80299b02022481b00ec044042a8f21a0002484f798004e1381a4000c0803f5f004224801a17cb90000a0805dc700ec7c800208eb35b000038803408001b7018450811c0809ea100c5188150080061108006fd00272900880f80e8003208001d306ad9c801605d558001a0200240004080062f0f50c4802a0800a5700631880120800f670013148002030080005e06b67c00502955d401ec05fbcc025c0946bc004e8fd3a80026080439300402480400800191013a048062080100f003c9880120800209013664803491638c00d80947ac03b0080008341ae14803a29dfd800362a74c4000808035b700451c801c087bf400141037a400ae436960004e0d9b4c001c53da2c002c080067f0238dc8006776ed8001c080a3000420214ec002607fca0004c080048b015ac881640801459001d8082f8372bd00068,
  0x912f1400340800dc70bf694800c03d5fc00a20800653005df0801408be5f1000058802e0800095080026906813d00144881a4007002ffac00240c19d402120800515005d08827c08003e52175e0835208004c102cf9480a8080013916023c800608002570179a08020080de0007811d5f0000a0800f1742a1948018080909b001074802408013810292d480440802acd0096ec805e08000b50604208008547a90005a0801ba7002314804008003cb005a2480083fabd4001c08012371679ac80184c5f9c004e08003130298688026080025101421c803c080069d28dfd480a008000590800515036b6500900818f490000fc80620817d970000e083a808003d1050890822829950000300ddf2000400818ee9000660800808001eb3a70f08072090f31300001c80102c0d6c002a08003e5135d38806c08013eb359b20802a2a9594001a080113902f498800401ba50001208110c30002948054080a9370099b48024080cfa90031ec8014,
  0x942af000040801d3516de08804208dabf300003c8054083f45500014480900a0ac401040804273006dfc807831c9ac070008002ab5458bc803007f0a4001e08002e706910880060806be10028bc80141a30e400180563fc002e080061f950c888050080009d08025880b80801b6b12b298801a33022c003a080016103c1b0807aafbcbc001c0228cc00600801ebb001f8c8024052be4001e49fa400024160878002009ecaab0000088030ccd058001c7bc7e0000e0e9ccc012a0800fbb007cb080e0151c700042080047f0100f48040058c2c00300801c810045b48218080a1c50004b480f014b71400640328a4009c49eaec0024188364008c294974001e08004190fbae0809604d6d4005a08008ef00f280823e26e23c00600323ac00c008009770db75c805c0e530c0006080115f0b0e0080a20509540114,
  0xb0ed800f008231bf000b48804e0808f99000194801c08130ff00353481020807907003630802a2800003bd6c6cc0120823da900067880960801307002b8c806e867610003408004c7007f08801808ad3800ae17592c00200819e31000c1c807008004490ea084801abd8ed8007020e06800a8525228001408029750006b08028080013d080050b010ec10006080023b018b04801e09ecb7700001880300802c0f012768801a085f4e5000044810608077c5018c1880d403f77002a6022de40004080b807001a4c800e10544000d69a0dac01ec0b7ce402a20bca080054080041b1eed508016080022d0255b4804e08175eb00022880bc8494f0002813434000c0080c7310002408014084b1e7000068804e08097d9003df48034be18140002081a17d000df0801cc5fce80056080872f0058048046084d95d000060802a2c14740026239800001608008dd031c2c80d40809271000c2c804e,
  0x8001d3009fec801296fcc800e20f3a8c006202fd20001c628248003e27e21c0076080097122fb00808008000e90ab200801e3ac1d40078a3817c000a863c40006614cbd4000e080b1f10009688006085dfc1000104801c0816f1f000504800ebc9e48025808013f90034d882d6104f0c04b4080d891007e0c80120492f0000e0802eb108254c8004078e7c0038081d0810001e4800a05ab2800061419b400ae0800119012780805002a0e0000a0802fb300c5f4804e08002d7006c3080025338b4000a08059f30049c88080080ed07005b88804221a334003c080275500179c80520803901025e1880c8724b38002a08040250025ac8046080085f2a81a880260800dab787bd4828e0814129000ca0801064b1800180080020901b48080b0080062f01d4208288db7d50003419c00800140807807006b8080360fa964002221b2b00074,
  0x80335f02068480460801fe70019c8800e0805f9900209c8076b9cd6000b00386000174080446f005de8836a01e0e4019a08017bf003410843208152210001648024086310700007c8018080044f00a42c8022332c70000808000e314b22080181110100022080075504b78c80540809ac3000864800c051114001ebec3b000545fc0b8004a0843c4900031c80161533d8000e0800427003e3c800a256c08003808012c102651880583c6738003c04d4c0004201b75c00c80a4d7400e208092d5000318801207035c003230a12002140301f8044a0800f4700dd9480800d0214001c0802c4107761c801e08007c30057f08006885c9c00960806965003c4881503444780008081a8630000f8801840313800065bd6e4007202aa48002e08037f10004a4803e08006df0064f080be080016f014dfc80964f8828001408001911bf800805a,
  0x8042e304177480588f307c018608005ab0262c8805408002ab08004a300642100080743f0034e0e6aec03ae026b880040048a980006080134900a35c8008080064d003e5c804c05ed64003608021b50907f880d22b4d0c003608004e199d8488044141860005408002dd0091d8805a10fdb40010243e34003208016db001040802208024f50018e4800806c5cc000c62f82400042f3094002c11d5840082080e77f004770800808000bf080023b016b2100ac080006d2fae88c032113a44005a08002ef160ab0808e08020ff002a2480bc080769f00539c8226080145901a190800804790002e20446e401e408038210012b48026c457e8001c0813ab70012f08038800a800082080085f00bc04809e582940001608025f7054354810208069470027908030080949f0002d0809008009e3006a508012227fac0044083e07700053c80540f40fc000a080551b000678801a,
  0xa459c005208028310018488062c51b9c0252080006507190081a808019c7014a90807203d1c400ec084d04b0000f48022080033502e290802614eb14003c082b36f00026c801e33fc70003a080124113c7648042386208004e08005270dad3c80020800d13016c188030c029c8000c0968b05000020803a7c0e9c004e0815b77001b3080362e6cd40030288b640012100fe0005a08001b19bc5bc80020800a61b544f88030087365d0000c88292497c34027c08011d10fe634812c080302301fecc812608086a70001c8811a047d240044064b7400220806b5f0067c88038019fe800160800c9508190c80080800b510ee67c800c08002572380fc8054114d0c0006d9fc10005808003d100a260801a0818f9500010c801c08001f301ee1c80140801ec501298c803a284448000208000a79d87fc809611a7e80042080395b00043c803c07a35c00162772c0003e,
  0x80064969ec10807e08006df08cf0480fe79640800ac0803be300db60801e085637100003c802a084623100009080083032c0001cc17088005a101b44009608022ed01d148800e08001b102776c803c0800d690157948016080048b007cc880140802a4f00094080b80803941075cf080200423100022a3035c0590027d2401e00825c39000db480244c74ac00460272880018080035f88d118802a0f25bc000e0800955010b2880281c28b80042082d0590001a4803c0800053091f148032080266900d4f8801c9e307000200ea3d0001608002ddb330f4804e080480b0051188002100e94001608183b90001f8803004b468003c193e00004208022f7002f4c8060698ea401161cfdf0007810053ab00052081d823595000180822fb10009c080b0080553d030260803a08005cb12908480623529d800160800a490046d4803c019a94009c080118320424c8020,
  0x22ac0001c08001bb650388800247f72c00100800095143f4c801a026270000a0801d7102e6a48032080042d2183688094180a50004421da68001605234400da0a007800580800b9300e5c8800208000a306f55480761086180038032128007202c23c01b4a6b32402d8167c5c04ae0800c77029f40801208d6c5d0000548084080878500111c80300806fe90019d4802a4fdb20001e05ccc400263b7b9800c053a6380034020f10001a080016f09e53c80480818e8f000eec801608004430f0a808026516094002201f230006e09277c002207e6f000ea0800dcd00150c80328a1888002e0801b5505bd6480560801cb7007390801e08338cf00086c82fe08009590017e880501ba9b801ae08005fb002bd4819e0800425255a2080ce9151040030113fd4006076dad400060810f750001b8806c40ac800028,
  0x809953000318802a02e08c0018080274d00afd480240fffe4004e18a3e00006080563300eff480960809b2f005958801a08004cf00efa48010080097702036480200887917000044802e081eb5f0005888090121f08003e08000c1080037303706d0028080263f000f0c815e080970f000e9080c418481802b47d66600006080dcd5002d4c839a080011907206080ae08085eb000d148086084248d000038815605dd040040b00ba4001208013eb0199c8809608002830aa31c80146de10400525f63d0000e0760e4000a08004eb071dc0800e08822890000c4801c0ad64c002a05d64800561eb47c002a637c48000a08014cb13f0ec808c074914001c6230dc003e79dd580040080195100d2188078080025f80458880c2080d87300018482b60808f7100055881c40802a650072d0805808004450166e0800808008210273d08568080373f0015c080360800265099a2c80480800eed00a7948002,
  0x466e780140052fa8001251a624006a08008db003f6080540801c8d01a238801808018c1023da8803226d3ac00a04e240c00260805afd0003e8801898c078004608021af000eac8014ccb92c0042080008368bc3080542227a8000a28572c019e310ba804ecc7e42000ea0801d23000d74805004b5e4001208020ed00d9a8802803d9c8005a193764005008009e300215c803001abcc00240800b11003704800ad13dd80008080026b351118800608170db0004e4805e0a731000240262f800020800035059bb4802a586030001214d50c000c0800c410162948034319824009279b0580046080555b004bb48018081703500014480240801c45016fbc808608007cd01085880540fb990012648be3401f2080327700758085be080128f064654801208060530002e08088080457d016470800e0251a4003c080cf9d001264809a,
  0x81241b000480822843479000d831c680002a0800fe9004794809202bcb800960ca782100000480ac0800ffb008a8480502cb42400ca0522f000f06e973000200802735001df08022080076d001f44805008241970000f4800c0803bad0008fc80780800dc70e603c801808001370e3a14803039c1fc002e08000c108000d308c419002c0d6c000046080122b01223481860e9bc800660800065080015b02427d01520817849002218800c211de000045a7d5800b00800abd002d68824a08005d1003f84803c08009d90149c48026080d9eb000220800a057f9c014614f6800030042e600012080049300e4d4800c34070c001611b2d800141d4470031e0802c5700694c81c0081278b00353480de02d3a8014c080015b163580807c0634f8001e09539350000248024081b11f000b1c805408280e700066c80200308a4000a08062e9001ab880440804f81001480800c027ad80028,
  0x8018711683b4801a03f0c800940807baf0068708006080003504aafc801808000b51a7b64832c0801b25000f34812a080055d47dd98805c6483b00022038514001e080188f01af1080a40a95283000008800a08011470116dc80080ddd4c0012088b9090000408034038748006c08010e74c4b80800e081237100023c820a08173d7000530803015001000281c76a0001408029e9003658802e48c8dc000c08008e1075ef48144081c6c00141f0e04001ec5e3a8002208037df01b3cc80e008056150036d4806c01ab6c01de08075b501008080420800c410030e48320080205f121624803a08015b5320388800652ab74004a0802d890017d8804c40b99000b40869115000048802c082b7510006108028080010f08001e701fb0100140829c5f0000b88094080d4c5002a30809608002099c570c801408099c7000d34800c0771f400060cddf800100964a970000188038080112d0057f880c6045cd4014e,
  0x2ad824000601f4a0000e1a1a3c003a0fbd30012e63dcf400cc080e61d0004f4804c5cbbfc000e0862dcd0000888084080132700bae080a80800ac1008db080a608169e700069c80260374980198080011508001eb019c590354b685200024080aa390008c88004069750004ea1cebc005a0800409b18dc0805a0800301080061100828d001808007cd001dac80140801c3d0011a480220f927002f00c7e70008466b998004e1ac3a400586f402c001e0807219000480800c0803637000d988050080585d0012e88046081aec000c0826d670000e4804208010a30421e0800c8b22e8001e05c634005414121c000e08005a700a83880220801999000f9c80426bcac0000c138558003e08000e52dc1cc80280803995026394804e08051890012c080d23709ec018e08005fb00478080a2090b1d300001481f20804091015ef8803408004d527fe70800c08719230000a88006,
  0x80201d00deec801001dfdc004e080010d0a2c00800c08002572257f8814001a52800182471980052080013700d50c80140e1c94003a024738001a02a14c007e23b1a80064080028301fe008396080276d0782dc80f6bc15b8000e080253101fcb480043261fc00844f623c002c1d4f4c002e0812b3f00010880c209125c0048075274005e03d00800080800e6b0016b880340800089080009508874100500800101a278a0808a080735b00a9fc806608002ab018640802812d170006e01fe2c0004080687100bdfc80020800a85050348842608531a3000134801208002b3009b78800a024324003c02fdb40026080197921ca40804c0803a0303f258803c0804e3501863080aec1991403c06480cc00ea080fc61000300809612d7dc006008009ad599a3c80600342b4000855633c00780800ffd090f1480060800287014db8802a02704c0004,
  0x800f1700335880ca088c3590000248038288aac0018080767300481480ee2aea4800020205dc009a080096b008400804a1b9e0c0082080157f264f1880623cc90400c008004a902bc84858c08008a51f779c805a080112701f1e880c6080015b18ccfc805c2454ec008e083602b0007c880740fdbb000181bfaa0001c085b25b00004880122a9a2c00d20800049080009d425d61003008004a90076808006d85e2c001a080095902d140801c0801d99105b28801a0802beb000e8c801c080a6cf0038c4800217f038001022f03800308c1ac8009008007cd0b9d7880aa080eac7002f748028080124106afd480c00a3efed00000c80cc0803a4b02406c800608001fd096630809608005cb0809f480427492800044b6c278000c08007bb0096a080f0080017b257600804638778c006e0389c80124080059304827080d4602a2803a02377f800120398dc00140801b7f023f8c8030,
  0x78bf4000e092b63900002080222092ec00780804e1d002e5c800c0800277d4d654803e08054eb003e7880dc5cd7e00476080023b0272d480362c006800540801e4901b0a0800ca23cb800d80859365000028816c080004f080009d043141001809293a3000030812e02d1040052084d6950000308002080b8c70010e4800a2d26b8001a12468400340812a850000cc804e23064000680828d050001f0805a08026c301073c80b40244ac001008006fb5f5f14804e26ce980002236a040022085291b0001b080501d72900012670d140076080032b0cdaa0803c084ab0700034885cc1b0470003a5db4cc0008080283d013c7c80cab8651800b008299350000f88048080335b005de8801c11b770009c0527b800600212280036080166f001974807e08009253bf9708080525950001e0807d3f00349c800408456fd00018c800808001eb017e94801e0806727000460800c,
  0x2a30003c208380c0028095064005c09c1ac001c0806f53000eac8032080036d11a1788046c5046c00200806157004084805a0bfbb8000a02dc9c00420800347009240806e01bdb4000c08211c1000614824a0807b01007458813a0c15dc0094080006508000c7032d85001808006cd06047480c2080708d01d73880241ddb60004e16447c001208014cb0078a080900a0ac000d008033a3077be080660d8b0400740800a7f0385548022080027701b798804e08009350573e480420800fef0030a8801a95df8c060a080005910fa408020280180012a0800b5d00506480803d7cd40136dad240000205828c001c08000fb1dfe1480060920943000048800608012bf00bc3480320aabb8003c08022bd001130801e080018597b9a4800ac2ed40007a192de40084a671d40010080d49500461480261550480034080026b00753080fc0582d8013e,
  0x80041b058a4082de63ec9c00520817311000360807855e57000121891d4002608001853ba380801208004077e5a74807c080052736c36c803e1782380010080006708003d105f029010801cb780006080ab0d000384800e080021d08005fb00d4b10006080023b00f2bc806c08093dd0002ec804c081192f000354807208026ad0017d080240801ce100718881220248cc0064a5a58402a20270f802da7cbf0c002a0800d03005af0806e64fd84003ac6d5c0003608013d5148b8480b4043f7400085dffac004e0801393001dc080461b549c00d404793c000409cbac700000c8146080033704bde880400801f7b0119e88006103614006c080a9c100081c806e171ef8000a08de6bf0000548038080068503eaa4809002135c001843177c002a080134329c17080901000013b9309080dc0804d95006af88018080022d0337f880801626c8007c80703001280800eb7001cc080a0,
  0x8b7f0800162f0ea40008b1e03c002a08004631360788102da629c00060804705003e18801007eb58001e08000bf037adc803c50b6440086032098003c080ce0b0004f0808808000c108001190133810008143dd00108081624f0015a0804c0800449003e288002083dfaf00058c8004080b49d00131480860359b00066080051b01214c813608002775a0e8881a606457c00160800047080019104e60100120802a73008094801a08040db001f48800640af84004c0e1dd4009e0804be30254d883340802717022320809208001c9009e24814a080184918b96882800536580014054280001e1c3e7400589f0f0c0096080034720ae8881b808000a702e628802a77d164001208157670006808006080841100719c8004081313900033c801209f858001e080c0ef0014dc80121bd278002c0588d000460800e75058254801e0dff38038c0800b57a80c5080de54490c015a,
  0x389cd80006080061104b96481c60800d1303594080de08030fd064b5480840800dbd023ff482720806df700117881b40800ae7001650803602442c00381b181c00720891abd000070808408002ef13b938800a1b158400020801337001550801e94435c002a08002391525408004037ba800061cd6c40060080008306534c80bc12c21400a0081365b00036c82180808891003ea480040b927401c803bf1c000e6d26b0002a4ffb8c00524db968003e080ceed000b5c804c080161b13d6ac817408007ed3f0bdc80c00af524000603309000c20808c27000404805e08004b104d5b0801a1b05540030080058f05a554807e060200002a08016330f20e48022080033506cc18802c0800cb3008990801608060e900bb44813e08009250020b8807401e98000be080850d00078c80c8080ec21001b4c83882ae064001401d174002a0801f0f00200880226ae72c000e,
  0x9621f1000030804a08001e7042e448012080e2c10015b8805e08040a3022f1480441cf864003a0804b850003c080020cdd51d000004807670e630006608007bb45048c801e080078d5c7e588026031aec00a87a050c000c5f41dc000a080051b058200806e08055fd000b548028772fa4002a0800f4f103980801208498f70003848012080008908001fd02362900740800f3115ca90809a361d1c00980fff1400220908329000018868a949cbc00920340100076097ddc003002d99c001ecd0938004e03dc4400740801a87005a2c801c0801b25007464800c080017508002c501ad85000e0806d990002d88010309d0800080800107080010f0108b9003c10235000280804d83001200800c0800d69002898806c2e869000082f7100009029d7a00006044a340160082c9990001d482961922a8003a0827df900033c800cc79614004409a6ac00660822387000ae88018,
  0x41f244004a29a79000821d5df400742448ac000a027330000e02dca4003c08a594d00001c800608136270005f0807c0801aab12439880082bf11800d8080d03d0008a8800a0801df908a294800e08000bf08001190341a9000676cbdc0024085409d0001dc801e476818003c08009230041c0805813a370002a0800d010474fc803802204c061208262510001a881260851c0d000034804808016e1013c04802808075bb000744807205bfc800080800dfd015c28804e08008236e47548046080024108003b3023461003c07c8a800cc08f85000542c50c8001e03cc3c005a08b4b8008c12e4a0007808000954fe910800a080273700e064807e080009d080031d08a1e10026080b83900229480160800cb30140e8801212bff4005c01e28c003a01a4a8005a08173ff00054c803208006b9498c40812c022f7802760800a9f001ab483fc0801c2d00805480424784800028,
  0x1f5c800e2083de5b00009c8014082932100005c8054dba8ec0030080187f0172dc800cd3b154002808030d700078c80023b95580004080009d080015d044a0100060c9bf400780879db700006c801208060bf0071a0804e080011508002dd075c9d00080800fa710a90c800c8f88c4001c0811d6500033c809c7e2094001e0822f370009308042103ac4001e044f70002c0800b5d3c3da8801c0814d530002a08084247a5807bc1840e000c608003e51f6374807e08003779523f8801808032a703b32880380803c4f026f1880540292900006080c92f002d1c803c05659c00160b8920001e,
]

theorem S0 : RSFrame.seg 52065293000000 52065293997752 0x410400000110500114000114100000414410014410104104000000111045010414545404554004550414515051454555454510414515555555514555555555555555554515555555555555555555554515555555555555555555555555555515555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065292991808 0x0 D0 7530 = true := by decide +kernel

theorem F : RSFrame.finOK 52065293000000 52065294000000 52065293997752 0x410400000110500114000114100000414410014410104104000000111045010414545404554004550414515051454555454510414515555555514555555555555555554515555555555555555555554515555555555555555555555555555515555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065293 * 1000000 ≤ n → n < 52065294 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065293000000 52065292991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065293 <= b) (hhi : b < 52065294) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065293 52065294 RSData.cov b hb hlo hhi
