-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999707
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:40:04.277038+00:00
-- url     : https://prove2.me/submissions/f0201e4e-1bd1-4ed3-a650-50622e3fef72

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999707. Every even n in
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
  0x8003f56bbae0806a086e51300009c80780805ffb0006e48074080071f0f90d482226a01300048080028d0cfe20808237a2a4000608029c301be7080200825500022926bbc004402e97c002e478c98000c08023090159f080140800269013f8880461de14c0050080279d0686b480040ac5cfd00000c80360818dcf00022880364b620400021ec26800820841dd3000534806e0800233022b38805e0800119015e1c81e248aaa803fa0819b97001794817401f5cc00300876edd00006c80de08003a1dc5b40802a080038f0446f4808c08006d94b01c48030080769f0045c48018019fe4004e06e3a8004e4193e4002a853b88000a0abb6400060805827022878800629909400380818de7000104803c080314b00c5e48048080143b0421dc806408044f9016a7c80960803c6b016920804e02a06c000208033a304b8808006081154f000374802208004810cb010803e1b982c161e,
  0x800959004f74800e31b650005a08003f5017f6c802e08015b51df10080140802eb7031588808a2b25bc000c554434006c0803d6f00dc94807808d44c00fa080159b0303f0808408212950000788008080017b048fb8804205b834000699f458004e0800e57016d6c802a083518008e08019b1001aac80440803f910033f4805402b7bc031208038dd005fc8814a08020c30b40dc808208011c5007cb0800e080253100119c8010080187700092482d209351b500001081500800b9b001a50804606b4240042080378d0144c080bc03cce8004c08030910010508060080064d00b190801e08055a90003cc806c0809aff00207c8020ccf224000a0739f800145184a0007808015c5001d5080040917091000018800666c5340072083959b000048800208002dd0800649006645003a08012af205500801a08005a7003bd480b408003d1003cac80100e9afc003c080001108000efae108d00c238364802a40a50000110,
  0x8000b301a208803686787c003cc75cb4002a1e6bd0003603d7640068087d0400dec43b28003a020f6400060800b3f5363e880324456f4004007d724009208003a9080047f00a0710088080006d057a80804a554f5c007c04793400360922c800560813823000824807e0828199000760802238b6ec00420800599008e98801a062b4c001cbba82c005c08002a1820ab48028080737f00657c80120a9f80005408006cd6cf348807e0802a6d06cd5c809001bf0c00a8132cfc0072081070b0007c880ce0376cc00581d886c003e080018d749b40801674f2bc020a080a60d001c8085b2080009d085a4c804408078d90003ac803a0816c990025e08068080026b14da10801e01f3e40060081370f0000d48018080018d067924802e02b7580036086be390000e4808c1f2cec005208003df12432080360a0210b00000c8078080b7910002dc800c,
  0x8001510a04d88022b95ca40036083eaf5000048807808e549f000018800e082842f000184807e0802db50402a080720801ce1002bdc800604337000040801ecb000c488026080026b0517ac800a08014210403f8800c080024b06d2f0803079bb700032048274003c05341c00f408029e9008ba4826c02a7fc04b40801d090309548036080a67300bb20803c3247980044b94e20002a0807beb0012ec8012037208005208005e7b732f4801e1b6df8005a5920440120181884001e2851680008080c019000188801015aa88008a080050b0a2cfc802608044090020f8802a48f3bc00240c172c000c01acd4005824dc74006e0f91180028080d5310008b880b00822741001358814a080d0ff00041c806a087870008c0814d5300089882884d2b58039c2e34f0001c08085a9000258801e0800061085df4802c080789501699480242d4fc4009a,
  0x51e774006acf3f7800260800dff004a448004080415901ccec807810fa6400120e41b0005408030d7011f28802c0800a8b19e0508022036504018ec2f4700012080c82900160c802a0cbf48000ca666a0001c356e9801ac0706d003540551680004837c60003c0a7208008a04c40400a80a84bc02100577a400fe0800e090013e88012080a0570008d48034080008307200c807402b6f400520812211003570801e0fe6dc000e08011c50af388801e080118d0c21f480361ba870000a0c0b64002a0800301080037101cea9007a03b1040064092916f00000c80200f347c00820800ceb019ab880300801a350008b8803e08017b30c949c808818e5d401ca0803109000ae885b801a4e800c4080279d0013508002b538bc000a525738004e081227500036c8006c9cdb0006093fd50007208023ad000714801a,
  0x31a3400dacf50b0007e280ffc017e207588006802399800100800805031128804e080016f1c3f5c807a026b8801a808000710285a883e601c024003a08002bd080031d02b549000208006bb1e65ec80060803853008108802a0c0a1c000a03a110002a08476b30000cc80080801bf7005adc803c08000ad193d5481560e4268001c0805b2b0040b081380c90c0002008006552d170080f4080735700169880c8084116b000068804c080023906e5b08032379b5c01180800b47026cc48026080065300b0f08016082dd910000548062115a60002e0802e1f0035648086080019908002cf0226a9004e0807cdb0001cc8028080181d008a0c83ec0c5c5400420801cb70091f0801808001671621c0800a0800a3d0e8644804208005cb73471880300804261000d68802408089ef0039008080020600004608012290cae248026080023907e478832408013d90103a080fa0800e5d0872ac801a112178001c0800eb1056580801a,
  0x452bec003c0804eb30399fc80382b7fa4005e085cd6b000150801a0803805000a0c800402748c006c08004c713e5ac81d6080279b01ed7084140eb71802400814c650003e880b40a8b6000282ea4f00008081cdc3000e80800a0a082400ea0814b8500181880060800b6f072e64803808001d313d9fc801c08002cf08003a900a945404896ed8400e6080070900cc6880540e6ea00016be06a4004a022160003a08009f51a92a4805a080078d0103c8804208006230779f4802a957360002a06b7b4003808002c5080cbc8028053ab400240800d035edb148054088260d000024802a08000132671688008080e8af004a98809a0aac4c00060817959001668801826c23800420de7bc018808003fb2c22d4804608006b9007e188156084b6c500017480d8080013902ae94804a080013d08002e302ad59001c08005ab4b0f00803c080bfcf00160880080800d3d004568800c0800e5d02c420803008005cb219e00802e,
  0x2f2fc003a080006b08003fb08bdd10044080246b040c28800c4b5a5000546b940800060800463065aa4803caedc4c00cc083bb9f00036481cc01c0740182080009d03e710800a080033d40c7348044bbb40c000a080074f312d20800e6e893400160823be70005b8806201f00c00b413763c000a08a0acf000018803008000650836588026111a64000c3fa87c004e0326a800b435e4b0016039369002fa080062b16f01480060800fa70cf2708018080064d23ac608114233f58001808011f50a00f884bcc00510004a0800ed50ef08c800c080085d498d4c801e080017f03d5b88054d4b600003608032b700070480280800eed1e363c801494aa7c00180e17b4000a0803daf0149e88044080015143b6b08040080d7bd003ab080260800d2d001f9c800c0803f0b0007ac801c3bc0ac001477d554000608451fd000100805e0afa040032080023b01d2608046,
  0x84f1880090075718000a094282f000024802406c774001808012b90cd59c8020089e3a100008c800a040e480002296bdc00120fb1d0001e213914005208007c9033ff0804e08000f105c90480180b0f4c0006080771d00043880443066b001009bd2d00036a60d64002016ec5c009007ef140022843de0002a083fd990000b4804808030ef097884802a06559800067ba6ec003c080007f4af0c4800e08082b10079888006080082911284480827c30f8023a2ce76400080804a4500059c802408002d70c2c24809a0800ffb19b7c8800266c1b400584fc524002008054f70185ec80ee080263b06544880180809fc700178880a21f90a400420802443014eb08486080035f59ca3c8002080013d27e660802808003cb00c5d08048081227b0001808014080008b1236c8806008008f5002888800c0800065056680803c106dc8003008018550030b88072,
  0x8a0880054472d600042080025f0109ac800c080517902114c801c0964c3f00000c8084080446f012e1c80440800065d1b18c80340801da5006234801e08006bb2c2e78802608016a907990c8046080004f08006b90496810020b089c00004351be8001e0801b250033fc80b408077b9009e94800e080577d0106188064708f3000180e5680003c08f7d7b000018804e0801e0b008ebc80120804d8d01be58805c0b1710000c1416e807ba08005d10043448014080275502563480ae080307d013580801c0975d8009c08002ef06b61080180800829004da0802408036050005588024080efe1001dd0801208002330a4ae48062070a080028082f94b000348806c080092308874080060406ec000808000c1020b04801e08026cb000928804e566a440034082c9470001bc8080c19274001808227a70000c4801201a830004208004250596848034081546d0024cc8020080aba70006748444080bb3d006794801208110830001e88390,
  0x800a6f13d1d481985a8b9400600239fc00a8080175d0d3a7481c80800527d32adc806408000470326348110080139f1c73fc800a08000b308004a3014dc10026080a6bb0016cc804601f00800980800115ae80f8805e08048010004bc801208001990751c8803c6eaba0001a10ed940016080010706d380804ad212640064080033702b4dc80360801345001e18800e08038d700fc5c8030080319900498480dc080220f083e8c85c60896a1f00009880be080006d080037104f19502ae1b4060000608008f500260c801c0c5934000c0802e2d05ba04802c4096ac002208005170045a8802c08012b901f5d08030080266f001bd0801808001151ad2c0802e1016ac005404f20c001a080172302ad2880220801f49003b1c80320804d0500d420804e0804177000f5c808210cec0002601e1f4002a0800f5b0011e08016087ab450000848006708bb80054080010108001cf0bcf4100740800ae7899e78827a1aab7c02900808369005bf4831e,
  0x81003f0013b08002081bc61000124802e080999b0017d08032063cc4017e08017e90cd9b0812c1644780152100001d0aba6484d8080b47700a6ec800e01b598001208006a300eaec807009abfc000808509a50002448046080075501006880aa0c371c0018078fac0018080244d0241f480be1639680018069be8002408002f9004f80802a08001e708002ab009c55002008006a100c95c80c4080614b00b0dc809c08001b100884480c204f6b8000c0509b00138c5e0a0010c0801115178248830e0809cf100028c803a080420700052880a83f31680278080410b052288800c0954b0700002080420801ead00ea2c809a0acf68007a04d5dc004002f34c0036080049300b7a8800c0801b4f0b8a708018128dc000064eeb44000eafa5180028096e5800a408004eb03ff80801c0800161080035b011aa9004e080b6390099cc8060446dfc00860804b43003220817e402b94026c,
  0x8003f12def60801cd5646800a208000f1226884818806cc4403543aeac400280801607008454800608022e10a5a5080500614900022054d1400da11a4a800580804d590027d8809e0232040066080030519208080460813ecb000d5c807a0802fed034900804e2bb484005a0800f290032f08190080025905aa50801e0803085000a8c80120800035057930801a2ad9f4000a08003a102d678805408002d7014040800c3a74d8001eb3211c0066066ae000b415c288003208033790036bc802408002f508f6bc805e08005171509308048cdc8c00614096488007008016d90092e8802ad5ad1c00260580880052080026900a8cc804a0259a0000a0807aed004cec803e031790000c0803d730010e8801e0804dd7003ba48010080580d00036c8014041414001e24d1480042071204003c02d1fc00b81746cc009608048cd0042608048,
  0x1f5da000460801051001d648026080016700b5188072ba0274001c0801e2b041ff480260b91e0006c080244304b808800a08000c702a11480243e60dc003c08031db0028a480260806f1f00d078808416da2000542319580006034ba400720800dd3034c2880102186280008c9a028007609251fd00003c813408009a30165f482e808259ab00007c817a0801aff05528080180d8c10001c1cb558008408075fb00081080120850c5700009c802ad863180074096410005408016690084c8801806fed802500800b29007ff88116080079d00a024802e0801d9500759080080800d5500652080161d8014006c0804a0f005ed48060990774000608413b300033080ce08072070003d480b2081558300057081ec0805171001518810208008cb0278dc82700977f1d000024801a08002ab005c20802a0466f400180f99dc003c08011e720f48c80220800ed5003420801a0803b5300055c8006,
  0x80040f0072c481b6880b38002e081e1bb000c2480305dc444001a1800025064a18800c08000a708000e502e901004e4b5e1c00e20fa1a000441795d803040806601021330800608000b303e1848032081a9f90000a080120803b390004648016111570000e080065bcbd64c80180261dc00245a8dec000408058d501e9b480920454d00004080134f03e388802c080080f06f670802a062164031c1dbadc00ea8049f00038080131900bea080188825f00094084d2c10000a8803e0807dad00065c805e7c857001461a015c0004080a18d009f6c801e4be700000e36ee84002404334c006a08000ef205fc8833c08046df001410822404d5a800b40807e6b008660800a1e9894002c0810ba900040c800405115c001a08004fd7be528803c345b800024084b64100011880580a9db801a408118db002040818008000e902c7c080260ace7c002a,
  0x2d280400101194e4006808003d1009b5c80240800b510babcc805e3b57a000061b00cc00325183500010080135d04c470807801aa6000b08e90400066080075517efdc840c081061f000c3c803810bd94000a036ac80006757254002a081333d0001388008080161b0ad048806602f2dc006c3b08e4000c0803fd3005c8c802401bf5c000a08001fd1b153080d20800da30010ec801e023d300098080008b027740801803db1000ba1dafc400360800eed001f10805e03486c00900f834c028208003e528cd10808c9ceaf8000492b470000e05009c0016080016f010b788038091266f000028801c0d344000d405160800300806c6701bf68801e088a5bf0000348016080029302d870804a080335f01c25c8018434614002a0f5348000accc1bc003e0831cb1000068801e08095ad0004848238099ad40104,
  0x1de78009636e7a401cc080546d0002dc81922a111000c80801f0f076700801c08171df000b588024154680005a0c084c000e0ce6500010070590000e0801a4d000874800c0800c610029cc80160806b89002130803e08015910550e480400801139000dec802a08248e30001e0803e033de400f651f0f8009008000a313d078805204e3240026086f505000178804e080246b0021ac803002628400be0806aa3012030802401bdf8006824a52800f40811939001710821801da40011e087e2650001148050080850d000ae4801e01a138001e081cce50004e4818c02cc2c011817fdcc018e0808ac700b228803c21eff000dc081744f001398801e020bbc00480802b55000a14800e1d4e500028084b45d000060800608060e9011db4802008256e100040c8058086ef3300003c8008080097100a4e480665fec18016020fec8002a080c4330001bc8350,
  0x802d6102778c801e1aab40003e080eac7004c7c801c08014b700672c8086281d80002e397b54001402806c000c0c5ddc00340400d4002409a9fed00000c801a080b005003a0080f00823fbf000160803a0802027005d6c80440abacc001c08712bd000084803201d0c80066243efc02ee080007102ed60c01208003d11073ec800c08038e3006d9c8040084d4e900006c805008069b3002a64801008010c102a6fc804e0810fa3001db880360c4164030c02a204012e33675800fa22026c01c8080026b1cc53c801808cafe5000084801e2ca018000801da28001e0802eeb00139481920800fe9006728805830da28009608005650283bc80aa08052ab0005688006080dc9f0009dc80ae0538d000840475d80040723d3800420800f9539921c80868f18180010080eaeb003018807401a95003360810c9f0028c4801e025f48004608661850000848092,
  0x8069e5005608800a4d0d840006090288006e02ce64003a08e5153000018803e08000ad015f8c81082ec984008802bb0c000e03b5f0026e0810391000294800208007bb01d0f08034081d633000468800808089fb00d4788058080224f00c19880200802fdb04f018801e08038c9005b0c80a8bdfd1c007808101a5000c948156d2f3a0044e080033d0931bc801808021b30dad0c803cd8e55c002a141b58005c08018eb002930800a0801df9002fac804208001a508001bb01af59002476cad000560800f17002d14802208918af0000c0801403a3780004113b500036080729b000a74800808001cf01afa48022082913d000990804a1ba3c400420806a8d0036c8809a03813c006e080368b00846881420c0954000e3a287800640805d05006240806e080c4550049dc818027dd4401b43cf05404880805cd10026cc80820c61f8000606f8c4001e3110a00012,
  0x1af69400de04f00800d20914ac004e3da568000c08009050042608038235250013005445000320800a75002fcc800c08038e100567480064af218005208003b3006594801e08007f75ada8880260ff8fc00300802185001d148066080142103e3f0808208001cf3bfa9c80d201dbc801b21c61e402f8080026b0065dc800608028f700070880021480e400a07937940014072604007e02270000ba019edc00ae052c30005208004cd057d1482520806ca1000b588158080025700af18800c2256a00046080485900111c802a04764000780800107080067f00e9d10024080013908002d701e94900361b750c003203f4e8006c0800b99142b20801c0800049080009d03b569013210bc3c0468034344003867fc840024081918900011c8006081a8f70009b0801c0818c9b000fd8802c080299b0c6220802e080c6b30064ec802c0821229000584807e0362f0003c,
  0x80457701d61c814c0800b6f02401480820803541008448800e0a197403d6074b80007a0c7343500000480e80802d4d00eae4802c08000c50800107094b3500065d22b800880802615094458801e032b2c0020085ff7700004480300803445015964804e08005e7002a1080405dee50001ec2786400261eb10800161b840c000c95de1c006218104000e80801159068cd080303cd350014c0304d80018080fc29001778825208054e9001b8c8442d30e60008a046e9c000e255eb000f4080c7ff001908802a08005e7085c1480140b45b4003a4c1988001e11d5340020081302b001b948018080017f00b884801e01f8d000b4080032b9bb3188028080015d02f088800e08010f30012a4806a081f675001008804203c5dc005002597c00d2080297500bcc0801684e39400a8514c44002601cdd802020801307015f24801413d5fc010c,
  0x53568001e0801e7102d81c800e080a4590051d0800a0800c6d0f80dc80e4080017f05c634800c080a6510001ec8066080223913e450805409c58e70000188042a6722c002c0a744c008e0846f750000f08054081417d0002e880800803fad0008a8800c080788300e05080963f2dec00122ffe60001e080bf8d0038b48114081e72d000134822c0802851000a74804208001150b18a08018081857d001530805408008c31843f88078092be0f00001880540801ac90008d0801e080da7d0001d4818c081345d00258c82f00e581c003a0805f7b0005e88002095704004e0eced8004008016cf0842b880fc8040900060080009502dc308036824454001413966400060806785000730802808007b51a040080083cddf000b40763a800180801c19000d18801ed501ac01ea171d6800aa0a117c0024080052947d314804085dcf40008080f01d0012d480520805fb30002b8802603302c0124,
  0x916cc004628165800b41a865000447ab1a800041a8fe000080801a4d02779080040c0f48008608075fb000374800604e13001660875b4b00009c801445d63c005208001cf1a7918803c4197600078080017b26ef50801a39461c005a089c8cb000028803c0802f510117b0805804bde000f60800713d1b314801408007c94ee02c823a1982f8022e0c43e4022208005d102268880340220b0001208011a70011c48032080b6e1000598804c080154334ad9080180e46000084218838003608010211f722c80420800083c01188802a080980b00078c804208005ab02dab0803e0819b250011e4800a08976000025906cc00067b4e70004c378528002c16e9200004080bd59005ce880b401eb70002a0807f8700417c803c0829fa10009b48114d55f340078161e4400080805213012e9c80f04598bc047abc9ba80040,
  0x60dcc00040871f3b00006c80021458a0002256751c0056b7e2d00024080026b1a77288036080005910612c808a08129fb00033880240a3f6000460b400c002008013930a335480220815f6b000ab081022ee53400d4080b6870001dc8432082ac6b00010080c008003f5093f80831e2463d4002a27e4d00078080010708002090d660100640827d8b000528802a081802b0002c480320800071080017f027c8100666510c40022080067902073080060803707033b7c8006adac78001e42bcc400082234e4004c08001b71bbd6c800608000970215e8802c4d9fb0002866aa40005a0812cbf000e7c80360a062000b6080008314dd0480340891a8f000024801e3b84d0003c037098003008021590313f8810208001e7116c7c803c01fecc00c8081c85b00041c80ac242a0c00f2080024106e0b0844e0806c5b0054548012022770017a08003fd05a30c80440825440048,
  0x80007108003b302a8dd007a083898f0001a88016080247d00105c80260a92d000340ce71800064a33dc006c08010f10d1a3c800c08648b900003c80c613c3e0022a0808ce90019cc8120080120d001e14810c0800e59008f94826c080017b0149a4804210d1e8001e0800d3f4a8ff4817808d79a500003c80e0080004308000a708ca05002e0802287006090803c14abb800f81f2178000408057c5001320809e08019c706f98c800a0800a9f031290804a05822c007e08003fd080044300c08100667e433c00065ff0380022080336700171c802a7c6ad000183aa760001e0801c991b3cfc80840fe4fc0044a20be400167df118008a083bfff0001bc81fa0805b4b000a60807e4f897c001608e59ff0000488020080037774e1c880ae093cbd700003480ac08019150223bc808c0802cdb000d3481720800175027b28800c100002542d23080380d0dc004c608034c9012c3c801e21bad8000c7493a0001a,
  0x800c2f00749480a8080142f000b34807a08015b5002e28804201ab9404c808ebf1300004c8024020f6c025c08032d102310c80c6aef5b8001e0801d7502dda480201300dc0024a2b6ec0012349fd0002821eac0001a08014d50d8b848064080202d007cbc801a08000fb02dcd0807005ba100006080a033001bb48024080020b623fc48018023afc002c9ad11c00a20921da700001080240b4f280028080009d0a8d68804a038f44005e02c9b8000c01e0f001d63dff0404e408637c100009c834808009fd09d644801408018e500469c801c08009a90050dc800801a4bc003c0944cf700001c800c08123e900049c80300802335136b5c80160801f51004b00803008000b32172608002080044901f07c801c0806b59000dbc800c080a6990030fc8026080085fc67600802a07aabc0030080263f001814800408001b1047c4c80660802ed308ac188062080156503bf8c800608084250005388016,
  0x1f770002c080023b028aa8802808037df034fc88014080110519cd80806a0804de10003fc802a08000d308001192452f900320800ffd00480480780800bdd0054d480d08ef7c4014c0800c950125bc834e5f0c50006a081f29b0002c4815c080569b006fb48198080023307883480e01e176c008808001f735f82c80080800ab5001f84804808f33a7000014801c9439a4000208000c108001c10b83a9003a080147100995480202ae554005e093c11d000018806e06470c001c1e95640042080475d0045c0803c0803c110122b8802c08026290015b080c4154ea8031a022eec01b40800133080015d021c6d000608150a7000e4080540812c13000c1881a00801f9100180881a845b4a8006e0812d190000d4802a08014b1007f58801c08063ef009d2080180806ebd002370800c087b58001a44aee40022082b60001e08044a10011f4806208009f500b3e08028185df0000c08016bd01606880c249826c004609911370000188006,
  0x11fdec0228082071d000ba4835a05cb90002a080486b01dc54800c080a2bb002b4c80102d7adc001e08cb297000048807e04ab2c006c08000950507248014080bc3b0040cc8046c7a28000440241a80018080518f01a4b88010080007f893c58801e08015b515d7048008c3e194000a52f1b8005a029ae4007e08005f31a0e38808008584cf00003880300805c4701e0c8801c321000002a3ab18c00ea080314b00058880127b516c000c08012c100a34481080808243006ffc85a01b722402be08051890004b080085608c0003c0800529005e488004080074500d440800236090400360802903025ab0805408f0a80034080065b0078c0801247712c001a469e880010322c980006080068302aef4805008009e3005384800455a16c001208005b300387080bc0301d800303c9398003c08000f101ef20806023bfa0005e09b95c300000c802a,
  0x1f638400e2107aa800a4051790006008b190000a0800061077334805499b6f4001e08029f3000a38801e086654b00005480384ae864003008008ad4e5d4c804c18d11c0056080028d1fea18800608002e300cb5c80521f6b780006652af4002a08005fb03c438806c0800239c0c180802a080035f010914804e16761000480fc300000e0803cbf00d88c80c608000719971d8802408272e3000bf080fa24423c01760801343002f50813c080058f0198d881c2080144502382c8294080041b0059dc80b00267f40054083f28300005c800608001c12b3138800612db94001208e77ab000038802e08006a1022bfc803201c288002e0802635006fcc800c0800b51070bb480300800f07202f74802a0845f0d0000608008080008b35e030800a1085c4000e08b1e000182762b00006b4815c00543006640078022034008208026d5098e388042080307d05d75c8338,
  0x25bb400428cc2c80002080008901f70c801eaa76e800781d7bf800280808ab50027d880140800ed101c2508040080015b22041080780806917001980806cc99df8002408039eb001da080180803067027d5081a0080205f0025108040080bbb100045080080800bdd00136080301000035caf60080220804d33001d0480b0080300100511c80f009232c0268080025129de0482a23c6f880046080122b0019ec8002042e7800040801e8f0008d08036080076111b38c800c08002772d0834808608009e3002ec080300894bd90000208124080033701438882060e182c01720800f29001fc8803208010690270348118080992900098480200363f400d8271294004606c8b800080656380022082512700042c8020080142f001244801e01cc48004608231c500020480380b8754000a08021af0119b8802a115f2c00a2493da00146080c4eb001b4481540800209673cd481ee02a01002ca,
  0x800abd003c0c801808cc7c00480801b37005424804401ce140090cc8b64004c0801229006a14801a0ccf9800640817843001800806ebe34ec004c99fffc003e080637d000830807e095d4c016c08113ef001c2c80420800ab501bca881c2080041901731c839082da0c00180801b3b0055ec80087f8ae40046081a8cf000d68814a08001df011d2480260801ba7000de8801808003e500dad8803655fd2c003608002930128208048080028106bcf080100800a75878f70803cb2d928001e269d3c00081a092c006608003010800445013a61006608006c500b9d4801c080025f01fe3c80500804d510025e4811a08008270039b880ba08908c006a0810edd000600800e1ff67c00aca4fa9c009607c920026a15c84c01eebf663000940802d1f007698802008001510543b8802a0268c4000a0801d3902c5e080420806dcf010dc480b60800d4f12d8d080423579bc01a8,
  0x8021b50a7460841008006d31f3e40800a0800aa916a2d4801208068bd0080b8801e080043f015fb48024082170d00006c801e0813f99001308804a7df62400465207e800080800125087e38807808021f5011698804e2608e4002e080e5a30002708018080003b105d80806e08545ff0001648022080315d07caa0801e58650c001208004cf015900803c04bac8000e027dfc00d8794744004e09fbe0000a03fd8c0032100009703e04880840827f350000a0803a930e4c012c08016bd020c7c800608001af01792885ea0ff16c001008399970006e4801e17f238001a0abd24001e0800493008408801c091530003284f02c00a20935d79000028800a0800d550d7d84801408012d1002b0c8078531e5c003c08001df03d34c80a80801613014b3c80102febfc001221483000a20801a8700273c804408005ad00cb14804608014cb00289880443eea90007223c3a40028,
  0x8004eb0031208030080010108001b702a3c10098080c4cf00031081080ab380023408002bd299af88330082bb550000588034167790009015dd70001808009f508400080240805dd70009a88024dc569000300efdf000200800cb9005e1080ca5e470c002406009c002a08001eb045ba0803c02a288006266365c007c08012af05ac3c8012080b46b003f48804e8c016c0098085381f00017c802a0800287c9fa58803072fbc800160800c6103b63480240801afb00474c801a1aff20006a59e7dc0012024fd80024080062b002fa0803c0800d4f07d388801808012b50090488024080082900dad080386bff80000a0805e9f01b2c4801409e0fe50000148016085017d0001f880620800167026ee480660800edb0018f8800a0250ec00120800aab003930800e08102830016cc830adb46e000b6210d6c001e0800b890104188004131d90000601b84c009014c2a40132,
  0x8013df0012748094091706b00003c800c08002b3080035f00543d00080efd1c00e45c816c00ea080043f05f278801c08006fd037500800208020650a50348034d3419c004e034ae8004e0609b4005c0800aed012c44805208000678af00080060cfb34001e038838000e0800757012094801c085f2c00440803ed70042a480120826df700018880720800377043e5c82760801a87001e98831808000e3187148801c0800c9d111180801403d318002e04e9240036145470001e81d86c005a08004c13c1b6080064bcdbc00320e40b004020bcc86f000004806008000e5080013d055c1d003c080121d09f1648022080010701b75080963f1ee4004211c100001808d0dd7000030801e02f30400120800853008c1080500be9d00006080098f023e3c80040803fbf02e77c8084080de970039b48090154f740020083bfb300051480300808ef700b4bc801608029a1011508803c08008f90055508018,
  0x66ce400f8050e9c017e0800599088b4880124c926c00180800239167a54801a090fb000541803b8004c080107902a7b08026080052f00644c803404b564009608000a724a950805c0406880030373a9800544d6810007808192a70000e081aa559204012a080d0ab00040883ce081efe50002fc80340d9efc00300579e40038199964000608033b9000c38803c1693a000780801e25000ad0803a080316d049dc4801a56f0780022152ab4006c0805455000384801eac1610003e04b0a400524d637000060812c8f00021c8188080ea89005774804e08000df08000e51f056901060807dbf00024c801e26d690000c080001325c878801eda6eec000817d0ec0076080222100078080083b1250003cbf8198003c24b680004808032f3000b90821008047b102ab3085680800503003f00800c08001b72c89c88044080fc6d002aa0801e,
  0x8030ef0006208060084f9690000a08040c1fc200044080a8a90052b8800a080fa3f0000fc8114094b3b700000c80200854c7900008c802208256b70000d881be0802d8900053c80720c2918004c080f89f0001e0803c11b54800aa2306a40022082650000e0a40bc000a26b6e00006234c0c00440815edd000bbc8066039dc0000401c4b8005c0800d2d051b808064086bc8001e0818d9d000c6c804803048c0026080a27900046080700800b2d00ccc0804808107a10001b081a008032f901c750804e3acb8c00280736bc006004c35c006c08095b100018c801a080ece9003ed8805a0800509014f2482ca0802cdb000c108210022330001c055a88004808001cf011d78806808000f1027148814e080023b080029500f62500501703ec006001a36c00280b61cc00182eadb4000c0808ee7003e1c80267df5b8003616258c001c08001eb00ecf48048,
  0xac3204004e08079d50008c0825604ad84003808068ff0014cc805a09bc9000464d3f04002401d40c00180836131000084807403ed640004080233500101480aa04875804c008001670172c88066082296d0003cc815cb14644002c1283e400420d06d8002202c99400385657fc00160801d3511f6588020416d68001c041fd00014a5cd4800883901f8005a080011b08001a51f7f650006080e8510003a88044099f10006008280ab000070802208007452c28fc801a08001fd3dc3588084132590001204c094000a09c228004a08002bd098df4810e0805dfd0148a881021bfe540058084f51900039c80ea06474000121f68b4054e264100000c0804cfd003bd8800c69797000161497b4002404554c003608017770014708038066f800016080103d11993480620817671001e50800a080004707c95c800e,
  0x80863900273483c00802f0900334c801c0800985063f9c801208007730056e880180826b3700073880120d7c94006c27659400c8080266f053744819e0a1201b00001080520800d0300957c804208000a308000d301e619000c080064d06a4d0803807876000068640c400a008002f5064c5c801a66512000a008000493c88e0802608018d904e2248138b6c63c00ac08000670c37ec818e0f45b000e8080019901476080300800905033900805008074b7000aa082141afa780120080055dc0244880b40802ec10011d0800e05804c003608103db0000f88010080009707f15880aa0800577006634800a080413f02ec8080cc080aa3b000858803c12a830000e415c4c0066080099b01082880a6021da403e0044a74000653887000180de740002e085104100033c800c08010fd0655a4801402740c006c080210d03125c80dc0800683310f5c805c0802fb300a5dc80780b1814001c08018ad002ebc802c,
  0x11f654005208009ad07c470800e02cb3400046fb9940144845034002408010790572dc807e080006b28f1a08042c0051c000e117f80001801ca30000a0805413003ef4801808258650000e480d454cca4001e232fb80096080363505550480400615b40042080d99100010880740dd9500190080035900a410842c081186d004518809613fdc4000222e778001801ef5800240802c690005f08022080283f00dbb4801208695f300010880320810e8f0003ec80964fbda8007e081d9f5000b6c800401dbec000803b54c000c08009f5292b2c800a6a8048009c0800b03001f80841608015670064e48058080058f237ccc810a06277000040800fb500112880620803841018bb480728bfb20001801fc100004080023302a5288030081623500043880540803ec30043e0801a10246c0040028d1c0026080017f50cc20812c06216800d2,
  0x8008e19c6cfc8036080001d080008314b801007a08010af00b5548166080065317cf4080384ab630051cb92408000c0800359026f80808808058a30289b0802a086490f00005480120805abb007f08800e034964006408079cd014ebc8068081199b0003bc801e080ace7007f8880480a359800122425b40004096368d00000c801e0800ae700cf9080b00333d001e0694af0004c080058f13c21880420849a7100003c80020806305003e90804c0804393003798812608ac9ed000024801208002690b74088026080e357000454800c02d244000c0fd6f4006408008dd61b05480300829dcb00030c8086080062300d748813c1b9ae0003c0800565a47888802c080c6850002f0800a08002bd026b2c800e080142100356080ea08358b100004c82c420eb1c0348055ba400784316ec005869f69c001a0800455008ea080dc08003f100aea8801e1edc5c00243400bc008608f750500003880280800a99017448804a,
  0x84674100006c805608004431396408100068c4003200800595d43c8080a8080c92f000610834ecb1c14005a08001b701016080100800fb30765c0804411d6e800243a51f000589642c0009e03965c001c2549f40018080023303b00480260819c39000eb0800401b9a8000e01d404002808125e7002a3c801e0800b47032b2080500871af1000100806a074f1c010808005171c32b480de112ce0000c08001d301e2e880c808053f5000698806a7bcc8401e691150801620833aa300009c840808001c13682ec802608285df0003c8801e08001e708003010090bd000c0a6d9c0040095244009e0808747000268803caa7cd0000c1cd8b800727b36d4001002951400120801e4f00441080020500d4005808030a306bebc802408003df0049448002080009508000971026b1001211480c00247c601c003a04fad000446894f800c0094d08026e,
  0x69ccc003608184c90001c8800c080353302aed080300801127007bf0803c1f831800d8059478000e36a69c00a00a3898d00000c802608064030087a08052080b8f90002048030042aa400300b43b4000608019db21e7f080380800a9f31f9c0800c0801d8705b9d88064080abb9000de0804408074e7012ef8808456d590001cada7c8004a01ff640082080215b007380801a081b59f0016e4803a08000292d0ee8801e042d14003c080c72d00888c8182080040705bd20808294cbfc05cc17fb6c001e08011d147e3288028080015d0800481010d290054245550002a0802d1f002934800e0800427a5556080c001a860002a826bec00100807673000324803c080029526dbac800c02f88c0018127ddc001a0ebe3800220847d4005a080023301a1008090213ba0004a0801ae310010c8148dcd034003c0800c410084e4802008273ef000224802a12cfb00022,
  0x80364f00b140819ec2aff40042035d8000241bd6780120804988004202d314002a09dc60003c8789a800644bfd20000cd803a800c6c2a72c00b401c41c000c585504006007572c0020086a98d000104800a0800029780f7880200815c8001c080132d1f4af0800c055878001a0801a21002974800417d27c012c221a0c002a08395cf000090824008003a987c7b08116080a40f00025c8010081e6910013a482f4080116f2549dc80720800f6700328880141450100022075cb4010408005bf5c248c80160830df1000348806c08038d70016e08020019fa0003416522800320802d71038e9480240846e8f000034800608b7c000960802615000fa4801c065154001208007610025f880bc0812a4f0003408004080f547000c78802028cd980088521868047c0801bd7007bd083120816a2d0004ac807810de240004,
  0x5fa8fc00780312f400700802b8d001944801e080161b000cd880020257fc0024080bbcf00107c802804d1840002083fd0d000058803c3e21b0001e0897be500009480a8080351d00062c80640b91cc0044059b24000c09257c0046080014b206bb080080805579001d80801e080aec50003a4802227a80000600507c00168044af0015008007b500909080740800a970030e880ac08002cf106ef08026155dc4007807141c02ee18e7c801240800a7f0247b0821208003d103617c802883766c002001b20c006a0809b2f0104288002080013d0231648094021084000e0803a0301e5e080060800af1002abc807230c95000108796f0000201e9d4001001b5ac00380800277007c7c809408009ef33ce7c80304f0efc00120dbff0015e3e707c001608000670513d8808a080ef71000774816808a4f810000248140075cf401c2,
  0xe5fec001408027b3019f648354080052f003644824409f20a300000c8024064d7c002a0803ee7037aa08002085cecf00010c80300f7e04005a5250f800480a49d8b00000880dccb7cc0001e035e8c0030080060d010a7c80482bb8c4007e140a4800fc080006507b6608014063c68004031a2c80030b42118004807c1b80008080042d9ba51880fc0807e6100b98080e42e56c8003008002e7017188802a0868a770000d48016025ba8000608064750006548066080003b080006ba242010096080240b00563480240800c070135cc802c0f5854000a0850e55000120804e036c54004e3eb008003e58fe1c001e08001e703b830801c080160f013e78812c2e2ea0052e080884300098480e6140608000ac7e93c001a0801051559c90808e0803457004ecc801e080017f035aa8807abaea5c002208019b503f960800e07982c004e080084128ddb8805a,
  0x20d06c002a0ca1a000060dde140008080136d008464802e07a2f8003c08009e308ac90816408057e5007c8881ec0807a9b000c5082be608d8c010e230588000a022e2400060800679152c288054483f90006c08000f109f468801ea7e92c0044026f5c001c04e3b4003c080bfe3004e3c805c080215f0162ec8004079f1400bc825754005808046c000c4110240060080026b005e14803e0800623005758800a0800059080016f11745d001417f32c0040164cc4001ea1bd700102081a17d001b9c80120832c81000078807808001fd01f9c8800c08000d308003fd016c810042cb4324002c0801f8502bf9c801c723594001e0801319000ff0804e4da114004a02450000c6081ca2100053c8028080219500362480180800463032f94805a080358f002040800e080041b08008dd003b15002a080015bb71970804ec022e40156024ba80048144a4800b2,
  0x8121930002c8811205b5fc0264080016108001a301f1dd00cc080e7610004a4803201b250001808006790247a08042080129700bccc802e0802861004440802c0807be9002398803c080cbb9000f708006080a6df00287c802428562c006c109684000a0802b33008310805c026a98004608530510000b4803213cb58001808032d1001058801807df9800de1aa964006c0801b47048cbc8132025310002e0800295071d548012021870003c0800ce5005b0880cc08020c3000a2082a8098d70043e9220b4002e0805111001cc88012080e749005844807a0965af1000020802e080078b01188c807208054b300cea080120801ef7157f8c80780a16040038088e31b00001c8034080016108003b900f99d0014080015d00a7bc8052080ebb1001308802608005fb00498480762fabd0001e0838b0f00057c8002197f300016080028708157c806608003b30f2598801a39556c000a04c770007808003730ce7c08066,
  0x1b7d400200800829467864806c08001b108003ad0119bd002406f524000a04bc780006080079d062124801e08000d30dc410816202def4002c720d2400f40801d99023a6c811044ec04003608003fb0657a082220800a1300436480d60acef0005c08002950142a8800c0800d790088a0801c0345a80062074d040052051540003008006fd085ce0806e080021d18bc0c80b81f11cc005617ea180028080833f0139f88054536370005c08460800640929ff700003083320802bf902e36480d208260290002c88010080ad5d0006a880060802753023b5c801e098400002c02324800160800b9b0017ac800832014c00a0050e1400065f59200038040b50003c080136900a4d880b212dac40234084c97f00009c80660800a6f0b6fa080142d252800825740ec0092080007f02aa3080e80804d8d00858080e408010af001e7880300eede80050,
  0xd6399000460808c6f00030c8032794960001cd9837800540738000188080d0150012d080a667596c020c03dc2400360801ea10007a080600e06200030080c5510002008052081f7d500138c80620a6378047a027f64001602e9c80030d8df08008644fec40010080a04f000d2c804a08010a3006ef8806408a10ad0000908006043dac00963bcd780036080033d01afc4802a8dc708001a6738ec0040080154300b6ac8018080421f00183c8068080062f1d871480be080095500346880440802cb3000be080160d6fa400083035cc00783354dc0028023e74006e1b717801c6080048b0f94148044acb79c004208003b90068f0809a0801de1000aa480f80801525014b7c81ba10d2f8017c080adf50043a0800a08005fb071b2c80780800f4d010ddc80200e0764000415468c023a0800065041ee0801404f5980046,
  0x6e062800020801ac916d1a48016abc918000620c5bc0042081eebd0015a880e4080064702c340803208040a3009aac801e0237e000602b55e0002402202800401347a800e610c6e400dc08d66cf00006c804a5df8800058080148d04e9308020080005914cb1080b20f12fc026a18f2e804700801bd919b9e880040800edb002f10805008089db000d9080280800043166080802004d6c0002848acb0002008016d300d030802408009250557188084080007f24ed20804605cae4013a09a4e001725d6144002c0805437006fbc8018092ca6300001c805808003cb065b4480020800905008e408028365df000aa080071300d18480280800b2d4bcad481e8081eba700044c8078080185501804c8054050584000a0cd950002608017ff001ae4808a0800e1d0f3c50803408069f700b358802408017f301ca408078080595700a4d0818008111fd000d50800c0800eb70014888074,
  0x80115f01b77480300800d2b01dfdc804208012c144524880140805bf100305080103e6bb00002080391d00534480100800aab102b34805c080132d0056a481b01f00c4002e08045ad01b3188038080463d0129b8802208000fb667f5c805a080032b00b370802408000efd12308801a129044000a0ec40000540800871059208804a38b52c001e084a6590000b8802e76ed2c009e2d2650006408be83700001880f63157ec003e0800515036ec0805208019b500c3e480aa080079f0056a8811a080008302f234831203ad9001f22a1ef40168025f7c00ac098e2c002a08006c500945080120918840044080671f007bbc8052080006105a3c08026080144d0dc21480cc080010f080015d04a21d004c0557ac0084080a4c500c3b48036859290001e078804001e06a66800060808edb00738c803cdd38bc004a08001f31799c08010080c18d007260800c15bf28004e0801ad501002c8012,
  0x80c01100450c8062089dddb000080801c080ba79000438810408027c1002bc080361eccd4004008009850173ac81f80802db5048f9c815c083bd8b00029481d408027b301232484b0080809500084c800c08011ab0b096480020e6128000608009050042ac802208000d309e148800c43266000380802e3300055080162576340008080e80f00080c801808003ad00667c8030081683b0002ec80a20800209080075100d1210018080058f09f350803c080cce900209880480814225000b18800c08010f1261af0803404a41800500811659000478801c08007d305667080200817ef90001f0800401e108002c0f69b0004608022a308022c808009480a500001480362280c800180800cb5081e08811e0802063001aac80ec08013af06b314808a080022d01a320803608092cb000afc80a002982c00260802c390007a88018080006708000c1782ea9005a2f3cb400c408006ad01235482fc081c5130001fc823a3268d00190080102548609080a808011f500b5208012,
  0x1d9d1800a2080020b155f4c814a08003970e32208024081039f00097881100d4968001caa3100004a0800eb918f094804e378250001c0743e80042080e7df00015c80740800bb7344b9480184f7c54005a14e3e8001e0802b6900091480a60801307407040809008fe7fb00006080180802d1f00d830800eaf3c6c002e0800061025998802c81bda0000c062f08000a01bdbc0090080d87300426c848e08001cf080024b015209001814b598001e111fc4005405a6ac001e0801105085618804c2169f000481bfe400140087dedb00014082a0082dc470001008010081242d0017a0801a1e826c005a6a8e180042080051b2f4914800a08e9e0004808003cb02cd90803e0802e9308435c808a080003d1757c0803a0805a1f001e3c8002cc1f58001c0800971008610802a080d01f0003cc8026080057702729080640292980018080398b007c08804208c9c40018,
  0x32474007008097eb000c248006080037700e388800c08001b101284080d4080238302b9d8806c080083f7b99408082033f54002a080074f0ce118806601f77c0024080a29500030c803698b128001e30d61400060808ec70023a080320298c400b203d90800663566dc00c60817f5f00240080ae08011d700552c82b44975c4004e0999c01000020801208009850023b480280b598c00021e141800480c52a801140d1510042c082a68b000598800a080080f00636c804847a93c00020800b9901535080100800c5b008e50800e08045410035a480b2081556b0000f0800858c5400010077be00014d43a38001c0d2e4000140801bf70764c8801c042ea00062490b440054080448f0040e4813e260f48042c080d715007360802208008f902307c80a80800fd302358c803c080d48900021c80a4a68a640028082bb8b00078c801a08016750039088028,
  0x8001b1039b60804c06e178001a2270fc01ea031bc000680802c9f0013d081bc0806ca10011c8801008016b51104d8805424db900020080151701a1b080d0080017b08001cd0858f10188080015b080023b017741044215c5dc0062712ef80012929014003a080026b0cd860800608002e7034cd4801e0800d550040f8801e0810505000f2480aa080041b016e088010081dda7000ca8802008147a10004e880420801a2f00352c8034514cbc000e3990a0001e02f5540028086b1ad0000248036080042d003d088018142f9800142f3e9000d01925d000023eb60c0060080810500028480a0065064002a0745680012031f8c000e03dcd8001e085d67700004481ce080090701e2c083e20818c3500018c82a20801c2d000ce8803008024670016a88022142254001408162c70001c4801810000ad03a514802a01fec8004608002ef3ccc9c8014080146b0bafa4806625c4a80012,
  0x80075700b3288038022388002208011630bfcdc80606f5c9400a4096b35f00001c861e08052190002f0804e0b4eb4001c0800f29001d4c804e01ae80000639ebec00620801e0b061070807608000b3316cbc806808209c30003f4800a080018d6917a080720801343008cac801808005990fc65480840775a4004e080c70d006dc8803051c228003602e6d4001e080014b775c20800e046324005a080394d03293080820810da7004fbc80d8080038b0137c4801a3a8d88000c0811333001850801208003b300413c803602dc40013c080006d08000bf0a0de901e004b708023c08002e30106f082ec0d405800080803d1b02f7b88022080139f058914804208bed41000060802a08000fb03e184804e1215900038958000004e080586d015574804c080ffa90018548006020ac0001a054bb4002a0f105800300800b8904bb18803c8846e0001c08001af03cdc8808c8b6d300018,
  0x8005ab00287483fe84da78016003ec28000808027550195c8800a0800e3b4af574807a0827c4900034080160adc3400360803c4f0003d880d4080259f001180801e08000e3080044901d72d00408041140024080161300f6548098080539f0003bc806c0f035c00280802c690852b48078022ac40176080abfb000d5880f0080019904e4888088056a1800200db6e800b408001370e9c30806008002ef022cd080220808ef7000ef4802408013f30049ec80021bce20009a081c8f500101481e808137e700011c815c805c3c038e0826657000078802c165bb000100b68500012080b65f000d8c80060800617437820809c0de0a800140801025003e80803608001a300c7f4801c5e97ac007409d0f4002a2332a000a2021bfc000627697001120c1d1c007e3c129000a40f4408003008019ed09a808803a0803f8b00216c800c253014004e080dae7000420803c,
  0x800049135810806258f70c0084081b893001d8c802213458000140cfa18001e26a43c00a603bc7000440813dcf00045881b4084ff9d00006082fc0806f7d0027e8810008f96b5000048800e0800aab322294806601b70000949f9c180050397978002a256454009008267c5000214800433b2d400383aeafc00061e3dc0005808012d1000bd0802008002a5031e10809406d2d8001403d10000b2100004909dcec801801eb1c002408001c10d61dc81ca0801393001730819607938c007e52465800680801607002618824408006d920d270808a050f0400780a07db500000c805602e160000c0804067006dd880b80a6db800cc1896c0012808002ab0056b080120805eb70019c4803c080788b000b84807005d924000e0800bcf3be50880340906f000140813e6d0001b88052463be4009e0822733000118807205c5ac00b8,
  0x8fab530000188044082e1bd0009b080720d191400880589bc012001c1ac016e080021d345060815208003b37f5a9c8156080363b048dd081900800029080003b3beb3100d808054fd0003c0802a104844001a1b6fc800460800de5538a9480e608031ff001160800a89bb84006e039c5000a65a46bc001206780000448798f80054080221b0056f08030d0b4f00034175d580062080a985000b8c80b208016eb16e72080080803ec30007f0809c09acd8000408008f501467080c002eb30000214dc0400660800eef00704081487f8bd002f678116c004808000950a5814802e023e98000208001a5054d6c803c080016f1246fc800407716c006e0809ce30005a8803c08016090043008018080026b07d29080603233f000720800ac1631ff4806a80a588003c0800061080020b2975a100720802b5500081c80480759cc03cc6ce8d40020049c840082,
  0x80801501047c8018137f3400121bc60000140800059080006703ea09002808022a30b78b8802a080393d013374800c4748dc00360858d39000030801e0800eb70070a4802408014e728aa54803c12b4cc000e0b422a50000088034180000591d7f0c0a20800935001a9480062aeca00006bd0fcc00c208058970048b0800a1e9084003c29f57400205476e4006608441d90000b8804273b2a40034037d340048801bac0048046bb4000608007c30bc8e0800c7fe288000605916c0078043764000c08002e301ea14845e322018013608006d3003564800e397250002408003d7228ce88064080446f0116a080d2087899b00009c800c02c574001801a244006e08247f3000568800a08004cd085914801e20b068001a072cf400ea473e0000040800d2d00130880368cc55c007e5bdaf0008608502a500028c803008017e101b6348016,
  0x8ed980028080275f002fe8807a1542bc00220c7890003c7ebbf801760800b03026a1c808e01cc5000de08022b700ab3c801a080013d00d8208186aa72b4000408f40c0026080089b09b8c08058080002f08003e50ba03101a608010a332ed6c81f20220a001542915e8015809d99e1000008807608001f7032604800c08003010d2c24801424b4dc004c12300c002ca2d0f400280809d5500b2ec8002086ff25000038807608547f100006c80d20801e95198708803e080cd9f000434804608019c700630080240822681000438807870e8880048097dd270000188056b6094400c4080f01d00168c8116080bd19000148804808005ab08007bb002ca9004e084016500005c81c20831805000188840e0faeec001e08011390cd4b0801e08001670b7a3480580803ec90004a480724e3c00000c081b580050189518000a04c8b400740803fdd01b3148066080015b0108808102080a0610042048094,
  0x89880900005480140c63bc0030382f3400a808063eb00520480d6091439b00001880480800161026f288068080103f0042e8806605fce400464dd3c000c6080129701af9482b86e684402900800db77fb764806c08027c10a01ec800c3dea64004808008cb01f8dc802a0803a130020b08028080110b002700800611f3dc0002080f281004d9080300fbd10003007f010001602088c0026182a08003491d430001e0800043863d3c800c02a9b4003c0275040410080f97700106c81d408009ef15c23c827a0800bf50dbe28803608004190058bc80360800e09072ff08084099849300001880c21b17cc00ae080116f309628800608023450e233480a60800ae7082290801203e7cc00140803745001fac803407feb4001a081b4ff001fb88022087ca41000084801a081910b0005f080460295a4001e08004fd00949880180846ee5000048800e09eb64002803c1bc00aa,
  0x80048b00859c801c0802e8503d524813408027d100139c80121df848007204fdfc00300800aab00607c82e808093c7005dec802809b9d5d00000c800808036cd074fec80100627fc007208109c9000420807e080055708008590042250072080035f0615c0800208d13c008a08007cf008d988016080ab7300156c804a22c258007e02828c002e08579cd0000f08014080316d05c288805a0a15441000014803601e008001008002390800301017e09007808008e9003408803c0804b130191408188151610010c052e180048080071f0051d880a2080082959111481321fed20035a083c2c5000234800c08006d90191f4802004a564002a0800815008800801e0bb7540024080a3ff00687480460800295014eb0806e09b0b4014408baab100001c80a8078b74010007485c000e080049d04af20800c032d58000a108c84024c5a6e4c000601bff0005008004cd563f50806008004ff005350803a,
  0xc09c4001608005d10049c880862a68e4008408006790316dc809608101ed000c5881bc0800f0701832086363ee81400d0080028d09bde4800c02004c003608025930499508006108c240036080103d006288805a084d8970000e480542b77cc0006ced69000420801d1b145e84800e251b90002e0814491001c14800e0800bcb29c968801e26fe4c00183e2c9400340800f0d0470ac80180805b1f00027c802008018d106faf4805805d744003608055a900c25880984bf878018c081289b000230805e0802273003024814a0ad0a000440e38b8002408045bb000530806a2b42d400ec0800ad901fcac808a08001eb06763080880801c000f00712e00024080035901060880960801cb701a1e480c6080033b07d22082a208012af35aaf480240deb5400527de6500014081b11f0000c880280800cfb20488880a40804159014750807e18000250cc1dc808e30bfe8003e,
  0x3995e40046046428016252814400de0282180062080166f0016048294d732e40198084df9f00015480220801807038ad8805408043a5005310801a683cb400222bdfe8002008125e7001798800408000fb0113708092080973700024480360804bb3011020800408000bf017f58800c080016f080017b020941004e080366d06d2fc807e14fe68002c05b6f000a00800a49008fd080b6080035f0b65e4806c62ff2c0048080ee4f0004c481f8080849100079c80460800dc9006b4080240800089033d38805a0814aef000dd480a8081ca470003548024086093d000084800617c0a0036e1f2964004004b2dc0066576fd80150080043f968ef8806c2e6500006e0a26f4002a19807000cc0b420e9000008801c082100d0012008014123ed80028da76a8001e080562f000c3c80305b638c0002021488001e03a894006425662c0002495320004e,
  0x28d578003010d46800125f800c002803d82400b69a1dc8003a20e20c001e0824dc3000ac881160801f97001e4c81e629f2a0000a080a31f007cd4803c2f981400060801fff000708804441fb00000c0804e0b02a008808e080619d012d8c801a080033b0055d880660917bc00780806cb30028b480040800551011004807e080013908001b708860900440673f000fc08005ab002a0882500800209093f48801e171b3400603984fc004208c8f0b0000188302080049d0048d480240802ba90287e480280ae18c005c11ef0c0024a207fc0018abb9fc00a6080017f024420815e080016119cbbc806608007d30d9aa8805a080038f11635480a8918404000a0803db500cd80802474e068001e08047390018e48090080085d332f94801808005ab00f60c801208322f1000078801808010a500ea1880260bd79a7000004801c4ab1f4001e08007cf007ff8805a08001f70387848350,
  0x80011b0b10a0803c1e65980274080052901428082a00803cf700d8c080aa6a2a7c000c08002690106cc807808b170d000074802809a7e2d00000c800803428c001216a9e000040800b7b154ab8807e08006470035ac807a12ec9803fa0801e7100111c802c2a56bc006c976d4400160396780024d37d900008030dc0004008024df04494080060ea684003e08000fb080025f027a89000448bdf000080789e000126f57ac003a081a61d0014888002080349700085c8040082d6fb0000cc8060080016f08001cd0d4bd5004a0809221007e7080040ffaf800240802e33004860804a0830c8b0008148160081542b0007bc8098841c54008a080dd3500773880280809cd90019c885300812d610042c88010080086900d7b88006080538f0281048018080120d2ec98c80bc01beb40030080072710203480120714400028080018d080024b00b91100183e3040000651036c002a0802fab0010e0802c,
  0x793d400261e23500012040a8c00460807621000660801801dc7000f808010a5002a80815608006dfd5fd4c80f008002dd01ca4480a208023290c47b080069421040034080089f0cdc1480260254900016080403100336c809608001cd03f1f8802a08003fd09c894803cbf89a40044090afc00ee0802eb100331880780800ae5347088806846932800b8022ba80264466b3000141167c800b40f9e2002c808032f300909081c208497390001d4800255fdd80022089786700002480660804a0f01222880089360280042080006b080011b025fb5004208822000400e9ee0000e023c3c005408114bb00089c80120800e2700a2f8805808003ad01eb28801e083afc019a281938018c080114500380080ae08007f7008a2c80040fff9c00200e422c003077891c002ea5792000061908b400180800ed50011ac80840804025000744803e,
  0x4c7c0001c090874b000018800e0833d9f00004c805a0800a6f154ce8803a08000c70d320c802008024cd00173c80d20a1da00052087bc4000813e80c007608099170003c0804a086c3c00120800095021568802a08f46850000448216032be802a462d0c000540801b250587e8802c0f7ac000601b9280004003e700009c063978007e080378d002964801208e1c2500001880aa04da04008a08001c90125c08004083401f00004881f204388400e6080008b080020b032eb90012080ddcb00490c801e11e748002a082b567000bd480160800cbb034098824c080045d0058b080ec08142870023988174c52f100046159e4c004408bbc400cc08fb78f000044804808047e1007b4c80880d18440032083d3af0000a08070028bc0002408033b9010de880cece35840010547b6c000808002810800397005e3d02aa080004f1040288090082e88f000198804233cf0c000c,
  0x847a10001e282c9c00de0808861001a5882542906f00144080092f00f9b8831208002e38af8bc800c348334001608012530018c080240805701000dc88036396d5c01d60800c910107e08118c206d0000c0800665008898801e11dbdc0086080077900fe30802a08000b394fdcc80182f8e94001c1ef3b4007808004ff003bf480140801069078cdc80a20809409011a288042080011550fb7c80043f2dcc001e89ba10004e131034005a0813fcd001f20800c089dc6d0000d880c69d536c00d2ba81a80006080042d16b54c80740800dbd00ad6c80c40803275013704824e08006bb83b6c0800a19f2e40030083150d00087c804a080064104a1e880e2080348b0004a481380803cb500047480da10a9b0004608009f52b2b1c800e082b3d50005188010138618003e232abc00160805fbd001020806608000c108002cf0f282d00420800115060db08090080032b067770817608064db00025480a2,
  0xca9584004e06ffc00020080139d049d00801e08004c700b77480645956bc00182a15e401620805435014ce8831801e1080006080006106f1bc808c16ebbc003008027370014d480241f706c002e0801e89046410800e0c020a700000480240801d41004bdc805208182b1000318808c08001eb3d52f08010084a285000390801a08017e1077cb480420804357048698804009fbe800149680b0000408221110003d8804a614d1c00d0080b17f0006cc808636777801c80e0a380120067eb8001008003b9072078808a081693300039c8026813f58010c080023b0638a081280842e8d000310821008013bb0420d0818c49d668000a03bafc004208050030027c0801a035df4004608019b10859808002081c6450003bc8034059f940024080026b006a2c8014426364003628aa88004626496c001e08feb000cc597828003e080101f05c7c48046,
  0xc07940004080903b012c2480362be10800bc080059902f6c080220800be90204fc844aa81b48000608029ab00069c800e08002f5072a4080240da78800060800815005ac480062d31600078730cd000ac08009ad005358817008003f504fda880dc080115f17ca0080fc0541f801680800107019f9880620273bc008208006cd0089d0801e080470500812480086a7a640006075848001803cbf80024ae7de000122485cc004810588c00121fb3980106080035f0ca46480fe1000c0002801f5f00060080022d5e1010825e44dc8402ba0e79800108ac075000c04d9930001c0559c8007802d67800200714b80024080014b0800305035d410012026f1400ac0808cab003804804e92c05800360807a27005b14801408020c500da7480de615c0800403ea708002a08000e9034404809e0800ae53a2f588376,
  0x804a8f00b4688006081f25f00073480340812e8700120c80020823900028080006b027de080e402b098000c02b680002008d8949000040800a08005c9015f3c80600800b6f3c81248030081a701000a748024a313ac00380800a3d00204483ac080008314b0a48048080202d011334801e08007cd002cd0807a08f8f4500004c800a08e0b4f0000488078080060d0cecb8800e080049353c6ec80180977b6500002c800a08001a50767b8800608116dd0007ec815008093b5000ffc806e0800fd92f15f0824a0800db7236f04800e080021d080062b00dba1003658c6240066080ea5f0005c8800a479c94001208001c900d770800e08005512afc2c816038f79c0018084aa4005002e49c006a037cb00086701504000c0801543009844803a08182b70002e8800219a99c003cb825cc001808001f706e02c80e205278803aa027464006005be1c0022084706b000090805c338e48000a0800565006d74802c,
  0x80bc770005c481680801feb0f422481560829717000090847a0800a9700cabc804a080bac1000d188022080d2590028d4800c080110b0c6cb4800e08005ab002b10804c080008b08003e50735790026355904002a0800a3100cd288012052c64003608061f1001148800608480f10002a480240803995001634801202e03000300800371261970805408456f7000358800408001cdb7252082dc0831b2b000078802692438c00600552140004080009d09fc2480249f438c0018080a6df0078e48020080b9890003ac804604b69000e00458b0006c0827cf70008c8801c080078baf1f40802a080184d000d8c803e080152902971080060802a1d02a40480180c44ec000459c7b400681d394401667ff8f0004e03695400380800d3d0b078c83060802f8101d2e8856a081680d0002b4800408008717ff6bc800e3a298000161bf36c00140d880c00b41f7dbc002208020e307c98080180801d4103ccf08014,
  0x62a1b801001291f802b2bfd234009051198c034e17971800180803e230007c8804e0b17ec001808004eb0a5d4480124194d80098304978001c05a42001ec080bdbb000f18803808004bd57e158808a08019c70009348036082a8c9000088801608000e3014fc48038080faed001e64800c0807e4100b8ac802a08001f72133d0805401c028001e031274000c17f4bc006c07ae84002a08032ed008cc880a20800955c96fd480941dec1400b64502b004e40f9228004a61a10400660800a13001928800a080c6400020800aa9682e1080120818f370006f4800a0800f0d0147a8802a0800dc90296dc80b029f774004208006a36a7960808a4655a4000608008274b388080180801c55002b3080420801fa5002ee4800408000a701e084808c01e82c004297140800ae0809167001804801c0b20d4013e08005f312562881aa0802d9d000534806c,
  0x38e4a0000604b8c4001a3db620001c0833fa70000a880021f4b5400040801ad5005ea4806201e8f8001c120a200012080265900474c802c080455501507480280bb3d4002403f6cc0036082512100006080240801387003df8800685f4f4004a08010a5017978802e08002cf0064a4803008365590002348026080024109b0f0804008008f534b6f0808a0656c400260beff0007c080121d052ae8804e08356d700072c8062422a9800f408021b30014d082d608001f302358c83aa080d98b000110805e08198f500009c804e08000179576a8803005e6f8000e080008302732cc006080238f0b8e10800c49f1d8006631484c001008355e700006c80420800ef9001d288030080265300a9688060131cb800020802b3d00076c80a814c17c00f0150b74007025af1c0012095dfed000030802c08001eb042cf880120e6974003a0802363043e60801a080078d004e148012,
  0x8011ab1ae4ac8056042e18001e07bdc400640803feb00117c807a0817693000a0080be033a2c000c2a5e1400022f1a8800048e8ba00014738b48000c08000e30cbb60803a0800a490067a48018080258d003ccc806e0801f0f00086082080bc3d0010e2440bc05bad15900000664eebc00180800c89085ec48088db8ff4005412264c001e01d0700090271c5000aa08043330013ac80100c3a440050365ce40010c62c4c00060275100050080013900f9b0801c0801241009c48802008029ed006b08800a08084e300030c803e080077302df688028080048133d6988026080252701d2cc807c08000b36cf234804449fd4401de0842c8f0000f0802cd224c8001c6421e0000808007370036b080ae080293f0a09e486720803c0d006cd0810240bf4c009c0801bd708885c804005a2ac00300800239080026b0337d5003c01af04004e,
  0x390600060080122319ce60805408174d300229880121d999401b00800c950cfdec80a20cd11000320801b910380e48036080be930005e0801807b13000580800c250119408674080539500b8b880240ba9d0002a784bdc00840805c090026ec800a0801c8b00a560806c1f4b6800660810079000984801208292990002588014080042700389080220803a5b00537c801808107950002ac801e0800823cb1c008038082085d000310806c548f98020a10d03c0006638eb800a008015d715bc88801e08009a301953c801e04d3a0002cc75938009a080109300f15c80240da40c008a080049300d578805c08000c7058c4084a2080040f0053ac808420067c00a208000c128cb908054080006b08001b7095fe900020759a4000a0cae9000361784ac00622f0cc0002408457430000888016080018501719c82de08004bdd719b0803608703e5000034800a051b70002008000d30eb0f08016,
  0x80401b000394803c31d79401d4322bac038e05406002421018040088080463d000504801808008ef12b814805652c21000101b61b000ae558b040012080035f04c230801e02b374002a0805eaf00234080080800b51002690800cd2af880076052e84000c080275500a1c4804a470480002409713800cc20962000dc080201100a1e8802c079fd00070033150008a080c7570028d481b6080056590c9f0814013dd50014e08177df0006b4804a0806fe3003380802e0287dc002c0800cc71d38f48282080146b05c0a881ec576130006a0804bad01536c802a02758800a4045280003675cc8c000c08001fd08005ad008a35001605c610000c088a5800720d96440078212b8c0042c1a2e0000e08031030054bc801807bcbc002a4af2c00030080187d011de080101bdec0003c08077590087a88054,
  0x1b61c8002a05427c000c0870b010000548044080959f002ecc800c237e0c006608000c51b1970801e0803ec900f214804008004270063fc8114094a7c00a405461c0088080006b096204803c0999cc00080829cc30008cc8064080205f1342ec800801f1bc001208145bd0001108022023034001a080411500c12880341a9eb0003e0e31040028046fa400124cffe0003008001b108007db00c0c1011c2448c8002a0800b2d00cb8c8046080015d08001cd142579004a046304038a126e00043c48c528000e081834d00160c802a0803ed7000fb880240806a7b020f3080a008000673cb310805a0801f0f0416f4803e357020001e0800dff02a434805822680c004e1000017d32b288056048f14002238be480006234bac002cddf264003c08094a500061c800408007b50099e4807e3c1b18003608297bf000114804e08095cf000f00809008000b50ab2a08062,
  0x9bc7000060815f7f00267c801a0529d000280800a3920e5c080c808001cd059b90818409bee850000188048c57138001808003b950380881400800679355f288342080186715a66481840335040078748b3c002a0803847000468805c0942e000106ba6c00030080045d00d860800e28285c011e052f380018082bb610000a880300800295017d188008083664300065880900235a800640803b5900e58080080811435000230803cb5d6c800762b1fac00500806bef00191c837c085291500030c803c0353f4003c05454c005c0801cc904704480a808017270150a480a80800f5b000f1c8016100001d53d90080840ab4f8002608000a72f356480282d1eb4000c72c564002aa0b8700078080157f190e00800615b3dc008c0800f0d04282480a804853c006a4bc79800441703b0003c080139d0a710881540a851005a2080c3c70021648022,
  0x800aed00651080b6080aee500418480901dd6c401c6080ddf5000e588014d826f0008a3dcebc0046080011ba6725080900803103029af0806e0784b4003a08000133ea600805c04385803240801b3700970080a6034ac400ce0337e8003608120e90008bc803a01c338000601b5c40018082998100078c804208009eb01cc68802c5e8220005201f86c00060e0b50001829ba4000b0080f6670060e0800a1fcee4006e0e5d30008404f6880034496980010eb1e364011c07226c04e60802395020e60804e091885900001480480804f8100086c80460853e730001f8800c080156732b6b0801a0821cfd00085c81060369f0000808006d90215c08036080274d0d229c80a8a7640401860800fbb0017088024080e22b00059080221bc5dc0024058b54001e4a8038005434f2c0006008001df066000800c229278000c,
  0x804393005218856a08075e5001f04801e080394d023078801808053830004288018195098001008004090b575880080800509009a58807008005810068b88012186bdc004228c5f000541ec228002408008157d238080fc12b9e8001e34d424008a04b048000c0802ba907f9e08036172bfc00308c2b9c001208039b301f3b08012080971500087c800e3dbcd000100895221000030802401ab68001208026dd000bc480120802173001a40802008003050c5900800a0800c41009744800c69cedc008a08006c516f74080d4080b377006ff8806a09062c100003c80b4080e1590052bc82d2080b1b30055e881741ccab000042efea8002a080001d07e414811a0801a4d001bc0803c01b678003c0805e8b000390806c080010d08001af15b2390044080002f080007f078651003698807c002808001e70800259026f7d003808031990010dc802e08001c1039b5880381ff65801540fda7000bc0b513bb0000088004,
  0x80018508001cd114fc100320802ce10073fc80060800761007a30806408019510011588050073118006c038dd0017e080312102ad8c801e08000a3080022309157900142ae9f0001e080283f0085ac802a1c5ee0001010a70000140b48a8005e1f1b7400260d90d000220800b5d006c6c800e08001c900a9d080100e9a30002408002390c29e8808c06c2500036175784009c23f35c01023dd818002e08003b900600c810a08132d9002b4880dc080038f640aa087280801f85009eb0801008002f90051f0800e01cc9c0016080010d372348801a02289400b80873fdf0000548012a5c5a000020839a4b00004c801801cfcc00240d09fc000439e9ac000c0802ce300b694804408cb6c0004096774009608000c10800185019c9900200807f63000ce88028084591d000048810e923d0c00240805ae5001734804825fa6400bc080e72f0003ac811a080024b1f667880c0,
  0x822913001434804a0a555db000010807803b7200058691ef0002a3a133400420d591800665a972c00841d37cc000812affc002808015972f0a6c802a080127d043a108026058e1c017e1d2b4800200800f430012b8800a080006102723480e40982be500000c80a2083a14d0000a880e4092b200048080eed50007b0804208010210c588c802c03b3b4003608000bf0c8468801001dc5800a4634120008e080047f049d7c831a22e05000e208000a3ac6674821242aec8015c0800db7014650803c08001af0110c8803408167350002d0800e083fce300014c806a080004707dfa0806807c19000ee3296ac000628b6d8003c08007ed0140d080140801ba700beb880a288fff400280800fef18a614800252dab0002e0a98b4001e080013903d788805623812c0030608b7c01720800b5700cd08834e258b4c031a08005270c37e880ac,
  0x81ca20005c080e90b0001e8800a080002928919480088048d4005a080010d08001d3029ad10142225b04033e100003ba402d0803005bab0001e081e92f000454802418844c0046469aa0000c082f953000078801e0800029080017538a5f5008008001c92282548138080099b6f8a7480400c61440008947b3c00b232b068003c08000ad080017b06aef1004e0802141011c7c800e24d688007008017bf1bad8880140801b3b15251081900b01f0017c02e5980042080d16b0021ac804e08006cd09e37880220812fe90011f480123b74500018080ac450008a0800608000b34dfa6c801875b40c00547af16c008402261400de08468dd000108801ea2c26400e40803d75005eec80b6023af800ca081603d0000e4800e0800259031fb880181b4d08001e080035f0045ac842c0581ec032a08025e10026c08018080321701277080220f15e4008c0de664000a1e8be0001e,
  0xeba98003608002410efb348046080268f071e20800c080059f0cc58880c80800517b9930880d608051a3022b54801406bbe400060801a7b028d48803c28000059b61a0c09a0b892c00ce036290049288fe640102081f7bf000278801608000ad080029309b94d001833b994005a080069d0021d8801211406c007808031ff004b0c80200c3724008808007b53f7e9c803c96ca44005408004eb015834800e375d7800600814cf50001d8800408000970bea70807e080011b0800283063f0d003cb88ffc00427645f8003629c54400300800dc7002e5c80240803bcb002514801808107b700057c801208086b30013b0805a08002cf326b44803608002e33d7eb08006080156700855c8008080072700dcc4805a08019b11d86a0802a08006c5d2283c80720400b8001e08004d50078a4800609f1a00046089c98300003c805a0800a970023a0800c08000f14a02f8809696822c01e80238ac0148b9168400ae,
  0x80060d0049888034080002f080034706ff9100140800655006838805a08016f907e25c804e0802173065fc880780252c8015408006ad1032c081fa0806e7700209c83960800b3f001b20800608139b500316c800c08009f7004d4480401b26c4003c95430c0042361c80000208002d735e8d480de08005ad00ebc0804c08018070034f880480331c8008a0804f75010a7c801412875c007808009a908569c80180800fb3008c54809043f75400c408005a71a86a48036a130b8001e2cfb740072023238002aafc974001a0800a49018380800c0ad678001c03b3d0002a0801d09002de4802a0d8b2800ba08013bb10f194802a1128c0023a100004328d8bc85a26fd348000a01e09c0006080036d02bdb8800c113fd0007e05d48c001a0fee6000061b097c005a095560001208019a300c4dc80469c6a5000183f9f00002a348e9400aa,
  0x800cfb0044fc806c0808c3b001ef480068fc92000040e2908000212a0fc003a0800977037f20804808108a70000f0804402ad58005e02127c001e07a970002408127a90000d8803872f068001208028610124b4803408e7ac00369c75600048083f2710002d0806802e9c0000608002cf0aa8ac802a0720a0004608030670946d48044080062b605a7c80d0080121d001ddc80840800cf7709fa4802a443f1000f60800cc78e9f748372080002516260080140a26e8000408001cf17c6708068080003b08000711de9010024028d08005a08034d300932c813c080020900cc24836040af1c001408001a501aac4801e08011ef18d0b8801c0803d1902d090804405e178004e0c4f240066d88ec0004e0843cf700004c8010661e9c00ec77108c0052658548001e0d13f40030080025f05a7bc800e080059903b35080a8083365b0001008012080143b010a548012,
  0x3d1b5c0068080de5b00304c800a076c68003c155c40000608b947300003c81041bf65c000c347294000a080002b30c480811a082736d00006c800e411cb0007c1abc080074080220f00239080220b54ac00060800f2502790080421e62640032080187d000ef881c808007bb0139e8824c080015b1909d08010ba0cf0006008006490726f0805a080064189187c80082728fc009a08000610800335054c79000208082bd00a6dc82881558ac0214a01d54004a081a7ad0001e880220805e57004464803833527c0016080033b00c648803c08033f1000690802c0214280064080ca9f001470801a0800283016774804008041f9000624800e1bfe000048081cf0f001630802a080022d02e17480640800047080018d248695000633148800600802e6f03b2c880545468a000060805e3101e2648090080007f080035f076795000c2bf7dc010411498c049c080364d007a9483fe059360004e,
  0x6db3000ae1d78040014b6c84c001c0d500c00b6b8c2280010044f5800868a12dc003c080305900a4b4801208002950087a0802a2ead1c0058084a1130000b480680800161080037103a50500940800ad926199c804201b660013a080059504201c84020262d800d60800a6302ef1480f0028d1c013e08002b3030de08014082c3470001b8800a0805fb3000b7c80300996fc005a08000df019cb0803c3fa7b8007219a5a40062081a597001bd08016081a0e700225c800203004000060992b4004ec845f80082080183702361c8078c5d9cc004a02a4f001920eda0c007c238914000e0823737000518808808328c1000048807a08568930000dc8046080037722a62880327018f40078080018d343f6480b208033cb012f30825a0847adf00008c803c02eaa4005202a8400050c96d6000e819b99001ac62145800ee,
  0x8002c505d990803e09a722700001480360c8648004c08002570177f080320802c69000d848046810600000e0809f3700b4d4801e080575f00473881ae080985100a74c812008002e701268483a408096650013fc817208e2735000060800e087a01100004c80720800713041c2080100800c830039c080180828a09000090804257d134002a0aefd800360800a7f0043a4806c080014b51caa48006229c98006e07603c00280dfe3c000cadc58c005a0801efd087690806e0b9b7c001e08c083300002880b408013ff024ef080360723740060c8035c01e0080a913000334800a0800119080020b0854d10002080207700128c8012080311900f758802208016d300a764801208000c5080026b0b3b21008a0801e2f01f7ac86e001ea640022080087127f558801e0878b4700011480360811227000ba080320801169097664802e046620001408006478fd868806c226ee000281113f00012085854700003c800e087fa810001108040,
  0x1903c800321085bc005a1b02c00058080663b000c308008025a0000460800097741f24801408070e500068c810e08011392377d0804215bb6c00360520c0000607c66c002e080aac9000348802001ecc800300dde28009608009a310b7c482ac0c1ec3900000480dc08f5d1d000054800e61b7600052080377503ecc4802c08005270088648004b573c4007a776078000caab3900010080b49d0003f0802a100003d10f374801e08002f508f160800e03ca54002e041118002001d6d801000802aeb014628804202b17c00120801f91000fc08500080f0c5000bc0800c0aece1f00000880189d9148004835aa4800040805363014a608012081afc500027c802a2ca19800506fe788027c0802e010005f0815c0802803006b988010445c9800563de26c0046080883700834080481872300012080095900a35c8008080076d002a8c8046,
  0x80010f0800277031d4d000612baf00014287768004c08013450021308134ca5bc800160e03dc01a025243401180801d390119f483540811c03002f3480de08009891849c88038326c4800047eb7f0002608029d5004eec801e08074b700501880100e0b08005a0804f870010ec814a0801e49013e60801a085ea0300002c803604a78000100803fad00bb208026080068507c79c803008002ef4d9b9480a848f5cc00ae080250700159880d0080079d145ed8800e080909500028c80046d926c012208020ff005c00806a4c7c04010a08007373372c8815c080014b080051100ad6100420e5c840120b4a48c00700c0bf4029a068628001e06cbc4003c08005d100639c8044085c153000044802832583c002a08000b302c62880aa73e9ac0022640170001e0817ad3001ecc800e0e5568006a0c27240038396e4400cc080ca5500243481cc08000b308001d311b3d501b6,
  0x800d3f0032a48034085217d000234800e0800685003350804808003b30ab04080580800a99173a30803c0802821002b3880ba1d6ea4017608000e3080017f1328c9056a08009d933373c81c614251800f0800da80020060298003a08000d301a6dc806e088d18003661c054003c02fd04008404956400046deb7c000c080003b08002693bccad002a9c4308002609864d500001480120a7318007c080267b038e20801a15dfdc0004080329f0009848050080011b026ac4802a080014b052570804c08794d1000078806601f224009808016690893cc803a08016ed027d9880840e86e0000e5c8594002444721400281c980c00508db4bc026808116ad003ffc84d610345001540803d850366a8803808001bb1d9d288024081bab1000370801c084b59f0001c8800e1363dc001e08032ad005fe0804e08004b13aca8c8030081c17100168480401a6664000c0856deb00026480a8,
  0xf45ac00668865a0003a05898c0038168e6c00460948535000030809c365148003c0801181026580800608047ed004c2c80120807aa5000e70805a01b7a4020c275a1402ec427e6c004408050b7000c8c800a8c6a3000381d8be0000408ce34d000048800c1c8180002641e28c0048083adf500026c80160802fdb04ff68804e080157f15fcfc801208038990013c8800c080076136f42080a408002a10800757006a59001008000254d7b28800cd77d20004808003cb21cd50800e3095cc00220d6170023008004932b333080340826ffb0002e88038080f3190003e881c20803bb9001c84823802199c00fe0804e8b00590880480800a81001f588118080077304e918806e080055100bce4805802c814001ed55b80004e08002770d947c8018080029300bb2c804a02b960000a080205f14450480200801241309b0c805a0804dc90062488036176224000a08009f50bf1788062,
  0x8022f70019bc801a1ca9f8000408054f7002a90802c11904800160800a1f003cb4800e084583b00007080040b32f8000e1401ac0046080008908ef208008081248700479080666c743c001215de20001806acd000040f9b8800ba08002f90379bc804a0800ac163872080187a8b70010208004257c211c80b809ca5c033c080010f70656c8258080194506f3cc80025f8ab000220804be301f14c80b00800b6500435480180803dab002a74802402032c00720804bd9001a50806406dcc800980467f8000c08c30000061d6684000cbd18d4005408007b501405c8022080003d080022d0b8771006e0ef4dc0028080774b00345c800c080038f46c56cc07a08080ff0007d88010170c88000e088362f000074808e08000a3113ca0810a1c613c00660a5880004c4ca4d8002a514f140032080383500c5308408084f200058080001d21e0d08002,
  0x80002b1defe8801205005c001808004090445dc800c080486b00099480c4081731100210c800808003291c5cf4802408023e305f5e4800a19ad180080035b2800244edf70002e02b5e400240c1854000808331f900007480240804be5000a7c807e0804717000758803608002ef080030502f12d01cc080036d1c116c823408729d1000024818208000e301304880f004af08019eb7a3c40126491780003c5579c8000c05e9d0002806fc60004a060304000408069e3000bdc80501bc5b4002802834400600804541000b4c80380801253085694802e080010d022a88803611a72c00080829f570006c480460800e575aa38080240801ead03d12881aa080121d0504fc81d4080006502382c8542087691900003880d80805a0d0019b8801c08067ab001ad0800808001b110d9c0803c080002f058228802801dad8003212693400160810499001278801408e36c900004080a208054490072948028,
  0x800c9500160880261196a40028080079d01bbdc80747ad70c04de0818683002238815808002b300a4a880460a1dd5900000c800e07ad80002a080008912749c806c0ccf14002408015290f547c82760802987002ae0801808001b108001fd009d71002e10ef840054637cbc007407337c000a080bfcf000bd0801a08061790038cc80120800035bed70880040806cc7004a70803808008dd005de0800a2128740024080028303b784804e34a358009c09eeb0005a08fa6c006e2efba00006032b4c003a08048ef00cde0802a0254940030080191b0020c4804808000470daed4802408010c1002db4800c057b1c04ec0800c253335ac80480484d4001a080dc31000be0813608011f50067d48020080183b0ab214836431b4ec00143809b40018083272f00004c801201f2b0001277c9140004080025900b934809c05c79c005408015c101c98c803c0366cc001a,
  0x800935010f58801e0802f110004e48016a2987000382f2e2000a008007555000a0829408024fb002418800e17879c00600829339000974826e080bf93000180801a080089b03e41c833a0809ba1001ff880ea081e1ed001b0c802008000c5012e44800c08079af019c04800608067c1003c208016080a91b0001a4803e24afd8007e06b174007e4ddd00000608009590387d4801c080266f0132fc801405156c005a3b4ee000060810d9b001684802808006fd00ad9480120e1720015208005ab013b6480940a6224002a6183c002609ccc80005208000e9018f9c803e08114c10003e08226090d17900005482a00e927400181e8934000e080016f0a2988801c08049df01fef08014055e88000a081c53b001e3c800c0a86540008080263f0014b4801e0800d2d00e65080400802db3003090806027b910000808001f70090e080060805957003884803c1ab1b4002808427790000fc80ba,
  0x1978d400ba0800b8d015fd8800c0800329692d0080c82a12500012031dd400340800dc9089724805c08039a1032ef48010110964004201c3c8004e507a14002a047e9800920ec46400f0289ed40028020ae4001e08004078635f8803c0b9550000c2942280044080075115e23080523bd444001219f668000808003b32837d8803408003ad012cf0801804db800042080078b2560d48044af41ac002e4d5908001808aee8001e080056502a804806e025f7000040832bc30000a8800698be0c003208045d9001768802e23fc4c0018093a2c005a080068521e35881880808b0d00296882ac06d5d001360e29ec005416ad5400d244344800a20800b5d023604802a08350b70002a0802a08007eb033354801e381c3000383444a0008a0811bc300437c80880a07c40006080009508001150f5371005c,
  0x45738005c080904300af008028080b72900429081700800fe916ccd080280803b1b005e8080d405b798006408001c107fe908054080507101b3a8805a084dd400124c6590013408378a900011882500807993001bd880240800b15142740803e03f4e4002a0a3ff0000a18e52c005a04dd48000621f36c003608000bf9fc7b08006080037103669c8042082214500066080c83456b0003a0800d2b009bf4823c08016751a795c8010080af1300b52c8008080972b00030480825982300086040aa4003c7994bc0052056088001a1a6f4401d808050ed00075c801a0800e87036190816e060a9401aa0800e270d6d8080300805921000560809608000e90f066480c4082af59000444805a05af18001808003a90f8bf8802a59ae340044119084029408007d3007124800403066c000c098e8c001e080e833000be8803808007eb407d8880040ec1f00012,
  0x8132f100011480ae0801145025128800201d11c001808220850004b4802a0823329001180803c51d7180046036ccc000e0800ec303c860806c06bc6800c4c4380003fc1d93580006c60f6c0308081033700017c80be42ddd0010454a8080012043f3c006008243d700016c803a09bf700038089e0330000208034025ff8002c08003b338ae20800a0563dc001468881c0058443b8c003e4863e800d003d9f8003c08004450700e0801a0b85ac009c08127a30005cc80281dd18c006e080336b003b1880100800acf00e808805a080035f0068c4804404bcac004008019510013bc80d27f5b58010e64cf5c03e002711c00584e1c740002080044f12c27880961bb0b40090080574d025174800a080006708000a75c470900d20849f9f000054807a0800115819ac080c0d7b840004e080015d05837c8012087afdb0000808064,
  0x1f7418002c080285d004be0801608141670015548080c7366c001608244d50000788018080018d28cf98812208008bf018eb480900c63c0d000004828c080fb2d00434483243d661400680557ec00062b47f800300f55180016080337903216c800e080242902b0d080525134d4006c080ddab0002c4800e08011d7016d68804c080016746b2a080a22db3c400b6559250002e352554009808357df00008c80ea053cb000947a314800980800c6104a9f8810e0806443000c2c80e41000067614aec806a0800d0100588080e00800511002ec0807e0c4bc4001e080cdc10001e880880800a6700d488805408002e3008670803808083a70003e080e4080d44b000cb8802447db9001b42c4c48002408013370010e0804e02145c000c0800133079c5c8002046448004c08000c710a67080500800fd9165d1080c4b070d80092057a6c0040cf2514003002c6040060,
  0x800e2100e9b8802c080058f0039b0804c1dd078008008003771022388048727f48015c08007ed012d70800631a264008265a2a00050334300007e0800ac19df9dc815a080018d0771f08080080300d00059080602de45000420800e2f00858480580800ffb0044dc801e08005ab0f6ba080420803fe9006fe480260803605001390803a16989c00bca5aaa4002a01b530000c0801cf901301880100894a81000018802c08000430c848080960800e2700301c803c0ee0b4035408018670049f4801c080086950ed34801a16625800460805a0d007c44801a0e48d800ee080047f0068ac802a08019db0042488096023724000608006cd027f6081203a1b20015810a8f0003a1de0d400500802b9700913c817e080062b0059a0812e3ac54c001031a0c40048a05e7c000803d00400300ca208d000004814e2971f8001a05209c00040813d83000bc4802a,
  0x800ddb0076308024081265900203880060471c40004d76b5c004205ed70006e1a9ad40004080013d080044f01731d0014c08b84004c025c5c0036030c60005416d65800483da538004a03a24c001e084665d00017880840800b030baef0817a6956b40046080044300d9b0805c08129070000c88036081be290000a4808805d2dc01d405a24c003e1ed2c800120800a310817ac800c08045c701d524808e03ed60001a0d49ec0036085dc00142080063d425b1480da09048ab000058822c08024d9000bd080360808f53000804805a0952b000560814f4d001eac81d808108ad00021c819808082cf0003b4801802b014002015c1e4001e01c558004208009ad00562c8034085c4e900018c8002080c03700065880300806607002168803c0800b150c2b10807008010a533f2d08030080004f033390804408112a9000118849c036c90001e0801ead02b1c48036,
  0x67434009003cef4007e0800043062dc081260800c8303f684803e0802a5500075880120800eb702750c80284c3d3400680800fa72c0fcc800a08002413697208098080136d00c1d0806008003c70113508012a54334007e0708b000360885c4500001c81da082b90700059081ea0418440012026778002a35ccac007a0800fb3007d308012117f1c01f60800d13003c60807e0800dc70f80ac80440801a51000ee481c8030f4c00307ed684001c04e87c005c0820257000df48012022768000408001250170d080560800617034cc48016086c8990001088024d4e350004218cc3c00920805bfd00039880b20803c35026a9c804208015650258608032675f04005e8d7740000c0806647000348801e0860e830000b480728abd480068037a0800e204c58400ba0800b4706978084ce08007d309aefc80d20800337498540801208022090b244c805a0800e4b01b1f8802c,
  0xc92fac015c08005810043a4830e02c920003408045f700091880e408003d7059d30803e0a2e240034070a7c00180917f400360800151043230800205117c001c1900ec008c1238a4004c08007bb0182ac8002080b053001cc08030307e2000480217f0015c08050ed00060880a208c17c017202355001526aca9c0018062b1c01980800d1358541c82443e448c0008080b819006ed4802408050e300367c8024080cf5500215c80d6128b9800420800071080059f043fbd003e1b5498002e08017c9018a2c80aa08bdc850000588028083e0800420261b4001a08008f5180920803a08008ad1a0ed48066080017b43d820804e0800d3d032bd480d8089dea7000024808008185b70003c480c4088636900002481b801c514019201f3d8000a53505c002a03603000800800239015950816c101fe80024080017f01d010805c081c9d9000188808e,
  0x800a3d04821c802408024fb0ddd3c80060734d000740801b23019f28800c0405d0002457719800060817c2f0000f480060858645000190807808003d108004bd00956100361064ec004609ab6df000018824051dc6804bc08000ef08c97080240800ce500df08802408000a7025e608026020324003418de8400ce080024b00d610803608002e3007a9c80220ae3600074080078b02db78804e0605140024d1df2c00720801e2f012130803022d99000164bc4740002080263f02bee0803a0802221000ffc808421b91c00a46d276400040800565021384800808058f901e3d48048d3b944004e08004631b45688036019f7c003c080090707f48c80601e50b4004808072cd009cdc811a0f99d002580f9940001c08242800560800b930014d4802801d87400500824d310001c48052080025f0230288012cf461400980800c6d07295c800408e374009c,
  0x80ea19000548801c3ee680001808001cd00bbb080e490583800bc135830003008016eb002c50801e0802405001bd4800613c80800060805b6700d7b480180f08e4003a080399101a898807e080149905ee3c803c05e92c0006080214115ddb88024070ad0007ad44fd4003a08541210001688012080019119212c8336722838066215f0c40040080161901017c801ad1fa8000067180f4001e097a680048037af8001e080094f001a14801e080074503bed08006082265d00048480840809f95009fec80042fe8b40044081880b0002ec801608000430e7c60801240287c001e0802af1008100802a788f7c0056080018502260080340682c8002a051b4c053a0801aff0362d080aa7c3714008e080015108001af01d5e100140805a5b00e068800608480070002e4801e080007f04e9d0800408013df012e288072bb2b94016a05681000b20803a3101e93c8144,
  0x81c9c006c02fae400b608005950248f08160840cf000f8b3f900001c080092f183af8803205878c00125a46c000045d7248006c089760036eca2184019c08022b705ba7c819e18ed300026261a3c00100246fc005c081002b00265c80720802e3f037778803a0250d4009e08000c10800419034739003c08188c50006e0801e08007e1039ea4811a08001e7517ff080420801567076eac800408100030034d480620208a0001c080083f023b98801acd103c000402165400740802f6f006d8480f60801a8720960880046ec070000608000431ca64c800e162fc80012087f88f00001c808208000b303a380813203d884002c100c7c070e0809b630024388034080001f363e40801e168ce4002a08002bd1a47b08020079e10000a08030fb08139c806e1ec680006c7ff8f8001208001af00f6a4802808005ad4b7404800c20289c0032,
  0x80671900036080ba0257dc000e152410006a6ce55c000e080030139ad20806ab7c534012808023630011cc8252080426100d268800c417f80004008001c93e070080d8041cd0009008001c101737080501336f000d20800f4d09c3148010093bcdd00003c805a0836f6d00025880b4026bb00062081be1700016481a813f71c00321ab658004c67fda0003c5b6518000208001fd007b34803601ead8007808032150023d880d82375f8022808033830017c880100800071a8c5e88024c05160001a08042e300d0ac802208001b1080032902b7b90452080aabf0001f48064099bc400720eb2780042080594b0182f4801e080010f204018802a113784002aa95ff001500805f6301ea50802608049d301111c8004081caff0001148014081df5f0000bc8010024f240056030b68003013caf8004e080050b2025ec8052045618002008005930f2d08803a,
  0x119f24022008475ab0001bc80d4080fa7b000c7c80400341c400063a3b48006808000e925dd6880820629c4005c044fd4003c9f999400547ae6b40394080d5c1007a1c803c080028143056c80263006200040080ceed004c20809c051e5800fc080016f00a5f0809e0804f250002d48024080015101be5c802808016af0271a48044084e461000034802e0f415800d808070ff0002288218080025908006ad00c2d901ae0800097bb6df4804a080071f01fcb8801c917e5000740800175050a68800c08006fdc03cd08072bd3ee4006c08030550042bc8010087992500018c801a080ab890003e08010081a4c10012c08162080010d08001cf0a2b65006208005d10062c8802401f3f00072080fb3f00322c8046080105101e900802008001df08001e706494100e4087e16900008883b2080035906737480980430e4001626d9a8007816a9e80074763060000a0804bf703908480020309580028080887b0065b8800c,
  0x3e7f8400060800071050be080b408011a50010688018b9194800560801d9905cc9c80a808052a500115c803608002830189e0803c0800dc700fd18806c08006f100f5508064080194909a3f88072080aa5900728480540817a1f0000fc809002d84c0038080bfcf0031b4801e08005150502108018a25a4002aa080029308003e50238450038080077301aeb4803a226cc80050083f11b000058846007d868002008040f70007a8800c08009a3022f3080f002449000662fee940010080786d00e93480361c44a80038087315d0000288096080285d0b1d648160085f6870000848012037578003e0818467000394803008002831f906480161a8890001e0800b9900ad9480066792a800780804c57000c7880180801c0900451883260809d310017a4801653b0b000120803cdf02cf7c80420824727000c4880800228c80138adbc58004c633a800018025410001808002dd0304208182090ba40018,
  0x4c3fc00be080011501e7c880e40805c0b000a808150080b64700372083d4080009d1399e8805408024cb0ee850804c098fe27000018803e13eafc0072dbb5a80012492cac004e8f1628007c48d9e000a4080d957006538809008001cf08005e70128f900a00a1f58000247fc2c00880802acd00a26c8144a392e4001ed4c82000140215d8005a080043f03ce8c802408003291430fc800a166f980020080af5d004b98803408033070094808036080013d09486c800608394b1000198802408001911d844080141ba058004e2c1c4c011a0936ec500002886340805fe7014ee080240802327020f88805048e3a8007c080001d080006d238f8100020801ac900481c8046080017b2ec4d080080801ad70170e0801008157670000c0802c0800f430fdca8804803bdf80118197f58002a080023900750c80240808c89000354804a020a28001c01f2c00090021120004e080103d02787c800c,
  0x8000f1017fe8803008015110030d8818c09138002b83b87100086080091d0c398c8006174f0800300812f05004228809c2bbd6003a60800b517e3a8c8066080049d13e138805408003010e922080500802abb00130080060803d73001a2c8016ae8ce8005c080083316aa70807655fb240096080e6cb0002e8800816c49800540d8740003608005d5007034800c080390101861480847fe9bc001208011c52e4a5080940840abd0001f88054080061100c24080483d1790002c3da128000c080074f06e8c0801608007cf093ce480140f897400f0080017f01013c8174080655f0119bc81f801c5c400b80801a2d005ae48096d329d8007acf65b400ba080047f33b3f0803002897000340800551038fb8802008031c30165c8802a54629c011201b8d000020860ec00160806011000900806c7d5668004a0800265051fec80d6080539900055880187cc128007a,
  0x80086900513880164217c4003e668980005a080019108003d101933d0024ce1acc00220805e0d00504080025c1e7400060860b0004608001e7049c8c80500805d7900849480280805c87009f2480981be71400120801421093760800c1306e800ee08001390549848014080090700ad8480160800aa974bcf8800c08000c104140080f008074390002a0815008002cf05898080fe08176d700020c81bc056f3c002899f48c071c17d134002e030468001e0bc3ac00502e05dc004c0800ab5013bb4800c5d16a4002608dba7f00005080042e75c80012b54d6c001a080476f0028d080102d387000449f8038000c01bd9000180f8000002208000e5055ca480262ab750002211deac008a05ea58000c02d600001a04c75c005e066b10003067acd000b625508c001cb9a36c0078029b8c0012,
  0x80898100b0dc802c08007e1100364805208008e90a1d90807203ba3c00fe12afd000460bafe400060800b037037288072127f5c00a807f47c002013cd44005208003f50142e08012080998500053480ce09aee000520800269274fd4802c08036b900369480a6080017b05bba883fe0802a8b00165482280800ae7002a3480060800239016e40809608019930018ec80040f2de4002401cf5c00321334e0001c080625f000fa8800613b7a40008087364003c0d7464002e10c8a800200801a2d001a6880162941ec001e0800355057e70813e0bc82c00ea0800107080014b0d884101800800481228b4080020800dc7008f0c80526fffd8001ab523ac00d60932bbf00001884260809f730082bc800e154090001608002ef00639c8008081adef000c6480fc6cc6f4001808181ab0002cc807e671bf00058881f40005008000df013ca08024080042d322a388018,
  0x80020904fc20801e2cbfec01380800cb302eb8486e0080a70f005d2c808a08003cb006fa0801c212a78001208038530173c48072080037107d160806e084eb2d00016c80120803ec30006e080540e68d8000602119c001c37c1f40006080142f0099d880a408a021d000020801e0975ded00001c8072082daf70001008064080110b006288800617700c000e0e921000160bb3bc000e084a41900014880340320a00012081d3f500009c80a22b2f780002083fb4001c063c540048046c8c004e08010c10bd3308080080013908005bf0211f103540800edb0276c8841a080312d003d7c812c0800d2b002c9c81548b3cec000c314f1c001452a26c0042090e763000010802ec6c6fc007808006bb51bfc480541fac7c002c0801a1700e804800a08016af003510801a080036d08005570050d5000a0800a63008808801e0825829000144803843efc4006a080164f03040880300801f4b004c98801e,
  0x362b3800181fa4d800084a0d5800480820c4b000328803415d170009e056d34015408236870001d4802608013d9382700807c5109d800f0080011b021528800857dc88003a08000b506ad4c801e080b3800360803661003c24801e01b0c0002402f418005c08001fd0cc5c080120804c2100175c800a0800515022b78804a0371b4002e08000fb08006a1022a89001e0bad740008083515f00013c804067d2a4004e080006d08006b903c0f1008a081a0b90000e48092b4d8c800ea08003a10074148502080035916ab20807808028db002df0800e027734005a4b026000a608035dd000474802c0c0f11d000004800402388c0002807cd0002a0b06840006080078b13793080280800935005100807a1505a4000c0aa57c001e080a7b1001348800c3ac36000460d275c00da01ece000300faf00001c0c1e7800200812d6f0026488034,
  0xa60f2c0090080296500075c808a0656e8001e08025f9004aac801a0800d8d01fbb8808809c768001481b5700012212eac00300800281016e2c805a08065710002a8800c0b1e00002a08002f50885c48088069654013a0801b4f006058805e0c11f4000608052a5001da08006080052702358c80680800557187a5c806010b1ac005808042c500152480069e5d58001a05c15c02dc0d4bdc05b0603804002017fda400225348880014727fd00018022ae000067016fc002408131a100017c80580800e27040fbc803208f3689000068803402b6b00054027738004a0885340016080eadf00070880260804789002584803408000e50a4394802a04e4e0001e05655c00562e1488002e05f4b400540800493030e04802c0800fb5042a1c8076080013708002a5028f510104122938019e0800191280e04837e080227f029ff08064,
  0x80074f011e74802a08000a3841200816a82ae8400120800fad0085e8803608004cf0153d4809c0380cc00be31ae9801ce080139100597c81500800a1300aa04822208647f5000138804e9cb8a40038080a8b50001e4808802d4d400120271f80008082dcb50000c8800c1343000042096a0c00b42c348c001008001750229a4822a0405e00066080100300916480a87e97ac024608083b9002288802a080a79300cbe4801e0861dd500026880100806d7f003258802a12c4ec0002cd4990002a08001b700e464800a0f5508009007e1380002080952100463c804e080014b0256b880d26a2cac001801d73400583618840012cf3660001e080119b001b0c800c2e1cc401bc0e691c019401ddf40400080013701db74816a0ab5b3f000008807e050884001c0492e4002c080614b00f6dc808a08028210248d88016020afc0030,
  0x6a07a8002a0517cc006a080684d009d80800c08036530005b8802a31d754003c081d94500017480120946bbb00001880a2087cf3100005481d00801ad5002734802e083433d0001c880e6dddeb40064080232f0006e481aa0801ad7009c9080300801f910436b0808408045d90019c8808408010032c8560806c100000d86c0b8804408000e32e62808024080085301d878804e0800647d1fda480ba080062b08d95881b402754000f6098814006e07ded8001e19bcd40018080026b5ee014803a03dbd8005a080059900ec4c808c02427401561ff2e0001c1b2dd8002a0349440108080152902b20c81fe096f01f00001881b20b9584002884525c00440c2d1c0018175a1400be0801807001b6080da188d0400ac0800b6f0024b4804208012790a54b08068080085f004ac080f6080009d01c78c80d6080215b0efbf880a40327a0000c08000bf08001670d68f900163b49840024,
  0x32448002a080003d0588cc80440845f1d00013c801e080e1890050c0801808016e125c850800a0800bcf02435480486fe5a4003c0e9b8c000e08006f14855e8800a08005f31b1adc812c080e287001c2c80b6080109155af0080043b59f80008080409100f8c880060806f8300022480460e4ab0016808034f1001080800e5f91bc00460800dc900ab78805c080036d0069e081180809557007a10823405a2e800fc0800ae70066308428089240003614130400040a2a14005c02404c003a08000a701dbe08044065c980034c19c5000120a6a04000c020304003e05f42800300804ee9019768803a08728e300003c800208019fd0c7c60803c08052c90009b881d4083900009608002bd35c12c800409828c00261d8180005a080cc4d0002ec808e6735f0000e2e29a401ce0807e7100d9a880c00800b1109888880ee0800095080011b16a8150066086f8a70001508014,
  0x801537001038802c080715100c01080ca080150b0db1148026288b300028080033b00a020801e0df13401040800da300280c84140804b6d022dfc83dc97550400c80242840004022dc4001a083137f000050802208003a90aa844803c0800097539bec8038081d94000a0f48300030080da0b0005708024080326b000be8801e081564f00051c800e44f950002e27d26c000e62d1e8002837d088007a022c0400580e484c002a0806d99006f90800c08005774f7418801a08010694138fc800a045990000c080553901afb8803220f1d4003c1de0ac01ba08003a148c228807e0a9aca900000c803c0337ec00380808c4700437c80181bed94002a0825b9b00028080900800a3d1e506080540800eb74049388022081d5750019a48120080099b01ea8c80b60801e8900daf881ec08000c50301f0825eb2ac8c000a01d2e000120808411008b5c80ba197fe80018,
  0x80094d0027f0804208007bb3c993c802406f38400ba731a9002a01ceed001980e04c002ba3c272c002a08008c300449881207f5d8800102800003aadfc880123515940024024e3400184d2a1c011008168d1000194802808036350007ec8056080069d285fa080d24cc214000c080dfa3003eb4804214f4a0002e080199300180c80260fe4f80006080008b053b04800c080013d080022301462d005a0800599043120800a04ddb4003c0800139080094f00bbbd011008007cd004c0c80240807cdb00a64c81140800833001f84810808041330055cc85e86f9f8c014208000b5080024b01fb61006c08000df015888802605626c001602b4d0002c080079d001e88800411d5d00006080abfb00854480b4080092b0034d4806e0807fed00022080600801bc50028a0801c080ed2f0001c8808c0817d230007f0807e08001d30085e4802e081dff5000348802c08009e30114208004080264b061f38805c080035f1e06e0807c,
  0xaeba0001e2863ec00660805597005298803e08021b500209c801e0801183043a6080300800a4905a3408016080575f001b3c8060080001f10980c807808029d7012bc4803008024af001584800208003f12ee500801e0703b4003c2b5764000ac1d568008a3b457c035c5149ac06ba01bb98001c0803001003540800c080c3950004388018258828006e080040f400474801c03bc64003003cfb4002c080027706b98c80120831d1b000238803c74df50001c0800101297d688012080052f00c6b4800603223800120801bd1026004803802b3940042080145908801080100804937001950810208585af00015c8014068d8c0090080017f097d54803404b0e4003c095e44004a0d8e90002408015d7005f18804c0801d1b00de30806c231f480018187a28003c080026b8b7fd0802a021e64005a53c868003208005112043ac80100800665032fdc802a,
  0x80121d1312f880302480b8002a08000e9022074800e022e6800820800fbb0026dc801a06fd60001233fa840010041a9c00064c239001020425340002081bc85001478800a08013d90155f4804e081e44f0001c880067f73640008998e04002a085c15f00005880180804d0f005df8802408004251214508010080001d08000c524a3b1006ca3f338006608002dd6bba3480a4adc2c400a62c2ba8005008bde03000028801610008bf04d0c4801e08013f90150308078ca8a20007e24d1ac022808045f500731483c808065b90145f4831008008210404f4802a089ade700003080240ea8580014cfeae0002a080103d0029b4801e0805e5700047080060800b9b01b5548004033444003c080848300066c80384016bc000a0801de1001d40801808000b30800115048331001a054dc400960a71d3b000010800601f00c004ccb468400260800c5f0450408060080059500bc808010,
  0x24ff08003008015050b4938801236cb2c000c052864003a08002cf08004a30078a900143e36000040083760100018080140800f4f40f6a880be080657100b4848060080082900363c801a0801d6301f82880109ee0f80180062d48023608cd3ff0000148016184050004e0801b7f00d854800208001e70b74f080124086ac00120800f070189888028080614b002358802a42f57c03866c182804860806df700bdc480040244bc002cb9950400068206a0001c080016700c1c880664ccddc000e080119b009800807c08002dd0061c88060080ae49002ec880060803c85011214805008004fd014b84802e7d1cc000261214a4001008004cd030ce480360813b6b0005e88110080276b000848801608f1540014025694006a0800755024960801a08068170070b4801c02f4e400600385ec0230080cb59000b7480cc080be790001e4869617ab5000160800f670119f4801e,
  0x806c2b00d8e080221ffcbc00c6080003b24edf0815294ae1c00820800bf50895f8824218b204012c161f74007c19ab5c003e0801c1900e0f88028a97ad8010a0459ac008a12d1e0002e1227fc0008022c64002808014d505385c8032087c999000080800a08000b30800277018535007e08f98150000308038080013d00e300801008004070ce9a0801e2e7f3400300804561004eb4800608017f30a93988056083dbd10001cc80e80800f6b003b64803caf4994003e080025100bfc8804c5d2af00072080281f0052d480e059f1a4001028ba74079e0273f00038bf0a40001656c2bc00020802c4100065080400c8bb0006808fe400028412e30010212366c00aa0806109011be8801608b113700009c804e10fef00014080224f001bf8800c252730000606ab640004411d140096087e35f000030803e091054004e,
  0x1000011080006520bae9001e08001cd0149c4801e0803dab013650802cbf9a3800600384c8039c080015d04bca08360080b7d30005e080a2081827b0017d480a00807c69000294805a080094d098328801e08045410010a4802a06e8f8004e080013d08001e704e715001808001c158f284805401a49c000e080a00d008948804c08002a1598b90801a0800d81004ab480b80802fe7000f2480542e9d64008c298c1c007e02b150002808001f708004ff00e1c1002a01d6dc00300808ab500042c801a0803d730055488114ae2bd0005a040dbc01e4081e5cb0000fc8030080401b042f0c804208aa1a100003080780e32e00074a5df1800c608001079142b4815a09c137d000018801e938e1402940806f400723267f0001408023090017f88012080004f0458e4801808005cf005c54804208013eb003d90801808010b10230c0803a08002e303ab84802a080236b007e78809c632f4000da16ed64014201a7480014,
  0x10a3a0019454c81801840800377573c30804a97e304004e02bd000084117aa800b80800985097458807e080156514adbc800e1b0a10000a363dd4000c0809d5b001be4801e08003130055c88134722b60001008002831aaa8080500807a650006208030080109302c480804608005ad0151ec8062080009d0264d080d0079f5000b608574370000648016080095f004368801e08017e10533dc809c5cce44006e0812083001618822c081573d0023d084400916f00030c8fff0002801a5e0004805dd50001a0800bb70943fc80220801ce1000858804408000e5101b70809a08009fd008f64804a264d8800280805705023bc8805c086ff050001408018080a26b000170801c083c205000048800606266400680800067027bbc802412d4bc002808024790007ec80f008000610f93548032243fa00114080ab730015c8802807c668003622d52c0014038e6c0016,
  0x12d7b80006080103f12c7ec8086021a1001d8080201b019e0083f8169810001c0a1aa8001802dd68000c455c7000244b29b800140803c11020da080a208145b700034c802e08021d70c8e8080660834b400e0b52b54001805866c000a02b830003e0800bc303bac48184d1d99c00742211dc006c0801e17074b2480c608000950ee160807004b300001a080337300f40480280800dcd00570c80320801e4f0018e8805208013690029f487340801ec10015c4800a0802e2d009f18803208012bf09f6a4801c0800529013134801e041ee0001208003c785e7ec801e0813e8f0021c0804e13e72c00060966a0500001880562c1b54001c0800191080038f02c5bd00ce08297bf0003388054080243d002bf080340800a6f0025f8816808002e313d5f880323e5b5c003c04f9ac000c7ed85c00640800841013b54800c1fb7d4001a08001af0800301030c51001e3d912c030a,
  0x433cc800140801b370fb8a0802a2187040022207f780014822c2000540801faf00e37880e808009c7da87b88126049e0c003e0801f97109960808408011050040e8800a080e3e1004f8c807808701ad00005480420361b000380800be900baa0801e5e42c4012c0ceb8400180800db7066964800608004c725da1080a00800b0300e4f0815e080108500ba1c80040ac554d00000c807a08e1d910000288078136ac8039c4efd3000400fbc100014492968009608003730366ec80160807af90022b080020802ce303b87c81382832ac003a03a30800300800f95169d888012080fd550000fc80360e3d4800023177c4009031d234008e2000005ad2308806205642c002e08057230008b8812801f5b800720f491c0022034200023001be20000608022630126dc802e5030e8002612cb7400823b9a1800360800c5b4fa364805a,
  0x2c6408057a0495cc0024081b5570000b4802c08000bf080015101a925001002bd7c001e0800de71a272880082cae180028060258002c08005570116e0805208012b9007d34801e0e7d80001abd6fdc007008059450048b4803e0824e0b000b30800a080003d10d76c806874021c0010080160f13317c804a058f580034053f7001167a3c5c000c0a02a3f000014800a0804f49005a78806e71519c00760800cc70d52708042084cfb100009c8024080144d001644800e06e46800420865cfb00015480460801b05151f088366080266903b13c83ba0274380074080026908003970070d1001e0803bff001694801e02285800040800335066ff08026345494002e0716580056080026b0800607006975000a096d4550000188036065dcc007e0ab1e00044564328000609d74400420909fbd000038808a3d0cc4009c22c2a400520807c730082c8800e080ecb90020a4803a,
  0x8182ed000810802408010871d2cc8803e0218a4002808105f5004f74809808004cf00998c8064094dc250000248032080ac57000da0802a0803341008fb4802e2aaad000b408010510802c8800208028d908a2bc800c08000890376b4803a0370680020080136700489883a008367f10004c880da0801d5d01cafc80b2080c8530007e08072080059500a824818c080021d01985481f8082dc110004d480380839d4004c03926400120800a610050e880200801ca3001328801208006bb14abbc801208002e7066d0080184af410003c10b6f8000408003e500d950800c22f1280050aa55280082063dbc002c941ef40078081d5e500019480060802a9d01e8c080280800aab1c9170804408006df7261a8800a2bae7400385b6b040024199bdc00be1211a001940807a1500063880be081ecaf0003b48104081c579000274800408007572519f4800e080042d08009230041b10058031ce0001808168490012908134,
  0x380c64003e0800bcb8e72c08090210a6000d6080249b02085c80240800bfb029d0c800e08001611a8750801e080f01d00013c800c25264400640251dc0038dc918c0036082a7ed0002d8809c0800a8b59b960814202586c000807bcdc000a08002ab0053e8801208002f90076bc804208008f90021f0803c04a508009e09145dd00001c819808233c30002e485fe17d99000bc667898002808387f10001f8809805d35800040804fff037ad08086a898bc000a0bddb000c008e994d0000308078080006d13a3a0801e4cc0ec000e0c9c380048081eafd0001188004080468d015990803808074dd0026c0800c88b7b80024080438d0514608018080699700071080580816127000780801e06822c003ec6f058006c12b470029e14a3fc01ce0800dc7001698807808151630002e88372080164501f7c481162eacf80024090d1b300001080243d6c78001c,
  0x80089f00489c801a0659f0001608007370071f48002301dc0003c0814afb0021c88012493d2c004c2ea724000c16704c0008084151f0004fc800602f678001022e7c8000e717d2400880806f17000dd48162080064d0047e8804403ba40014256d7d405f0157b94001004f434004a0804d650071d880182eff78004206416c004208001070104f08018080004f08000bf058dc10010115da0001e088ec130000b4802a034b90005a1b05ac000208000d30783088028080079d031908801a6ff0f4004008017b300e30480260800581014af8802a0549bc0018080517100e23480240800119080020b0453ed0036030fb0002a08078bf00080c802a7cf598000a106674004e0800aa9175f9881ee1f2d1c05440800c0b045e94801403bce4004208004550565a8800a5489ac007230e550001e246654001e0973f8001e,
  0x2587cc001e075c58001602d81c0162083715d000048803e0804273021fac80a07a49b4007a06b218002a080358d00cd7c801c88ec54003c362a6c00380330d4000c36df940028080f95f003444864408009a90220e48012044f90001c0800d2104bd988018174b8800300800053080010f0dab0900148ae3e000840806869002ac880720804dcf008c24808208004cf061d70804a03ce3c00280800883602ff480a8499e540054d9f5cc003090e70c004208024cb01df70800e080076d05908c8006081b49d000ad8804608012fd005bec80780802335002e5c80320805d5b002488805446f340003c0ae788004e0800ce5004b8c80c61f20a00066080bd670008d4808a06b2c00070080098f0108608050080016100ba40803a0802dc701ad84813a0688b80430080001f0800565086e69013e76d2140128080072702cd0480820800191080029300fcd9001a08009c70d0f7c8028,
  0x804ce70019bc802c0803b2d014dbc80460809751003c4880d86fe44801040800065033640819e0dc51c018c41f8cc00700800af10492b4801e08017230298b0801e03c8ac00ea0ddac003c843775000ee1ecfe40002080055d033af08006080594b004ef48046214a88000202d5b400b20800e2f129ff08018080003d1d4ea080120800bdd07ec84803c0803aa9001554802c0801ebb0054d48094086d1bd00006c80480f04d400c20938b001260b8964003a0800595009330803602247c0074080010f00f6a480dc19689c00c608002f50204a8800ea8bfa4002808055fd0041ac8008112b14005a08005ad1b0b48848a0803481000e7c80f8080174104081c81120a074000a808000a70800241040e3100d4184a78000a04d7cc00060810079000168800808206270009c880700804847000ac88002025124005a08002c5021100802a08086e900115c80c4080018500ee5c8098,
  0x8028f70243ac8174080415901e77c810e19ddb000e20806fd7000bf4804e08004070057f080380e2ca0004608061e100059482b808009c707425c80f80809bcf0016248202c35c1000f0080733d00027080fc1873680008086181d0000688006084903300005c800a08002771404a8804808005c94349288020720ce80024080028d08002ef012d710034046758005a080448f02a2c48020028dec0106080f0ad0004c88152080946d00ad8c804e0801237460f288012586acc000c088092900008c803408013d50022d48032d15960004273d7d400c0081267f000cbc809a0803fbf00196881fa4b420402e608c47f900001881980d64e80030adf83800500800d2b00bb288066038554001602fe80001e08001eb02124c8012080022d1d8da081040803fe90007a88030082cc9b000098802440dab000960883cc003c4070ec0006021ac0005e216da4004a0c32f0000a,
  0x800e210bf7e48012080004318e778800208190bb0023448024079eac0010080393d007df48008080c019007f9c80fa080585d000678804401b2b000523a887c001e904530001e33fda4001404156c0076080004908000e9076021005c0810f79005458801e0288c4003008019b100922c801c08013f90042248018080664100414c80140477ec0094080222b000ec48054080010f017ba480625de24800fc0801e7111249081d45244e805ec08043c70023d0807a080177b03b09c8004080f8c900183c801e0801615007ae8804e0800c410121a480983356b400a6080004348d6e080183780f0001a7c040c0004080062f004fbc803808061cd0268548028029d24000208007f7977810800a7ce72c005c0807efb004e74801c8c9e8c0030260bec00080803bad002804800608b70cd0000b0803a9cdf2c00120bca48002009e6ef3000008801c08045f7003a20805a37512c005c,
  0x2efe2c0030323ee4004008038cf003204800608003fd27fc18807208000bf080025901f26d007e080034700c19880901280e8015e3c1ffc000a0801afb023f88800e08005ab0236e4802208019a9005268803808002813f83f880700abb58006c08e5df900003080200e137000fc080a27d00030880c463747000c80800359004e80809c080440b0008a884fe02cbe400102b9cbc000c080c83f0070448012080290505e3b0804a3ae94c001c08002771e954c80e6086e51300002880900837603000088802e0808f65004a4c801808032cb00195c8062250c78006069d838008408002dd00e560801c8dc6a800181115880012080395b0105cc8066080b4bf00088880125ac33c001808002ef00767480ae080008b08002d701b4f900180801b3b01c6f8806c0801fff00b8b0802008b550001e0800295012844801c078bf40054080398300527481d0c0b83c066a08000e31b24c080144b43a80016,
  0x80102b002260804608046cf008304802a081231f004140807e02c64c002c08003050142548006025660002408c09c50000388010080229d13aad880128c097c005c13eb9c003c080016f030304807c04286401c2080127300df088134a9cac0030045704002e20810f7b000c74800408000fb080036d012bf50060200d6c000e08001990371c8804c0800871043500802a0c867c002006d3dc004e05dc50013008003b3029430800e09857bf00001c807017c514000e08362d50002d8801c0800029080025720f221000608012b9031eb4802a0693c000c88fd310005e0801efd00177c8030080b53f0004bc8048082bde900005480680801c13001c2481121e7d70017c220a7805640e39f00084080161b015688806a08007c3030da4802c080373f00497c804c1de5fc000c02abdc007e133b90004208124b50000cc800e039ef000166f389400b60ae0fb700000880d2,
  0x8005e7080071300510d00504738c4002a08001a5031c60804212118c00ac230acc014c1ee93c0024080033d0178cc808a0800be90ecab08024a2878804cc19cd700048a9ad6000320805c05004384801c0805b970036548012080d29d0001e0806e10cafc00280800e1d4533b4809808001c902c8c4806a083ed5b00051080960800df3443e5c800c0a8174002c0832e1900016c801208002bdaf2e50801c08003350063d8805008017e104ddc880540846d0015a05993402001010b40024026b1c0066287378000a08678530000b4802ad32d800012398d84002008ada8b0000ac80346fb82c0078082ea0300020480f008011ab019b0c803208003b9005a80803c05934802e208001cd03925483704fa99400300cd6a4004e2eee2800380800191d352088028075e28005425950000200800e5d0ed440827a0800f6b00fa74804a023818000c,
  0x71bd7800040b16f000480802bcd0c1fe080789d74f000060802b270023dc802a0801181011970808a48941400c669ec70021801dd40007810000a30193d080540bd7a80090a3a768008e1ce30c0024083175f0004ec803c04770c00de2be33000f80801cf9004100801c34219800d4260f2001362fb05c001e0801d87009768801e08585400300803e0f00084c8036091950001401e77800c608027350006f480303fb98c00f6820090004e080257301feec830a080028112da408188080078d03ef50804cb95e78001e0801cb70cb4b4806e45760000660854d9300015480ac0808821000894801408006f10f6bcc807606e6b800fe08003c70542ec824408032c900845480a808038e30115a4801e080d21f0011b880146d3090001c080b25b00ba18800c03a440002a080801d00552c801457cc9400400800347025a648018,
  0x80051b16c91c80f6040240001868a890003ac2664c0008029f2c008a080139f0b1748814408001012b80d082040816541000608808e4f680c008a080020b27fbb8802497e930002408bdb6f000078800c0e2bf000780e88600056080b30900c08c8078bedef400060bf70801841cf9500024023c88005664dc2400b80802c170005948222081b7ed000f18803c06b9d000b0321310000408003732aa938806008a048003c080015d03c2d080980803e2f000f80802a18371c009406bbbc00500920ec0046081212b002ef881be31535c0168080051700b2648090436dec00600b5d3c0052039a08001e090c5f100003c802a0489a80008199cb8008e0800107080016f07287d02240385cc029208000b3030ba0801ad4915c00405c112c001a08006c508d3b88036037984004037cfec010a,
  0x72330000c040c380056080d9a900496c80280800101440004801a3fea88004038ab880014036d4000662b7e2400480fdb8c00420800167cc0e608018028f300012080a7230003d4801e08008f90086b0800c02ee88004c08000f108003d706bd610014070858000c08458450000a0801c0c7878002013e9f80022082a17b00027c801409e6bc001c08023c5002e74803e08001f301134881c00801393000d088222a1ab7c01da0800f6b025110800861b340001874dc70004e20a22c001c098e2c002662ec900088083b13b0000608060080430f0005a080f802e3d002680800c2531dd60800605588400e009341c001803af6c002a080002932ad708064030c7800844c53c0000802bb10001e0800e3b001d2480220826a97000390804e024eac0008d354b400ac080051504b5c481160800dab01720080ea,
  0x80121d07605c8096080de4d0022388068053258003a03f32400481df91c020c08006ad05f0fc81aa08021a1035fc8801e02888c004e08c3c3100007080d801e7c000d8104dd00100057210001808005c90409e080060800139027ccc80180698dc00380801acf0fa5dc8070043dc400300a9704000c3469a4000615e490006602c66400200a44140336080275f03cda8805e093aec00840f66e4000c0801ead05cb74805a08d7ae50000488060aa3d480050080f595000188807008002b3080050900f619022803100800260209a400120d9fd80040060c180026080266f02de9c80221fff380018089e4b900001880860802ec3001b4c803008089db0110448070d2c90c00062b54b000fe5503cc005a083f00000c0b0b2801300805ae5000ee880ec080187d00757080be01a9340014d49f9c03ee,
  0x800455013260801208009f500dac4802408224a10000cc804a0802e07038620801e080335b011564801c0803ec9004b3c80204f96e40058080058101e654802c081b00500188c8010d41534002040f2c400d2080b07d000260805208f1b1d00006c8036075630005408009852dce88801e84ac5c0044b057fc003a083cdf1000210802c0800209017398801008004cf003df8803c0805a77005340802a0800329005154802008006534efe3c802e3776d000060d713c00d8080008308000c1066f6d004a080031311bd0084f606e82c009e39bde8000a086a44d00006c806e0904b4900003880600802fab018a78802a2626cc0004ba9054002609b480006008002c50205c080167aa42c000208004bd0a405080580c1f20002a082cd11000144807e8f6670008c7aa6c800242d427000100adf70002008023c900787081ae1b182400b035f5f4006008022b70013ac8010,
  0x80191505c7f08044080711500c7e88016080723b001974800821706c001c08008bdaa015480320803ee1003250805a0274fc00700800425a8d65c8024a8e2bc006e080247d0008d8800c085d4ed000140800a01c764002a0800a99034ea880081800013167c68805808001b71769b8800c08001b1053700801e08021af0224ac803608086b30015d8813210b864019a0850c0043218b50c0168dc6f9c002213a568000e0dc60c0058080102b1946648008080151704a5e4802e03c1b000a80827587000cc0800c080d5c7008808801208007c31c6014804e080149f0c163880300353880032b7f9dc002208009f75c77208078084935100015080660801b6b00465c810208064ab00f06080080800251080028d01b171000a08004fd002f94800205a8a800480bb98800180801fb5062b2888344c93100048080068302e04080a208092d700031480420860080016050b2c0020dcd7f40016,
  0x80024b0241d0800a1dc00400a20800139221fb881ac06aae0035208001bb0d07648026087ffc700013080160801da500b34c80487f29b400ec08038dd000464800608008cb012a3080040349f8001e08096e50009e4801a1863c800220d0a1c008407bcb4000e08001cf281230801e214b44004208001fd20fd50801201b5d4009c05312c025c2b46f4012c1c3dac00ce0aa48310000088018069bf800280800f59022548800c0802ae30026708054085ac7d000108801208176cb00035480120c9ae0018e0801f99002f84807050ee84008c02051c005209cfd8001208000d30800101022c2d00620802da9035600807ebce5a4002e080006b9b9808813e0804c55000594801e0c3990000c0fcdc8000208000e901a4ac8052080003b12fc30805008009850ec930817a081b71300115c837808006c50ac60c81f8080f2ed00415c81c2081c7ef0000b88040080025f0083588024,
  0xcec0c0030080ad5f00022480460800599029b3880960801acf0015e4805408004198fa8348008042fa400660800f95011758802e0816fc90002ac8048cff3b400e6081708f0016d08064356f88046203f954004415de5c000c04b314003005d3f4001611da0800140801a93040130806c080134910d678800c2121a000067863dc004c047ab400da0800047035698806409bd00000845d210007c08002dd2156288194053f30002e081e30d000444808c03aeec0082ac510800aa0d06dc010e0dacd8021c08003e51a62d0819e08004b103283c807e08005573e8f4880640c44d0006209d384008265ee180014183ec000160805c3900fe34806c04854c002ab692c8001a1286e4004008002390101ac807e04fa88006606783c01705a8a3400f005e6b4006404ead400aa,
  0x800ae501ad888036080083f59bfc481020801da50010e8805208186e5000594801814ddbc001e0811b2d000c48804802dbb800663ab0cc00060801697000ae0801808a87000601edb30003208001c916fd2c807e0800185060290847208161450016ec82c608031a900ba2080e2080aa95000ad48006081e8590003908038536560005808063c5000330801408007ed50a058800c08002f51907308034080006b171b88801e080d82f00183c8048081abc01dc08013eb01d27c801e0806e9f000ed8800a41760c000e0dd078003c080955d003fa08024c8d958000a08002bd07fecc8036052ea8000e06eb64004008014210c67a480ec08597c015a08c596b00003082ba0806631001c24800c34416400c4080012503726c80d2080006b7393f8806e080028d005e9c80b20802593002e088092080115f0071b4819e0cb30801602ac768000c05bf80005008002dd028c60802e080f88d00219c8020,
  0x1140c4002a08173ff000628817801d26804105b0c480004080074f20415080383a78c0003403979800060801ec50092348056088b1fb0000e080d2080d141002e0c8058035c7c00c03cdc5c002c1309c4000a080686900a4a0801a0814167001dd4806c08028db0015648082080109d0ca1108008082e10900014080760808851000714803e431f48001e25d44c004614c2b00018091860001808000c7080018d038011002c0805e2d00bfa8800c080089f021bc0800608d8e95000064801621b388026a0801ad70023dc800c080166d01ecb4805c929704002808808c3000024816e08006f7217668851208001192688dc803c08004e106031c800608001af01e790801c08004cd0809b8805008970801200806781008f488052085adc0074080e1590002cc800a238608001e080283f0019ec803808485b1000364800a080143313e37880080aecd030000088030080658d009bc8808403b9e0006c,
  0x20b2800a609ca74008008038d5003cbc80a8173504008a080286106cd58835e1c6e84003005b2240018080793900f81c802002bf54002214c118010413ca3002280800e950109a0803c324218010604a1e4005c02d184000a43a4f0006e0800ac11b4a14804c0800757004b3c803008016af001f74801e08004eb17844080420800071081c0c804208005ab00bce8806c1e6d200050080050337bac080fa080032911b704800e0801f75001030802e0468b4002c08001155b9a74801c0e04840026d9bf88038a77ffb4010e080349d06f818801e06f23c001c23e8840038440684000a08002a108003550084910006074cc4004203e1c000ea0802fa500e15480a80b5df4003e08036d1027b60801003b88000440a832d1000008804c0800a7b4f9aa0804a08001a3080045d0142c500a00801b470144e4831a0800b5d001558801c08000e50664e08002,
  0x816d7500022c81cc058d94001e08a569b0000188096b5e7d4002a080e42b0037c8800204747c000a01d1c0001e0800e9b184af480022a4c00001e55a14c002408033c1057044803a52ebb8005002025800700805dfd019fc8801e0803aeb00c864801e083d4ab000690800c087f180062050adc008208000533c69f0803c08005810948188156098312700000c800c16788c000604e6d8002602225c009c3f158c0036,
]

theorem S0 : RSFrame.seg 52999707000000 52999707998426 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010451540105451050111541415454110451445501451154551540410415455551440551551554455555555551555555555555555515555555555555554555555515555554551555555551555555455555555555555555555555555551555555555555555555555555555555555555555555555455555555555555555555555555555555555455555555555555555455455555555555555551555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999706991808 0x0 D0 7670 = true := by decide +kernel

theorem F : RSFrame.finOK 52999707000000 52999708000000 52999707998426 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010451540105451050111541415454110451445501451154551540410415455551440551551554455555555551555555555555555515555555555555554555555515555554551555555551555555455555555555555555555555555551555555555555555555555555555555555555555555555455555555555555555555555555555555555455555555555555555455455555555555555551555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999707 * 1000000 ≤ n → n < 52999708 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999707000000 52999706991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999707 <= b) (hhi : b < 52999708) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999707 52999708 RSData.cov b hb hlo hhi
