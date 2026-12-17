-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065493
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:15:05.678178+00:00
-- url     : https://prove2.me/submissions/83632007-3256-4dd1-8f64-881cda6a82f6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065493. Every even n in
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
  0x43bd3c0028080470f00141c8092d1cd10005808000b50199808038078e30002e0801d1b05d444805a0801c4500f00080140805bf10002f880041ee31000241e43080002033724006c21dc34001c082082500009c802c080207700262c8172027078019208016af021abc80a80a2cdc300000c8648080159b24e1cc804443ec4c000c4192cc003038bf6400780908d4008401d344001e11f300000a081a7f10004ec805a08018c1003c78801208014590f8f7c80320375b0004c0800287007f688030100908002408019b500c6f0802008075e500dcf0800c01cd98001c0a8de00062127f04003c05df4c001808007270244fc801e0beb580096082d4550001c4800608000b3080021d04ed01003c08268c9000298806666be9400ca099f18006c08088cf0004b08048095f400056081e9cb000b24806003fc5c010ea121a81560,
  0x9d19f500000c803e08014d5007030807205d0940022080335f0033788038083ed47000368813678a41c00500801271180b9c80220800bc3001de8805412e4c001ec0800469050ef8816408018c7008660821016c40000ba0800373004c0c821cabb7bc001e2f2b080004080a3210015f0807e08030d10058bc809c080044908005ad0091150032080008903b308805a7513540012080064d002420805208002dd005d8480125368c8005c0370a000580805d550204f0809039fcf000920a54b400ca08001cd072678808a08001af00a77c817495b71c035008f3ebd00005c800c080132d00391c80520800445080048b00ad410056034aa400182dcf3403a25192600010443100003c6d5258002408001fd080026500a4410068080358100053080240a95580022b371140042a274a00024464718008a087b1c004805c97c002a0806c970002a080120b2584002c,
  0x800257209c34804835e014015208018a7031f60801e13dd8c004820a4c4006a053580006e08078d9005ef48052080017513dd00806c0562f8007e0aee040086080738d001b2080880a27500180086447500003080e008135000ba080074591f90c802408018e5041bdc822208031c3000af081d80803991010b60802670f06c001c3ba4bc0024080ccd100039c80425ea010000e15d5a4000a08000f1080025f057061006008003294075e080080800fbb00cfb0804808001a300c94081f6317d54001208018ad0764d0800e06af94000a07b180009e393bd400e408091db00062c81ae0800233015ae082880801f51012c3080600801ef7000750802609fd4c005884d104003639277800da0808d850005d4800ab38f20001202c22c004a080e36900018880040800ffd07c3e08024da7888004a11072c00520800059197b20804a0605140040,
  0x21b37400220800dd503af68800871c0c8004608475cd0000b480320bd3f803c008003771915b881b608012af000c8c826408fbb4b00001481620803f67000860800408001b108001f70bd2e900240844bb700015080180520200006080d0e7004e9c80080800493024adc801c12f71400ae049d70001808007f70057c0800c0ca87800bc0800a97256c90807c054888001208011ef0031ec8086792ce8001c080a5430049b081d4a3f45800de08001a50bde9480d40cd1f4900000480940800b650e7dbc80800ac814007053435402ae2842a0003608006ada4d1248006080102b2075688052be664400320419600004080006d0f4698807408007ed9ca6d0803a080069d055ecc80c0080d67b00648c80780583a400200803eff0124cc800608049e7005a40807802f1d000540801cb5007658811e042b7c014008010250015d4819e04aff000660801813000db4803a1f3950004e,
  0x80c0d70011d0801808010f306d3208206020b0402680bc6dc001a080f11b004630801825fa20000c02f468000c0a0e43b00001080065a7f9c00100476ac002cda5cf40106082588500096080de0801445000d74800c0803ffd00243c8012098e38010a080277f000bd480480be604004e02f9f800042784600032147254004e02102000b8bbba5000e6080099b00796c81a80803a13000b3480b608002a501038880400ab3180026108244004e0652c0008e13d064015c3fe6ac002a59a5b8003c0788a0003e080c4cf0082f4802e080314b00b47880c61463ac02400802cb3000d2c804208581801b00810b250003a8803808086a5000778800c1801f00012039d6c0004aa84ac000805e6b4005808083570001ec804a080562301561080600846e4f0000b080100c4b90003203f3d40018,
  0x8029ed0097f080160800ab501c32c804a235bb000e208000ad078564821c8244fc024c08001750537cc814605bb1000c408054490166988032068dbc007610000173dc60882040497100026080856d013b7c80307f411c005a4e4f3000220ae0fc00620d6a08003c08051f5000490801208179b90001048012080007108000c714616900280ad148005c314840002a01fb8c00161004400014a243780022080dc75002b14801a0808f990002e081900804e8b00048080422cc07c002c08156a9001b8c81bc080179f0045448154325a34028e08012af002688809802def80012080370700055c8006087e40900006880160806cf5002c4c800c3111fc0024085ed11000174800e0801afb049220802a0801597000a4c806c0cb5dc0016468888007208042070009cc803ea3446800303eb2b8007e085553b00031483be02f43000de0345b40042,
  0x1e55d00088080114701b7e0806608037f30506f4801e0800c83059808804a0286c4008a01e8b000b408005f304e5c882d007f028013e080021d0231a4800a49ea08003008a4fff000048801a05948c000a08003377140f080060800a8b3093b4801809e318b00000c806819c0f403e4080900d00019c807608009eb01ec90802408001cd03c678801809393b100001880a80352c800c218b704001e0800b9397c898800a083cd810002648008036b5c0088b5a76c000c080238f04fe0c807208100a50005588008025a68000a0800d3d03dfd480422f8a70004a084c0030000f48052037ae8001a8a785c00b20800aab095d00801e1702d4001e6db0d8000c080137b00cb708054080052f6ee0c880060803379005b2c80082fc51c002208427370004c8802408000e9066de0803c0800c8962431880f60be2fc003c02c43c002c0802e5b002c0c8010080563f00b31c800e,
  0x8025cd0039e081e6accf7c001e0800a6f028b38801c080095f003c60801e850cd400984c55b400a61332d8000c0804f49000b10802608002f5075e548034047dfc002011f8cc0028080b69b00321c801e07f7d0001a080281b014c44800a0800167027948807286b074008a080061f007f50803016a490003e0800985011eb4804e091d9310000288022052644002c0800599004d548010c04f44001e0812599000660805a082282f00011480861572e0000a0805341021924800c5cddd4003608035bf00127880bc0800fd901c910803a01da9c00800834a8100058487960800b1b0548d08054087512d0001088036080007f608184801eae5fa0004806a9500050080061100929080040c49380030085d5950002288002083a46f0002cc801c08007eb0c2d54800cd664ac001e08005ab63bd7880140e8c90000a131ea400060800059084210800ea03a740012,
  0x80556f00a7bc8064086087100003c8180080025136a554809c08000df00fd5c80c20412880030028378006a08008e9018fe483de09b7d80036080406d001c74803808005d503fc7c8004be76c4000809153ab00001480046e02a4005008009fd42f074801c080037702c16c8002080a8c700d2d080240800061080017502a00900300d88680024b585c0000a2039340116080018d04ef80813807969001980688a0025e433364000431d9c4003c08008833d014c802a07e75003b6080264b006974816c080050b1c4e44800c080020b74dccc800c0ec1cc000c08003471ee0ac800e22a46800060811f8d00289c80d60bde1000327f372c002208058df00ad5880320800c41002894801c0803dcf0004ec802a08029f3000888801a0813427002f54800c08054d100853480822e0d88001408102df00032080300800b9b039680802e9fa71c02420801d4b12c92082040800dd3003ba883fc,
  0x81286b00060c843e0800a93029a60837e884b740024080ee4f00057c80120805b0f01f9f880384473680052180001d0a57bc809808085a901442c80ac08012af2753dc8014082011d000dcc803014539c00300800a49057b5c801608001f3019968808ad8d86c002c08007e100221c804e310e8000a80800985055550802808000e9018ba0809810c69000288dc7e0002608017bf0a0b7c800a08000a701860080261a3da4013008008bd23793c8138080245f00084c80a4080229d0031e4819e01e8e004bc21fb08002e0743c4004e060d50000608009a90087e4802c080025700661480280802905000ef4801a0a3c64700000880881082b8008623527c015c289bbc0064080e66f00702c800682c0200066080071300279c802608017a500108880062663b400060800d6901c2508094081a0c5001f9880060800c2f03290480060301b0002a0802e3900645c8048034d7c0308,
  0x80eec1000a7081389fc4a000840a0fa80058057dc8003608008e101d00480247d87dc0012080ef4d0003308090080906d0008d0801aa183fc00220d6428003008001df024c488090597468002653c4a40052080072702dfa8801e0800f0d005e5c8024354954004809266d90000248014d97b5400300801b6b00dcdc824693c3e000160804549034f14807e09d2d80086bea9b40036046e400214279228026a0800e9500f3e480b00805675000fa4807c14e644003c0800779073b6c802013cd9c016c01b48c004e0800653339e4080260802d490155a4814a0802b4f063a6080dc08015670086888026080d159003454805a02130800361564840034db81cc0086316d080034080001f0e4de0802a08000d3155304802608019cf0085c08034151c0800b008016e514e82880f43f6990001408098090003388066165fec0040,
  0x8023d5007b7c800a080048b024198806c08193e10000f080440563180042099fbf500001c8006080395b0719a8800c37daa0000a080350901fb9c80500272440012080013308001af0167d900540327a0007283f134002a0800bf506fd88801e0802b130023b480360800b7b741700801e24f2cc0078b1a5740024080006109a45c805e080132d0104d0801823f6a0006e0802ff90005d480a20ec18001740804e5300056882dc080059304d4208166bac18c03440908b400040380dc00120802627000d20805473405800300811e150016c8804e080002508000c71a6c4d00186685740026316fc0000a0972c5500000c801a6e19b8002808000e509b9e8801407b680004cab2898003c080634100777080ba28c5e4001e08012cd123540803008000b30350a0c05408018d10358f880440203f0005e03452400082f21ec007608002650441d880325d62a40102,
  0x8018f5122b9083480263e0037202138c0006037a30000604d0a400120811fff00010080760bac840066081f363000798800c080109104ae5080620801b3100197c801e1bd5d0006a080041b080042700d68d0072083c8bd000048808a0800977005e748018080882100033c803c080125f0017dc80180800a9900351c80062ad680002c085089100003880822c238c00d2066d80009801bad0044e080017b42ede48002080534b00031080460803c1f00207c800e0802a730012288070187e78005008005cb010748801803218801bc1bd760005415528800640800655056c10804208022a308b2fc819208591dd0000788018031f0800080b16b8001c080064900d8908014080130714282880042ff5e0004287e754009eda6de0005a7f747400be083e353000210856a035c940042067728008408013270dc8f0800208209c3000914805e0857241000030804a,
  0x8793000ec047468001e08006cd21a4b4804603c3f0002c08003295bb248803c08004cf09cfa08034022548003c080017501c080806e01c7d400540800c41003ba4807201c23800b40de230004e07006c009a0826c1b00006080080bc5900010087390005c023c08003aaddf0c000c17802c006eadd4f000661220cc002ec67e48002a08026c3068934810e08007dba9e1388174081b2ed000090853c37aae800101d2698008c0a16e000240845d5b000068805a080c3850001848058085f6e900006c812e9b1368002e752b140072368448001a01f5f4004e08005c901b53880d8080f881003248800a084a2970000fc806008012311bca748008134cd40018080013708001f70502cd001c100002b13680c8026080029500970080646ee608000c080681100d02080020804df901229c8006021c10005e08009f50157148152,
  0x8008ef0852a080a8082ccc900007080482e6d00019e0803b210355b4804c08002dd140dfc80120801bd9044508804204de1400240a4a9c0014080149f008b9c8028080e53f001f2c800c08003d748582c800c043c440008280ae4001608eab8003829a65802440800b6f027f60821e080017b3a24f4800a080238f0095708006952d94005008207df00023c807203d780004c10e588023c071ed0004608008f500de6c802a080013d05e590805c77af08014e0801d1b00168c807218277801a608000bf01950480060804d8d0307008078081c8bf000230808a081da670000f480661c10b0007c040068004431a710006a08ca92100006c815808006bb031ec4802ec1cef00048d01c40000c875508004408000974b60e08118080028d0cd9b08036081b7ed00059480d21e912001ee4294f401c8080022301dcec809430b0640044080cef500105481ba,
  0x80c0b300066082c608f280300001c8006080006502e568800c073b700046080788b000aa48050081567f0004b4801c08006cd05742c800c080163d00507c80600802a6d00183c800e0800833004238803a08044fb003804805a0800bb9269670803e0803059000ecc80640a660d100000c805c0690f4004c1f494c00200801cc90062b48046080133703225080ba080364f04bc54807a05340800182bcad8003c0800d01015d00820408000c1085a48800a07f1ac01e208006a30078e0811469d9880160080006708000a3265cc900fc08011810b76c0801e085d25900018c80800800dab00367480460e332800a808008277759c880ec08021b3007630802e08aa5c00549bd05400500800e6b08dc1480c6080048b01c220807e0385dc014208001df027ba0805079f400005e080bfcf00108c80060800a9707b228802a080046901761c821e0e3ab800be0d953c00266f2960008a08000fb4547b481d4083887b00009480a2,
  0x801145062200805808000c11e60f080362798dc0056080050320f8a880160800e59001be48044080043f005dc480040b5a64002608003d76ec7b0803c080014b00ec6880a295f5cc001c080038f49398c80260aff10005e077d9c006608007ed120858806205bd6c0012023780008208000e5025d6481b6080177700f630807a08003a104e4e482882f95c4049e08001a5029810801c08003a1292ba8802c080468d001ac0802402432800a008084110006a8800e0805563008bdc801e4ee3e0001e0806a7b0022348058080033702a60c80120c5eb000180bfbe00078bfdb10008abf6e2c0008069d7c007c02dd8c005c6167ec014a0b5c42b0000088040132eb8006698a68400020807f8d000878806a0800595da103c802a08042290020d08002080108723423c8034080395b00225c8078099bdc0030080055108005ab003745007890372c003c3de2640246,
  0x80149f0b7c9c8012237318005c081b8330000b0835a080032b080079d0080bd0294080075500685483e406811c0028080116f17c8a4802a0805cdd0057a880080801843000f38803c04d2a000040800805001f988024093924300003080068339f400420c198000540377e800600800a8514b51880028f93cc00100809f7700032480d296b0d0001808222a70006608014080229d004658800601beb400060c65e0004e30c6ac00060862c11000128805e0800fa148fcfc80480d5eac01b2080357b002338805a080189b0022fc800a11484000480801e2f000c30802a06e3dc03a462f8dc00220c7ad0047a9115d4003c4c89e4003802227c004008008e9008634805408006c5015984801a01a548003a080161900116480020839575000160801e08303dd000a1c8024080c7fd006b6c8004080022d045a8c8038083b7bb00053c805e0814261002208803c08001df023a908038,
  0x375dec00324c9ca0019c08043690017e880e0080042d0162e881980800e75078428805808002ab006f1880f20800d794ed82c800a486a50003e0800a1f008924807c0361ec001a08006a300b6688022080ced70012cc803675e6b80012487bb4006e4125f8007c080062f0195c080b001b3a0001e0c989c00520bd78000207517c00526080457f0345848060085b0c00aa01c3a0000a1c101c00900800481026e8c80122ad488005c08000a701d8f0802e080274d02bbb4801e0a9698008c08004cd00602080a0080006b08004e10245a1019e0800c11001b248050080025101217c8064cf845400081000025933ba4801699ff00004e08012790a66bc8020027a54000c1427e4005401af2400188a0efc006a08006550eec20802008196390021208004099858002c72f3400028021b70007408008f9095d98804e08100ab0001948070,
  0x8002e7004e78800e72cbec009c05d254001608002391350d8806c080bcb9001380802c08002412272b88012a02e2c007c082a2a50008dc806203df2800342171a0000e2a42dc00960801693013c5880240bc5f00036038bfc002208008bd1003e0805608034f10009d484f60800e352323688018080112d0346688044024a90003a080003d08b74c83fc081fc1f00027c801408073e5008e7c800a080160f03f6a88066080dac9000384807a0801b910097e88016c177b40012038c280020091e7bf0000388012032b940046c7570800440800049103f60803c082a8f900020880161cd5d4000208004ff0e4a188018085328008408002bd375dc08108080149900dd50804e08045550003ec804603fd08001e052b9c005a08001010ab2b8800801d5d80066088b5d900004c8010080383500195c805491b774001e0587e8005c04be8003f0080085f12afa0802e,
  0x3bf70006e0800cc70090d4801c069e4c0002080a12f002b88800c01ba4000645ed208003c08003f51bd800803208006a102baec805808010933c6dd4806c082e3450006cc80c865f0cc00400a0592100000c80ae0806863001fc880240801ce11315e080260ca5ac001c08012fd02cc0481f2080074f0c664881fab4b954022c08002e70945848008080052907c41480180802ff5005114806c0800757009efc8144080452b00d95480b408015d700140c804cd1d24c00262fbc4000424e892c009c593fbc00ac0800923015d148042058c0800a2080041900b784804e08009eb002bf8807a0820ac700116c80e80800dd515a04480aa0803a87035870800a080d23b000da4800c081133300135c80ce08000f1011a588064080025f00c1208392038c2c012a0803703001e18807ea29924000e05e6d000a86d2a40009a080281b01989c818208000ef085c78802a080341b003d9480120801813052490801c,
  0x8002d701524080240457680012087ac870000548042080a0790076508012080030511fa9c803e0807151000d3080180805ba3012f8080180be330002a021094001012071400980800d3f0019fc803008004cf01a284801614bce0002a338b2c001a3a2e38005e0800581017ea481620801073052d58802a02036400120a2ea0005008013af015800802e080004712720c80563518f800361a4a9c0018a4d7e4003408002590800377008d550086d22b18005801b108003e4cfeac00881990ec0018080446f0014c48036029c10002c08727ed0000e8800c660ce0001e080eb9d000314800a30000036c47d0804a0854485000034806609b5f002c4041e28038405e960006a080021d64be7c80921b7d080198080ca73006058801608005cf01bfe4801e09c090001208001c178aa9480660800fa309fba080120319bc009646a7f00090,
  0x1f1c38008408012cd00a120840e29d34400183801f4001c0802a0106a8cc80060801e0b0023d0805608043e704a62c801e0245780022834d8c006608005db00a5788012080003b1f09a4804a080125f22ad2080581a04f0001208b19400aa08060110031188016570954000c07ecb4004e08001514dc178800e08cdf2100004481e408029ed0bc3dc80ea0801ad70e9d608254088378014433e81000ca080017502031c8006080fd670000f080180812017002ca080a81000017168090801a0fb00c0010683e14001a6cd38800840357800198177eb000465970cc000c08069bb0027e4809808016690031b4801e03f64000a6081468d000b048012080051b0181b080362e6e6c002a0800fbb405b10802c0cc4280022081c00300009c804e08017d50573788008417f6800187cf25803400800905021d08804a054fbc046e0879980034,
  0x1e730000a2e40dc000c080011b08001cd0dcaf50048080010d080013901c735001858c04400200d5214000c080020b097d54800a290ad8006c080366d007da080140802b7b01c958818a08007d3004494809c0800059030a5c801208004a900c768803c0879f000321726fc004010a814005c0800083198314803c4b156400043a887c024e5c5fd8003c0800be12f3420802a080246705cfbc8082032898019e0801183274134804e0809151000270835408b53a3000018801e1aea1c00060769800008085ad0d0001d0806608001159a04fc802a080151728b5f0806a2d0e7c00320800d1f2c7ed8800a086898d00005480500823dfd000094809a0800c6d64e390805a87d68c00503d705400302fa6d4005ec909c0000e080017f0b5c9c800608039af0487a880962057bc021008000b31bb3bc81b008174370004848018080a52b00027480221fa868000208168d900055c8006,
  0x8030cb02e13c80dc08003fb051abc81be0429280180055fd8000a0801607000b94800608003291b1db8800c22df100006136074014601f2c80018676b0800240802867000b20801808033c10024b0802e080badd001b24802c083f92f0000448064080003d07592480a401b76c0034061d94003c4582bc002c0f1e1c002e080051b1302a883c61426d400120807525000288819a0911e4003c0802f5105b9f4800a0630180150028b78003208020ab00496c80180de25c0066089a58028e080417b03121480040800b57004b0c803208039790007a080160841d40018082e96d000264801ad21c700036080170f0046f4805a5edfb0001c0800af1a97c28804e081b6a1001a7c8002026c9801382b6708028e1589b4005208008ad25c218801e312c84006c08001cf01080c8024080019104ded480864c184002f2081034500093c8026,
  0x80b79500022880bc0800a850051e0802a080193300901c804e080066501c390800a1e902400540807a23001c8c80620800dfd004bb081860d4be403180809739010a44807608075b500490880065d97d400d40237bc000a28a280002a619ddc0056080615501c780802208003b900dbb48042080010f08b4588036b839d400260801421025300801c089801d0000a8803608112cf0030b4805c9172f40090a4378c00be09ccc7f00001881e208d86230000148120080b3810012c482161130a8001c0801d6300e2e0806c08005650800577003b29004a080050314f68c81740246a40012021ec80048080b93b00038880360800e35001b7c8022cbb008005a08009f7002154801208002390078f0802a0803aeb004f8c800c26bcbc00180800a1f008f648050a7c224002e060c18004a08003d7003de484e46cc03c001e68826000440802e8002e08002598fb50c803008194a70007ec8020,
  0x8057af0040e880400800241013e78802667442c004608000c107c0b0813e08012b500213c83e40800b8db27574802408000ad0466a48032054b00000c080809500f21880a00b56c8003808005290e19f8801008000ef31dd1880bc080084100d0a0801c080044308004490036d90002080384100400c802408018b90d1174801ebfb2e00034020b980156080245f003ccc807a057c98001e3ffb6c011408123dd0008d482c40810f61002dbc8046078660002008012730145a0801c08087c70016c880068c6394004208011d700aa2880e4082e64b000270824e08003f109f73482224482d0001008030950004b08078080028d0196e080140801021002828805216d6c400020800c5b005dd0801c363d3800321ea364001c0800a751d3e2c8018080011501374c805a48dbd800440809b9f003e90803a0cd53c004a08035810009f8802e080156b14948480c0129f3c021e8784b000ee034914001e,
  0x5cfc88002a0997a6d000024828a354640001c01abf800442f2700001608005e700b694804e355788003271d1b40036084987d0002c881780813caf0005b8805c5116c000a0059880001808007270069308006295b6c002a61c530005c080e419000448806008059170094e88136080017f019dacc12683db4000140cae380010080038b05abb8805c08010e700134080e40800df301b3288474080010d080058102cbf100ac0801597022bd880b627e9ec007c09c06c000c080505300756c8012080235108d618800e0c5a5c003c01f9540010080013900e70c802408030df00f90c80140801c4f06253c80d60800f95001e188024080485900750080c23916f40024933584002e080062b008d1880202acf58000ada682c009eac25380036080136d33255480240801d9901552c801608099e500ac38811008211a50001a880be08004cd0affd4807808002879a44fc804a,
  0x8adf700010080332501f530805a8f1504002c080017b00d4fc804e080025102de3880040800fa102e9e0808008010a3385d20803a3e180400965ae88000960312cc000c080026524585c80060810f570047708048080121d0e42a08066716e44003208ab0e30000d080100883c4b00003080b0653750001c020358001403f8b000280802443082a4080060801aff08d42c8002080055d3c16d080a0035d90001808842110000c080180800869398fd0801a08019cf20090c8202084b1eb000318802a081cfb50018248014024874000a08005296136688036b870ac00080800e87002734801e0808cb100e5708076023b2c008c1ad68c00160800097bfbc208030361c80000808005e7057430808229dbc4002c080023b00640480520800223080065300bd91005008000a7028c7080300a23ad1000010805825bfc0005c0801b59009c9882e2080c293002a94834c0957b7d00002480145e1774002e,
  0x80014b09a8a0800c0801a2d009178800c0800611013e5080300807efb0014508036028814003608002ab08fde8812c044ae000840800fd939abe8809a19afac009c08005db029874806e5e1ff0007c1ec858004e08005ab082efc80020807cd5002ac8822eaa52a40034965ea400d2032f100108080187d002dc080c8080152500817082dc1a60a8001c01d64000840b0478002a0801087026ab4802024f7c4003c23f074002e0755d0009e08388930001dc802e326f880042080096b0032dc802c0802a890b1efc804652b33000600804a57043ad080de081dc6b0000cc800c040f5c003804ec6400fc08001b1071bf4815ab42a60014cd7c73800460818dcd00099c802001be8c001243cb280018839728006c0ae59000ee08001cd2e0d4c844681f5f800ea3ddb34002e08003ad0041e88024080071f0158108020,
  0x801b9d00c15880e4080de7d000310802808001371e948080240807c1900097880380676a80004086d0270000c080f208000e908001e701eeed049c8aea6c00140800aab0017d480580806ff701842c80020292e8000408000bf028a4080360800b1b003e4c801a6462a002d6080006b080007f08b9fd008401bd84002401b52c0036080119b000e0880167436f40026272140001608008a500f15c805a08033a301c1a080120a211e900000c80320800061026918803c407de000b205ed94001811c55c003202865800180707a800a00f6d9800240800a9702c0d08042080010d010f2c802a085ed8007886656800b40800335006480801e58539c009c08074b100053480660800101080065501374100aa081b9790017fc804e1078d0005e13ca1c052e8af588003c0800a937a4240801a104324008808203570003fc804808115a9001494810e048a5000240806d6100f0488014,
  0x382ac001e08b60b100002880c00800101070c7882dc0800b51003be083ac080f6cb00019880440800a5700bb008016081089d003414803208020270314f0804c0845bc90000788084080017b34d5b080082524c0007612714c000c0801fe100981c808c081737d002a44806c0828aa100037c8022164d180008520238000c08966eb0000208030090b000070080023907e120807e080028300eafc801a5b4f3000a6080d5fb001a7c806808080db0011fc802808000bfa97e5c8032083022700052080b2042684000808010c9005fb4800a4e3f18003208005fba58c8c8366034be8051639cd4c006608cef0001c0803a5100c258807e057714002a08ba27b000078804808002695c533880061755cc0014080001709a76c8004080681700a464805008009d96a56c480160803e410079b080620802c0900aebc800c0801a3f000e448154133e0c009208293c500020880640800b235177a0808a110934001a,
  0x264700048080413f009740800a080094300c9cc8012038e68005a030fb4001e080109300e328802a080009d080010d0cb28d004e1be3e8005c14915000c02f4b50005a99d0e4008e47bb600032080116301550c806a08004d50e63e8808c13943000a20801f99033974800a08000d30709f880da0801d3503ce9c80fa08029ed0883b086a8440a00004408a998002408002090800727009b91000a08000ad058c74801aa6836800063a708c0054213f44004008001610911dc801e6d05a8003c15330000aa45d75c01ba080016f059358807205e83c002408002090853a480262a854000060f04cc003008115cf000db4804608161650005b8804804126800360805e1301fac4800e0821c2b000fb0800c080028781f1b88004ab5df0007410133800760805c7500060c801a4af10800360803109003844804e08008bf0165808052080f6050006248044,
  0x26600021080ef6001980c5f30050a080ad3f007fe4800a08002e3019ed8804408003050cb0008010080027701b1e08024082c13d000078803e073f0400460800f47001a70801a08098cf000b0c804c0804879003f9c800609553800d2080ff5b0008ac802a55fbc00024083408b000828806008081b30085c8800e08009890081ac801e0801871010ba08024026bb8000408004c100e730800c087ac800360800b2d001404807e08006d9bb9ef0806ca68d680084060810006629c514000657a0c8002a1c4a6c005a036c9001682b7a00005a08003f5021c3c80900800337080055d00540d002c132cec000608077e9002d68800a0803d3f0036cc80441dc684002e08021f107bdb0803c3058c8008c326440009a080031d08003770167650296088959100002082f8080009503b250803008019810084f080c80802b8d0a6300804e080263b0d154c803008016cf0010c480480336940012,
  0x8005150435ac80520800eb100fc60804a0854bb100018480a60800abd17eec080120802e7900a2b4800889c9d4000c3af42c0010081568300033c8024619f740068044b04003c02273c0016047568001439adf00004081f11d001218807e2423f400bcaa21b4019008496c0098080147500229c80dc0598440012080db31007b7886a4080026500fe0080240800137080043f027cf900100a84080078080004708000fbcde949009630000055a123c801e080011b05c1c0800e08001df14e85c801e0800445167728800605864c0018035f74001c30189c004842a614000e0804bd9012658800c080229d0048d0803a027804001e080010164cb008014080747b0100a8804c080036d018fc0805a0a78e3700000c807e45a830002c02afc800a00805a4d0006d880180800151047bc8800280a6ec000c3322fc003023b07c0016080cf3b0002a080d80800dc70042308038,
  0x994c802900ad048005208000a7080018508174500d40c09dc000407ee34004208005a70270c0815c080d1ff000558800219361c001802b504006602aff80004080574700030080322432d4000636817000180d0f60003a08f32290000248222080043f003c1880aa0201a4005e0238f8002013f56800180800b9b0091e88036080085d016f0c800681ca3000240f73b80036461524005e1e48c000240801cb7003288834a0cc66400e4021f2c0214093abc000c3c179400380804a57004994800a080b0cb0001f8808c08002770d67c080060800151080017500da75000a051660001e0802db3055b9c8024091a3e900003c803e27bfe000420676f4001808080230040f4806c03d16c027002e26401ae84ebc800900808bdb0061c88006463f740012106188005a03f5dc03980821ca70002cc80f0,
  0xab7c80006042ce4003c56414400200800c8900215c802208001b716af40806808216f70002b080400297f0000c01f7b8007e02aabc011a0803e870019f8852e08009ad006084814c0804819002ef4801e7b068800040800a8102799080a80a01a00006080036d016074803810f634005a0665f0001808006ad0863c0809c0ab058003008506650001288076087b51700003c80e00802a1d0017cc8012080076d01bed8801e0801f7502bd14806a0807b71008b68801a08040b703a04c8046080003504c188802c0801df50f3e9080240817e87000ef881cc080fdf30001b0808a0807091016d94816e0763200086d2a6c4003008014b109d9f48102a0199000240669e800fa080122900cc848170117f8c01a208058ff010b30800c0fa188000c0801b73201ae080141bf1a800120a781c00240800cb31113948034080460300083480200200cc0094080a3d50070bc8162,
  0x83724300071c8064080065504dea4805c0834ee300012480705e341c000608006d30038b88062080763300045480520800551185a608050080118100c580829408005d5183c3881262c2f1c00249ec65400660702280016054bc40072085e18000e0c7964002e0817b670003908006080059500a9bc802c0808eaf00bc14801808003b9409edc801c08043c700120c811a08046f90011708012080059909cc0c803e3c41b0003c0812a2d003478800c0800a8b00b440802eb430840050080623b00580c800a0804b1f00195086f608000592fa75c808a08070270022b08002080061102593c801e250f10008a082869700008c80360201b0003c0b3f2db00000880b206180c000c080016701049480da0802d4d004e588028080986f00a3388012080022300a17c801826f724000e080555b001c888048080006b0528c880ea080eb39000214801e01f3280010080001f79c18880480868b3f0000d8800c08004e11901a0806c,
  0x25fdd4000a621c4800300800599008418804404bcd0000a0801391001d4c800c0800b2d0c963c801e083659b000288805a080028300644480021f3f900042080069d267a648004080d43b000144800808002ef030a6c80100802dc500413480b4ac6dac00d21fb13802e808016eb001698803c4638c004fe0800241cd8cb4801402d2bc00180c11161000004801c0911c4004ebb4a18006c0800119010740807208207e9000084802a080c9af000138803809a1780036080015100f91c804208080650025a88022237a5c00802f86940024105cbc002e01a4c000143285880072033a6c002a0800067317ea080cc18ad380088080004304675881ca4e4c1c001660dd58004e088704005408051f50315cc805a080063d09a080802608027b907d654825c54ae9c028e2974e0002c08028bb0066e8801c7e5310002a080015b01b2348044,
  0x9106c3000010805e14208c001449e73c0126080e1fd000800803c08335350005a8806c0b239000040814c5f00172880120a266c006608001a5a2f7688008a0c8e800160800fb3398e44808c0f6b9c008a082ad1f00035085560198e4000670f9080044079d9000fa080112700f084801408291c70000a4800c0813019001b64805a649f780042061abc007c0ed0fc00060800b89005fa0805a080003d080059f05feed0012080061f6d897880660804bf101ed5c800e072be00022080bb9700054c80aa0aca701000008801e0813ef10001e4800a37f33800ec10a620057c080235901cda880160800a8102baac83000822b71000b1c801ed62240003e0927340052084316300006080380f97d0002e055254001a0d7aa00018215ab00036a3c03400640808c99002ba4800e08006d31fcfa08028086e5bb0000308074080fd5500203880463641ac0038,
  0x5af1c01b408058ab00b874801808024fb0016a4801205d330000808007ed029720803a02042400683c3bd4021a0800059d2e178806608002f512f6cc802005fbe40088ca7d6c00620820f4d000098845008000bf1586f8801008051df0198a88024080300d021540804e08008e1002de48032080430f00434080120806b9f00409c80f0086771b0000dc8016a99170003c2bf2d8002601985c004e0681d00054080207d0007b88016445e84001e0a39e000ec08004430d0b3880b44d7920001c7208280002081aadf0002bc808446700c00a2080427d003d7880420d370c00341fa1fc000c08068ef021774800801b424003a0800035080003d12fed101380800337085c208282080009708000ad026a9d017609a9d0b0000108190063cf0014c1143880016080500300051c804e08000e9b4e3d080141bf968002238d57c004a0292f000360be27c5000004802a,
  0x820825000148802e0800acf72decc8012025098000e0800bc30074ec803c08118a30030bc80c0096892f00001c8006080883700be2880343e4c00009805d530001e080768b0004f4804e1714d8003a097af4003c0a4d6c00f0080006180532c800208155b10029988042080137b02688480186c7c7c004e080035b00bc98805a098504d000014803c0a998402824a2ad8012a081a11f000b04815e08944bf00002880a00800cfb0162d880120800905006024800e16acf8001c0802a5f00276080442c1b48003c18de200090080217301fac0803c0801a35010c888006a361bc00d208096fb00e288802e096f217000024810202d2b800d809072f9000018801a080152b035ac4802408025430016e48022042318003601a994004262aee8051c4e9420008c08001c908005ab0131090012019f64004e080077305daa880b47b9be000360764ec004c0804d650055bc8038,
  0x358778004e0800eb10bf0cc826e0802dd30ae4e0806e080226700bee480121361e0002208004e17130c480540800ae7090834802a0802ac500a3208012080154308706c80020800359028bb8804002df1800140854b7b000170806c073a6802b808080e100155883301492d80010024888002a16afac00420800be1001fb080023154fc0022080655f006e58801808012df059478800c0196e00084086ae3b00004880620f66bc005a0800cc701f9a0801212d90c019608005db0655b0804e03975c0062080082300c85080221441a4006c0800923044f1c800804112c006c0800fa30013dc80246fd49c00042fb284003e5da8e0005808002a10800301023c710018080eb01000d80803285d9fc01b4080065b0c7d6481b0080007108000a33e772d035408001250800419015e35014a041fb800662d96240026324500005a089fd010000ec801201ffb800464bbbbc004a,
  0x32f14002a0811e5700056880ee14544c006c08016bd0038c480062521980024125430001416b2c8004002e4e800c6080d631000f84801e100001118ae0080480800905002eb08036081c8fd0019748002562700005a257a7400220842b8002c538150005e1497b400120803ec9000ff08044080076d19461881500800e2106c6288178354fa8026a08168df0000e4802cbfd27400823604c80006038f94001a094625b0000388058488ad80002080134902933c800ab1888000320796cc003a0910f4b00001883cc098730002c0806ef90006f88016080f931002274804a08003f50053688028c75e58001a086823700008c800c080ec0b0028e4800606d310001614ea4c001412ed8c0048082e5010000748034b7b5a400ce172f2800a805b5f8005208010a5003e1c80683f096400780421f4004e,
  0x32ab8003453541000c209fb0c003c080062301ab0c819608100c300013880ec0805e75001810800a9310d40020b2e67c00100804dd700fccc80240f94bc009e08af28001296bedc01440800ae70015d4800a1de008001e0810c5b0027e480386c35a4007699dbc000a41c27d801560851b6b00011c82ac0801979001e5c80f45670540002037d68005e08006a1a03e848018081efcb000864800613ed5000fc08003a1038838803c0800a8b2d5820800c03b1d800aa1583fc000603abc800d2080092f0d08ac82d0027e8c00b8089c6dd000084806003d8cc003e08002cf1c0228804e080cc590029248010081d7fd0001748012019f38001e098536300000c800c0800419376ca4802409da1c001e08000839e598080120800aa901833c8020080095f00b7348046080036d0296d080300803e330547b080922ff43402d60837e610000a0814a,
  0x8121cd002308804c080480703570080c60b4e7c02a2c3d7300078080011b9b7f40801e0800a31011f5c804608a9f55000018804230c9b400a2b04e10001845c780000e1dbe7c00340801c9905553c80020810da7000658800ab34dd400a8022074004a0800071047c00802e0802ba900c86480ae0196c800180800407018738803608001d308002bd01cd65003808096a900028c825c08006cd466cec800608066f500028880380497180010080017b2342b8802a1dd3240006125448001a068aac006a080391d017e80804e9de18c0018b3f28c00420805eb701b6f080380467c00036af8f74000a19eb40001808000b3017d3080120807c310021fc80c808016b50009c4801c1d9e5c00148df68c0028b4fc3c00eaac4a48015008002f908006b9008c5902e80805fa10080b880f2080708d01b41c80465ad0080050080179f078a58801e080010d080028d05c5c50012,
  0x637308005c080004f0f2620803a19d0c400200804ce10059ec80e808005db004284806e7364800076045f24019e3329b8010284377402cc0800ffd05fe8481ae0800047034560800e1c82b40034080018d080022302bbb500140807169000e84803607233800522603f400025d8320004c0e2968003c080042d0813f0803cd043b8000608444d100035480e4080285d00504c80325f8ea0003a08844190000b4800ea310300090080036d008a1080f60800883002f9c82f403c26c002a08007cf002c9880640803a130075c0800808003d12de0b0800a081204003c3f8e14000e0804a0f02c1088196080001308003711003ed005402114400ec0800dff19b2848288680594005e080026b08003c700f27100200805903001bb0807c0800c3100184880203a8388007608009c74e7f2c804802f274000c4cfa1c00080800035080008b0449e500160801d2300b3e8800608004fd0379d48092,
  0x800b930089748042080160700e380800a882f840008339a94005208001bb1744688002086a3030001fc800a082426f0002a08044100000b08000adbf321900161a51ac004469170c011a080e6ad0001f081ea080629f002934803e08068ed0048e0807808000c7db8450812c0801e8900080881320b320402e6081c6210000d8804e08002830085d4800c0800d2d003864803208001cf0228b0804608031a9008b8c8080074f54004608004430035e880360813f070002dc8014029dbc007e081436f0000c8800a08001c108001c90968ad000e08073e500030880540800e7105b1b0802808002cf00af80815608026ef00102c804e0800b990545588032400d74003405670c01623ffa68019e0ab079300000c81b25fd5a8000c081d453000d10810e080132705551c810c6dc9a4002401ddcc000604234800080a8a78005a083624d00074c806c082238700010480300ca459f0000048180086cd4005808001392d3d2c8012,
  0xa53cc400d21006f0007810fb40021a0ba66c00e001a42c0054b98b5c00e808003a13566648098a5eaa404f21eee40002e0807b2b00fef4801e035538006e080181d002e0c80040800449006d8c801e080c7ff000408806e08705b900014c8016080001f080009d2490010036a06f5c000e08013c305a5188064558d50009008004a90637b080087e338000ee05bd1c00061a5a88000ec93c4400e208026590d8258805a08079cd00e3dc807e0800359080061700a39900020581d400280836dc70004a48020080009702a1dc810e1bac78004c09e34003a26bcf4c0300032784005a08027770367c880b0080036d0095688012080bd170001b4808e3fb5f80018a63ff80032080055700cd24803c01a33c0004080462700de3c803e1ce488002208023ef00479480205b129c005a080180703fca08082080125f01020c8002020908002a,
  0x800b9900363c85540ebf1c02e80806e950004f480de08073810003b0802444b088000a08001514252d4804808063ef00348c801e64891800240800ab50090c0802a08000fb205d648002080aa6b001768806621c4dc000a08003f500af38803811af08003a08384d3000084800e58f628008e08358070005348006080016f0504608014080021d06af1880181169c80012083bccb00013c804608019db00e1a880fc0801a7b016aa080565f2ef4001808108050018d480ee3e44f8071a5099340072063810001a39308c001602b7d00026080138b0022c4802a112670006a0b6e1400240867b7d000234801406ef6c005a0a3af800360f2aec001808022910b46d4804208033a10040b880240cc9d000040817321000df8803e08518c50001cc800a074bf8000cb51e8000b021e420009008001eb08001fd05fe01001e0811fed0000f48006895e880072,
  0x1eeb1400446d361c002230a78800380a53d71000008806a08001c9343434803c08001fd05856c802c080815300100c80240847227000364804608011ef062850801a086ee4b000154802a08002770a445880760d85f4000e0dd7400010080010f08c0a0800c095a4800260808c470002bc800c2c9c24004c0817d97001adc806e186110013605451c012e08f713f00002883045345a00302083481700032c807e29c560001e08007610d90248036115e88005a0808a85007714802e0815b8001806e868001a15e264004c87ab6c0024079284005a080011b08003e501b3f1001e1ab56c001e083dbd700034880620287d4000c0366dc0066080007108002930c4ff1001c080055d0810d88012080229f00a3ec80380c4ec7b00000480360804e2b011108801002ef08006e073b5c00eadbea28000405bb00006008127070000c080b4020ef800ba,
  0x8007f71fced0827a080a793004c14800801ecf400c00800a131e5aa48046080059f019e008038080071f01487081d850592001ac0815b8900011880120486a400064bf448004c080156500fb408032080079f24bbac80be04e66000440254780024080283f0025f0811e02736c0090080049d003ef480266cd6880024080ac610011608078086158b0001708130080002f081090803c0802beb03a2d880142561f0001008082490005708014080366b002c08801e0da1340090c0070c003a080003d0459488080080110b002108800a0675240002080017bb5f400804ec145f4001642a33801b2080405d001ef4802816d45400c20800b29003a0080b8080b69b00033081500888a7b000090806801a120001608123e9001bfc801e0801a2f12dc0881280c9f6802e25c3c2c01801d891c003408008c300429c801ac3dc28001c084cb4d000030803e55dad40028,
  0x800481319bb880a60800dab013f8c8048080d8a10002948078165774004a039f38002815bef80054080017f048ed080060813f1900221480365c7d3800cc0803b390057c080140b2539900000880062ecae40006cb618000541e8078000c041140002808002a1022830802a032e2c00203dddac0096c468d002080802fe70239a0802c328558030408000470d0d40805c443918041808065e3005118802a0837ffd00032480480800b1b00c36c801a08102f50001408066080439300040c805801b9cc0072d8ff600006083d24001408005b30050b4800a080019901baf8800c080146b3352808044946b28001619f95c00d401fcdc00960af7301000008803c0ada80007e0800469041f14801619c7e8001a028ad400543cdd14000601f1f000540462b8005a09026c00a208000711229f0804c0800a81083fb88014,
  0x86f9bf00006c8024185f64001e0801d6301071080684ef76000480b5fd00006273b0c01080ae32c00c60801aad0160e880480800089027cc88028028bd800300805c090187988008082eb050001b88072559504000a17cb200032371c8c009486d6e4002408043250016d4807e080044363d050824208041f9004ef4848a080127100319880420803a87000bf4800c080279507140c80240800133080066501d64d000e7193f80064080187d071f10800c0808d9100ec2880549126900006b265e4001e1a21e80008486218000a46c2fc003e0805abb004f2880b408521630000e0800443c0f8001e0805e1b0004d4803203e07800d20638d400480800b5d018e0c801c76d8d400c2080a2790002688060058f5800820803871002d248182084e0c7000040802ed18b8400c8081727f000974805e2d05b8015e0281ec0100044dcc025a,
  0x80002f1eeb5c800608043570050588036080010116e6fc800e080413b0008608034080c8db006078803605a8dc003e554e70003a7b17dc0006080007108000c107f4d100900800cb9173490804818000251ec8a0806e080287501875480823f6d80070808006d321f7508080031ed0001804f7c00010080034708005ad00cf6100180280b000f0328cb00024126288000c4e1a100014080e219004a38806c080563f00c79080240800e710215f880a008000d3713328801a09886410000148018096290d00001c80280fcf9c00c23c7cd0001e0daac400281c91640002080164f2d4a6080220299f40018080232f00bdfc80600800ed107e0e480140579d400a005847c06c87df08c0180080048101fe94801ca044cc001e0501c00026a85bc4003a080013d01c800800e080538701448c803a08000ad0357f0805008003cb1f55908022080fbe3000f9c803008da8c003c,
  0xd20c9c0048080273500246c807e01ffe00030080005902f04080740818f9500009880d82e803800640801f39011b2082100800bf505f7c0802a080061700f474844a09583cf000018802405ee90001a0867bc70001048054031bbc006013edf400120320300022080bd7100321c803204f258000672c63400180802f4b000854801608003ad3c18c0803c0805197026ad88014080253d01cfa08030080230b0796c08052034014007242235801560800b0307a454822808e35c300002480060802e6f005250807a0800ae70ade6c802851f39c000e0802a5f028e708024080122902c99880180802c1700cf9880ae08144ad0000ec84ce0808dd3001ee0819e14b88c004602c5f8001207f8b4000e0cabc8007c08000494cef60802008001331bdd2080160984109000024808a3b8260001e1ba83c00320815e030017c0804e080c21100186480d2080009d0e2a00802e02b3d40018,
  0x239904008c2d7dec002e080031302ce68801a2bed240012080103f000e20801608000830abe04805a081bd7900060080a40800a490130188054882dd000340876ea70000d8800608000c5025b0c80360804ac5000450801a080022d0967e480180392a4000604de4000180816c7b0010f080c60b1974000c11b8bc0064080e77f0000fc801a08015050016d0800c316658001c1487a00086080637f000d948148097142d00000c800207e8000012cf9a1c006c0f4f4c0016080a931002f288024080015126cbb080420800665013c7480740800ae50564dc80ea08028df0285b0817a03b4c4044a276d48003a08006d31206548036842d78002698c77c00280801b8303933c8012080040f00f768801a419bcc001217ff90006a0809a7f00159c8068080160914b73c80120805e27002558805813c21800240800e9500819080e018767000f46e7ee8001e,
  0x80139d0262bc800808010030ab644801e08003350231b88090022e5800100800059080042505c8c9006ec3d80400360800293005cc08072080018508005d101c275036c08001d31e7234803cc52cac0346080a6c1001b00809c0804465000738801e08000e5080031d019b6d002408006df01fadc80080e86c400be08000c1080047f0583c900120807d8f00c3b4804a243700002e0800cb503602480ea0813d83003d5080780806fe300222080a411a688002e1bd92c003c086cc430001ec800e4a5b38000c07a35000e408006a307e6988016053fac001201ae0800060a83e3d00000c80ce080071304cdb0800408057230003a8803086d7080044080c3bf004a6080e4080151f08a29880420800971004ea4800a06eb8000080808923000610801e082860700013c802e02b938007a08001910090c4803c81d60c001608004190c57c082b40832909000778804008f50fb000018850408001df08004eb00c391008a06f05400200201040028,
  0x800ae702022c80060cdce000326f3be4000c080b8f9000a3c809a18e0100024080033d06df38800e484eac00cc080006707695480700af3d400660835ce70000d8811608008830038cc82026fc85801be128c0c00ee08000fb1dbbc080a208003a9008214800e0801343002b60800a06033c00360805fbd0067e0806652b96c001e6669a8006e0397c400520807ef7001308803c11aea00026073b2c00d20805c39013010801208029d50046cc801008013931ce18c809602bc80000e50cadc003c0801c4b001f6c804208001b10800281009de9009608055b103017c82e008007cf40806c80960800b156cb01081ac0804d4101683881d80800b230039a8814a0c24fc000238a97000100806d0f001ad080187d06a0000608004fd00b10c807888efe4001e08006c506442881460805705009a8480120e81d8001eb5ae04005a7abca800468836ec00b4,
  0x80076d04b98c804c3b487c0158080035f01135480c404662c034a080037100436082800837295000120805608003f512d22c8060022ffc005e090013b000018805a0801a690d7e4480140801741081c4c803408002f5007e54802a0801a2d0128a080380800f532018b080345a214800149d71a00078083b8f1000050801c0805bf1007b78802408031a9061a1080266f407c00a808002590fd3cc80220803a510205b0801225305c0038557854001008006d3050034801e327ae0009008012410018c0800607bbf4008c0273a400f60801b9100e6f0805449fc5803780b22080120080259d029338822808004451dd028809c3562f00022039d2c001e5d13b000bc0803599000488801c045de0002a34e57c000c3117b4001208001af02cb50805a080082350931c802a908ce8003008000e30576488072080031d0800359013df501f447efc4002208018d1020cb88036,
  0xbf638c00701000053501ce4801a078f08003408058c7000960800e916dfc00400801a4d0020ac80c8580a14006a38f3a0000614a99c0096080410b031308800e0800d8b03152c81e408026c900599480c208002232389c082680804541047790828208054e9001914821c04176c002c062e0400120800f59002908802405fa10003665a4fc0042666680001008044f9001ce0801202a93c00140a0bac004e765a4800ee081962d0001bc809c4878cc00e0080d87300041c80c008717c00520800c2508538083320b622401ce08004cf0b52808052080b6b30002dc80300803b9f01184480020253b8000608014b7095c54800a14926800e4592050010a0ee1840028048edc001805af0c000602949000560801a2119a924803004ed4c007e05556800061c1024003a0ae198002a0e9cdc0068,
  0x81421f00015c802a074b80001812303000a8327f000030026ca0000202368400160802681064fb0805a04da5400084d2b34002e0800bb7009f90803e0801a2d000adc8022607530013408002dd005638800a08003471771ec804e0801343055de880500d6df80046080148d01e564803c080dd5300012c803e0f04780028037db80012080127d00155480540494640074080d4b1003fd48048080095910196c807608010f10eecc88030081c6d5000a9880420800a39007674800608005c90c4338800c08081bb0002108050111a10001c080008b02c178800c08009f768a120800c08001af0d147881700800ffb004408842608df26500002c804005af840098080541103190c800c08778c90000bc80940fa9ec0054080e3d1006a4480309b2e9c001e0801b4f0d13288024052560001e8f6f7c0054080cc230040a4801e3d6b00001e611ff400a8080335b02619c808c,
  0x71c980006080187703de5c80220803dc9021fd880740801a030484c080880801cb5002a90804e08cf3790000248008059894001608016c30631088006aa06ac000208004ff1468d8802202e2b4009008022c007a08000bf080010f090291019031731001a41abff805d63f4e24000e080283d0005c080060808c89000724801808003d70a1e7c801068eb54003808052c70002bc808a080ed55000920800408048590483d88026090b3830000148004d2d95c003207a5a000221649ac007801c5b4000e080b0fb0011508042024f1c007c2307240056356d9800400d9ab8000c097170006208038710033c480be029af001b64beb1400c808118bb00071c8234080145922bee484c8080e81b00089c804025a9ac008408016f900b60480740800329007f6c80120ef6d80088032e68001808010bb006be8804aa58434000c18161c0004,
  0x800bfb4c43d081fa0801607002554807258f648004c0800e1d050d00802408001010c5a78801e08004a35f9eec801835d4a40020081227500026c802810386c002c08032d100c40c801eafba780028355f680060081e2bd000348804802e45800a208003fd5b0b8480920802f83017660832e5f480400140800d2b1d3a2c823808229810000cc80260802b1309a7e080d002b2c0000e13f82c02143a7fc40032b007f800540803437006c5080220809af300966c8012083018b000078800c02e2f000c027e31000322cc24c00f60825b370000a080129f879400720371a800760564b40054080001f1d0bd480ae0805b4b00040880e03b64e804600ce0e8002aa6cb0c0018080ab710004a480c202d2200120080195b0631a08046080321d00ffb4801e080023908003a9009769003669a89c001e066570003c08008cb020ce880320801f4b004514804e,
  0x80063d109424801208032170136608016281bbc001803723c000608011590b66e8804a4dd164002e0801f9d004998802008069bb0012b8803c08005fb013e10807608000bf08003d701550500c81235540172080010d00f69085dccac4e8018e045b44002a027268003408004b100f2a080248b25e800020a102c001218b570000a080263f04d9948020080004f083d748054c517cc002473990c001e080090705c990807808011e7031100801c08006d32d13988078087a51500004880068895e4002608002c534c780805208003d13f8e2c80720807e670002b8805a0c5fac001a1a0150003a080006106d584807408019a90023cc81da114800011e38c1fc0006080066501a3e880560801c8b0b417c820a080a0f3000538807e0c737c00100a49c9b00000c80cc080159700ae3c80060807267001038803208000b3026e04800a0800ce505ff4080508a9ce0002e04707c002a,
  0x804e37004d70804a172ebc00600dc084001e08015bb02348080240274b8001008167800aa08009a3004b14800a0803b4500285080120800a850103d4805c06a5a400fc080010701548481c007e75c00d20684480030021c48000e08005db060bec84261788d0002e21e9f400482bb15c000818775c00302cf5b40052100003b04b69080181038c0007e7d3ebc0050082a2c500006480768cd34800540805bc90020108026080015d02446480f408025d9009f8480560ce9f000220800e8f00546c800808018070020cc802808011d7001974800208009232543f88036080031300998c80d208078fb01008881600fa48803240800f0d02dcf08126066cfc0258080128f0011ac80968a4938007402dee0000626e4cc004821dcdc00480611b40022081412f0012308038ca340000220800d01005bbc802c252d540030,
  0x3016cc02c808006a100227480ae0d7328003201c5940018d3b0d40054023a040046080166f092bb0803208606eb00005c800c0e2bf400120803eb9060170800649fedc008208009230a2f60809c08008dd00d57880600d48c800021a119401ae01a9e8001a0801ec50008cc80240b2604012a0800b51001a58812833c2d80060080bdef00086880180817e33000328805208006417e60e4802ab13cc001d401e0780162080006b08002d705c58d02f41348a40258080247d010e3c801408001eb0128cc80300802c3509984480060801393001ee8807c022890001e080033b325cec80021bf530000c09467800700800c25003ac88044080dbf7007d90800608004c10dbb2c81140805623005b3c8042089e1cb000028801e0800ab502443c803020104c00a208002ab2f85c88058080122b00e0e880780843aa5000048801a0692cc00420bd88000ca0800dab019a1c816e,
  0xfcb20001e100054002a080576d00035081142eb9e800545bfdc0003c0801bbf039428800c080016101b0708010051bd00116080a21300893c806a08b4a5b00003081441133b8018c0953e6900003081500800e35005190805402fe38002c11b4b0001801ada0000c0803841024ad880600800649002af881069bd02400320800f0d150968805a0801ee301b3bc80600887f0b000034800610eec80054080049d02e51080060cd774001208001f7487f00800c0803ba7007358804e02ed6c001e066bb0001005199001dc08036ad0005f881080805f77004b08804208127010002cc800a4ebbb0001a100080500a99c803407509c011408005a7186504800208f6d800280801807057dc8809e07262c004c081e1510000cc81346268f4000604381000b80805c7d000fc0806e0bb2d99000004808ad2d930005a041ce4000a03b1780242,
  0x80071f00e67884b415519000fe084071500021480dc080243d00132c805a64f248002c08031d5001c108016926b8c0038033b4400480800d2d2fa52c804802b0e4001e080bb1f0055a88030b33cf802a604c3c4006c08345c500083c806608007cd7f5d7880160800355080035f006a15003c34599c009608024af04d02880ce028e1c000a08016090012d880242d1e600024044d18002c086e40004e01d74c001c05d69c01080802d610017c4801a2e5c98003c8123b001420800b29023f3482b20805281007548803e06d444037608013bb06d1a08068519a9000963b15d400280326340026130ce80082086f64001a0800eb10018708054081abc3001258802a080782b00e3ec8022922dd0000c08011c30018d880022d8fbc001e0814c450026c8802a01b7640004023db400020807af90069c880220803d19016a04801a,
  0x801aff00282883880295f8003208000a308003010863a50006084f7dd0002a8802a1f054c01a4021874009408002e701d13c800e2d0cc80010080481302ef68803008001f7019ae8803610000293ab2c480604cdf94000e080045d0a1e40801e08007db1eef5c801c080002f0d2924800e08008590047f080c4a87848003e080b3ed0009648024d83d24002a0712f000a00887b330000f0808c08000ef39bf988004080023b01a7f08026161e4c033a6f2a30057e7ca26c002e0802e5b07be5880320839bbd00060480ae080c989003488804609b90ad00000c80080801915000d0480106ee38c000e3320800028082cf35000bd0801227ed54001e0813a590011d0801208012bf01161c800e08060110006708024080098503fe98801e6ff8bc0036080003b080005907e52100107ffc80007e27d3bc005a219c9000e0080031324f73080b43ec1980016080151f03195c800e5ef8a00024,
  0x52830008608b994100001c80e28074e0028208001912c67e481ec08090170005c480420e7240000e522bd400a80801ac9004a9c80044240a400c6080009502d6c08038080207703f1308016080031302e4dc8068064ed4004e08000e9035618801c08003a1614b80800e063004000408001df0eb07481dc61baf401840802a8b008454812808001cd10c74480c0080034700eca4801e08029ab006e5080481d57000030060220003cca9e2800b2080303b000cb48146080067f32306881122c6cc40104040fcc000c0923cdf0000148004b9bb9c007e08007db0020d080200803bcb01f0108148081ad230014a0801e3e2e0c008c081306d000f6480040800b9b64485c803c02e404008a0800ce500e4188164080f1210010d0811e0811b2d000d2c81d00836e2d0000f4802a0260c000a20351440012080085d03cf28801e0814dcd00035c80160451b00024080109d00dab88020,
  0x80005903c4d880f4087282d0000c0812801a3b003f40836689000828801408f0daf000020809c084c4c50001e88202080f94001a081744f00049080786aaf8001aa082132b0002b4801e4a9db0001008014e33482d080020f0724004608020890023408042080963d0017f4802c080a8c10004ac800c46098400b208028030126188014080238f0e804080162cd4bc00968a1e78000601fa04000c0ef5a400c80831a5700040c809614e32800821016f4003e3fa5080472080294706f53482963772e8003a05016c0012138120003008061cd00120080062f56440096080474b020ef88060251868003c0823e8b0000f0802a0802b3f000bdc80029f04d8002201d184002c080109d144ebc80b4080a2d100018480421171d0005413c5580088ac3878003232ef3c0042155d7000820e99c4025408076b5001edc803a,
  0x211dc014a266d68008a03e20400164936c8003c0fcc0000180800c95001e90803c08002ab8ad038804a0800851013e64803413b57c00080f1634002a0800d8708d418806a08077c50003fc802a08003e50529508066094a04001862897400203e33fc001c08006f7184b0c801e080033d01ba20801a0ac72c013eb6e8d0015602e72c01de0872b75000138807851acc8000c0800f5b026d008062bbc48c00700801fe7007df48014087d2c900005c804e080074f107c08802808005c901af5880482c32c8009e0741ec001e080028700b840834008098870045c080300800de7059760809608192b500060c804e076ae80014081e05b00091080366af2bc000a080009713c0508044083426d0004e88028083e249000048801e078abc000c08008a500d1dc806008286a50001a480260802b31000f688006d2e38c00240805d6d01a2848004080010100e214801a,
  0x2052f400587a2a4c00b6a6ac90001e080157d00433c802a080444b04294080b2080f20f0000fc801a0518c80004074be0002a08063d900f75c801a08000ad08001c90676d9000a0bae64003e080f0e90055b8801c080004908002413cf0f1004804f2c0000c04b0d80060027fd8003e08a989b00007480e408072d700080c810c0800aed3c0b4c808c03a58c026e08001851d9c2884620806a75000e94808408000b5080011b03d5b500061514400048bd29d0006218a11400120800443020e2880160803a510095c48026085c52500007080100803a1f038010806e08001513284d4800a0800a852dbdc0807e024504004a30a0300004080012508001f3021619001e7a0b44003208631cf00003880183a8b68001e1395bc00be080066502a66080620369ac008a0800da30012f880480801b3b071b8885be083159100017c805209836b30000188048c64fc800241953c000ea026cf40050,
  0x198c9c00140801d350019c4800409001bf000054802a0801aab0a3fb080388f3ae000900808aa3007dc08268080024b2e3dd08026080535d0017bc8090080016700f7fc826e0806b2d00448880740580c003ac034e18007a0802d1f00091c8016241b18001488762000823e36940054978e1c008608044a1023bd8802e9e8e0c000c080005308001d3048a45006608035a105ecf88026080fe7b003304801c0b157c001e08019a92275f8812c080019928ca70803208010790023fc80fa0ebe7800240803b9f00b1908044086798b00006880102f96e800060d0554004408003e50093f480300806e3300035c80724bdaf0004201e2e4000c99f86c001e0870c990000388100322458003205e07c00d2080448f00035080e20801bd1075bc483da080664d004e98803003c688000408ca900024067338008c4656d00048080019101f04080280801f7b000e108002,
  0x800329022d50805a0315a4003613eeb000040811d11001848803c04aa90000608001c100a19480900502a402602f4964046e08006799d2c288022081386500086480c201f1c00174024aa800a608072ef017b74809055e5dc00060842b290001e0800814141000040800463181638802408012290040808024107628004a0800e9b002114804808003130535fc801807f3cc002e0801619079428800c080249b0027f0801213a6dc0044085ce4011e080042703f85880620616dc002e14170800423e95140072080e1ad003000808c0807e730045b881c60242dc003e0e2820002208003f500504c800e08013eb069b8081c838c530017e0801b5500d05c80ae0800335230cb8815c0805e7500066081504c044000180f6ff00038080010d010760802a028d84001859d4fc00420d8ce80004080078b0a5e70809c08001b103b0888102,
  0x80153701535c8066081c0910000a080160d8fe4001e082f677000198811a0829309000084801e08002a500dc38813a0802975001f6c84a845c23400ae0802ff901c66880ea0a40f4002c0802773005a5c801e0803a67000980801c786d3800140800c839a02e080e808007790041d080f2a4ef7c01c66d2ba000541891f8000801ca98001680f34c00260800053080032b02e9f1405a080007109964c80180b35f400240804739000dfc804008ca6c3000024802608000ef01278880c4080026510791080c2085bca30002d480840808fe100167c80220889317000120817608029ed0225ac82e608009ad0134888074080431f022c4080224362fc01c80800679c04824809601e3c0009e585ca400720d77a000281b7f5000060800f5b048444801a08038050012d0810c0801b37070068800c6be6e0009c088c909000078800c433ad000021388ec006a08003b3062598805c0804d6b0010008048,
  0xb4be54001c0800ab5006f3c80207286740036080dcdf000248802408058f90002e0802e0805bd50025bc802008017bf0c39d4800c081f8c5000274807e34bd9000120803e2902a7b4805208002d70ba2e8803e080ecad00064c80165fdf0000560800a6171ab248054080877100fd1c801808010a500e97481420809355000258822e0800d132591048096080014b080021d0abab1003e08008e1439ff480040a5e4e700000c801a0800199595588800c080b5a30012e0800a035d3c0056084deab0000e0802a08007370b96cc800c1b41d4001208019990009108072c8e3ac01a40805ed900c35c84d2080142118e280800e25580c0006085d19f0001288084be8bb000160dd3640014080138b00734c800a08006d3073608800c075ff0009c7864c8007a01d4140024080118d06cac4800acfacc8004a0800137080062b01f3e5000a027de000807e9fa000dc080010d017868802c080044f008b90803c08028bb0115488036,
  0x85d1bd0000408036123dfc00280807e61011244807808158c30020ac803e08387670002c884060800fbb00c81c80421c126800c05c9f88003208002390099dc812c01c9ac000608000e902d4c0800a0801ec1005454805a0801ec51694b88032080059507b8bc800a52998000fc083454f00070882fc08008db1174d0805a05f64400220800c61025188802cd9eac000460fb124000c08045130091ec80563e23d0006c1d4b6800ac0801367004740802c09f911b00000882b60eba7c020a02d618000c080010704ca70801a03fbb4000430000036ff384814a0844d9b0003008002084b515000214807e01ea00003c1f1828003a08338f900018c80147c24040048067bc40136080006554d1708078080008b0ab900805c086ba3d0001a8805a080582b003ba4806c08024c5019fb4823ecf2f4001aa08009f7043a9480320805563019f7880ac0803e230039f080f008081430003308002,
  0x8007d310a03484dc1155ac007e080685700c128810e080289f000f74801e080035f0d7330800a08254f30007148018081a2eb0001448036042de00008081ff39000190802208006a3003d4480c608001f703ec4080440802ec1002e18808203cce4007a08008690043c0810203dc840082139368000c5cd4e0000c08678470000d8806008000a301add8811c080044902dfb08006080008b2fb4e48106080019908002c50110890408033d980012080fbe90002dc803008005fb004b3c8086080c1e70070e880221fae5c0020096604001608000f10128588062080033b55e614804e08004eb08006c5002f49001e08009890904dc8070080015d08001f700cf6d02ac2eb89400d8080004720423480720903c00008044350007808003cb0127c08048090d900010080c4570044708014068d58008415eae0001cb7de780018080033b00b898802408008e902d4b0804408350fb0000e8800608c870500002c809608016d30212308018,
  0x5064c0008a0800283037d4c84d00896b110000bc82b610000a70d82a08048040650003635160c001a0800035080003d0851b1004008006790715b0801a105e14002a080e35f0009088028ae9dc800140804417000950802408007d30029c8802e081834000608017a514064080969994a4002608001398754b880722d334c008a0800a750d0750801c0801bd1001f08800208554cb000064803608006d900267880e4976fa002b8020290008e12fb4c04b0250fbc003e080010103cc688052080144d00179480420800025120570805408009a30ef148809c079ef00018293ac0001261e06c00024b61d8003a080022322f08c801274220000a436efc8002e1e01a400022c7e980024756410000417245800080800161235f7880b80481f8003c0812ca30003308008080def1001a0080060809e470001fc80240800ceb007fb4801c31a91c000c,
  0x85cf8300018c801a09c58000240802ec3018e98802a080222b00a7d480480801e8f00514c80127c8eb00046082d683000084802408041bd00999c80780467dc00562866c0000608006fb016684808203c2d0013408004a30039c8803c080370300275080421191dc00f608067bd01dba0802209631ff00000c8756080388f019a70800608006f1009654804a0c5810000a08004a301dd9c801408006df003db4800a080009d1cb180804808001cd0235b080f8032e0000120cec0c000a0800fa162d018800808000b524d648800a7292c4000c08008716234b4800c080032b038b7480320e8d3000340834f4f0004988090080244100343880382dbc18001c08010c9003f6080260800ce50190dc800c21337c00240828487000e3c800408000d301e7a4802a0803ffd008dd880140a60d0006c083960500047880125bbf1c005e080058110f1b880920d48b40030080014b40a51c8082080006502b8f080d8,
  0x800c9d0069e48006080160f006498802c08007555b3fc0805a080ca9f00012480d25eeaa8003c365d500082080010d080010f0117b500540807e410001ec804e080006508002bd0fc559003019f818002c0800c31001250804e08008dd02e61c803408062ad01500c802608905ed0000a0805403fed801840801a210eed70814609dbc40484080165503a8248036020970001e087b25300005480c008000bf1132bc802006b69c00e201ffb001d028e5f0002a08064270002fc80100800b3f00a17c805a061f08001e080002b1fb0e4800e1b66700006080b8750009748016080157d03046880060800683012414804a019e98006a08003130800527004b85003e0fad9800221889c4000e080219500b0a8800c0800b47007850815c0846b6500008880160807ebb00111c801808031ed00d614807e0569a0066008036310086a080080801f51007990802824414000080885c3d0000d080100800c2f2fab10808a1194fc0024,
  0x37f5c004e080113900771080300802735000ab082845602a800c4055080003e097776100001480120800ab503eba0807c08003b91249f882ee2a5f4c007402fc8c00640800dc7001f748068083b9770001b480340802e1900063c80920d7000001c100002908000830e2cf9008608003c7092f3c8046080055d087450800c0817d47000288802c081b09d0001c0809a08058ab0016a48014085397500004c80422233600048023e10005e024da4000e08017bf19f56880720800d795265ec80120d5bb00094951eb8000608007ed1a7c5482d8030ddc041808175e100012c800801cc1c001e0800175080041b026db1003416e1f80084080010f05fca08038021ad0002a0806b2d002ecc801808004c7a28a9480900bce04002a020738001e038374003a08031a90033a8808c0338f000188980c0008208013f9013c44807a080a27d00063880580818c2b0002288096080683f00060c8024,
  0x83e7e30001388092019f3c021ca88b94004608009a3018ab080780802d9d009d8080120ad7cc007e10926002f408012790371b8819208002a1018d5c80021349f00028080045515fc0080686410b000063390f400a808000c104db9c8076080008305b9c8808a0800a81021c0c805cccd774010209c0225000008807008000ad049ea8801205d27c004a080100300178080880923ad3000030801a080439302c764803a08aa42b00001880320e79f4023208017771b1500839830c0b000104a2950002a08001af080058f01c915000601d370001a11bbac0180082b17100057480540803e81000acc809c04cf640070080340f07632c804809097bf000054802a05b968002608094b50027a4800a080076db9347880064ddcfc002a08001370a4cb8800c0802a25000720803e0919040024080bdbb006004801c6dd70c005a0804ecd0097b0802c1997a8004208009490018648004,
  0x8000fb08001df01a24100580300f0002a0cfd2c007e08024af0099c080325052bc0030171044002209691a1000018803c080003ba863c080620821f190003d4803408017f500131480da08002390ee16080161f4d9c00da080023b037f00800a088ab2100012c80448bf67c002289aae000080820ed9000230806605b6b4004c080115f0019d4809c819b3400600802635005604804a0800c5b04d0e080ae17b25c00a2026480000c493e88002e05766c04023878e8006e6d3474001808020e3000bb482fe080035f01aa008050080094f0f646080a829b5b0000a0774e4000217ad4800420b480c001c55173c001e03150000980801e6d0108b08012050fbc002214644800240801885033d2080240800d035424a880ba089ccc700003c80c87ae5a4019c01d00400320a3a6800125d1c7c003c0800f0b04a45c8022,
  0xaef16c0034080092503e604800e54b128002e029c4c00540293f400207a9554003a0e8c50003208033c1043dbc80241c8a0c001ca201ec002608011a10015e0800409bf0a700001880420d69d4001e080002508002e72c5b7900662e4bec004e0800445294c30803608e3d3500006c80f608291f10005288170b24c08006408019db001bf082b20800c5b001ecc81ec080305500981c821005a75c000208003fb01b170800c08010692b15288012364994001e08001331a52e8800402cbb0000608007c302c22c802691ba28001ea51dd4006608003df04c45080be1afb44006208035bd009710805a0a55ec0024043b1c005a4634c0007634296c001e10000b5015078809c01a16000600872d9d000060819a0801f970090ac81ae03da1000e608011f501210480be08005e7060558845e08036070096a4801c08013913305f4802004e554002a,
  0x1f55800060e8a6c005208005292fe368805a10b4d40060181d7c000e0674d8000c083b6e70002608012085bf9100011c80888cb59c0018089fc40014181ff40030072754005a08006ad3640c0800408043a5046bd8800e3c29bc00cc08535270001dc810e080038b02aae880a81562d800a00800061139818801408024a10a1810803a0804d590096fc82843f077c0256080007f08005650351d90050080356500656880346f0c00003808156a90001d0807e0827f910003048054b0eda40028080161b0046d48060089a4e9000024801e08003130534608018080125f09cc30802c0800a6f76c2e8804e0800167266f9c809a2b1a78009227d9cc004601beb8003c409020005c111f88000a0802ba9011034804204a3700018080037705cca082908d5380046e080cee300028481980804d05000794806602afe8001c5ad110002008229c100011080d2,
  0x2a4b4000580801ae3024870800c65d918001e08036ad028be4800808051d3005194807e32f3b0006405f328002c08007bb0412f0802814db40001a61d0fc009a0804c7f00031880d448d25001fe092fec040208001c108002b301405100cc9851d80018029ee8002e08008ad62da8c8006080025f01fe00803015ae6000206ec8a0001c0800e0900b118803c18b3100020080167500299082fa1ddc040016083d735000150803c08114c1001f98800603d20c00020804ffd01d488802808006650052388012080010d080024b0563c5000c08005930800a1f0028a5001a0824d550001a8806a1e9444001402557400060800aed0280008016080f31900180c80240804d95018d8c804825056c00540803c53001134804e080268f013908806208109990002bc802808007bb0205bc81fe7b2f2800da080f2b30001e483e208005bf00f8d080d8080440b00b5808002804e5400940804de100116480ce,
  0x8090b900062c8018a08e5400100802f110021fc806e2e8d58004008004fd2419088104080006108000970b4381004c081de51000ac8806602ab7c001a080009508001fd0481a9000c0800bc3039e9080300a1f34100001080480882aa70000a0803012c9800010080cc91000420801e0800ffd004884801e08d04290000488056082d8fb00017c81b008058150021a4812008018fd007a4484e0083343f00005c80d2082bc75000c888016059c7c003c307cbc001208011470218d0800608068ed0004d480241eec04007229d138001a0831e1700008c807609e2680014454f300016283494000e0817d29000178804c0807d3f005eb08002a81a5c0034adc1e400ae08000a3083b6881740801e2b00cc6080d4080152902978880e4084370f00005080d6080035f010494808c080146f05f6d48046082d1910004e0800808002a50566f0802e046a0400720c28500062083cd7b00015481e4080044f004a7c804208005810b8ec082c0,
  0x8086ef008bb080120399fc0002087ff4300002880e4047a800232081aa4d00012c8284cc8ca40024080037725b2148012033e1800a6b987c40014031474030008020e70016248046161a78006c194d30000c0800c9502485880082abd680070035e38000817b538008e1083cc000808004091d095c803a080c76300310880720876c6d000054800608008ad22504880246f2460005008076c3000740808208cee7500005480260a741000167a1bf4004208000e3025bc08054083329f0000a883120809247004e0c8012085e8b50000908024342a080026080049d071894802e0800277025920802c080c541000218807001dd78001a0800bb7260804801208003014989d08070cbe53000da90526c00700807a2700ed6c82fa08001af00f1f882f00801073015c088096080467b003ecc80061004f00016c1db5c005a080011998cfd0809c080f86f0006788002,
  0x6204a8003c2346000018080011903f09081aa1f06bc002608008ef0023b0802a08024d9008f84809a0898f2d000108808c10cf300012080e9030024ac816608009770023a0801209da4c000e024ce0002e080008901f8cc80860a9168002a0800a7b00270481a808001370800293017b4502660cf088000c270d1000040264d800982f3078000a080008b08000ad05f7e500084c3fe400dc8b73ac001a08045ad036008804c08069c501b030800e645d1c004218dfd000220215c4006008004cd04374c80141ef1cc00d60201d801220800c310577b4803a08014e3000ae080140801145002458813e0898c9b00008c824408013bb000ce4804a1575a0003a0991bc00b008c4bf500002c80ac08057a900e31c826414d57c0114088038700011480420800cb90036008012082100500018c807401d44c007e25c138001215deec005a0801d990013a08058,
  0x2b228001c0800035049410804a0e4614001c0784ec000e0703e801080858729000098801e156eb4004c44cf7c000e50ae0800b804c098002a0801b7f03939c801a080bf7b000eb081b6424eac01180800b5d20601c8188080022d0ed09481ea0800923004830806c080016f0800301009a99001408285a700025080ac0827d63000438800c7dd4e000240802acd00dc088092105b2c001c283014001e080e837000480800608098dd000954808c0741ac00700965dc000e0800125021a6080120801fe702ef34800a0800d01001a58804e0800f3101ece480c001c01402d80801b47001414801c080050b005ebc803809361c001806d52c002408213af0000d480d07cc41c034a0801a930b10c882a6084f55500007c8048080007f9a357c80300308ec003408009f700372c80180b8dc400026b2510007c20641800061f782c0054da577c0006,
  0x80041b00502880360800f7f016b3c805a080044f062e98803c27a6b0000808015c104cc40800c08021e5000cb8803a0800125080052f01afc5001a080c5db003e00809a08006cd009324800c08008cb7098cc8006a084f80012081436900032480660a6518009e063154012c10ea5401aa0800ab51fe250800a0d70ac001e0801e8f000a8080120fc324004e08000c708001e70308410084080011505efc8819808001d30eaee8814c07a11003ae02a2b400ba026f20006c08b0525000068802207811400240803d91002934802a08045f5000d98800e040874000a08010f1000f48800e038ca400461f18b0001e8228ac00a43c4a3c007eda9d7000340ac2d8000208b5dc0058083f7990000b480d2080109d0069f080a808005bf00ab00827206af6c01a20800527019e48819208028bb00237c80623b437000520242c4016e08004271457d08020081975900061080e4,
  0x75d9c00041fb8ac001e341670003804cf600022080074500552c80c013a7cc001408070330018ec805a08025cf001900800c401018000a092a96d00000c8038229f7c0016080025700f618800228e5e400a608cf88003808011fb012b0880880804bdd000f788020080486d0173a881a2080ee490031ec8090080164f1259dc83140800e59007c0c806a080061101b078809008010c1018438812c080b92f003e1081b608007ed00434480e4080055700bd84803209ff87d000008801e081ec3d000a9c802a080009708001bb028439001208057070008ec800a023070002008003730ef6f08036123e24008a080eaf5003790818408240f7000078801403bb000094af9ab800023cf5b4008e0fc9d8008cc0b1e0002a65b57c0108319eac00de08000b50aca8082706d8aa001aa08001a35380f4803414e01400060b3a48005c0800025080011b0824610076080064d0031bc8066,
  0x6de200142070014000c01c5cc004208000d3080013d02634100180832e03000510803208502a500016c801e144490001e08004bd005a3480a6083bb6700007880de18354c050a4446780008080170f0193e8803408039a701896080660801af3000bdc80082f54bc00420812cf10001c0800c8004f800a2085537b00004480600b7c7f300000480d2110000004808012c10354d080a008001df08002e30084310090080035b017cd080f60800f4734f29c8066080163d038e3880300801c73009678800ea8c2d4003c50897c00060213b8003c050320004e08003770a5574802e0801d99000df8813e18320400060cdfe0006e08075a70003f4808e08001f704cd8880fc252b700264080eea30006d8800e0ba5065000004800c080011b33ece4800a07e720002008002dd01156080b25513c4005c080247f00089c800c0800c5f0b753c8046080576d004da080ce08187c9000eec808a08008db340f70852e,
  0x8057e5000534806c08abc400300808041003a2c8006450300006005ba40002008024bb0038008046080017b041e44801e0b659803660800f0d00e2d4806cd0d07c0020080230b001ce4805204fe30004a08092c3011f9c82221034a8005433c9b0002a08006c50163b4800a089e033000078800805dc8800100c4b18001a08069e5005794805810e26400d80810a330002ac818608001eb1052b8806e080081501439c80c608071c9000e5083482c9e00003a04d184013a0802501000a88808a08286030001e480583c8e4400120800a61366630800c080021d027858800808006413f719880063e495c006c0803e2f00c13c8046080031d1da3d8801e07caac0012aed698002a0803dcf0084548096023a48005a039b4c00bc0800eef025c9c8016080bdef00036080b60815bed00010c80301eddb4004e081cc1b0000c8804e0810f75000914817801b4740146,
  0x80038f12637c8078c4d20c00600801d6308d0ec80300801e3d03463c80425ae1b000340800be90363a880aac61eac001c7c67c4002c0800b1b001eec800a0805219001cb0800805c4400078082c30000a0807415009f24800c0822979000234800808185530009748004376704006804348400520811261004b7880803622b80028088b4810000a8801e0800a1f004f5c804a065fc8006a225ffc003e036e9804f808016e5000e0881680800e2100519880280800ae780b69880020801369001d6c8046d99c68007210003e5018c2480020800557265a2080365e006c00b4080071f04949c815c854eb4001c08005bf00378c804404cf24004034764c001e08fbb25000048802602425c00ac22c23c00a8053e440030ab159c000608041bd001c688006080949f0004748078080179b003bc4804807023c002a9dab38006008047bf00cfa8802a,
  0xb90dac000c07a6cc00122faff800400806fcb000318803c65502000181d0130016e0820fb10000fc800e080887b000ab8802208001073975b4801a0810a2d000680800c02217800ee08014b109b22c802c096ed4006a0d092000cc080085d005508801a08033670035bc802a080035900dfc080d0b2bd20002001e0a00490080308500e0408036080427d014f3480060aa088004a080227f0049c4806a8c8ce000c80800db724119080160d2f3c005a080044905faf080320800829614d4c80c6080143b00310080a00803fad0018c0801a09b2f4003004e07c00be11bfb00120a3d8b0002a0c429c003208004251c21d88066038abc00760801ba7011700814091dd8004c61796c4000e31356800720800053080024128694d002a63796000048b5b880018168a980006033294003208000e5080018d0153e9004008001af0276a8801a,
  0x206b20008c081683d000338800a0830d4900027c80140801cf301c90480421a8da8004608146e90004ec8102079ed8049808030fb0004f880e408001333063c080022028d4009c3b059c000a0809a130004b080080a4b60005a0bb70eb000004809c144964003c0802bf90984648042024e78000c025be00166080491f01df4c800c080003b801834805c081cfbd00068c805a0806283000590801806f260000608630cd000274801e08100b100068880422cfe3400360a05b80046080062b590f1c805a0802a83000828800ec73294000654f1c00004084b3230001c880a208002a13a643481d0080283f004874809c080e0d7002b3480d018eb440552080013d00b298800e0800eb105fa7480360800b3f00aa308028080e1d10004808020080009d14a140801e0e90fc003008072b3002e84805a1967f000d608c45dd00006c800c080061100c0548018807aec00b6051590001e,
  0x803c1101b1588030080a5df000a28803c0800655277db0801c03352800a408000f1184ab0806604744c0012a1594000422ab17c0006023350003a088d3950000cc805c08006df014584804c060b940158088a569000034811e080004f05b680826a06fa74001a0809b9f000178801c0800e5d1c3ec0800c23e548002c27f490000a08013bb3b18dc80200805bfd002f6c80ae080ee0f000c20800408000c50fffa8800e2d4004001e08008710737c080780804633042c50809c029ea800bab40ddc02ca022670017408010a33128d880040800067042c60804208016a90fbd9c803c0556a400aa080114700c49080cc080257305dff8808808008dd08cf2880307760b80006ac7c4c00242966ac0044b7de1c00242dad44000a080033d070f5080185a28e0003c080003b080020b0cb7a900c8cd167800c40865dcb00021081fa0256fc00281fd4840036,
  0x2bfc640034080061700366c802093916400041c775400020800b230042e0801606c15c004e2fc71800440a5b0a3000010801070aa9000f611baac0020080a939000ed480f008012af01dfb48042080161301172085a006992001c802a9d001660800f0b019e6c81160197a80004b91c90001e2b8f84000814da9c001c1bee8c000801d32c00460806e2900039080360800bcb0051e4801a2a6f50000c1ad5d8000a080136703a1c4801e1b46080032084e7150000648004c8c21400501596ec002e080004308001bb1c854100200bde00003a0893dc00480803db505ec5c80620800955004c1880160c4fbc00f6080004f0800101057ea103a2081054300045c82be080009d0eeb60813808059f3012150808404efd800080809bcf000c68801c7f36e0000e243d0400880de684007a069f80001e21d984001e,
  0x2887c005a04b9f8009a331ac4037e60d788049e09cd59900000c804e08006f11e63c0800604bf6c000204b370005808003a9037f80804a0803a5b000c74801657f5400014782a6800ba099bffd000014801c082c02300051c801e0801639006150805608000890bd284800408003290ea6e48002080d1ff000208800c04ad20004c080157d0013f88018080326b08cb388032080458f021b8c800ca334cc001208020fb031958808e08007cf0c83648014082b0e100070c801e081159d0000e880d0080024100bc28802008083d50002d8807e08000a308001fd028fb5006c17e4b40034045e3400bc0805363031f94801e03c868005a1c408c006a080a98b002ca0802c3db0c80024058900038a5cc43402a62e3160015408004b1a1848881b22b8c74000a2aee80000808027550d9b708040080033b1644308038080286700e3808004af5df8008608000c10c3364800c,
  0x807f3900029c8030083d7f500034c80700800fd10af9d480a8080c4c900603c80067dec380002080025900bb1c800a043440000c080062b014f88807452b440000a0800d2d21fd74803e082bffd0005f0805a08242e90001f4816604e09002160802bbd01e234821c080003d191124800608031390015c0804a080c953002534802467b62c000a08001af0736b0804808001391ad9c0804e08000c704449c834809f0e4000e068b880024432b30001608009230023dc802c0869ec001c33137400aa0801697022c60806616689400f6080008b08000d30d1ee9002a0800527064204806608056f3000388804e2d073c002a0346b8039c4802200016080044301c2b4805c057d240048112c6c003608006cd0763c080480803857002350800429c3880006028adc003e203fe000340473e800125feaac005a080010f04c920805c1672880088080275f0037c8800e,
  0x8001b7437448805a0801bbf000dd4800c0800137080017f02e5e5005a94d208004e0ddff4000c0800c61002ebc8212080017b00a6a081b408021e501e498800208203a100008c803a2bc68001c4043c8800541c5af0001c2eced8003c08001e721aaa080060856e1b0000cc80029c9cd0002a0d1c44008a123748001608005a7002a3c80f20800f43007b28807c080004708000b30355e1005c08347050003988070027738000c0808b13002010804e01e05400560819907001ca8809a080632f00024c80aa01aba00058080010d080016701545100780834000036048b4c00080804c4b006bcc80124f60a0001e08091330003ac800415b70c003c0807a0f00075c80060fd278003208095b700035c81543c31ec00f2080249b000d588588080f1550000f880a208bcafb000014804008011ab059d0c801422036400820a89d800063ff624008423a78c0048080440b0043ec80c8,
  0x8067ab00723c80260800b6f79171080040800347012978804e1e834c0002c904480018bde3f8005a262fac001e085bde300008880c40801e25076f80801808037750067b0802c0800f3100a3b8813808007cf0061188054080023300bda080180801139007390800c080188f00c74880047095f00018100004708000c10460e1001a679084004c0801fd300cedc80a40801541008ef4825e0ada1000b20800ffb4401fc801263a21800983a9fe8035408042910090d080d8081a57f000280800408052db000468802420d4b00018037200006e08000e9d7cbc480b808004fd028a04800c08106c90017348008c9040c00a2081c4930005788034208c200042081cba90001d48006080012508001fd00e4910044c376880034080ca5b0020a08024080215908ba88800c0800295010800807408005571b077883061c25d4006a0800d813ce298805408092710035d08006080403f00d4c480320c8de0001001fb000024,
  0x80006d05c1b0805201c6ec004e2d939000c808033d304e50080220c8e2c000c197034001a080ffa90014f0804e11d5d400c4080dfb70003e480080811471001ad4824a08b1d670000188248080adf900c93884689a5cb800900545a80004aa53e0004208018f501b054802c080008b0b546c80160833b59000258802602651c002e08002ef00f93080060805449000474802a130e30005a08001d300d26c801a081444f002858808e15255c00aa7fc3a8000c59f2a000100800b5d0bc280800609d2fc002c09346f300001c801009db6c006c08260d7000bdc800208005110de1608004080125323e27880607e2f58001201d28c0008080061f1afb9480760801c2b01a148802008099cd0002f8808e08005294ac4e48476789c50000a080065b003474802c3d3e4c00100801ad707956c806cade28401500843d810001d482d6075cc0000e08033cb00556c8004,
  0x80d5490014cc800407052400020800f7f024d1080040800da30072a88012180504001e080025f1113a8801ecee05c00480800dbd50ce14802608601a50000b0805808000830800371022ce1001202087400180802273000bc480480800223080026b012685001a28e5d8002891c5a8002018b3a8008e0800a1f6050dc8018035f940072092637f00001880260800ffd01999c810c0e84340024081f32500027c854e080667d009e80822608000710800191021b1d00380805e1300716c803c03db7c00ae0ade700058080023383c340802008001df0367008070699120000e08023f90465f4803408033470870b4802a0801525002028802a080029511e4f480368dad58000c08f6100002155fbc005804d45400020803071001af8801644715c001208037c901288880a8080060dceeed8804e08125d7000174807484a474009c0801cf901859c800a045b2800200800a131aac08801209a209f000014808a,
  0x80134300340c803408011f500c24c8068088a35b0000a4806a0810c5b0005a0813408001e70800265038cf900ba1643540528335efc014a08002bd006820801889cb7000660801ec7000dac801e295bf8002810f518006c0801ca503c54080f008001df00c5a0805a259c4400020800829007af8803c3ffc500034093b8800062ab8d4002408e547100006c80180a5a41700000c80c20800cf1079840800a0801b730079d480080800851004394801c08017b904f89c800c027024000c449c340012080141b001ef0801e08000530800083246a45000c065ebc000610eed000180802b6d00a200807808000e52414108030082407f0000f08044037ec80040160f6800ba1b9774000e1ed7980052028df400380c295c039c25de3c0144121d5c031207b9a00240ad2fa000460497dc003c0595ec002c080019115c26c802e14d4f80086,
  0x8002dd080061700c5a5002e080538102eef080080809ebd00044080065563340022d0353001d608050b700400480dc080022d080059500df7501f40801a21058f3c814208013af09d9e082067ae30c000a08023b101170081640e85c800060800c07911464805228bee80012141144004a08044fb01943080100800bfb004dd080728a7074000e08002a114a490800a068c3400380d18840012080020bc46c48802a01f934009a53b6800098146f90012c0809c49007198837008190330018d880020801bf71e5dbc80520876e5f000090807e0822e1300021c8012080122b03bdf0801a0800089033334803608002b301ffd08010080563f02397083fc080006d23db2880a8114d980062144524000c0b9e0400421a75d8001837a0980034080394100db908018da9820005408006d913e5588074080040905bbb08034020238000c091ba8f0000308002080067f075d24807c08000650532448014,
  0x4cdfbc0058063b64000208016070047308094080011b1bd398805002e79801540800b1500690082c0080061fa78480816608004190740c480f601a4d8000e0800377005314800a0a4b680060080016706d63880182419c800320800f9504895c81a2080000d080004767200101e008024cb068c40800c0a0ba8000c0804609004950801a088d1bd00008c802a080006d08008bd0213c90084080094d00ec808018080495500367080720848f190000a4800c08157c700022480040800b1b02472c804aaf21b8008e080b629009bf4803208039b3000ae880a81a91f802b81a334802940814fad0028d0800a322b24000c0800503c33e94805a0805f57007ad0815e080050b004f9c8054080a7b9000164800a0809467003fa880380804121003368801257c5bc002a2f53f0023a087eccb00008c807608214910001b080909456f0001e094194001e08003010fa128806c0801d9900e4c0801e1d58e4000c0801fff000e648020,
  0x1f21800140c7dc00046044e1400060829bff000138803c08031ff00993080240804e9102956880200855bcb000038800c0801b91005810800608026dd0a3fac80fa2528d0004e08024fb00e85c805a01f740010e08032c9009324801808000a30e84948044d2d174003074e894003c080b8af001954805408006d9006de481923221a80096620a740330137b9400ee080e615000ae0801808000c50161d0805c12e10800ee78ba9c0080080017f0bb15c8030041d94004c0803b2300066c812004e33c005a14c6d0006c08004b101bbe8803e08013af0e0e64803a051d38000e0277dc006408282b30000e4809e08007270118e88016080615500024c805401e354001403a8ac000c05614401240804c550004148026080078d0024e080ac08004cd05245880c008047dd000a38809008118c9001ff88024aca6a0004e055b6c003808474fd0000a48018,
  0x801a17002398815a080057727b514826a08015d704c5f0803808000351d66c08006957d9c003c426c74001c0363fc000e2227b800dc080315d0723f0810e080064901517480b6086277f000098804e03781400a8024cd4007809f04c015c0800bb705188c80160843865000078801406c340005a0332840214081afc50001bc800c3183cc006208002ef005978808816a5680024928530000605afb4000e7772c8004208718af00010481d408038ff00a86480a60800c418386b0819808060370074a0806ecd152400120800095080015d0271a1001295bc7c00286fa9d40032081b1cd000218801e0c819b100000480b416cf04004808003f500607c81d4080bc030033648016080233500528080f00961e0004a2d88b4002208052e50370988042080a81d0001ec800639a0f8004808012b51cec7880500801a2303c6f8821408007cf2017e082ae0800ad90331e482ce,
  0x803901003028800a0803f0b0009fc80260802a6d0110f8816c3edfc002ac3753d8000e080091d0034648088080472f003d44805c0800337012df481da08044a50415d080e2080061706defc81e22b9b88003088c4a8000407c6e00032136354005e7500c000182b9b30002408000a308001a323f539000c080003b756cf08012051bc4002c080fb4d004ec4801c01db8c000e08002230eeae080be0800fd30c2214805408011a700537c806805d04c00640801025007ee480208bf5340088611afc0026d53fc80064b628c001aa08004c70800515003ec503780cea6c017012857c000c03685c002a08007e10706d0807c083cb210000d880480816d290001688026080115f1dda24802a0a4678006cc17bf000c40800e57001938801808fd8e30000188014081556b000a3080160801ac901ba4480c8b3a524000a08000ef02238080360800dd5756f54805419be04001a,
  0x802e2d001a78803a08066eb0007ec800805ffb4003c0800287014f3c8030080629b00052c803ccaefd4001667b948001e24534c0068080032b0194a480041048ec00aa080010d49bb6080726720ec007608005293d10d0801434a73806fc08031910140b080540271d80010080af5d0079f8803c0b4090001a08014a10c242c800a0820a950001f8801e0a9c6b900000c8012185b6800140801da5017da0804e080015105f0b480180fe94400be97744800421666ec005c08005fb0140cc802a080010f0258088088156a08004a309a6401006aeec4013e0819e770000a88002080014b10246c80d20800283012e808352277a7c017004609c005e0800059b3dcc0812e08058ff000f1c8022081a785000a2080060801537010c44800602d078003c0613500030081c0ab0008d080140801a7d006f38807208006df002584801208004074a308080788fd770000c,
  0x33711000324408540018d79b9c002408000f105cc24803a20bce0003c082d9fd000af880480800883038dd880de0423fc004e080040f0201c08212257524058e0800679063580802a6221e40010080116915b5bc801e080006d080018d043ad100360804bbb03f89480240802bfd019cbc800e080049d00950080cc08001cf08002a502f1290034683d00003c01c818000c2523f0000c0800d870092e8809e080928700ea2c8006ccf430002878f6c0003617126400120202b00018225c0000362d4f8c000e0806a75021f288034100006b33f57080240806e15000708805a08001c90dafac8002080112d001250806408007d3052278802006b398024c382cd0028c08002230342a883320c45fc700000480880837e61000054800e185a28001c08003550fa9b0802a080443f00303c805a080011b41e758804408005a7033e0080f408e458001e1c709400600ef2a4004a,
  0x4d6d000800804d2f001310802a08009553d483c800608092a100bfb080700bdc90002c219818000604e05c01121b3cd804c80801297015168808c080013d022a00801608024dd0e4b4c802a022080002001c940001008005d501e1e080305db640002a08018eb07d4248008080049d06283c800608001eb009cb0800a06779400420ee548003c080006b08000b30ea2410014080063d4df468810e664fcc00f0080224f026444810808042c50049dc80544b569c014e08004435c5578818808007f7004a98801010000496de6d880a408038a701c91083b208003f100542480260805b490188208010080aa570001808060080033513d1c08018051d500024c76488006634aa2400480801cf9004554804e08739af0000308134a195780018279208000a08025cf016b24803c082d7070003e4802c27affc0096080021d0bd428804c08021730007b080ec32403800225712fc0042,
  0x97f508002a0eccfc00700807ead0026dc80300855b050000b4805c4c20dc004e080006b080010f5b2ca1002889715002000818341000a30812a4e08f4004a0800833001f4880ea080264b011884805408223ed00034c800a092448005c1205e00046080028700c3e4801a080033d0d67e08022b97b6400300d6b0c00020801ec5025c7881c008024050a75388008024a180012080a0fd0037cc802e1adcd802ac112f5001b008000a316b57080789b5c80036621a1c400660800065165798807808006f70f7b7880028855bc00d816d8fc0022080241901da00801408000e9011498801c08001d30b96a0802617a05c002a080144d08350080122c43f40040038b74003608001df058b30805663d5ac004207364000180804dfb0152b0801208854400062b5a60009602995c00180800e1700604480f00804ee90004b482c81efd440012,
  0x8154d5000264805c04161401260815bdb0013a080400ad0a00008084417d000050804008000d308004c7038d91008c1818f8004c080080f484fe081e2114fec003c080046300e8fc80d2080be7f000580801207abfc013018d5fc00540dcc74002a03fc00006c0815b2900238882be08001990691a480900800e7d02499c80380802e7f00d99480280396fc00320800bb9009d5880540649c00054a01bb80046084892f00006c803e9e2370003a080d8cd00066c801a699478003a16334401be08009f50ba3e8804015bcb8003e08115a9000a0c8036084b9e9000070827a0809af70012cc80a2070248000e08037f702473c804808fffc00ae09a5b55000010809408000c103196880d42cc80002e0083b11f0003c0803c01cea8000c082dd33000210808c0afa9bb00000880123b621c00820800e27718770808a080010f0155ac80560801e070044f0803c10f5e80018,
  0x3b37ec005208156bf001350800c08001f703a9688006022fec000e084a100010be4010002674b09c000a030090007a87aeec002a053168002401f9c000280802333002010813809498000080801b5905501081120800425005fc48008080236306e62c804608000c7230550800c080010708001330166090030081df8004a080427d00410c8006848bb800160291cc00bc08012af00538480a0080446f00495c833808000fb0a77d483ee0800577005f28802008022b7003d488016080898100f2c4800e2330e0001e03d72c000459181c007e08008f50198608006080187f001bcc8038066f1c0022080510b010b60801e08007452907b48014784384009408006115676b48006081a93f00013880020e87240072551aa0027c080458f02b1d8812cb51f300052080154100711c8096080107b02ff40801208020330c4a7c804e08000e90800833011e8100aa53b3f40004,
  0xa5df8c00240fa44c006c080008b08002ef04da25005c02bebc00462573d0000e08034f1088a14801008fc6400f068c1e40002054110005216f3d400c20806227000dd8802801d7d8003e0804e9b003c6480160802a8b00b670808a0800f4d4d844c80d208698ad00007880cc655e600062080801d00ce5c804e174f800028080038b00c210811008023b100e2d084980956e001f0080001f08000c71a0d01006c0806ac100028880086be01800340c2370002408161710010f8809208013af001f248006080443f000398802a04a6e4001e08006d302ebb8804c06f210005a1ebc64001a08001d392b958803a0800b7b8a5ff4809c0804fff003a2c809208016c31ee9a8803a07266c00984db74400ba08000c589d8c080a00717000108664350069e50392c0010080060d00d5e4804a0803a130053008048080049d023870801606ecc400060801a210022688002,
  0x8008bd008514801e083f68b00018080420ca47c0050052e7c00120805fe3000368803c0800607030640802247bdac00bc08019ed0e3b0c800a1c953000e608001b708002dd03b895000c09008c04e0080268f00427c84140815c3100047c80040800649009c9c800c08011a102dc6c80a8080224b002a8480381efd3c00420801349000dc0808208002d704a40c804410ab7c00042314d400480a1031700000c80260ddff00024080279b0509088040080c6a1002bc88006080095f0028bc80421284a800303dda180048195ee80038080008b030e08801e080201b0045c480340803be30004bc80081c81940012080017f3f49c0803c192758008808ae7c30000488056080903100503c80700801127017c1c800c08000df03b424818218c950010c08023f90bdb888050145d680186080ca5b00016c807e1d267003c45d4cc8005a02238c00020801dd705ec90805a0555140004,
  0x4c5914000c0820759000b44801242757000360800b2900802c809c080448f003df4800c08002ef12298480b408004cf00b344802a080047f00ec088198080020901fa3880103d57f80024080a6e700174080560801a350178cc800c9946dc003072fc04003408003a93b6c3480500800c25001ad4803008085e100251c805222bed0004408002d70084088064080115f1c32c08026030af40046084db15000138803e08409990001cc803a0800821004de8800608006fb7f8ccc8054081574500014485b8b376b402600801d7514cb348004080acab00c48c801e08061b500747080420805e490003fc803e08001859928d08010b212b000740e4f5800460741540006080025f02cf10804e080023301ce8481040fb204005e116a900002026f9c003608002ef00e2a0803c0800bdd09fd888016080018500e13c80860825105000bf08024050528002808000650800209065b09002c387c4000221000025d66aac8060,
  0x802fd1023f8880060808a41000384811c06dc0c001c08003f50049ec80380836d7900019480e28207e800b40a2bd00038036c40001c0a6f38004808003d70087788062082f9330000d48060080193100329c801208003fd018f7080ba1a06b4008402abd401ea080004908001cf04fb0100a46ad638005aafe19c002e102d68002a08013d5141ffc801e080594b01b678801a080a0db00205483ba6579b002d608010fd003f4c806a01d85000540802f110377288018080fa3f002ad880300732a8002c08109030000e0803a0801dd70074dc8024422f7c0002176920003c080f5b10052a880120802653016294802e0800283048318800e080085d00ceec810669708000e41d4828001e54129c007e080005923f5808044067078001002557800900800aab0041e881a608003fb2336a480fa11c4d800180800133018738818c08007bb0025b0842c2266080026,
  0x83455b0000c0801e08196d3000a44800e08010790041f88006a3eb1400ac08002bd08006110056f5002006d4e400de042da802560805bf100057c81d6049bd0013208023a7000df4800a0e79d800500354c800460870ecd0001d480200804789001acc80520524280012080a765000744801208006cd016c20805c96c0f800660b3dec002808065ad000954802692194000fc364678013c2b161000541000035a30f0880262fb12400043d491c001a2f53a0003a0828c8b000bdc805c4aeda400040ed234000e0f917000160955ec0066080017f00ab78803202dbb400ac080076d02a44480182f9cc404f2362c58002408000c10800199088a410026080089f234dac800ca20bd4000a0c7f38000c08006fb00795080b0ca36300034080027708002c50235c900022993cc007809eb040030af198c033c08007c91c4a4c806a,
  0x6be6000061e6844006a08000430800061502f81000c08203800a213038c009e080036d07fa38804847fe4805943ef9b001ba0aa13c000e05b0a000ba08241a9000394801c08025f9000c0c803c080413504c3a4805a0809e230004c880b0037468004608042dd00078c8020057b0c00160800d2d4361d08006080051b3682148068080009702d4f4801608006f10043c88014204d40001c0803a5b00aff880560801cc9000c64817822dfc401980b82840300b0db6400500800293118dd480120b0488015601b0bc004608012970b07c0800c080011b11ab88808c0802593002a7080bac7652c0034080254f00083480120602100128c2eb4000d6080364d012fe4804a080290300268080fc0800a750079d8803008004273cf7b8819c075150026a08000a30ea774801e08098a700fc60801a08004e120350480360805b3d009a4080100d7160009c08011ab39d8788054,
  0x1311f0007802d180000cbe6e480072080170f001f8c801a0800b1b0062f080100800abd14c0d0802c0802a65099698805e03e46c002c5c06b4000c095c24000608002b3008de08016080019900c9b48056079538000408001a5019d40803c0827bb3000108801204635c0008a65fec004c080950900095480260bf0f0004202a104001e09e9e5f00001080a008005f321d4708150084e28f00003080c80801feb126700828606435c00480551c40498089eec00b608018eb027f88804e080159100b17c802a2d7558003008001a308002e301b609000c0801ca5005aa0803c046e8800a2115ff4001c080024b3691ec802a9cf828002602885c001e3d51d0001e082335f00008c800a14dfc0003e29176c001208016b50236e0800c080077358b928800a08003715608bc801e08024bb002b68805006246800600463d8002208000bf067b3c801a,
  0x83352100089c816c080044901899c808a080092504b438803c0367e000b61b9724001c08917a100003c802c0805eb70023bc8022019f200038080b579000e90803004ead0002a16ce2c001c099c6ff00000c8056028088003c08220030002e080040801b830554588188080015102414880b80343980032080c7ff008bf48064080184d0009cc800e0800cc7001ed0801c084088b0000788044082543f0000b0808208001f72e9a4c81408b61ec02a00685c4012008cea9d00004c80dc0803c430144b4808c6ef98c0046109a70000e0818e0300022c80160801675002e3880420801ef7015fcc801803bc4c001254b7f0007a2441840010080120d000c6c80260800359011b10807e085059700016c818c291d3c000c080035b62b054804627ef280042080033b0437ac801e0802d710accc880180803533031bd8805033921803dc0800137121290833e080040f00b7d48136c8c328000c,
  0x803871002368801c622f50007a08020b90d481c80060c54d0000c0800745011558801c0826b49000cc080020801327046f3c8058080163901d5bc808c0801517004cb480420801bd1138890801e0884db10000c4802e080159b0190c88032020b0c0214034df401320803f0b0007c880660800cf7084954806c080152b1ef3cc80720b9ee000321d884c005a09b7c800660800481007c1c801e0811f750043408060080050901748080e40801e4f000ec8825206058c02500800fb5037ee48038be099c000c080011b034694801c0800133d9b5ac801e080044300787880180804625028998805608000652f0abc81ae09eac0006c08716b1000138800608027af01c2e4804a08000e9025688807e08005bf1d098c80881994ac0030080050900d5e48032084edc10002988064080098900e310820cd63a18001c08001f700db60804a080d74500140c805808009a3b28f6c81a00802ee7029a5c801e08019ed02b8a080229f570c00ec,
  0x166a64006e46a198006a1deddc010e0800269046cc880ea0800883028b24801a080715100052080540ee438001c08001e708005c9014a0100180818ca1000db08006080ea35000bf4804e0897de100001882b408001d3080028700d0c1034c16bbb80168d5b02800140800b9b0256d080720801ebb00c55c8042080314b000ae8802e0aff14003c0803623002184802c05e7fc00123fb048000c08007c9014120805a527edc00120830f8b000068803c08002f9af69708012080014b062b4c809a346c0800420b2854006c03ea0c00f0577c440162080033d29b42880740800a6178fb308028080ac4500048081ce0259a403c008001070fb25c800e021d480024080064744f2008018d25a1000ea04e3dc00360d7030006a080017f019d94800e08015f70057a0803a08001df092784805008006c50035d4800a2089380002d5fe8c000c084b1ab00007c800608041f301f2708084,
  0x82737d0006b480320404000594080006708000e908b41900100830d970000a883d408000710a7cf08046080496300285c803e080049d6c9418800401980000080800a13069670802a085324006a86620800320c2eac0012081d741000340802208137c500033c802408009fd1c26e48006080261500a4e88024080071f017520808c53ee6800040800a9f0024c0803c080402501594880c60c2c4c002608084050005f0801c40ae68005c08012cd027100800a08003df00bd24805c080087107d59c804c11ff64009208013670097d8800408108cd0049508098020440029808000b30280b08006c77d240140698d2c0054080dfab000c348238080006b05ae6481b80682640016080010f3c55b080380807c1b000aa080cc080048b135c0880240800a7505d98080400800727495600804203f8f4003e080109d0a9d0080580803299001ef080f80f4ae000700fe880000c3140880020080156b028808803a,
  0x80152b001154825608007c9247c50840a0802e0d00200c800a24703800320808351015e9c800a951b70001808005111ab7a0805a1b9dbc0024080b58d00a5e4800e082f34d00038880669d7c2c002a08041f90047f882080801bef0021a8800c08000531245c08026049364000a0370200026072f7400042470a4006e08113ef000ad080301af7b0008408002e70999688036083f3a100047c801e2318e000280801df5037dd0867e01db14000e0800a856c479880d6312f24006608004cd00564080082345f00006ab8be4001c1412dc001408000d317cfec804e08000610800067080a990022082cd910000cc802403177c00a40801aa702cc84803c0815d93001c7c806c087a1c000608001c900a868805205ebb4000c51a044000259ac2800420801a3f023dac800c09b114001e74096000840800aa901049880584cae08007a0519740028,
  0x8011d700963c80900800a630019ec802643e3e00006311734009a08075eb0028e08060080188f006660803c0800335004518807e0805cbf00048c80140802d0700eecc80180808d71009dcc80781841fc004c08089f5008b2c8006080285d001680804a080349700121c802808000250de14480064fd2b000260309a4001ed438b80010081168001410ccc0000404c8a8005c08000d3080010d055a0100cc21c0f8023e765ce401e208004c101592881b6085cad70001dc801e02d080000a2f696400247e5d0c001201bc0000021646fc00060800e5d04c09080b812ee8000060802717009984808a08009ef010ce080240838657000048802c0ca24000b4080824f00b1b88106baa0a400983bf74c00780800a97025bc4800a028878001e0800c25002cac8096080e0b70028b0814608136210009dc80482a3bcc000a080061126e08080c008002e70051008032,
  0x8007eb3c6544801208cf7fd000020802e9da85c004a22cfd0004e38b15c0004214884001805b224003e08296000340800c2f0d21f8808c0801aab0009a0802e08000a33d914c8002080003d38af40801606b7b4005a0809a1b007ce0805a080da8d00177c80060800139411ba0803202a6c4004c0a8fe4000805324c005a089fe0004e0800aa9003a0c803c081d3c300017c80485a63ac04bc08079ff00020c810c08009a91e05ac821204a5e8012a080aed100099c814ab702a0000e08024b50023448006d2d408000c082e4350000e0802e0f89c4000c027dbc0012030018001808124ab002118806008007eb024378801808674800064fbd140002081d4730000c880300800a39291d88801e0284e4004608001f303ef108024080076d0cd2d8800e0948ac000c061cc4001e080006703ea0885281236f8009a08039b300e46c82f4,
  0x7c44c00054080050309d038802a08005e70032c4810811670c0018086a3c000874647c001e0684e80094080019908001df0132310014080018d080085f00d5290010135468005a300b64003c08002cf08003a9004e6d005608195070007d0803c12801800dc08000170800745133441000c0804177032298803e0801d1b0d9dd4804c08009efac7574808c0b5b440058323814055a08003f1534568809a08008bd03ab6c804208015bb0028e0805a020d24001e0a9e90001e21f8dc00060d1208000e08009d9001dbc8036b64da0003008044c90274c0805208023e301d784800c0849c3f00027c801211cca0000c0815ee9000b288044080008308001611e98c100063320140048080c91100382c80d2080038f63da808082080913d000474804a02453800580800b29037608804e02277c009e08008a507fa2080e8080006508000831684b106540807957004c68813803ed18005c080397904d840801808006792aca908006,
  0x800199080032901535101800422b001e60b76bc00460800e7d003ac880120881ead000024800807374400360800e6b0133e8809a08904af000024807808364d300009c803c08000a70280d4805696cb3001da08028bd030adc80340800025080004907911d0032062ed000400e58f0004e081d31100159c823049b3dc00166cc01803e608002656cd264800a0800a6700217880025b4e54007c0923dc000608001610b8320805459cb680014022870007008003df080048b005af1003c08006170245b88032100003b3be4e4802a081032700080080580800bf507aa30803e6b9b54004c34e42c00b682aff0000404fcf800cc3127b000420ab9cc0044b4f694000a0803b7b019590800609c2c7f00000c80420800f6b17268080780805cbd007b90809220000110d25b4807c0800bcb61971c80d29b61f000120f8de400260573a000a0365e2000183fcf300018,
  0x8006830785d4800a32f4f0006008017f512ea30804e08287ff0002348020080012566f74c800a051900004e0275ac0036081898b0022f8801e6bbf2c004208001a30bf59880c8080079f3eeeb8805e08005f345a17c827e080022d080032b025f3100fa2a97d400c8080972500d19c8076c85f8000d4081a3b10014c8809618f1b4005808140110000fc81d00803707002df4806408055b70013a48038024d1c0040629ed4002a278f70000e256cac00c40828de100006c800e0198b0006a080263b000864808608092570012d080fa080201d000fe4801a08205c3000868804e08099ad00a01c81d808005039c1ca4805a01c3f8000e6cdaec002e0d23900006080037108005fb00585d005416d5d400aa0802aeb00d0a8801e0506ec007603eca000620807c3700187480120809a61002f1880041d5530015c0541c801080800a93011da8807401e8c0007c22b978008c,
  0x2f020002a0800a3100e89480840657ec005808000970218f4808c080059f072394807c0991d7100000c807e08c9e4d00007880309812e80002080074500402480281dd3b404920852b550000f0808a391e0c019e0d00e0001e803d84001e0800e1d0227e880f2043bf400060800cb9017bd8800a080005908003770d7b2d0026924608004202ed5c00641444a400a837fc2c001436ce6c002a08000a708000b5063c810036405f14003608004d50163d8804208682a500004c80040806bbf0180b4800201b7280102080b1b3000dc480420e66f00060080083306c130800608019a9018c0480400800bcf963774802601e5d801c2080bff3001424807808363c70001b480c60808cab000b68802251da34001e0800ec3001f0880320802b3d0005248054d33d14007208001b701715883c00b5618003a08002870800463008305002a0800095202440801a1f9f3400220320580002,
  0x825c4b0001048016097d13300001880080801bd900b5b88046080013d08002770c2a2500261f279001ea08009e301e80485b80801b9d00bcc480da08093ef0016a880280800a7500502880500802f05000a7880044d9460002c080010f00fe1881060824b9b0001a480ae086181d00006080121de1ac008c0d09c4002a081a9810006108006080178d00114480366780f8001e2297bc003a69b688001a79e5ec00660802e5700e2b8802a088f4d1000034804c081dbbd000a74804a09eed3d0000088016081c5c70010ec800e080059500a120811408181990006388054082c11f0000d0863c05310801daaf1c3c005a0798d000040800047080008931f0690062153074001c4d91240018080004f080016f25c4f500480805029000774800602c2e0003608007c33626c480240a2abc001205c538000c080024102a5d0802a574014004e080618b00258080c00c1e00005c080006d04bab88018080875b006d18803c,
  0x80e8ed0022d480720800a8b037878802c05066000a23e6344002e2b4940006c0c2c8801942c99c000824d9c94006608026590012308008080078d1b1ba080c6080bbc900044c805e0802417003a38800808008dd0df8288028043ab8006c08000ef871860805a0800649007a94806c16f2cc004a080025f00e14080240800be90c5ae8800c0804e19003ca0803c03db08007c08008f9033c30804a38f8ac0046080107300567080060810b7d001074829a084436f0002d080ea0829467000ad4802608000e515e7b083300803b5f00a09083100802ba9000bd080140800de53449d880120800fd10080d4803c088e7cf00008c8076080623b003cc080180816739000450804208005fb18c33c80240801b2f002ff48008082a44000a443be00062080038b08004bd0077ed00400804067009dec80382b8eb4007208091330018e8802802ac18009208001eb011e7c800a08009f57f800080321663cc00049939540038,
  0x80b8af001f8c803c085fd37000204803208008712d0e5080b2089ea40026080015d483b0080727d994400580800641294d5c8054137a9c001e080157f046548801e0810e7100117c806c077a3c00022d2050001e0801d23003e2c805e08008f5030e8882000803577003a488360b77e6800ba08000a3080059303ec75001c081cd2d00138c800608066950018008018080049d00c810801a08007db001f6c805802cf94006c0512ac0026080028d9158c880245eec80001e0625e400b22c9a60001e080045d02a39c801208003710e0880808c08000fb0800515010c4901560805beb01946c8088080475d02397c803840526c0118489354003004b114000808016ed17c01480940807b9b000444800c0801763000b04805a034008006208006df0133b482140326f403561ccbd0000a08001a50d017c8030086d9e70000248012cbe3c80012d87d4c000e0869afd000038803008003e5156e68805e,
  0x80009d08002810f9601005a04a6dc005a0802065015c488080d6ec3800c43c49b0004204c89c006c0204e400f2080002f080065b0ac2b1014808007731260c0807408006df00317880220800be102b08c8006122fe800080337d801321f984c00820800fef12da1080d2080398b045f3c801a020a8801fe1fa294016e026b6001020804e67029044802208002f92a7518802a053e7400060803c1f03829880140800257045d3080040800c4121e0b8803616d91c000e16d48002800805b01000a8080f0031fe000fc58ac8800180811f590018a880141b853000782033e00010080002b08001cd05b8c100305545e0006e080061f0062bc811e75bec80072080013303e64c806e5ae698041a77f2ac0012181af0000440d808000e0806b5701078c800c082c419000064803c32c4a4008207951800da080260f00218c80de080be8b002b48817e,
  0x3f8ea000b20800a63002844828a0803d0d004978801006d9680026080332b00b3b48028026724008a08e5a8000e0806fcd0006ec807608003df080059f00b431002a0802ec100096c80960811d53000210800608000bf080010f0a6195000e080015d00bac880781abe88003c08001b121404080420800b03074d4c80305e60040036ab8890013c4f0b4800cc0c2ca0004e08001df17442c80200805cbd0132ec80a208e27ef00004084f201e49c006408f0b0f00003c8008080135d0160648004a86534001208002cf0334c880662f0e5c004208188b90001c8804a08005cf01c54c801c0801ad504c464801e08031b1002d00805a3aa034008627904000b40802e9d000548804c083a9150003c080d2028f14002608009f5022d5080a629457c00b0056a7c00525dcc00001a0803d97003f1c81aa08001b708005d100965900040800bc3018630801408272e30001e8809a0413dc000c080f0d900024c807e,
  0xcee49800160440ac008c08048a100feec80ea0d1450004c081d5a9000258801e080300d027aec806c0800137071fc4808616aae803cc08002f5006d40833c604f480028d3bbb8003008001a5afa5c880445e5050002a5353f4000408012af06e16c80543c4f8c004283e9f8001e40e99c000e0800d8718ef50808e080163d0da91c8018116ed40054030024009822fa9c001201c358001608002a1119d24805a080044f3676f88008080120d17b568801e084007f00005c804006954c000c081ec910002dc801a080038b02c3308046080010d04b564800c04bf0c009c554bd4002001acfc00160800049325d58805008089b300d618806408030d70185408044048b98049c5db88000900b0e20003008c1000006080faab0005f4801e080fb3f002208802408003a1640fb080442957a8000a05c2140062080017b080077900f5510078,
  0x4f77c003e081f3810001f0800c080026901cd4880220803fdd000a74804816bad400486a992c000208000650659b0802e76aa840062bc5d50000c0807e9d008138805e16376400aa45a1a801328eb2b4003a124bf0005407bac8009c0c1b90001a08028030097ac802e71a2a0000e080c2d50011ec800a0800c95006e108036080b72900024c801493ffdc01a8618d1401a608003d1019ac081cc0810bbf00010885007485c800180a8c58000c025ee00070080514700fa808012083214d000834801e084a55d0001e0807a01bc140046023a6000129ef994000208143cb001168803a0800119050eec803267fde0003c0800281010658803608009d900183480280803f0b023e8c80260953c55000020801608050ef0093cc80140802b31037bac80300802a97000544803abc98c8000c08005f3046260809c080489b0021a8807a08088eb00094c80c6,
  0x800bc3004ba0802a2765bc002e08003f500bfd0800e11287c0078080094903271480280806421001aac8084089394009602b26000300800c7701b000806c080d4b1000438815c08023350178b080183f6b40006c080137b002508803229cffc00120f8ce000640abc18003e085d37900017c805421059c003c08001990126a482ce08070ff00102081a0081e583000520801814b870008e0801c8d012504801a080074f9264e081a23f20f4011c0e27ec0042080024b0422e08016800124008a080014b040aa080ec080163d00ccf8800a0800e35009c0c800e4a18680010507c18003608018fd01314c80480b6544002a080bf8d002988800808016091be9c8804e08011e701888c800c080c28f000eec802ad4665000120303f4004608010c90010e080180868abb00003084fa080687100227c80460b097003f28ec514000c080033dcd0334802803a674003c,
  0x80035b0c8e5083060805abb0015248008082185700017c80a2080b6e100a210801c080004708001bb208759003e08015491065c480064809d0005408025e1012aa8801c0200d001f408000530369e88028080571f001c98801405b8b0001608002f50074dc802408001a301fe54805008007c3007334800c0800d8748fae48012125ae000240b336bb0000088058080011b0952f880aa0804505000b7481c8613afc01da080092b0047f080a008001cd4d739080120816d390007bc803c0805e31009aec802008003c70b89e48030080208901fc34805e08008cb010668827e032774020a0807eeb000ab880d808020510098a88040080003508000710baa99001e08097390002dc8024080149f002454801208009718cadb0801a08906c70000ac80300800fd30026e4800a029e08001e08058c00b4c16914000c05c55c001a0804bf702a6e8804608006b902fc4c80fe2708500208150a80018e023fcc00f60803605000ea8805208002511c0584819a,
  0xc3b37c048c0e96ac006609ba00006608000a708001df08af6d00b41528740006080021d0753c080e607f5ac00425f67d000240800f5b0d40f880540808441000980800a237b64002608012d1085360806008004c70139a0808208007b5047b748014460454004c0cb8bc0038632c84003ca43f6c00d60651d8013a08041f90008ec80f04d032c00660345f80292080aae900147c821e0820c1b000118826e5dbea4000c080826f0009548018081a5610000fc8072022f80005c08016cf08886880040805e0d015fc0801a538e4c000405aef4003c7ecbdc004a2c6e1800069d285400880ec48400063e96d000300800167017eb08074082c43100050880c6080031d0095a480c40800cb30032c4800c29de3400500800283005dac80ee0801feb029ca08230080079d0b9c00819008259ff000060807a08008bf013ed48052469848009c,
  0x80095f175058801c082390f0000f080980811ae500020081503e7c200162080033700507482bc05456400060200e8003632f4fc00b60199c0004c080018d00b29880260803d6f00115480402c3334000c080060d00999c806e10a1e8001008026830054d880960800a490032dc800e080002b091e80801c1000011dba578800c05d030018206250c02ee4a6230002808000ef05a000801208000ad0290dc80c8055b64003c3cd72c000a080008908001d32c9641003e5659b40028066954002a08014e704ef60805616ddc400700800e17019e248084080018d025aac803018603c003e0df810002a0616c4001c08023c5000e9480423896a00006032304008627bf68009c0844cb1000070809c08050fb0150b8811a083f00d00007481c808009a3258904802e081087d000138801208037d5001b0c801a1008200052768d7400440814c2d00032c8088,
  0x80d0c100745c80340815f6700012c80320800223019000811208002950800407008e1504dc080e6950001ac811801e0cc0002092f90006c08006fb00254880108b9878001406b4b0008a0916873000044802834136400120525a8002c0858b0003c0852ec500009880100257880002080008343d054807e08014bd010808800c2c5c4000760d8ad400b40203f4001a0800b57097e888004080f5b700033080c00bde7000261233ac0022080080f075960804e401c940002708800009c0801529269458842081a348034c04cad0008c08003770d0018805a0b5cc400180c45c40016049e78009e080269b000a54801cac065c008609b0f800220800a3100849c8014081f471000afc800a0806a750074588020087bd01000028800a08022bd0250bc80122fbfb0006e080107b39505481f605a9d800d20e676c00300381b4000e,
  0x8034010009cc801808043af0015fc808a055c08011c397bd000a60827c550001a480440800a670079e48226080040706b91081a008058f1018e5080246a5248003c0e05100180081e3d700049080f609fde9700001480e403920c005ed227c0002053008000d008000351128608048b1bc7000120e3ebc006e028c10003a0800355365c04806808016a9009af4801c1dd414006c08025ab0007bc804419c264001608002c511aeb8803e0800e1700343481180561b4034e74f7000320b7b5c0006608004bd2f1a8480583d5bf40024080008308002830337ed000660e1900068081199b0045e080060980e4005a0804643000fa080340811a1f00019880322ad3dc001c0801f0d131ab481e23c39280006080e0b7000be4800c080fe2700015480460801b5918742880c0081a7d70003a88050065c780028175488001a08017c9002b4c800c767d340030,
  0x3708c0048272a8400260805d790094e880a83c6278001808000c508007c3016bb9000a082162300057c804408427490003d480d2100001d52a6988046208974003e080363b0013c0802a080201b018f34804208be97f00002880360a1a64011e08002d77f044080547c6ba8037a76d7a4000a9b0a300014080194501913880420802d3b01aedc8066084ff5700024881de080632f000a148008080071f0030a4800408024dd0271ec80427875c0003c0821649000e58800208004ff01106c805a03c55000b208008210028ec800c0800047080007105948500c011e104006608003ad13c6c88038949fa801023e0e3401420d9350003004fb30002008000b5483cd0803056a05001260848ccb00007482b0080000708000e5621c5502248b8a9c004008003d101736480301346c4002c0a9f3400d2080022d08004630155010006158d4400220801bbf0477908038021340001c0800ec346fcc8801e,
  0x3527001546853c8028e0802fab000b9482dc08008e903780c8032080013d0250d0803a08016d32688b4804810000136ad2a4806234bff80042080017b080050b00f395003c0800ffd04fd5c80060801849001cc0803a0bf93400364a0fa0002008006fb021320800a080395b00420c80aa080107b003f288078080134502b988801808041cb0072e88018106fe800a61743fc01b2685208033425a1f0019219e86400802ef36c00241e483400242e39e401800316fc00ac0800065046a64800c080020901bb1c804808001cf080036d01770d0014080098503d9c480940800757020d5480480800233080051b00e425004a08008150c16b880b43bc8c000640800b51036ca880060801aa700123c803801e76c00a8080281f0902ec8178741c3c00920805b19018808801c08086d1000f60807808008ad12b13083ce080024b1404f480106a07dc004203519000621da0f40058080722f00e8bc812c,
  0x816087000e7c8024080002905dffc81a4080db1d0003fc81040802d070682f482800cd35c01da30e0b800a40267d000be0298440098080080f026f84801e03fef8004808033ad03aa08807e684794000a0844a9b0000d8800e0800c6152054c80580bf16c003604b090001a02597c004e08a9a0004c26f2f800380647a80004078b10001808079b70028208020080006108002870704e1004e08b81a100001c8118512d2400147de6e400be0e7e7000660801a7d01908c814c020d1c056a30bb1800100800c1120b4e8800e177f3400240864dc001c0278ac00240806c59001ecc80067a809800062427b4003608001a5034410801e99cb94006ed26cb8008a08015bb0ee7a4804c081187f0000cc80420468180018080610f0022f8800e0bb739b000004802408003d73200548006a0e7d8002e95b6a400fe,
  0x800df3003a5c800c03b52c006c155bbc003008021a1000b4c800c08053db000a8c804802f66400320386c0001202fb8400160805e21014c70800c080300d03bd48802406b2b00072080020b2de82c803208002d702d35880be08004fd00d4f4810e236bb001860800869004284804a08018fd00593080280802267039fc0809608006a104c05c800e07e1880256492c6c02a008015050e92ec80260800f6b216ec080160800de704296c801a054520001e08057130146ec80460875a5b0000a8809218fb7400040805dad0059f4810a08009552afbf880242654300028080017bcf5940804408024dd01ebf88066080235310bc4c805a2bb358001c4a2b00002008121a5003d4080181de6300022080c7390077dc807a03bb780144019bb0000a0801c9901c0bc8006083deef0000f0800809f8e00018160a9000120800107014744801c081966f0001ec8006080be9f00187881c2,
  0x800ed127548c800408053ff0008c48030,
]

theorem S0 : RSFrame.seg 52065493000000 52065493998086 0x451440000111551155440115551051455451415451155555441451551455451415555451555455451455551451451455455555555551555555555551555455551555555555555555451555555555555555554555555555555551451551455551555555551451554455555555555555555551555555555555455555555555551555551555455555455511555555555555555555551555555455455555555555555555555555455455455551455555555555555555555555555555555551555555555555555555555555455555555555555551555555555555555455551555555555555555555555551555551555555555555555555555555455555555555555555455555555555555555555555555555555551555555555455555555551551555555555555555555555555555555555555451555551555555555555455551555555555551555555555555555555555555551555555555551555555555555455555555555555551555555555555555555555555555555555555555555555555551555555555551555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065492991808 0x0 D0 7598 = true := by decide +kernel

theorem F : RSFrame.finOK 52065493000000 52065494000000 52065493998086 0x451440000111551155440115551051455451415451155555441451551455451415555451555455451455551451451455455555555551555555555551555455551555555555555555451555555555555555554555555555555551451551455551555555551451554455555555555555555551555555555555455555555555551555551555455555455511555555555555555555551555555455455555555555555555555555455455455551455555555555555555555555555555555551555555555555555555555555455555555555555551555555555555555455551555555555555555555555551555551555555555555555555555555455555555555555555455555555555555555555555555555555551555555555455555555551551555555555555555555555555555555555555451555551555555555555455551555555555551555555555555555555555555551555555555551555555555555455555555555555551555555555555555555555555555555555555555555555555551555555555551555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065493 * 1000000 ≤ n → n < 52065494 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065493000000 52065492991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065493 <= b) (hhi : b < 52065494) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065493 52065494 RSData.cov b hb hlo hhi
