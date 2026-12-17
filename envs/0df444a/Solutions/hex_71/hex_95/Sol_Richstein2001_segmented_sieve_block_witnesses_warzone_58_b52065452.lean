-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065452
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:14.335836+00:00
-- url     : https://prove2.me/submissions/cd23f5fd-0b05-4cda-a7ea-48ff61a1df51

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065452. Every even n in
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
  0x80319906fd6c8010cfe5a400121182900050049d50001008009d900ce10801e0196d400420800065032eb080300bfd300024080e2d3004c98809cbe2f30001403a598000a2f7f9c000e40c95800360801bd1002f24803c06443c0028081271300165c800c0801c9907a544803c614c34005a080198105ab40800e080629f0002a4806408040db00093c801a05e76801ce080095f01a7f483b208002812cd4f880e6091084003408000b5061e548008080150b001394802ec8ede800b4080006b677d6080720d0b6c003822b22c002213a74800480800d55013f388008836f48004007600800308189b8001208001c102334c80cea88938000a245a0c000865a80c002e96bc28000c062bb0004a0802c9304c3e480420800133012ea8801e0800b2900aa14801e08006a301ac20806408012b529aa68800813f02814a8,
  0x8346cd0000448046d9ef4800360801ac9002b748020083c4df00008c8028080eef10009248008080094d004774800a064f38005cd0d3b00090439870005e080100f003ef48020080079f01697c805a115ee00028054c90003608165b5001b0c80e00802b4b0cc91c84da080008b01abd0801e088244d00008c801c08000c109435c807e0800b895f1d80804208019a30058d4801e5094c00002080585b006b84806c5f425400700523bc009c0806b930054e4802a08006df004f38806e0800d4f42f07c800408008cb006d44801408098f90024ec806c2074b4001c080007f080015d39e9dd006e080152b04fd8080e40915580040230c28000808964fd0000288022067cbc00440ced1400580800abd002c4c806e02b07000d2578384002a070a78005a86b2340118080087103398482ba16c88003fc080018d2b8608807c08016e1073c5080300806467015a50800208d4e8700002c803c,
  0x291e800102e28b8003e0804ce700c6ec80460800373009f908080036010001208537a70000448064080bd59009d5c8024081276d0010bc8060020724022e080954b0011a0850a080032907e2648032080c5fb00560880700800b470e3b98805a08000e51ae0148044171afc002a08028310189e88022080183506546c8012081a98f000090802008003d7512c308054d47968002a080059f0060f4802207aeb000740373480054699800004e0865b01000134807e100004935f258807e080d279001ebc80104f39a4006267b338000c0478100018080af4f000440801809ff02d0000108028080010d391ec080a40ca628004270dedc002e09fac8008a080078d4269b4837208000c1016b6081da5ed8d40192062688004408000fb08002230b0841002403659800060800853013d6c8046d0c6e0000e3a6954001e081dc6f00117880120809bb70016fc801c0803167004efc802c,
  0x8008f9005300801605ace40032080f2410067708012894a4c000415decc004208192b5000cc0800e08032cf0008bc800a080c9b50036f0804eace66c00201e0f74006a080052708006cd005ee10020080038b01c8e080360846f8d00016c803c35045c001c08080e700144c8014081374d0000bc80780d89f4003008d3999000014804e08017a5000bb08006058874001e0a5e0800249a0060007c08017950073088044057be0002a0804e5f00ef548018080ab0100ce6c802a379c18001601e6b40006080143311b8308014035c4800e2215db40008080245f0009148060080215f00550c802814e6ec0086080f6ad0047d8856a080047f014df480e208007e1007ce080c801d2f00064080ab0b0014e880320808735003664805408166e10020d480840800185043f1c8028080991f006234800e0800c89001da8802408022850e2b80801c0801e6d00ff18801808019db1060c88006a9fbcc001a,
  0x8009eb00a264802a08000c508002b3040061000a093aaa700003c800e098a52f000010803c095068004601f7c400420801b910130388014080273700d8408036080143b0be8948042084d617000050801c08014e7010458804a085fba500002c8016080033b35674880140803a130006d0800a08337c001e0800277008b20800e242dc400181c74140048057f4c007608003b909589880928b56440016080006d0245b880cc080003d03f8d082c4080179f002a788188080dd170003c882d608005d10fea4c805a0801633001798802a05537c0010080c5a70001ec80203b0b64002a7135700034024648001e39738c009017b7c400a2080020b03fb88800e0802b4f006e9c803c083f2b70002a48040082a12b000084802a080005908000670297c1001eaa54c40002080033b192b80807e08011ab00502c802e082a3310007c880180695e8007e1ec7440288033e4c05700214d400320800c8315e2188054,
  0x801dc508ab60802a1f913c002a08007d3080085d0028a90004080c59f000b10801808001b1026a008038024a7000040655f80006235674000e080017f9b35a08052344544006c0803e5700c75c804e6200e801580800b1500a5688618087538002208011c503a80c802c08010bb51968c803a06a068003e0811989001c3c804c2b908c001a080037300b0f0800608002ef0b9dd4800408001b700daf480ec01defc000a080036d078ff0803008002098cdf308020080085f0037f0801e08009adb43cdc802a08047390410e08030634480000a10a7fc004808005f3005214801e0801543005d6080600803be100102080b491dbf80066116a8400720800a57015cd88062086d45100012480580800c0b04b0b4803c175c140018080023308003010126cd0096083fff5000180809e1cec0401540804807001ddc803e561020000a025944001a080028700b01880f0023ac800be037bcc0404,
  0x8005ab08bf2080cecc211c0136080023b2a442882124d051c022608001eb5d0a9880200b30a8007818752800e80b0ef80218db9cc8000408666c7000150802ccce43800280802c590098e8802c080013d0107f0800c6acb28002208012cd087ffc801a08027a70009e0801c08002cf080041b019bd9004454bd20003a031a0400921aedd800ae1a260400fc087645f000104805808009f50066cc80060da268000608010a302f364802a08030ef0088f8806008051f7000a98805401da300116082f1550003d4802a08004190098b0803408003e500b26880740317e001b608102290021ec841408002f90c004c802e3d80f0000e08353c00283b091c0014039d24007e6480e0000a026e2c000c0232bc00bc080269f007a54802808d20400360800c83002640802407594800020803ebd000b54808e0800565053cb880960806ca1001ca48026,
  0x8022ed008ef88048188e08003202465c0354085f43700005c81c80920d9100001480708f076c007824d47c000208001f7033418809a041f940084080083307c254804e0806a3d0024c0800c08001a50133f8808603984400220800b89008d48806008100610003d88074ac34b0001805638000720802fa5000584802808000ad02e85480060351c0001808007094a91f0802a08001f7051b1c80140800b4700d82c8054ac5e44012011761c035e0800d550fdd1080e008015830057b0818003c7f000a808006bb3c5d20804e393b44000623bf780010080006b0800175399d39000e1f783c006408836b90000848042081520b000a5080860800233b7890c80220800f0b2d28208036080663b011a54800604ae680074084570d000200800a07f46400240801b7f00b07c800e0818ad90001a88024080009d444440803a0aca4c000c080008b02f5bc804e0681d800600617b8003c,
  0x53e8c000208000712a8780c082080d2e3005e74804e08002b30052e0801e08002bd07983c809c07e0fc002608708bf000020803a080079f003804801e0801ecb00fff0801e082400100012c802c0842f190001948010080016105dbc4800e0804b3b0112a080243a3ce8005e080aa6b0001d4809c080010102b3a480140807207018fec80340801b3b0e7ccc800c1e447c000604317000181000007080006da11181003c0800373012fa8829c0852b13000070822c281d7800ae08027370027cc801a08004cd3aca388010473e680056080134f01ff0480160fa0b0001208001990d2924800c08054190002f4800608047cb043ab880360218ac002608008db0115d0803c080016f08108880281710d80048080819b001878802608015370fad8480300806ffd00244c80c0081636100067c8018084b33b00004480225fab28001401b830005e081c41d0009fc805c08004816abc64809c0b692c002805c97c001208026b3055bf0800c,
  0x118808002808003b3014388802c0800301057fb08010305b50000e0578d40006032018007eb76c7c01060811821001b608408080551b01875081500801c09000ff080c610e24c002c081ed67000394804c100001f71a4a480aa0800e7d00292080600801d210016a0803008008e1dbc100807838fb700016110214000e08004c7187dc8802a170ad400760802755010d28802a100d4c00320fc350005411f0d8000a0804a89000e04801adc2b2000360a1804006a077a6000b60bb9dc004c5bb2ac00060691b0001885e2a000680800f0d4af71080168d9c3c002c08075a70046cc805e09e6d0007e23d72c0032080155f000d108078494f0000466442ec01ee0824a800f6080069d8b640c83c023455c000a0809efb0001c880480803d1900061880080806217003d88804808000c7c6cd4880760806157005574803c,
  0x4c4968003c08002a508002b300c5c10082229a04004e1793a000300809deb009cc080485999d0001408001d311771880300800b7b067c588034080018d714e408072080042700be5c8026080265301d63080520680340206210260000a0820b91000fcc80140800511002df480168fa888001208028bb00687c8002080156b0704508006021034001c08024df00aa048038080c6590042c4804204afd8000c01d20000124860d4001e1280e0005e0718d4008c0800139171f44811e08001670591f0855a0810bb30001cc801e08024670447a080400bcd600080080005308001390329e100160235a4001808051e300b1548018099ac2d00000c80420825e410001b080cc01af58001a1a977c002814b5b4005c0802b1300206c8048080689f001dfc802a08099910042f880f0647408007eaf724c003a1a73a8001a1f7aa4000408023d50041c4800c0c132c000e,
  0x55f080038080020901ac98801208059ed0056b480044b339c000c01a49c001a1e5000001e080052f006d24804615001800540806781005490801405cb78001030000054f81f8c0321a2f84006c0800bf50a91ec80cc0800089080010d0a5ddd06a2068dd0005a080f709002774800c06b794006420e1dc000601b9300048080121f120c008030d19760001a0e260c0010c96abc002a080c0b500031880080400d8005e07a61c00a8093c54001e080008b080016f02fa61002009776000460806bbd0063cc801208000df01d67080322fe54400585652840084081c8350001ec80260800ab5ba740880dc0804997032910802a605c04001e08077f9000300806e083868d0000ac805208000ef1cd5808006078a8c0018080031d292614801a081222700023080720800d810013b48166621120014a08a718300002480060814513002040827c288b280008,
  0x80038f075fcc803c0800ceb011d54800608f808001e0800043080044308e7ad0056024f40004008197770024c08054081824d001998806e08030bf00493c8612087cbc70000688012773e7c000a08002a1053520801e080015d862734804812aefc000c46c614009206c86800040807271000b70801e29add4002408004490ff7bc810208042e3037a588048082c03900034880bc4931c000244204d8000a580224000e0800e5d5346c880045910c0002624755c009008011390070fc802e0800b570146b880508505e80018084b4190000b88012080a93900086c807e3597c800040833f41000180803008033eb0005a0801208020650e9d9c80980833fb50001048004080064d00372c808a0800d3d009c30809c02f0e806320806b4100221c8054b126e4005a6343e8001008005bf002fe8805a031cbc00122b47c00084080003d08000e304dec9006202767c00640800347429b3480a2,
  0x804a7d0003808076022e0c00121d75100002087fd750000dc807208008e9015ea88012080a24300d8bc808e080013d0367088032094e07500001c801c0800841005304806e0801d710d4650805a08044230021bc8048080def500099480222af9d8005a08283e5000084803235759000404e86700012080526d01ae8c8026080ada10007c0802a08004cf2759d480160c09c000b404e52800d8484938003e08000fb08001a30172dd016008032f303cc0c811046b7540240142db400fc0802501007d8481c82266fc005408050e3000d3c80b202929800540802185008af080080800c77008680804c080c34f0015788006083b7d700018c801e0e92e0001e1bba6c003608d7ee5000018800c080006b02bf20800e0803571005c3c806a08028c1003750802608027c108dbfc817408bc54b00008c801c24c984000e0bb048000a080005304e18c805c02eebc009a08008050031c880180800aed0014588006,
  0x82cdd300039c8020080215b01acfc802808005fb0139d48054080685d00359480180abc9c008408002ab117f2480180555540030ca0164000c3504cc005408013f3030b3480929279c800042c35b0005a08006d90718ec8032080277f01b388811a02272c0214080da05000ffc802611a710003a080007f0800095167e45000c115b84003eccf9580010070128002a049584003e945c3800460804609005fac806e0812a73001cf080640ecef800b40c744000482f03d0005a08003130185f4804e080002b08000950523e10024080470501aef8804238565c00900803c1f00a02c80c80249d40070080044500d764801412fc8c0016080416b0229b08012031524000c0800fd1015f3c80200800455040b948010081918d000384805a094b60000242d184007002e434000e1703200048180000b22c090807c055e78043808000ad1a76788134,
  0x801b83002c748030080009d01be44801002139c008c0806367002f5482202171dc001401a90c000a0800a3107ff20805c08003d101349880041ad360001208004d538f6dc803808023030116cc800a08072950165188020080009d0195c8806c080002511132080408c7ea0005c2b0b58006042d7180078080335f01524880540800e8f135df0808a52327c029a0800101037658824043a1f800a60800049113b2c8026298870002e0eff7c001e023b08000608006a3002db480968bb5a0001e080f34100567c800c08006551f95fc801a11fd88007808997c7000068804c0800a216a9650805a08783b300006c80a808036af001524815c08011a1000e4c800c08011a70918b48002080657d019d6880281258c80014080a58b0005c08030099ee0008408004930148a8c04002056800aa080003d08002650f7515007e04e7d8013e0f927401c8080019900cebc822201ea48005e,
  0x44905000404903b0005a0805ca70019d4802043d8fc001cdba2b40060075bf401d601fbc8019e0b953cf00000480cc080087112b374800a560af00102080055d0059c4802a30a03800120800dff002454801408058f901d34480360801d5d000da080220800d8b0059ac802a3025c800a208108b3002394809e080eae500011880480800b03003ba880a80762c8001608001f700e64c804e01fc20003e36ab7400be0802a2f0254e88026142d3c005803c624000c080023b080028d00cabd0018080dfa300375c801a082438f000190803a02c19c00660823bb70008708018080028310f3808054080029504d778801e01b8ac003867ee7400640215040114343adc00fc0ff1d403f202dfe0003008001af058c0080180574d00046081807d0000cc8074c44e4c0046081c70b0019508018080048b0332a080180800ed1004b30802004d710001e,
  0x461c28005608034bb004e8c8016080004708000f19603c10062080110b00a934808e03dfe000e01668a002ac0841a1300003880d8039158002423857000e45b9af8007044c208000c0801843000b108024030fa800240b3e8000260800607050eac800a0863239000060802a08037490134dc80180720e40084080089f2e25ac805c29c644005a0d53980076080142121708c80b650015002aa0800233092db480ae208da0020a0df58400260802f51000940800a162d5c004208837fd000048800e10fef4000408003cb038d6c807408023950082f48018080042525e9f4810e08001f306d8508078081c8370000e0807e080157f06ebc48006783b480082080010d0262bc804e0802cff003e88807a082b1f50002148006d3cd68005461f8d0000a67422c014008000c1688f3c81bc080014b05fa3480c412840c005a07bf180072039d44001a,
  0xd96f1c001e08070c3001d908072157e8c003c3172640016080563f0073c880120800175055374810832162404ee0800d3f0c0c58807e0c8384000a1802b80008080014b010dc880605dc518001006dd58000c165de000020813ef100140c80420800e3b00e768807808005ab002dc880120921e8f00001c801e080008902601880040801a2320c9408026080b21f00017c8034080568f0002c4807ed35990001e08004a91292dc80180981e40030146004000e4af6180162d8670400522800005d55dc0806e08056e700321480700806a93000e04802a08008a506b430807e13a40c01c20817cdd0002d08302080224b002bfc803a10000251e5bc8801408004ff0046908024035cf8009408009c705dae080260803805037474803c076b4c005808397e5000204800e0274900016080222b000a5c804e5005f8003208fb9f300001c808408130af0036a480a808006cd09557c80fa,
  0x47b2f4001c082a13700033c800c080099b0be20c83082bea9400c0bc469403a8082c57300067480180aedac002e6f9f18003c08000970800119036301002a0803983015c0c800e0800a8b61f010807c04c878001808030c7022f68802007d7c8003a08045e300177c8006080062fc9d63880ae81c2040020080179f06553c800434d3c400020800dc703610080280800761006090803c08000e30a3db880620897feb00001c8114044bf400a0080038b14e6d4820607c000001c7a28a80036081c28f00024c80420ea768006811fbb801b6a13c1401900ec06401b8088a221000034802408008a57573f4802a368ad0003a082998f00093c800c0800617005a3c800e0824d630004288030080928700ea5880160824b810000fc80740836fc1000064807604924801bc0805ae50002708012b7951c002a080bacb0094c880120800581043fbc80020da4b0004e083c5c0054,
  0x80020907878081f47a8bb802500802ccb005a18814a24d6a40002031be0008a1047f400100800fa700cdec80960802987000600801408004454bf4a8802a1bb41c0018095ee9100001c8042019e1000227c8624001a08002ab9d9fb88070180000b3507d8c00602070c009831cd74000c034f0c000c08006f7006104801010000fb02baac817c08011d70184ac81c608009430048488006080080f02a774804806d20c003004d63400260c93e0009a02757c003203d5880064a87a4001a408c70690000188038080871f000e48821660596c001c044b74003208006650035c080361908ec001e085c51900024880100ae1c80062d9874c00a608117ef0003788024a37be000181f31d0006c0800b230049f880480808261002178801876246800020bb6ac002a0811389002200803a080636d01c9bc8012080021d0070c8801a,
  0x2f9f24001008032e900b94c80720800d85001c3880440f8200004008004bd0cb580818c01f8d8001208104f90000fc813a08006a308ae90822e081cde900017c805a01e6400018080183b06fd90800608001eb0187cc801e084e6af0001188046040164008c08010a30061e480183cb084001e2ba8d8003a08005f308619c807e0800347100b78803c134490000e080040701b89c803a080ce51007bc0804a08069970009ac8010046884003008014450135fc802a080332f004218807201eccc00b008002ef13225c826e08007eb03c4c8811008013670014f88028080150b021f1881bc08005bfac14f0811c0873d410000b880641b1050000608020a1001a34808408034010008ac802c8e973c004c21e5bc000e0ce830004e0801d3500fea480d00219e4009e067eb80004080652f002d90800c080028d00c2b8804a34189c000c30799c0030040b5c00220801525003b5880e4,
  0x279f400060800805002380806c2dcf6800480ef408003a91842c00a208011e70040e081623f5574017c091e85500002c811e3c5928009c2670f0004e05d684003e032fc800669d730c004e08411b5000050803c080025100a988824c080015112f22080840b08d8004008006112aa9f880141d473000189efec00004080210d004008801a1b8984000a237150007208000e5017c0480627fc538007209292c00d00458c4004e0800301143778803008005cb538de8806e9e6c5c008808006a303597c80ce0816211000140832a08009a300292c803a0802dc50849d8800c08035c30005a0802a444f84007a080ea850017d8804c24540001080443d00086080229d019bbc80783a691c0054081cafb00013c815408574850002dc800212dbe000464778ac00060800de502afa880080eb9e800242167700012,
  0x802cdb001238800608016b500139c8046080036d03354080d408000ef080022302763900580800577008fe8801408036bb000dc0806611041403640808eab000834826608000671f4120803006490000960800727052a3c803008003fb0125fc8016037e7800444d51c000e8530c70001208005b3004e8480300808f2d003e4c802a28f1b80002a3e2bc0030082512900097480ae0801b370014a880600801c4b00a528803a08092e7001cbc803c083952f00023480cc0226440030080149f00288c80145d235c000408000bf070794802c827174007c15a05c00481898ac027c0800bcf13b564810e08000bf250ad0800204217c001207e7e8000c0805cdd009230801e08075d1000ee4806c080245f000e9c80b4080013700e2f480ca20e8c001d408002dd00f70880fc033a2000081a85b00046047ff400320800049080064d05b9a1003608341c900007c8036120038000a1b70a40014,
  0x47c5c400e808003d743a25c80685a42dc00961e35b00004b89de801ce080166d005c7c81820801a5101ee3880ca08012af001974802a08004cd0e4d20802c080013308005d100ec99002e08020c30007a48164056b1c0048111f7400d004095c00b64c46980028b3e308006208019a300445c806c0c067ef000004802408030fb00c004804e0816513000238800608017bf0720ac80060818e9b00016080a05bef600050080dde9000940804c080074f06ac9880020836f6d0001ac80880e5854003606a458009c080569b014a90807e021774004e080397901ed3882a019261801d41ffe90015c080188f011058800c08045ad000360801208000e9362a5480b608001370692b0800ca351e8003a0800b993b6094804e0800a130027d8801e080031311df3c8014080078d05ab2c80340e93c4008a2af46800b608010c10043fc8024081070f00022c806608d9c1300002880120f58dc0006,
  0x2f100004e04a8a401aa8b5e10020a08041350016bc808abdcca80014085b13900004080820899de7000054807ea88dc0035c0800fe902013880300805ddd00cfe8802a0462a4001c08032d1000a448002080011b080020b033f09002208002ef00c78c801a03eb60000622f844001c08006df0023f4809207fbb8004e081cf5b00025c80340800617b45ae4801a0800dc974db008040019f8000560385cc007618dea80018092c9d7000018806e04ca6c004c3a8f3c00780804f85026bd48162080e6e9000cf0805c1e789800061691e4001801ce8c00542dedec002201bc9000e6084bf610003c4806628db7800821c79dc001a08032a700b4a0803008000c7012380807026eda00032060a7c00dc080094901019480b631f4c8002808001850141488008082b50d0000c8805a0803cb501b63480300802a55029f6c80340800125066d8c8020,
  0x2b0eb40018077fac00720245d0003e080446500212c82e877371c00044de8e4003ccf269400060e8398002a094100500003c80680ec2c40126991e28000408001df00be80809c5bad48000c080fd9f000870801e10836c000c081a1f100147c80026270680064bf2fb000442528680048026888009408032cf00f810804808000c10c084080a428cbf8014427e8100096080563f009f1484202b298c0036086d2f1000038801c0800713d65ba0803602ad5c0006080004904f03880180804c2100463880600802add00ebc8803c080374f007080809815643000120ab874000c9bc9e4000c3f3dcc0046d75e30002608221450006dc812a3ce1f000a802e980003607fc140038065b4c00160800115012048808408008230c0390806008000950d3e90807408004ff017108805a08cc14000a,
  0x7ad3e4001a04da400036080042d0240d480420756d000409b4270001e02ff34005008036e3053b6c8094180001f296094809e1bcb30002a0878715000064805e080ec5d00180080180801271396c90801a11b384001e07ade000600645a0001c06c918003c080094903339080b408000bf151de880367d08ec002ab8cdb8009e0800eb703058c8024080da59000c7c8150021d0c01800800c8304b0ac82ee0807a65000638807e20c14400107776e4000e222af000b808002bd00d320802408004d50052c8800e0800107048854805e4b0300000c02aa38004e205cbc001e08cd90007a082821300007c801008165650007bc802a1d3298001241805c000c08013190208bc8060081394f000d8c80200804d050085ac802a02832800529cdb9c001e0d0f0800ea1143cc00741903e4019e163040002e,
  0xce1bc003c0cb78c001c0870441000054801802fc94001449af2c022608042070009a880440da0200016080025702c8ec807881e7e4000c080065500c8ac800e08096a70027508016080142f00416480f2080071f11740083caba978c00060e26200048080143b06e550802a081b64f0000fc8074080e68100362c80640809007004c14806607ad00002a08000c13ac674801408002ab006424806c15232c0012080d12d004af8800c08002410800265006b31001808083ed002740804c08001850304f880080817825000e98808809d6680096080d1e300032480f00805491023acc80da0800337045c5880760a161c000e080085914e6c08028080198105dbd08024087d3d1000078800e08010c928469c801c5590bc00a24e38700080080e567000110803c2983d80012080c4c9002a1c805a0801f510026c080700825e9b000060807a0811bd50002fc8060ad18bc02d40806467002ff4827c5d89dc000c,
  0x22544009408008cb0118d4806208000bf13ba0080dc7fa9b8014a0825efb0003848342081f7d7001410801a0801297003994801808016d903b87c8072036278000408002ab00c420807a08032c9064afc80300800f07003bcc8066041a40000608000610800557055a1500125678b000060801ddb03fc44802422f8940018100eac016c08025cf03b994800c080433700120c802c2a671c00720743e00054da648800340fcbd000743af688001e08039dd06d844801c0808fc90001ec80ae0800f4300c94880f608006d3731cf482462c3ee00020080398b0070a080160802cef00081c80800b9d94002a08007ed0164208018084db030003b0802204ae4400ec5e0f04000c08021dd00402480300800f4d523b1c800c078884003608008cb0940d8808a8301dc001e03e5b800b2080132d00477c812c46bcfc00fe0800f1724ffb080ea025afc007e080006b16cfc08042,
  0x39128009c14c720018a08004a93001d4800c08001c9bac174800c0c66e4001e041ca000140801835002e48802e02208c04becbf1200028aa3970016a080083fd567dc80781ab6240012720328000c080091d03a5d080400800a6100b490800c208cf8000808000a30207e88070080114500b748803c08006b916977080ea0390b4002438f25c006e0199d80064080b9630098d0803611fa240014020bdc007e36ad8002dc0801c2d0afc78813e041c44004e1adb30000c0ba0b8005452b9500046080076d155afc804208002870be320801e0800dd5014334803610aaa800801d4cb8000a81f174009c080051b002ff4807201e798015043e228015602441400200b2e6400120a9df80004050430000601ebf4000e08039eb0010a88010080004f08000b50306d9000c080023b19a4908002,
  0x71afe8001e080025100c0448022080118102dd3880420e4f84001208005c90075c0816ac3233c03d208101bd0017d8801e3ef3bc000411409c001208005cb05a5a0803247311400d208162070000c880160807063000cfc800208008ef03acd8800406606000020800265461b1c800a22db98000c08000b344e6b0806208100f10002bc807001c3d4029c348adc000408072b3000c24804203c3480008045728002408001910251f080400a96b0002a02027400125a0768005a717fe4000e01c8e8000a0800101031f44806208021130009b0801e7ad3ac0036080124717b65880460801619005a84849a0840f3f00003880520a13fa700000c813a2da7f000060805b670268348024082071700051480303c30ec000a475098000c0946b0005a08236ed00099c800808004fd018d6480241d0dec004c080016108002c500b07d00368adaa000a4,
  0x46f3a402780807d6301879c80248a9e2c01082ee5a400d80800c6d0c531480760801625038aa8803c08000d32930a0807a0802fc30a0ab481fe0800c31196db0808a086566f0001dc802e08010850b79008036040b84004808ae9d700003c8002080dbcb000800801c0801b0500afc880662802cc00f60e3bb000060800a1f0435fc802408030c7008994819448400c02080801393002424801408010f100421c804c090a69300003c80d208030b901bc60800801de90002e0968c4008002732c00d0050b2c0192080017b0297308050080558500cfb0800608a0a3500005c801004e7bc00140800ce30264ac802e07c56000ae3032dc000e08aad80004080055d0274e080b0083db9d0001c0803c08014cb36d748802ad43884007008016f9192e94801e0fae7801040800115080059902801100701fd2b000c20854133000254823e080298f0126f080026885d4001203c7780030,
  0x800cb3039afc803c1aa7e400ee081068d00223880720610a40062024cb0008e054ec4015c0412d40038080cee7001ad480a208018c102ec48800408031a90802e0804e044c94006e08009a902828880664dc69c00060c7d30002207d3f400680803d0d005e0480dc03cf0c01e60832f1b000768801a22b62c02804ed4dc003208009ef0303e08018080307900173080060dbd6c00a208001df08001eb0651e1003a2ac024006c0800557335544800608017a50034688014080010d032fe08006080037100503c8018d42ab4007c08030fb003f24805408007610d90ec804208023ef000c008006082bd6b0007a4801a08016190026c080660802627013c6c8052080156503ad70810208003c700c9e4801a0a6953d00000880340801c450cee5081260800463029c7c80b008008f558f6c48054080b951001eac801c08120a900440480504b1d2c002e0800f673f87a8800cb6e3b00026080010d02fe9c8004,
  0x2171e802162215d4020a169158000c0e21700002083fa3f000434804e080582b000350800c1fb638006a44f55c0026080006103ae2880540823ced000070806c1f628800dc0801c55045f608086409814002202e0b000244eacf800e408000df08001250171010050021be000060807b2b005714801808a664009408002dd10aacc802c0800871023f9c805408047510010b4800657a2d0001c08025b1041478801e0804bf100b3dc80141d701c002e08050ed0121088066080018500fd5c820a0571680074080040f00413083d60800ce50030fc808a080625f0042f080200801567035390807c1e6d98005005217800302e3d68000c51a760003a08012b3000cb480020803d33002ee880060f4574002a08001a31fcd48804c0808ab50021f0800c0827f11000078801e080048100ff3c8014080aa150001cc80ae01db4800b802a3d800aa2d82fc0054,
  0x80187d001c0c81120809f3700082881b2080019100fe3c83700506dc00c208328270001d08114033c5801ce080aced00017c80400806b590013a4804e93b91000200800b150018708010080006d080018d3e8d71003210db64000a427458002a0c552c00623d70c0001c1d33e8005678202c0028080020b0800515012bf50026047740006c2668a8001805f6d8002e0a2d14000c08004c11c45748092080016105d0e0804624312c0078080047f74c7cc840a080ad6500089080660800c61032f6c811208574cf00006080b608bd96d000014803a08009431b57c0800c1df8f800866e505400180800371060cdc80660800dbd0307a0802a0806ef9001c64800c083442f000094802808021dd008c1c806c58c5840006080035bb638808042080136d01edec8014081fe1d0016ac80469fa368001410ffa00076080094900e5a480ec305af40028a4ee9c00060800c250a1a00821c,
  0xda3f90001c080014b18b7d880320808621010ab4802445b59c00100801ad720e89c80c01c60140006080201103d44080380800469116090804e0d3564001208017c9000af0805808002950800443009c61005c0e5088001c08067df003ab0815019b750009c080001708002f51c43290066080214100645c86542a1a94002610fa6800040800a97001b90800e06fadc000c0805071016e7c801e08001c901dce08022024d14002633b330000c0800e090230a88012144e14003008012fd104564801830a2040082080924100c600804a03481c0066912760002a0c5a04007e0ab2b0005a02d19c000402cc4c0014085795b0000bc804c41e31400202e5e3c00165729580050075a8800060f1ef4001016a25c00361ef7b00090082d5630009f08012080222b0040ec8012080032b0148f8802004e688010c081c7ef0001b0807a,
  0x4946d40040b50a94005a027ae000561db21c00280804b0b036eac817008002957b611c80fc0805e8b00742c8058dbc4ec000e0821905000f4080240800d2d00344880340803dc9050730801207a2a40090b512d4000808014d51f7c1481ec01ef9400c00801c2d001eec80c609015802fabbf3f4013608000c702ce388090031b480066192abc002608a6a23000040801608002a502961c80024e6070000c0aea4d9000008803a080dfd5000bdc8008080463d0457cc8076038b3800324e73c400701762a4003008024b500bae4802034a65c00160b2d2800560800c2f24794c804c7f64340006a716d8021c3f6ab0041a0801085001914820655e4d0002276761c0006080068559b3e0803212ade4000c08157030018c4800c08003f10a3a8c802a38145800220c49a400a402c0a40024cb899c002a,
  0x808d3700ba80801608004cd01d0c4800c148f14000804c3c4001c08c0b77000084808c0800bcb00d90c85403260ec00d216fca801c8080b501001268800ab6210400020809b63005c308064434838005c08003df00e2308058c3db600018101d30004a08073c90117bc802a0bc9080034080003b0800469080761002608091d900058c800a08001d3011d0080183ba090002c08006070ac958800a08044bd0006e48020080235300431c80525fe080001e025fec0006080025f47bae8801e0800a6700ec1c800608002cf1697d080060802ac50b08ec80c8039a9400340283bc005a080059f04aa188024082e795000570801808006650ff840821c97ada8002a08007cd625ca4801808002bd080042d00761500180800623005fc4804e080009702c178804808013d5190e1880420440dc002a0880c510000f080201fbe30001e044314001608067370191e88060080109100f25880a24b2d540008,
  0x3037440006143370006608034ff000b7c80b40800665108bdc826608002bd01bf5080ae3d6b74016e63e558010c1403a0032608002d7018f8c8018035f24000a0808ff9008d30806003fd50000c080049d36b4d8800c0800b99002ca0801e261ce4001e0800cb30607c880261d782400040888f970000cc80420800bb70013b0800203c724007e08001cd03b930803608012970eb5748028801d5c013208013af002070802a080075100909c808608007559e50f08118080224b01512081f4080065366c15880d87f9dd802380b4048000222decc0028080c4eb0001a48002026d80002a080d2110049c4801c08000c508000e50e9bbd011a08006a100dec080f8088a5170000708198081ed6d0000a08004080046300493880361be8d4001eb432d0005408002830a8a088006581b2c0072080258d00b86880560b3414000401f0ec001a0801307000fb0800621f9340072,
  0x16b39c01200869a9f0000fc815c3568bc0186080b587005730802c28ca48000408008dd0099f0802c080125f246b0880600800d4f00cb08800c08026dd0008c08030233920009608029a707dc148036081e16700018880060297dc00520812785000168812e12a3ac00280881e7d00002480b0080049301c114807e08000830d53b0808808000a3037c8080301222e00050083e2c3000080800c08009070084588034039f0000b0080b6ef0003a084780800e2f144c308096081b635001fbc8026080388f002d28800a08011051020848018080047f04f3d480080803a87000404802e0e3fb8001408373db0004a0802a044354001c0bbfa400cc1081a400140e7d0c01f60804c4b0040f880620d94ec000c4111f400240c907c0018080bc410014548036080020932dd888010083cef9000378801a0ebdfc002808000d308b86c8002080f595001340802e08000c1014124800c08024cd05ec2c8048,
  0x802ba500b120802e109c2c0038080008308002a102d8fd0046080060d07a058802609d2bc001e080004f08000c716ba4100525ba3c40002083f75d000058802e125c34008c0a6eac020408800e700001c815008000490800259325ec5038408006dfd0474c816808000710310c4800c080020b08005810126150016080028d09f1208006080227f00102c801201bbd000480800a85014be08018080078b0597f080060802f8100279c801808026350665dc801808009070035c4801a0e5b10002408019cf0765e880a00800097513b2880a808007e100ffa880243aa6d0000e0a4e24004608034bb001038800608bf321000024803c0883bc000608069d300d27880121fbb4c00480ab5f40110019ae400a2080232900baa0804c04af88001808024f70bec38803612faec003c0801a21011484807e0801d39000cd8801e082c3fb0005ac808a267a380026220934001c02c94c01080733ec007a08001af3363208046,
  0x8004a325467c8446bb0de0001008000c108000e34bb70100386ef4b0001c0af188005a0801b4f05c5d4800c0800af39ce51480440c28c1b000004800c08004eb01d27c80460800209080044500762100f8063df000cc2c9a68000a080095f1268dc803808022ed000914809a080685d0002a08012418c8c000c08001f70e319c800808030cb004e5c804869a6b4004c70f6bc00721ab338001408000491142e080122c0d94008a04c708001e080ae6b0001b480e80814a13000e4c80aa0ad13802ec0879d7b00003082f030d13000180207e0002e11e644000e981e18001c994fb000261906040054923924002208188270000d8802c6ee2a0006408012cd0fad28817aaa8c8c006605e00800c6464a24000208001af0220e8800c0267b0001e08563c00121da4100006021b5c0016080e8190045d880682afa180054,
  0xa2358032e03081c0042121c3800087f862800100801e130b323880060ac17c000e176e000096272d9400060262a8000a0809d3d00cd5c80440303340042073388006a0802beb002214801801aa3c000c0800139019e9c8084123f6c001a0801e17002510802870a100001a08925850000d4800408375310000cc80980362cc005a0801d1b0a096081300875cd70001808198025d70000697a6dc00e60800c5f3ddaf880520800a1f398b2c8030640fec0318080189b0caecc80de080003d08d468811a080015d2e34948074080a387003ebc804808001e700a82c8012176b280018080033d9cf638802448c4c00030b237e000280800125019950800e9e77fc001e08016ed0084e8801c0800eb1231900804a1d39bc00e45d5974010e0ae2119000008800c2e5850000a0431940054113bd401260807b1700091880de,
  0x800df323582080041c6b48006003adb8006e087c94003c080016f08001b109cff50058080007f0b88fc802408000950800463029c65001e0803761047070810e080305b00794480120800407271b3080322e000c0016020dc0003203671c00900801f9d007afc807e0af9c000101af9a00062080006d0f2f0c800c08b18e90000148034081876f00249c8062080031d00d5e8800ad181340002080035b091c00804c083844f0002b8803c080032b0091b0803e08000ef37120c80760802267010398808c0841d850004908150080134500391082a408005ad11aeb880b4100000744aa2082420800f430053a480fc080622101dfec800cc024ec001608003350a1160805a842ba4001a080103900de088084083f2930000d0801208016690056a48012080bb61003c988054701f80002e08112690004a4801811573400600800281005fac802a08009f7011ee0800cb501b8009c0800223007dd0807808001f777a8a080c0c808200374,
  0x81e4e50011488034080044300d980807a074164004c081ccd9000174800214ab900036080259f001b14800408006f1057b04802a0800d2b00331880480800d690147d8802a28b9fc0026080010f0108e8808aa42cac002808000670800577069d5d0126080120d08d2b88218080158f05fe88807602262c019e0800af302091081c29fa92c007e0800425074250802a0805cbf009c5480080801ddb0009a4800a08d7945000018802401ba5000540803541000f1880140b40e00054238478001c0800fe902ee008098080232f033650800c0800acf002c18801e028cf40030a1c3d40198065a2c001e080eac7000230801c0667f800060800c770c14648096466140004e0809d5b00018c8006082dd910002b8804a08476590000ac8024b66c2c01566addd00442080028302565c800c05379c00260804f91012ae8801e08000434dcdbc808a0821233000db880220ab33c003e08491810000e8809c,
  0x85bb28004a0868f40006ae2e78004008004a9003ac8800808210df00050880e4039ad002320800347040674801208396bf0000788008035c08001008017b90010c88038080618700cc38800c0c6d70004e2469f400280800097032eec80aa0835ab5000050801c032ec8000601da6c0038ad1c2c05080800b7b04992c802405bd6400060801af3002d78801402747000180803bb7005a4080cc0800d8b0160d8800a0bc93400ce03b0f800280cd458002c02177000245758d80028473fe8010408047bf03e2f080225ba22c00f60800061cf000080060800acf003c3c803e3b2ef80034080c919003870801e0807ce5001e24811482d304001408043e701921c805208000e902fd6081be08012530c1ab4823a081fd3b0000b0819e080008919579c809636e0c8007e0800ce31fe1ac80341ab0440062080f65b0003e0800a08132050001448032,
  0x80020908002a500ba1900620806899000b2480fa08004490177608092080de6d0002fc80be08233d5000540800e08003350218b4804c086870d0001ec804208008db0042188008c3ff98004808059ff001658805805965801460801583329c1480300901ee100002c8060080052f0053bc80221713d800780249d800029ae79c000408002330b6f4c801a293a08005802b7e8042e03fd9c000615f580005e04449c006608079390005b8802408000530800083041af10002080ddbf0025ac80de020dd0001c0805a1300f28880849137d0002c0802e7f001c58801604cb6c000e0801181002830806408009e3379ea8801e6bfafc002c6b426c007208005d500269080342aab7800784e65e800aa04588c001207f4000012080022308002e700bf5500220806251000d3880320800a9f177aac80940801a3f05925c816408132f100173c83b28e99e00006080105105c5bc80208623ac0076,
  0xc72fc00126ca998006c08000590d0d4080c26ee0ac00a608001f3080023b0753f100c20805a7f0060448018d4f66c000c08005b3047504801608103bb000ee880480d53d8000e08000f101eafc8022080085f034338806e05f95400640cbed4008a080283d000870808a0800a1f0545f4804a068cf802680800c41157008807a03799c00045d36cc001a029608005208323270001d4803808018d7001db482be0800c110034a881bc019de00010080024103930080aa037424000a08001910551b8804a0f5534001008055b7000294802a1086900006080c19700104480063493f8001a3c071c0036020638007206f63400340802da901002c805408004091766c4807e080425b00afc88062a0fd8c001008818ab000054804a080eabb00083080ca03fbc40048080092fc1275c800c0a57fe100000c809012f89400e60808893000728800608060110002ec81d2,
  0x8196990005888032b0bd5c01600d5fe4022e30a4b800021773f4004c0800949023d0c80e60800aed001630800c9b61c8001208005a7110d14802288539002fc0807c1b0093e8813c7ae2000018080277f00543080480800151080026500c6c1002c083fb7b000038801e09b9d40004052dac005a08470b10001b0802cc59788001209be2400640800e7d01863c803c0800fad00bf7c800e084bce5000128801208fb38900001c81d20800b6f228450821e0629bc000c086219500002c801008000e9012edc801a08001370117e8801008ce38000e5ea4a4004c08000430438b480183987fc00860802275006e9880f046715800e2081470500063c809e30a058002a1986140078080122b48553481200801139397c64807850449c006408026ef0007d4803c037b24002a0809700078afc5c00042080013d01b9cc804a08d7a0d000038807c0804091005c1080ba,
  0x1b4e40052080052f006450805404b4080008b79bd8005a043834001c1507d40084085224007a0807e6100e390810e069944001827d21c001615be680036080d6af0066fc8062080786100729880c0141fc8013230a26401cc64ebdc00500b77b400580210b40066080136d3c5190812208001610b02ac81800801381002dbc80040800c6d002b74807823fb740048080003516a2ec804e080051b0237d880140800649006ec0805483e858002e0803d790214a4802a08046e5000d98803008078590004f8800c08000431e2df08032080010d0501f4801e09c3b000527103340024080069d8f436c801e08003ad4acf58805008005650941a880640800d550156c08090057960001a16afb400fa4339f80374380230000a4c578c0014084f0eb00010c801204a290000a0812fe900012c80500a445c00040e00ac004e,
  0x81ec5f0010388018028e78004e08010c903ea6c800c08028d902ee84801e215148000224704c00be08017bf0b6478802c0a3d6000060c4260f00000480b4a8f074004e3487900100082cecd000930803e086199100006480281fe384003008009c72f70cc81b2031180017e080003b221b14809e080edf1000158802408005ab77aa00806a08d24c00bc0800ac1006fc4803008b448b000014837c0800b1b020d548026080109328d2f0801e08005930139ac80127ee390003403a9080012297d5c004208008050c9de0802c080102b001f4880609f9118004c0802a5500087080780801025003c008054080aec5000918806008001cd0443b8804a92095c016c08001910126548036680dc00056080014b080017f00d21d000c01d70400040800623007464804e080586f0078a88048094e78028801e9a80002087e4df00004480c4080788300aadc80d4246d4c002e119d7800aa,
  0x8a8469000084802434973400d403662c039608012af2ad9108078c55a8000c619304c003c0805c890016b48016080008308000f11718d1006c0801d5d0039d8801e080028d1518cc8126080033d018450800c0800829008b6880120803b7b06332480060800a3973ef48802a0800427101bd4815808021e90a6dbc801e041f98003a080011b01497c80140814aad000614807008046d5000ffc80124b5538001a03458c00280801159003594807a2dc0d0003c01c59800be08011a700738c821c080115f003da4820a0801e9507d2b081a42afa3800600800095092b68806e5ca58400240800f43009e8c8018533bf40078080283d00441480460811eed0001988014080c3670002908048080001d080002b22e9810036020384006c064574004cb35f2c005c081fd3f001054802a080245f0028d880300806f7900066880160dd514001a08000b508003d103f3f901d206cc0c016454428c00fa0802519093eb88030,
  0x8a7580040080179509a96880720802b31004fa480d2080451100ef40802613aefc002a028660006003efe0001008067bd0215408068080e35f000290800a3d398c00980f925400cc08003c701cae4833a08086d70010e08162061f1400aa0473a800060800049050adc800a080009d08002ab1043e9006208010f3007c9480365e1b78009c080169707c400805e939b640042080011b080015d020341000e0804f8500b17480120804c4b00a780803008007eb1914e0801e2fdcc4006006004c005e3e4c180006080286700e63480aa0395d8003c07c430000406aed800180921aed000018809c0803929061aa0802a32f1cc002c08b5af300001c802e08007bb011c8880260801ab90b7cc48072080247d00117880dc08000a7080018510d55103f220fcbc00520872b80006080026b070a1c800e082b16900008080180801c4504bfd0804608002f501149c803c0f0594000c01bd140054,
  0x801e2f0fe3d0802c4cfdf8006a3794ac02880304a401c802d804012801facc008a8d1ac000cc1716f800464fff2c001e080150b023a60805a6ba4bc008c0e500c0070080e903000e34800806440c001208001cf1dfb0080120805e57000efc802215142800200801b3b001f88804c1f89c000620802abb0036bc804208014990012588006083611500079480760b2f8001a60be30c011a0808bfd000e00804c08005d51ce4c880840801a870d3fe080bc08005031cbd188024089ea00022080003d0800199046075000608025b1014e5080420814e67000564804e029430001a0800985033dfc80280e814c00080801f49114b848354081841500011c819e3b4488002e287b2c004208003df9882a88014046190005209ecac00480801b05017754801e08001cd3cfe40801e0800ad903f1bc80600800d01020274802a4c3ad00060080009708c9d08074,
  0x8001e700a0b4801c0800f4d5882c480aa0805fe7000268804c08269d10000c0826c0334e800ee08001af00fbc4802001d6a400180d220c020a080f99d000e38807c0c6db00068080025108003b902b4c1002a05e27c008e08083cb00057080140cf278003a08031b10156e4805a0826f3500078080084a6e7000601eee10009c27bac8000a06cf8400628f1fe000220800b510020348012082395900043880200559e8004201b844005e4938a8007e08028130b01cc8038080102b00327480042c691c0024191514003608560ed000090804a080065b1903b485c81a7b34015e08311cf000790803a0800a61027aec809608ecb0002c08012cd006b4880300802ea50121b88028080b813004ff8805c139d50000a0809e810007a4803c081a9a700009c80c80803bad000f348042080059f0032f0800408024d706a848804a08000c7599b04800a374a00003e0800101033dc4800a,
  0x43fd400780800209072b9480060673f8005601dd94001c74f6ac00f6084262f0002b881b633966c00020ab868003a19b6840002362f000046080257300192c800e086431300009880160f9d440020167044003c080c59b00378480c0080040f0076048036080555101c05880240207400252263e94007c09af27300000c81b8238754010008f9c40042080be0700321080e00806be1003b508036b2300c0076567d68000c080a673000180804e0ef31c001244eec000860d096400f608098050014388144050440008208001c9ca3f44802a882f18000608000250b47bc805404babc01040378dc0030022d14000c080035f2af6dc80b80825baf0007d4801801c4f4000608010af01bdf880420f8bd4005031d834005e0d0d2800b008072950003b880300aa6d1b00000880460800c830060e480bc,
  0x988ebc003c0804fd900034c801c343a4c001408003378f56cc8028043c2c001409c81400160802395000a208026022744000a081b6a300060080560800bdd1374ac801e431a58005402179000b441a32800a6812f34000e044e60001e080021d080067f00b745000608003710800a3d0041a900ba1ec12400e404f0f4031e2f4fe000180841a8900007080c6031f84000a08010bb0011708048080001721978080380801d230059b0805e6034440006339528001202b92c011c3b803400240f236c006a0801f0f0036f0809008007db2d897080de0801d0900bcac802a08000b308004190446a100f2080d181000184801c080042502c91c80080804bd901bd3c80220802bf9003270803603dd1c002a08016db00915080180801a51185f408044065ca8008208000610b0c1c833608031f70015d8804a0800d3f12c28c81ec0819963000c44801c080affd0031d48060080d265002a548018,
  0x80020b804250804008003fb2fd0908008069280003402bd88003e08026d5049b148004080033b00b19c807a05abe0000a0872c4100003c800808020c50160dc812c639b6c006a0800bb9004b3081c808000b30371408356080a9130034c4822e061b8801140b39300072080052f0068e4802805f90400440800397bcbaec801c028734000e08ab101000080801c0354a80026290494004c08002d71d622c801e08002f5006ee880140800b57035000801c0d2a080020310c48001008005ab003c78804e0b552400240800cfb00e01c803c08000a3019e0c800e0c0af00048080e2ff000be0803c0800e3500944881660800101081a4486b4080f4a30003cc803c0804bdf00a4dc807e080017f03264080081423d0003408005510092b880145370a000300900ce7000040801008008bf002a60803047f4c0004e0863e8100003c803e0233d8001e080064d02f17c802a0806dcf0036e8801e,
  0x801bd100f064803aaf8468004208003596324248170080025102f30c800a0303c000604bcf00002407c188015e05893c001c08006cd5a432c80d20face001821f932401060802203008f7080e003617000883c6cc000c802ff300022021fcc004e118ad000381a0de00066080020b0185ec805408003351427fc8006464920005808011810101108048080025f0cfc60803008025f90ad4c0801408008bf002b78811e086481f00009c804e5fa240007e08241cf000b1c801442d12c0036080016f0a4b10802a08f268700001c802825746c019a080230b000f988478080359b00c9a8800602e79400301a8f5c009e08001f71eeec08034080a86d008208802a080bb97007c2c800e0afe88f000008801e08092ad00e22480481efe9c001e01df600012083e1af0000748022081fd4b0003a8800c1279e0001208c9f4001e08000590724808038,
  0x80045515d33080ea2f99fc02ee08097cd0015a082100825bdf000340800a08079f30001ec803c080025900ba3c802037262c005408007db05554480220f0f18001202ee3c000e01a8a800880801aa702bf98805c08037f10005808024080501d000368801e08001cd00b084806a03700800064ef87c00b4081997b0010a48018080005308000e5c690cd0018083afc0006080075700da58802408011e7000f0081580802351019d30806a080296901a7848030080142f04110c80ea0807183008fb8815008fad8003e05d64c0004ca9c1402525b9380002a21ee2c009e085536f0000b080245611280012071d8c00340805fbd000d7480740821073000f148018080155f18695c812acc55500164430838005a08d08c00cc08011f502c50c804c081a95300060c804208e3800062080076d0051dc8024080c31700061c80400886477000054808c08000472c92fc80b408016550fc88480e4,
  0x8032e9002f10826a7daccc027203ae98003c080075734be0081141c7ea80042c5533c0046d74c1800022529a400ac0c60cc001e0800c2f0080d080180800a1f63810080360803d1b00be2c802408001c901cf2c80364b07e000aa039424001608000bf0142e08030b442000008040ab0004608033830004ec803e0818da500047880c008536ef000238808a126fdc00fa0da6a000ec0dcf88050207722c006c25abec001e08005ab037e9080020eafec0070674994003e6ea6b000880800025080040f06db0100540800cb9002088804e08000c508000ef014db5001a2d1598000c08000c1080017b21e35100220800ab5001f14803c0801a8700129c806803784c001e0801091000d58806608043eb00959c80222252e80006a29e64006608008ad002dc08024080368f0817c8800201d4d4006c080a24d0001e4808203eda8004a10de54017a,
  0x3442c00120806403017d70800632dac400100ae63c000c0802f5100072c802467efcc004288242000360805ad300e3dc803e04008800340800d8b0052b0805a08011470b94cc80440815f5300035c800abc28c0006c080138b089b68802008003f5024068801c08003a1c8e8f0812601d97c016a080358f00061084ec0800d1f02c7e880460801bef020eec800608028d90023a0804e080010d0a35b4801e0800ad99fc768800e080005908000f1a73865002e080189b108f30801e081193900015c80c21e8530000c438b780018109ec8003c02f7700028080467f021cc0802a0805189005d84802ccdef7c0018083917b00041c8048786be4000a7f0440002a932bec0006081e0c5001320802a05afb4006e08012b904439080180809c6500a40080dc08002dd1d2ed880140803be3009be080b8080005908005c90686d1000c08003fd090ee8805a01cf5c000c037d4c003808030b90004dc8196,
  0x8037750148a480380a024c001c0831e59000084801e5cbc8000380809f3700793081440b09a8006608057af0003a4804c90a95c002c081e661000284803c5c76ac004c08000d305b98c802002fbc4001c08058bd009bdc80840824fd3000b1c80200c3eb39000004814a080010d5b97c8829413a6c000183b90b0004608a130300006c803c0d5144000c0802e9d00864c80de0801c73010e188002080024b00c13c803a08013ff05c7c0806e080050300329c801605deb8000608754a300003c80720801b9104ace8803609ac14003811753c009a0895f99000018803e158344009a080bf71000228819a1597b400ee2e5af8003003c618005008007e100656881121198bc000e0873b0b00006880460fb4cc005008012bf00b3e482ca6e2b28006608074ab00091c80947a382c00560800517024ff8802e08000c701de7480503530e400222a2d780002,
  0x40d9400364609c800263a638400600842ea10000a4800c8a1ed40048080738d011b5480760801f7b09b6b880320803dc9002a94805219c7a0002608dfca900001480b20800d1f027a50802c06d98800fa0802911016d7c804e0802a8301b37880120800c770f61d4800e0805215005d6880ca080d09f001e9c819404ad4c021611cae000a82b10b000a2a2c08c001c080afc002a08025ab00a2c0803c0892e1f0000d8808401c74000080800fa33b52b0803a08026150839dc801863c80400e0080058105caf4808ecf61b00014080107b05ba18801208001d309308c80c40800e5d0073d4801e298fe00090080157f2a9480801a08027ef0844c4800a4b1e18002c080188500aca080341d2ba8008a4301f40374109e04025e081ee110004408066080076d00367480580800649005c04802a08023bf027e70803c08003c716c038800c080f8590030608048080060d31b2108036,
  0x82112d000154801c080052f01e0fc80068b7a600030080002f1d3a00802008004cf75fec08022c6ecdc002a0801079058ea880140c8f0000161fce0c0014033e2c003c0222940012090790003c080010f00e678801c08db0cd000060809c0805b1901b6788024080c06d006ae0800c2577d800440800f9558e440801e08003c74b20e4801c13be94001e06c690005c080f11500011880580801525280a58801404a900005408013f3000bf8807808404c9000248817450d280019841f1d0015c02640801d40b7950005202b1c4002608038c50338008028312f30004208006d90052d480184c73dc009c08003cb003b7c8032080d217002320807c09f434b0000188068081a6ab000cb8800a0808ad7004c14800c09834c000e09bc90000a541c14006e0beba001561837c4020a08036d100142080340f5958003c0c87c00006,
  0x1a4000036170394001e57ab1800060a3b9c00da0800aed002798810001c8780128080026b145d98800a08000671ea35c801eab8538005c5339c0005256721c0014080139306da3c801208006830111b0800608075910002ec80cc0803f3b00d904804608003a12cd42080b04b844000520e298c002a0813cdf0002b8800c080029500699080080802c81002aa0805a0b70f0300000481de1149f0000810876003522b3c74001e0801b5501c2c0801808004e12d3c30803e47a32c004201b710004808016390ef78080a00800133080013900c841001e19aebc0032080028d0151a0802e080075102e41c807e061b7800d808000950e1708801807b0a8005608021d714fe2480466a34700012094acbb0000248056481b20004655dc94005a08a6ee3000060807e080100300bf7c806e481c78001220b7d401687c096406be08175eb000f18801a,
  0x4acf34002a22cc08001203e40c001498c3a4001077055c002c0853fe70002b480a6032688002c035300001c0d5c78000c024570001a0807d5900e324801e022e40002e6c423c004e0800869159b288030b88af800c65bf50c0192049ae8005c08080d70008808042082e73f00011c807c02229c012008004b170a97c82bac143b0020808008f92403c0801e18fec400020800b11002800804e01ba04005ad46470001008001fd023c708018080cca70017a08002080a397001e8c801e08238fd0000a0808a0801ff3026044824046fe440028688344002608003fd0295708016822504006c0814543000264801e0e59500014088dc8000a0347dc0020081219f0002b480184e8dbc000a0801a2f0ec2508074081520b00045880120835f5d000494804e08003e505831881c2094605300001481f64c8f48006c,
  0x69f54002a0807f310081908018080016f427680804a0807d750024c4803008613070002448016084595f0001208074397f78001e2c3d5c0004080061106768c800c0801c2701b96c807201bfd8005a080025108005ab010dad03381f81540364080016f01bb34805a9544f8001208002f5235d7c804a0710e0004c080cc9b00019880500808fad000718800c08563d5000050801671e7dc000237d9e0014a081265900032c801201ac68004e08010690057948054081a5970019248006080269b03b5d880160802bfd00069c808a0800a6700b658809e13948c0028b957ac0006080cb59000480802c080022d02b948800408004a301ae20807a081d7a3000d6c80360876ab70000408022b7543c002608024f500a4b0812c8bbc58028808016190028d884140a966000300800083080d40801e308464001c769e240006081f9a900084080421b29340032080205f012ef8803c0817ce70022608052,
  0x29c6c0004087ce5b000054801a07fb500016080cee70006cc802a08001150a68f080423f8c04002a080010d08005fb0146b9000c0800089066360802008c48ad000020805408009ef0256788054080429703d9108034080034700a4b88014292d0004902c1120003c081ba51000408802a08001150bca3c80240395940350033404006a21aed8001e0812f3100063c8054080006d080015b069ccd00741d3edc00360800e2700a760803c0ac6b80004029ee0002608019db05209480820800251b35bf080180cd1a0000808011a70019d0806c08003a90af20880480800d85004b38801c08000ef46bdb080120806b2700c78c82a208031ed00b1e88070702318001408107db000100816e080079d07367c8438080028309f4fc804810bb1400100805c0f0005c4803208075770142a08072026f54002e080038b640da08006080008308001cf0428ad000e036b980022082309900009c80380663ac00340800cf100e2a4800c,
  0x4217340048080a805000444802c0811525000454802e90741000240800371026598803c46eab000021300dc001224c68800cc0801b4706edd0801804c66000d8d5695000e4080221b024b38801034b01801504eb86800802269480544080f2810010e0800808dcd00010080003b08003d70610b1002c080448f01c8088036ce8ad4001c0801421065694800c08af1d700006c805c0819a270006448004080015100c26480562b4d1000104cac70001208002e701a724801e08002bd079710800cb61e580078080413b000438801e0594fc0054080a81d00039c80261bc95800067da4dc00420804ed7006cf8809a028e5400064f597800961dbcd400440877ef3000034806405280c022e0807e290002d0808408170bf000eb880c007be88015241f04400a8082b29d000064814a01c34000fc0802a650382288024080030504e680805a,
  0x8018b904911c80360808851004320803c08001eb00916880f845a448000c082ad57000a6085be034444001e0241d800520802f41012dbc805001d53c0028080015d870b64801808003b34bf1bc80025abfe0000a08179450000b4800e257090006a0314ac001408075a70004248004080077900447c803601e8400090080051500ac2080065004cc0024080016122bbac801a21c0c8001608040eb027fb4804e0801df9000a508030080928d0030f08018287ac0003e08018f500470c801c08021350069cc809c080012545867c802c0810ab700038c80340800b470021b480b408005176a1ebc806c0808c9f00762c803208878c900007085ec044568001449ecd00004080d7b3001458807a080a5e300128c801c080024b360fe4801e080017b10fc808012081cb250014dc806c120f6c002a08040bd005cd080480800f0b022f2080de10668c0006a05d98006e6d6c6c00181d8114001c,
  0x800251110a4880c608cc94006c03342c03fe01c138005a08780c0034019d64005a46b438015c080373f03bd30804a08013df008e7c804227f448000a1f2bc40152080061f29cfe0801808000e3019430802e080035f0197dc80568e2f98004608a24550000e4801e08003730061e08014029c38005a175c7c00582ab7fc00200800b93068b1c800a15f780000e568f54004608003d704cd5880b008059b1004e888102080136d014dbc855808058d50008fc820a08f810000c0800f430cada8804c0800493be8c0080300800e955761e08002080069d2f411c80160800d03020970801a0288a40010054144001a233ea8003ca42c70000a306c54001808080e70003cc80da9ce408000a0223ec0006080159b26db8880a2974fdc003c0800067080020b0787bd000e060e80004208016c3006a04802a06a808000a0800cfb1cb4bc8024,
  0x19b24028a03abe8006628a1a4003a0fee08000206a324005201e33001be0a223c00c00563ec003c0801159001964816808110150000dc80040cb43c001821c1bc000e1e29d800164a9b2c001a0800185723008801c04b3000002080020905de44805401f3f4000a0be5c000140a1a88002e08031ed000dd480360ab4b000421800007c20b14802608730b100008080040800a6300c048805a0a7fdc007e19b708001a1cf85c018a32b98001b80800fbb01f69081d208029d5000a4480f808004b100babc80fa080177b2aa7b880420aa251300000c818805873c000c080a03f001e74801002a02400360802063029af0800811e7c0002a08000ad024f4c805a080116f0458d8800c01da20006408052ab00a7b8802c08018df02900080220bffac003e023d40004008015170d74c0804a0cdb253000004800a,
  0x2968c004643c44003d208002d700873c8008313a2400100800239009e7c800e0822ca5000770800c7f073800481cc9e8000669dbd400067121f0003c108848004ea9391c00c6080016704ae70804e0707140154c5f6dc00ce609bb0006c0877c4d000058801608008ef0112d480060806b750043808002080850d002fb4801c080a4b90031748032198b6000460835d1f00030c80bc0801247000e14802808013d501d07c85ac080018d36cfcc8072080001f0b65b080740800b2943a64880165d8e74003c081ad590016148002554fc0003608066eb007cb4800a0800239020ac0808408004c10d522880261ed8c400060a76e0001c0805cc3003e28801408cc03b000080800c0c25b8003a06ee4400120800269211a10800804d0c0005e03c42c002002c06c0018080059f607e6480ba72eea00088080163904b870815808008db0356e0809a,
  0x8018f512ae3c806620616000541bb628002c080050966682080220800137bf15c4809201eff800240807bc70015d081ae02600400149a2f1c001c07d31c006208033730769d080283445e0000c0801b4700e298803c0800e4b0563d080f61c158c00140800c7700aad48034440afc006212edb000780800d4f41a86080cc08164a10000b8806408000fb66c00080380800d013fbb908004081393f0000d88048306a68002c34e820005e2c979c007455ad4c004c08005cf002bec8078080afbb002a548072032d30021e04dd14001e0801931004088803a2cc58c00ec080d0690022ac803c100003b240ebc8022080013908003050194d100540675d80456080274d00b22c801408010af09e4748016080133700d7e8803648aee4002a080098f0367688020037558001604bccc0042080088303f6d880264cfba400240294d400300851b4003c,
  0x93a4e8002acdb7d4000c080e2bb001bfc807e08002c501af70805608003b3d83e7480420800ac10019a0805416f408003a080a59d00042c807e0801eef00b8988042080009508000a301fced00a8080015104ba7480060820d7100037880900807f19002fb88020080698900398880960ecee401660800a5719f77083a20800c2522d70c805c2c573c0096080012500c278804c08073c1002fd080080803cf100b600803c2d035800360800083080031d047d95002a08381b50000688054080051702bbe0801e08000bf0192c4804c614bd4000e01fd300004080040702f7488026080876b0012ac800a0801d2100b658804e2058e400500804393051fec800a06f2b8000c080152b0565e080081b8b70009c0804577002e2880a60809031008dcc80126249a8000e0f998c001c080920300021c80ea080001f080028108aa8102ccd01b780064080146b001fe0805008025970593808258080683b00055080960e8db40012253b80000a,
  0x8001252a24c0802c103688001808008f502c458801608007510c9d74802a0800a1f044b98808a08001c9009ccc803e08016e101dbb88006a44ca4002e08003351362c080446337a8001603b61c027e0198b0019c0801343000d08804a080cabb005aec800408019a9007fd4813e0800b1b005640800201a03c006c080032b00e1dc800a07a0d0001e0833f830000b48090254cdc00082ec51400120801f910008c0800c08081df0054c88030080b875001748810c0800acf002970807ec8bf74006c04ff14024208037c9004678803620b2bc0010091014002608030bf000980801802d970002827990000660800119952adc801a082ea93000a0081027d77fc0324031c8401980802abb004ccc8066afe3e8002408081b30020f0800401da78001e3381e40042081c1ad0001c8801e080599901341c803c02223c0002022c90000a08014e7014f648012,
  0x1f27c005807bcb4001e08024df0b182880180807781006468807243bf54004830f1ec003208002650e795084421ff3ec00fe530810003a08294110000fc80d204f878006e08122ab0000d4802807a94c007a01b118003c080091d63bb008094080074f009348802a081d4790001ec80060800e2101d4488090080121f00256880060800aab256fd480260801d5d05c000803c08786800400800f7f0192488044099e80002898cb5000140800aed003ea88004080950500de0080380811f050018b0800c0800c0700aee8803a0800d79013f74809e0804409000ec8832e080029501e9548012080594d00b1a883ce08024f5000f74808804770c003c080069d00407480020558e0001e08068c50005cc804c08033f10007148038080606500037480043d062c0042080a64b00081080b008001197d2850801801d540001c08000bf01d1188042080a17d00141c803603a848001a0838dbb0000f48052,
  0x25c64042001fe1401b608016af0010a08048bd7e50001c0800355091068805408027c10189308012080ecbf002db4805a0800cb314e998800c0800883348c0080aa341d14000c08075d900529c802e08029c3003e58801e2872ec001e021840001408b08800161ba02c00c6080085f20e4a08012092eb67000024800e30c86000160dd09400ae03cb580014228bb00016080034702592c803e0800d2d0066c880dc080095f2ccd90803083c070006229ed4400161782c0002020b600006a0827c6500027c808608000c7046360801071580000a46905a80016ca7a6c009e068350010096aad0010808005b36b694082300d1d20000a080163d00b67c801a0f6a880016268cd4002c0805b97016c3c80ea08006117e83c081b00801f490f802080583971d00060089d241000090800e080b91b0001c4800c085169100008c800c,
  0x8002f929b8248026061d900160053310012008000a7023010801a0801a052398fc801827c794001c083639d0001a480e4080197904b3cc82a208036e900b9a88058080018d01a658803208074e7000e24807008043e10041048008080019101183c8016133428000808015250014c8806408026ad00a500802c084a4f5000058801e45c9ac003c6b43bc000408001a305d54c800e07309002aa03806402f40b04b400180800049080009703ce650012852e4000200800e6b0a7200801c1000025200688800208038b703ad5c802801cb0c0044080359900077c80de080142f001c3080120f196c0012131c08001e31de04001608006a35b9680800603efdc00241667f4002c0925b4001808d3dc500002c803a226050002633d10c001e1274f8000612b75c000603c550003c08000530a62e8808284132c015c07929c002c0512b400fc,
  0xad22800360800853284444803c02e09c006c080022d00e5cc804217bfe800060e327c005408016070d60fc80103e95140008082b4c001014195400140800d2b001dfc80066fe530006a080f38f00030c800c08269bf00069c807a0870d0001808001c952a9608064a09a580002080443b02b19c80040800095075d5c801a08015f7057d28800402b830001844766000fe0785d400102fb0a40054047754002002d92c005409832c00420806779000350800608004eb00800c805865a714021208001d300fe3080b8ab70e003c208876d300004c80061641d000780627a000840a2481f000008804c0804783004500800e0800685041164801e025b280058035e08004e0534540002034198007018a5a8003e17d3d4010c08000a3080037302793d00a2080b69f0017a080140acdd800828ed8ec003c,
  0xaf98a80050085228000408002cf08004cf00972100e408005fb0a9ae8805608005ad00502481001417ec02720800137080033702267901f20fa6ac00d80234bc005804b7740024080637d00b8bc801428717c00540889ab900010c80122d60680030533af8000a08000c71256648090511d7c0008082367d000b2c808e080094f005b08803808554bd0000588016080028101c854804a08001d3bdc508800a1af4fc00960800c110292688086214c6c0022080018d5bda488024020b800072029bec001e08176b900126080261ef49c004008009eb0162cc807e7297c800080800593007ef880d80800745002368809a080032b69f15c8006080a021000a38807e080010f018f9c80720a6098003808002570b4c58800c092c707000010800a0800e5909e31c8044340d3c005a080012508d9a0816001b72005be9c300c002a080047f006b1080120800209011e44805008461f300004c8012,
  0xa6a52c00120800265080038f01eb2900380807e2f005ae8804e05536c0082080a6d5000df8801e02e4f4009608031f702ae7080480e346000261dec54001c5c565c005a042888000e2b7af4002408e72400040810f750002648018166fec000c08033d30038f4803e0803ec5008e78801205bacc0094442ca4001e0800fb31f82708074080312100846880a60806c55004164816a0802bcd001588802e05711400240800049058344817a08009f57a0eb081be95e92402260804e4f037128822a0800bdd1760548046080032b0089b8800209314c0010a973c4000c100e84001a994d3800426296cc001808a96c90000d4804808021af00986c800aa6c7a0000e0800bfb3f047c8022080401b00d380810802f8b0006e153d0c000a209e8000200806b59002540802805d990002c080044f023c9880480801367050cf880340806c2b003c60806c,
  0x1e65400500800a6f33b6fc800c1a81540034074f34011c1fe76401620806745004d00801e08133bb00056c800a08001a33eded0800c08006c52088d8804209f024000c34104c005c080025f0303ac802e080011b080049300e359000c0618900048b997c0001898ef5000241c75f80014096c127000020801008006fd00348081620802b3d0466ec81046e4d24018a080271703c360807a08001370f9b8c8090bc20c4003a15cb580134ab40f0008a8ab134002207a4d8000c183fc00014080b7f500038880940805d31003c90800205d98c00280432e4000608007c30672f0804a3e8bbc001e08005a70205c080420ee08400460800bfb0ad610800e0802a1d00343c804c0bff7c01b073d75400b608003558ce9d0804009b01000200801fe70436708070080469d000bd08014080496d000328810208055fd0213a483a20803acd06c7a0800a,
  0x800265080028700ba3d0026080569b00353080161d4e7c0024080232f123504805008001fd08753c80705eacc400740870e9b0001dc803646e09800101f7a18001a080568900981480040801b910578f4808c79f9e4002408c32400545831240006087ebdb00009880407bbce8020a11529c006c6f1164004808002ab00d50c80fe0f5620001e1c92f400580817b850007ec852e0800f950047e8807408038ff03b6308028080022d07f0e08044a6cb0800120800d030014b480c0cb36ec00420800a3d0114b0800c08008f9008e5880220803edb0012e4801e08002f9030a68801a08079f7000ab4801c206934002c0c3dea5000004803404ca3400120396a8000208005b36e7bec80060802b4f015fb88004080ddfb000ed0801208001eb00c80480080800fb30812a4801e0800a97001b8080040268f80026129f14005874f43c00980801087026c8482d608025130063208142,
  0x8121b700051c80200801ec50010cc801c08003470388d480200803c710042a4807008075e500264c8044960a3c000c12061c001c01feb4001808001c9080037301d275002c177d1c00060800b990f9f08800408507bf000090800eacefac009417988c00c2529ca802bc0a6350001a080008908000b30f5b7d001808058ab003ea4807e0800a130bb7b0807008016c30f3ff080ce080098f002e1c825008003e5007404803c08140930001a4804a0aa8b8006c08025cf02f39080c002ffb000040801885003fa880140800abd00f580805a08039bb00400c80220807703000fa8800c023f70001e818afc000e0808293011ae8801009241710000188050181e98005e48edcc000e0801565000f80804e080067900d30481660801cf902af1880960807e43000354803208010c9000d2880062d3d8400e40800277019b9484ba01fbc00044080e8af000b18800a08000ef080035b04c64500440800b47002e9c804608cdf5d00003080ba,
  0x8005cb0097b8805a043904005a6270a0006408048590017e8812008002b3594f18809834eba8004608001150a7184800e66680000ba08004073d48fc802a0d4128029a0801237000eb48084080f3730049ac80d60800ddb292950802408001330800239035869002c6a4ad000122c7334005208000b308001cd0623590024080006d7517a080e408047ed000be880a4041b70000603397c00f4217d4c00200800125080040901e07d000ac3f6d80026372944000a50ca7800660334bc004414933c0132080214f0010108124142968034808004250244c8801408010390cfe90813008018d90093f0801208000a708002e307b6cd00ba080141b1faf58805628849c003c080230905fa7480120fdd3000065a4f040028696594007a08004ff08008c30037a10022047ae4001405a88c00720803b210350b08004085cb6700013880c62515d4011637f790021608169cf00280c80c4,
  0x5f58fc002619bbc800240807655001100804208e094000c080243d000de4801e376858008e030aec01ca080c3cb001f48803c1d8700007008000e974b02080081a0150003a40dcc400201fb14c006408a77cb00002480380802eb100ae6480340800d01001a04802c08518c00a063183c007408001517ff54480121233580340081f9790001688018182c88001a01edac001c35dfe400725c0478021e439d3c01b4080065b55e63c800c0822ad70002c4802402e3a40002086723b000190801c080097700844880a2080086900acbc803e08015c1014be8802466dd30002808001c91d0e8080240de3d800080aa2467000008801614cb2c002c1d99ec000c0800233062444805e080f4090001b08030080202d000c9080a218945c001e080008b01af1080560811b310003d4811a09f9cf700001080641a4408002a080059911fdfc8056,
  0x801d1b009e18801208f470300001c803402e50c00080e4e54004eb00a40004ecebafc00dc03897c00f0cb3a6c007a1f4758007c0af92000aa82eacc00820809ef90022f8813e02490c003e023bf000124e64c4002e0801393005010807a080179501192c802a08008e9005c3881200810f0300110880d0080a98b000a688050082664b00015880220800c8300bd3c802601b00800040800565003b708014080b2a900014880301c7048001c080007f080010f236e51004ad719f402384426bc01b62be6c00062084dffb00005c80340800d5500af8c82ac4eef4c00083f670c002e08004b1895e308020080050303a1b080183d04200042b9f4c4007808001b706b044808404b98c000c08011ab000f2c801e09adf000040800a1f00ca988024080663b0009c0803802305000ee09410dd000024804808018df1ab74c811cc47114004c,
  0x801c8100defc801a0faa78004608204cb0007bc800208014b1009c58801e080052902f23480520801ae30afbd88036080074503957c801a080276b0046a8801e08009f701317480460638a000a4aaef5800be0ae6fc002499110401aa08000e98f4a8080980800241178690805a08719c008e3000003627e80818c08002870995e88026100004f38aa0c80644bb8a400a404841c004208051a7000388803c08223ed00047080b80800b93910ce080140800aed05a2688016080694301d334805a08015c500208880aa080930b0019548078306ab4002e080035b9c51a88044080398b003f10804208034570005d480100801051391b9c805009e32c00ca7b2e0801880805a0d0147388234149e60009a08190330000cc804e080004712d770805a0800e350ea45c805008006470f9de4800a06dc68000220a37c008a080044f0057d0802210eeac01d4997a1c0096a608780008080003d0e62a88018,
  0x19efa0001e206c24006c0800e2f47246c806408077f300074480140808bfd00139c802893e964000205f3d8002408a4df7000040803c080327b0107d8800a080166f018f84804a101ea0003c8358f8003001c9a800ac08012d1002f1080120610bc005c830c44006c086ac8d000064801e080083305000080a008003e50d2b40815e0b212401ae06b41800901276080006b7d374003008096c100a52480861d2f1000300803307024d10832e24153c00961bf1c80044646520000c081417d0000e8801001dad8002a08001d390f2dc801408062090094c4801008003fd0170dc80a4080044f0348f48012080055122e3e08094082e2730000a8808cd3a4e0017225f10400060884b0f000090807e0801fff002f1c804e0804fdb0002e8803213834402028f64f000020801b3b0016fc804008017b9201d44800cc7e354001819f6d4003c,
  0x800b89009f4c801e08001392ce13880a0080092b499008801808009230d9ea88092080551b0039448004080146b0011f4804e027ff00042080022d514bfc800c080422f028bcc802a08001e700b6a080781333b0001208019db004ca480d2081c225001608819e0818a870000cc8338087c5c004808006a1006b44821008002d7008864803608368c500026080161dd264001a0800c2f0a2bc080707771200098080265300c3b08004086fd37000108806608003ad02f97c800e0801b650266c080220801c9900255c80380cf04c00122463b8006a0800c615822348018080035908003f50168250012049d40006c1d0f580002269c740012080015d00a6c0800402c7a8000625c014003208416830001d88042062224003c666b3c01fe0830e830001d08064080a2b30094f880ae0c98f4023a090648006608b119100003c80ea22df88003c0800751005a6081da0800b5100273c801a08272f30000e8806c,
  0x7343c00060800b1b01cd80801e09be840030080198101ddf4802a6978700130080169705295081dc080011502aa288004206b500006b94a5c003208015f706bf00800a0800af10bab64802c084b9770003748010099a47d00000c80149d785400600800641003a0c801e019c30003a0815da90008dc800c4b4ca40098081bd7900014c826220421000380801a7b0179e080420801b5502275c8028cf99fc0006041280000e0837f3300043480c602aa780076ce1a44032c51d184004617089800083efb48000a0b57ac0032080754d000280803c03d2e8001c08017e100fd50801e080715f000894802408008230028ec8026080c64f0076008148080004f0b2e30801208001b1045da48002084b1ed0001b880de08033d3002d7480e40800071167f9c80660804ab101d818808408002ab63ef308010080062b242f70800e92b61c00466345780068080b5fd000298802a,
  0x4545c000c76aa5400067bbd48002401d670001818db0000480800035116f708008279a600064080149f0dc458800e83e9f400100437340050080155f00120480ac0800509104f6481a611a2480534db66d00036091d9c001001eaa40056080023b01c868801605d93c007a08000d30224a88022023d6c007e08b50750000188018079848003e08001b110214c80480800fb50017a480243049e40028603bc4002408fe8c0054080050b07c92c80920816aff0002908064080011b0ad9e880063965ac009e08003472d54e0802e0b505c00540a41fc000c080010d02a954800c3a8d4400380803bb70075ac806608001a324c07080580800b650021008014080a2230030b880341102b0005401efd800120715a400d2083a6c1000600818217e16c028c3b69c40140080f4990063ec805e0330a8000e,
  0x16500800780a83b8002202ff340062052ea0004e0447640028679cec008623873800a008002bd00ec8881d4080609d01d1c081640a5c76b000008809cc2b9c00190080747b00e5e0803c08001070962288176297ab4000678eb30007e021a8400160802b97000858800c08003350045308018080111506c9c0800e07b734002e8a1d28003207777400160800fa300142880504390b8001e49dbe40072080018d28b4d8809401e1b0004808017090294c0800808001c901e5908010080232f00f990802a084b0fb0000b483fe08010b13dad40835a08005a720a88c80ac4fd37c0044080008308b40c800c025cfc000a483180000808029f300127080460842a3f0003fc804e080095f002fe880060804f0700057c801208013ed0aa088802a0801e010fdc2c80141f9c3c0054080037300de74800c3502b400521d5ba8001201b51c003c,
  0x80399b00045c801208000170d7f28801408005fb0ad750809408146a1001458802a08004430acc748002aa10d000a2127b5c004c0810a11001a04800e0800d0100b9d88010080e00300052880b60800115080019108e6c5058c1e6f84002a048a20000608020110a33a4802615008801c608005d50155c4807e09de000048bf8dd0003e8b55e4006608008210f63c880180814543000298801e0806221004b94800460e22c003806c194004c08001c91d03348006c757e0008c082438004008005cb0034988030080026b015198807a080015d0c06dc800602622803903f19b80088bc9dd8006008006659075a8801e043a64019a35e9e801d2080235902bdf4809e03ea88000a6e6c940084559434005c080011b92e77480162115a80006039f6c002c0852dd50000948004aed77c006008003cb025f5c805a0800f17023b3880120801565021a2c8026,
  0x42dec00780c491400200809d5500d4ec801008013df000b3480a20754e0002a3ab66c00021024e8006a0bc37c004a08005098d60a08100081907b001fe080c2472d0c01540e3b7400e446101c0278863cb4007c641d3c000623a6d800087f1338000608006cd00366480c408911b70000cc804408001cdd4102c80064a6ec0000a04c3d4002a08186b3000618803c08030c702ca60803e02071c00280a3de7d00000c8032022c30001c080043f03dc9880020804255006bd480820800137015ab0807a021cec006005c33c0028080006d08002b3022a4d004803632403800801cf3000d9482ac0800a490ba41c8082080176307dd0080121b0ef4000e0801433003dc0804c9c2c28002c084afe30001d080400805eb700bc1080cc0817e4f0004c880380a37a9d000008802845cd68000c080844f003de0801e042b1c005008166bd0006048034,
  0x206d8001603af440008752794041abbe718001c080c8b70001e080260803b89004604801e033f38000a0844df50000fc80060992580012080102501a9348012080121d0096f0800e080059f1352b4807e080149901bf58801e08001f700eeac800a02e0680012080741b006744804808005e7bc14d480bc0b7e3a7000004802e080007f08000e9065101000e0a4e3c004610ae3800360803d6f00531c807808047230072b4811418c2f4007a05b22000306d97800034034b48020608019ab00c95c83cc09913c5000014802802358c0018080908500039c80120800b5db8b7508030080044901a6d080aaceff2c004e08000e508001fd01ee8100ac08000e9118ed88002450d54001008000a70800287021b1d002a080048b1bc33080020800e3b01d6cc800c936254001e0198f80012186274004c089138d00009c807404cf1c0010080abbb00335480180803e4102fb8c805408002a56ca9748084,
  0x805d4f0154948028080003b2ee7148072081c6a3000360801e0808f2d0003248002b683a000223da544006808008bda8ac9480420800b1b003de8803408001cf6e74e08242080760300461c802808005d1004374802a0800239c6748880200a75729000008800a08004a3009804801e08000fb00f768800c08005c9004230800e08bdb6f0000348312080041b13acf080060809d3d00017c804e080092b084cb88028080049307fe48800c080084116b480801208a11e5000054805008001cd00e74480842939d402bc08000f111f724805c0224e4001c0801231061314803008001cf0ef9c480a433e69c00161a9658000e02980c003608035dd00fa9080be080179f01c8e48006080019908002ab0123490014080615b0025c080100d04a0004a080176323c8248010082393b000174801e08011050a06b0801408003290434a8801008005f302ce9880200821d51000718801c0211b0003602fa240042080003d061080831e0fc03c02b402bbec002a,
  0xd865c00886fd614006e0800ae799fd40803a0801f9d00abfc80780a0296300000c800e080082106e540806c08220e50002f8805201f70402284c38540008561b8c004801d92400dc08f07c00f610ee10011009ab91f000010808e14136c00680800a7506ef248004080015d13358480aa081040b0029f8804c1122300098080517900e6008094852eb800020800e4b011d64801e1775c80030057ed8000c4cac20007c080467f000e28800e34d51c0028080a03900acec800201ec080048081a5af00140880c602fbac03c40802b3100b54480aa080006b08000df126141009a08006a300239480365e42200008080022d006ef0802871d5400072080e01d0002ac801e08003e503e2e08026080118d00109c80060837f0d000388807808056330002c88112158b2c01e8080279d000e248016a1197800142f78900046243a2c000232a6800036,
  0x8044bf000948805608001910486d480700e411401becdcb80037e03aeac001c080006b08001eb0ee7dd000e0b0c90008808015650d21e0802a0280bc003c0800d870e44748008100000bd81e0480180802b3f0014e48064b6a0cc0012763d580024080010700e9a0803807a090002e080009501863c801e0d3c98002a08065fb006dd480140800f4716a5ac8154c75234019a2588800006567f7c004001d88c002608095e300cd7880360b8d2c00107c0d1c005c0b339c0010080127100d2e480ba08b996900009080aab546fc017208005d1048e5882f6096cac001c0805e1b00111c802a08000b51ad8a080241fa208001408039250186d08064034f38006e9e35dc001e04a5900048080c6cd005140802a0801349020f3c8060080011901405c8042081b77b000388802e080b1b3000834800c0803979031d7c812eb4ebd8004208ed140054,
  0x85f13d0001e08012080118314bc4480a4080222b003064802407891c00043de4a4003c6cd6140026085160b00032080960802a73000b54800ac87120020002a5e002560bdb6400fc15483c0038080b1dd00256480180c5d04000c128a8c0028bb71cc001a3f4a8000300800b7b02696080280884179000150802014c210001e080733d002594803408023f300141c80b09ca76c00460800133095400803e080a2c500611c828c1509e4001208003a9080074f0065b9001e080496300308481346e7eb402ac08d0ea900001c81a208053ff001e788062081a97b00022c8054041bfc003a0853e0700034880441715e000221ad2640006a3f3b0008c14eb580004284d9000201966f000466c29dc001e082068004e0801d87030414801203fa9801f4297e80000a080161905517c800802095c004821b27c0022,
  0x80189d0a0370802a081f65b0000ec806c080a7d70094848036080023b006548807cce6ac000ba080019908004c10215c5052e080006d022290808027bc500046080098fabd37480ea9b9a30003c18a33800601bbb98002c0801c8b024500800604486400160801f390144d8802c92813000181152400072080100318fdac8070100005908e62c8060413e440014086d9e7000064800a08002ab016f80800204e454004e080187f05cda0804608174ef001284803c08007cf0498548012404e6800140a32b006c408091d9004e4880120800ce302e5248002080008b08003fb03ade10048b4e950000c082b6db0000f880306ad518009608613e7000284802836fbc400240806fcd00780c801a2ebce00006080017b01c4bc80480a9f3c0012080158f000aa0801c0760f80188080632f000de8800ac39bdc003ec20818001608427c001230d9f8001a0c29cc0052,
  0x80013d08001611626d9007e0800301055ca48036082add5000090805608013ff00439c80820802849000c6080240804aed02b66880a4345a100168448700002a035cb400e81ca514003e09faa000046d10880014071a500022945204000c1de7f4001215dad0006c08001c9021408803212b63c011a08006b90064c081de3384fc02a008000290800035abaf5d019a2490d00048c48680004c0d036800020804adb010e44808808000d308004090292bd0048080048b0358a48002928e400006c8fb9c0016080009701a0b880300800fb500a87880060387b4003602c910002008006852634508022080011920dc9c800e080800f005db08022458a3c000c16ed14001e0c049800380338380030080009508003130358490052080031d01dfc4800c52976400600801a8700cb04804a0305c800b208007730147e4800e02e058002206132c0002,
  0x8005db006b14801e08028db00207880583ca008002008003973934e88088813fa800b408002390068108048080300100bbe0815e044044002a0800c2f0012b080600abc70005e08048f7005e2c801a0800b9900622080460803275005e74802a08006cd1008008002031ec4000418c864001e080ab5b009d3880b0036c8800420808c1700242c800a0b07c000140805b3d00093880545f7d7000b409d029900000880940b1f60009c501e8801b0080052973aa788398082839f0001188066082bbc700039480420802ea5017e288054080010f03f46080700207c0001e080023901b714808c08068d70015dc80d0080a5350055a480060802d89005f40801a0806c9b00955480420803659000578800aa8ec4c0066080033b01dd18801a0dbb240048059ca400a80801d4b00104c805a58ef200004084b05300019880080802983000de880160ce0c4009803d63c001819759c0022,
  0x8027530ac57c801208715490001408004080015d00d3f8804a1b592400400800a7f02fff480061fe3a800980801d350411b8805408001fd3100c080120824f2f000c8c80660866b0001e01aee4003a1378e00080080ddbf0051e08234081500b000bc881c60802831002a3c800e3a8dd001cc08000bf08003a902c599013808285bf000498801a080006104bcbc80461d6c58002c0b44700004081466500010880480242e8004409905001065dc0b400aa0801c4f001130801c1169b8000208035510369348036081580f000158802e01aa54001808014330013148096058a100008082c43700008080ba26ba8c00060801e6d041e00800a025aac004e053a3000320926b4016e20b190045033e75000288acde0004e0809caf000924800c25d994004e080009704407080200800de700b1b0802a0882f7f000074800a6d3578006008013d904ea98804a,
  0x80098508600880482fc8b800fa080457700033c81263823c8002cd0a74000100802c9f037020803208012b90f7c648048085eff700017c800408010f10016d4808c080e4c700027480400801247024c3c80860801b7f001300806a080214100e6f4816e122790017c0804c150041f881c811375800e4027d0000d2081039900052480360805bf101087080100801931000e70801a09719c003004363c000a1118880084082dad300066080360800ffd001434802a0800d1f00b2208036080019100f41480241554b4001207ccf8003c08043f90329708086081861f000e3c805a2db5f00118080a459004fe0801a4889a400100420b4000e33b9300016319494000c72bd54001e08001f3030870804e08002ab00f564810e08001330125e8850416a1f000c8084a521000220803a9e031c004e07a850001808427ff00006080500800167272000802e08016d916c0ec8020,
  0x8772b401d6517828003407e4500020080044f009170803c08012d1003508804694c07401640805dfd004d5c80360800b8d003838803c081135700022080241e8b480016080013d02682c8044128d5c005208000a301e3c080364086cc0036d7ab5800a204c284000c08087c5002fdc809c08000c12148fc808601d4c8001c080375d000690800c0432a800060812d730001ec8048081193f0004748044d6aa14000a08030a300a2c0803642051c00b008015670032ec86dc08000c108004cd0429cd001a13bfc8000adb2b44002076e7e40006080f485002df880b8054fa8000c08005ad02a1e08012080105107d7fc802a2a2c28000819abe8004c08000ad5c64008018080014bbd5eb08062022cf4001e83bdf00072068f5400280fe4b4000e08010030e5580800a0802d3b000594800e665890003cc0a2680030bc51d80048,
  0x6e708000ac15ef8800202d22a8014808060d9000918806602148c001e5441700018033660000208004073a2e24800408006530fc66c800601f15800264d18e400d806682400b474731c013e033ea8049ebae9540072080051500afa880461652f40020080144d02e52c8070080345700432c801a0e2dc800460fa1dc007a5aab68005a0c565c00162b873800a20801b31001434808a0800d2b031110802a08115e7000624801a0a64c8000a080291103ba9c800c0804b1302436c8006080134300513080020801d7d025d14800acb527800309f2508000608004fd192dbc801a080016716bae8801e080413f00175c801e080008b58868080220803a51007644803003729c002408024df01fadc801a0806da50098e080460a566c015e06cbc801842e08f0018e294e9c00be0800fd90037c880020800061073bec8088,
  0x800065479600805201acc4004408006832185dc801208000e501b350803a080018503054c804a5a7958002ec9c45c00420801b59000be8826c080036d02ab50804e3296a400d0081294300030c810e0264a8012008008f5004a28803e08047c30266ec81ce08005270052c0800c08002b3036f68803a0a8559900000c8026023fc800706e941800480860bed0000488026330494007e080c853000770804608024f700207c80aa080368f00241080cc08001eb00a088801669b9ac0054160ee4001e0802f410004f880180805fcf000be8800c08007732136608038080283100c710801e48c6dc0048033c4402040809f4300109480f008049450476fc800c081ac0b00017c8082080c8110005a0803004cd400048d50cf0001808000a76dea8080060802b4b01d57480d20800647027330804e08004450303fc801e080649f023238805a1135a4008408002bd08003c7005e750078696234008c080037314e754805a,
  0x4a468004e28e8bc00bec150c000aac27af400820800049080065504f9990174080098f617b80800c080201b002b08801e08c2ec00320802e010017a880220a98a7b00000c804835361c007a080da0500740080780801ead0a41b0800a1d85b40014080e8ed002344800a08001c900c840805608021f10a0a9c80340d0aac00140801c8b16d6cc80180800925004d84809ca5e07400a273aa5800120810a6f0001548126080204700afe8816e08ed74f000014803408018b30099e4804808013d900cbdc82c008009eb0d48048178086e4c7000084800604d328003c0f3a2000b6080eabb000674802e02ba880092080135d02a4ac802ed1f6280044069d100004cac398000c080631d0003f0802c032738005208016150a0e248002093250002e126d2c0006081143d0008b88068c615e800b8a1a768001201f6bc0032246080004008008e1d25d008080,
  0x800d870029108042249f84001808045bb00884480200801147112f9c80342204f4005608719a5000088802208887990000cc8024080cd9700081c801e08000292b30808054080006708003fb024df900800554d80036ba0d34000447ac9c001a0a02435000010802e0801ebb000bf48096448ab800360800025080025f0683dd005408f88c01460af9933000008804e13960c033c974c6c00ac0215f4004e080002b080014b0ea60100620800de5002804804008227ff0000848032087080d00003881ae0fce34003e08018d100298080dc081e4310001c8803c080035f04be708042028104004808091f100212480260ac030001e0800e750fe7a48072082dabd000850804c0806c97001ab8800e38e954005e8491e0002a02c8bc0080081c6d500023c80523af548011608008f901cc248052080006d08002570336a9033c0801433020fa0800e046984000608001cd0800251010679000c437920000a7cc89c007a,
  0x8017e900ba488012365394008a08030550243f08006044664001a080088306b21080480800175079a8080300a3a20000a084b82d0000b4805004897c003c08132eb0036ec8016c2974800aa0cb6d7300000481ae0800fef004db882dc1297e001f8737370006671ef440008b14a240006d286a8001801d6980066080a4c3004a24805a0800ad90b619880641aaf90003e18858400420804ed70028d0801008013450036908030a44c90009608003d1080049300624d000824f464000a081da17000b40800e080143b0148f4801208058d3019d00802a0d9fdc002ec45db000c0085ef7f00015080200801f4900089080220807ce500060c80508c825c0054082d96d0003dc80782c6eac042c08021970017d482ac0800e8f003f2c801c1696d400380803d7300259c80160800c89001950807801f860006e0802b5500116c800408051250039848014082956700028c8022,
  0x496098000603a6ec000e080325d023a20803608002a5067c34813806bb0c037008008e906840c80f89229cc00040847dc10002c4800c084dfa700039c8036080c433002da8802c0827b0300007080420816f9300014c80220800d1f00ec2880241a3d0000380800167039d70804c1985e800b664858c0082126468012c08950990000308146503344000cdb6f8c0028482f4c002c080293f012ff48060052c4c00364df5e8000acb3c94006e08015672809e880a008010a500187880120a1bec001408187c300009480120804e950093f88090080109d003218805a7aaf74038e1a1678008a3fd5b400a2080337f0117f0800808038c9052040803401ca58008608035dd0413248010080474d00fe1c803808061550011bc8016080028708003730068d1007808029030007e0807a041f54010208009c7002a6880c408002a103486080aa0c8b640016b3eb60000c,
  0x8026c30030a8802608013ff0126ec8028080d463001f2c802a293d18003c028d100008080550d000320802203477c005a08c4ed100001880741700c000220802afb0035c48042082cf5d000078802a080ac7f0074c48066080909b0058f8802408007bb00be5080fc08004bd237c78816e031e6c00a41c8a1c02380801db7001a7c806803fd340022080db25000630803e0800d8b00a99c8058022cd40014a7869c00060800f3100247080760812eed00011480500800049189f2c805808137c5000294802a045780003e08005950062bc803a0d4f70001408050fb00074880c613246401f80800827001d44806a08025b100241882dc0322e001c80803659002f70800205f30c005408088210037ac8022080107b003120803208009a30077fc800a08dd52d000018802c7e7f10000c0800b890028a880469ec754000608078590010e0802008017ff00272080340804513001de8802c08519d9000160804c,
  0xaca1400460800239c45ca8801e517b3c00180801c8b004c148002bcce48003008418cd00030880300801a69198c28804608002f9016134802c08001010262ac8054080554f002144807208006c50075e8800ac8550c00240801df500291c800208022f70d26688052080085300dc5c80060807b01000468800e0800b570893e480d2080fe9b000248806408015d70035108084080988300940880440801c13009f80802a23c54c0042080012500e58880360801e3d06747480420801da50c050880b208000c70800607028045005c61bdf4010c08132d9000c84800c0803d79002094802008045a30009f4811e08009e3018d5083080b18e00438080059900491080ea0ca05e1000004802e080009d08002d7112a4100120800a39006294801e080275f02a5a0802607eacc00281dbe2400540802ba50a51bc80380800e351d356c800a0dbee8000e084b3ad00005c802204dad8000212cab4002a9c70a0000a08022bd078864804408006a30a08d48016,
  0xd1278000460800b29002b14801a080322906104080ae080536300061c80cc167354005237849800064eb93400300800049080027703c1d5008675889000600800dd503a73080540802fe70006f88058080281f0008e88030074538005a080046306d6d4802c0808f9900310c80fc3ce13400ba0803bcb005b4084c62a4b24004804092c001e0801183008dd88050301a18003a08005953c17dc809616e048000659b3ec000675e5b000260727c4002a0802f0b00e5f080180801d950007c080d68a363c006c080c4990038f480da087c729000098802e01992c00129bd01800500811f6f0003b8800c080a105001f3080540b5e60d0000088022021d5c003008058f100e5ec80080807d7701549c80060809ab70009f8807620f13c014c080630500358c802450846c001c080266f0015e480200804ac50008d483e201b96003a2759894007e08007db7f60208026,
  0x8012d111e6908010be5e7000960800d3f0010d48018080008b143e8c806e0ea5f8002a0800ceb00f7e4803608026cb0005f8801208007f711769480460811a1d00028881e09d2bb800e608089b30024c4806408001c90105fc823c0802a5f005d1c80540823ec30001e482c80800c5b007b0c800e31bb78000a08001fd00d7f48030080051705ced4807e01cd880024080340100063080566792c4001e6aa97800280800b03001f68802c0800ce31b82008004092eabb000018800e340edc008a08253f3000988800c08008330295f0808808001b127ab60801837809000260c6f34006609d778009408026d504be10803e0803a6700befc81d21c0dd000d4080044304166881120a5e6400b00800f5912b61483d6086d60d0000d8809c082009500030080181478d000020831d8300028c802e01a130001402d578001609543c001a0800af311355880280a2588005c0199600030,
  0x24ffd8001a1ee87c000c08011a54033b4800c0819a4004608e09800020803d910083fc8058038994001408080950004dc801e0800955061d608006031cfc003408009c7017b74806201f9b800340198c0018008000890800137081cc100300800fd1003ea080c60567fc018e0802717000e78806a0bf45401aa08002510177f082820800359080055100c93d01220f1e3800122fb304003c080044902380c801c081e31d00053480380801c3d0016c480228dabc0002008004c70b720080360a56c40012120c1000060800a490043ac80346235a4004a5a2338012003231800641a17e0002a08487c004a08313e50007e8806608785c00ac0d118400420800b112b6b90823c0800335006ce880220800445014454829a226aa0018012c4e0001a0809c5f000884800c762674002a080357703544080b2342f0c005008007730b81448006,
  0x801a2d00d290805a12863400060a7fd000261873dc003c0810c4b000944800a080018d080036d04b8290074092ab2300001080ee03b52c045e0373480052081fed10000fc823c9d7c840024080016102923480461106e8003008cb08005618e98c007e756ca000120800c5b5b054c8018ad512c00701525bc00420800b15006e28805c08035d50060d0800601a2e40018080260b01563480a0080e5a50013d48020445f04000a0801f3910e0608036156eac0032118f30001e080dc0d0020cc806a080146b00f6c080ae08000c70800101246c0d01620800be90392a083147848580226080201b008e44806201ed580010080c0130011e8804a07a9d4001001e0e4007233e1300002039b0c000a4d032800020879d21000134801e080098f168e0880a204caec00ba08000a3139a2080280800f0b08d27080e60804c0100ee848046082e4270008e88048,
  0x804a390018cc80260f1f10007e04219c00060ac5601000008803a0d76ac000808056390178cc809a08000711313d0805008002330084708024d1b7080084083980033040c46002ca03b11c02940831499000074802a0805dd300fa108004080906d00118880600821a310001c880260883f40010080293f0109bc80180801cb7000a44801e080013d0e34f0803009b190000c08002a5d3c3c8800602d93c001e0f1c50001e279abc002008005290217dc8028442884002c421dd400360810ec500076080044b5ad80042246174001819140c003e20e8980148035ce800920801f0f001c4c82ee0f5e2800b808dea55000048809c080067f0486f0803608048310052ec80200801343038024819e0801e0b00090880f4080467b0247e080aa08016b5008abc801c08027d1000bf4802c04894c0022083727f0006d8800203fbec0018080c1ff001594800a,
  0x22949400080e9a740034069a8c000c08008f9ad69048038be1704000a49da30002c01adc8029a047d7c029a7d9bd0000a66e91c001e08027c100a860803c54133800083da43800580800599008688800e08016af03274c801074cdcc006601caa000140801723034d688024039d90007803058000520801ad50446c4805cb54df4005a0804c9900a670802e716f94002408019c70054e4803c08001a500ef3480ae4de5a8004aa854d400c60839ceb0003e88124080268f0007508222080356f029c7c802a08013f900115880b608001b77100e4806a08045a30004f8800c48b8e0020a07887c027c52d13c00208f2dd4001e0800e950de9b8800ab9fc94000e080005927bc18802e0800b9b16ea2c8008080107b0241dc80220d44d8000c083289100036080380809301000410800a0297fc008008006530ee5948010,
  0x1d5d80094085890700006081be0555a400ee0a79880110080d2e90009e8811818000110800065146539006807a5d8002e080819d0043748090080629f00117c8048080349d000e4c800c08c5bc00620800c5b05258080220250140120307dc40092080b04b00399880cc0aae4000120800493b375548076080007f1ed71080320955ebb00001c804c066a74001808008dd14388c8020080a6cd000d34818603c4d8008a0dbf1c00722eb340006a1206fc005a0804ac500466880980809ea10016a880167e2dfc01b80dd1c401c0561d8c002a081799f000378802a080315d0090fc80123187e00024263e98000e12c13c00a037c95c002a080546100b5f8812208015f7034b4c807c08004cf11c2d4801448be5400062f28c800728d0f5c002e02fc58004208001df080026900fb0501101aca2c005206507000e6085afe300019c8010,
  0x80042701c5488062081f2e5000ecc804c0897f9d00006c804e080a5df000570802408046a90007c8800e0806c73000b84802a72ca48002203831c00060802e5b0341b8800608000c702fdb4800e0800493007600800a17bee4007408002f5083f2c81ae08000d305f208806e080011508001df04f13d02b0dc09bc001459d704002a0800065080024103f611003a078144003c0802e9700084c80060804a8f0006d8802608000c73cec3c800c8a148c000a08172330001808008080026900c010801e08016cf18f5548016b181d8009e9e484402320363180056218414000a2221f80198b513e8012e6bcc5401c2387ef8002808031090028c8801434396000640800f6b0091c88068081c9c9000158805a9497e400241319ec00220952de300001880261e8794005208066410003a8800808005d10120688016080490300816c809c080005358db4480020807ce5002960800a15d5b40062,
  0x80007108000b317ab01006a0800fbb074e148044080f41300031c80c403eafc006e080063d9af340801008a660002c763c58007e606b5c004008005650e43248006a026c00002080c6eb00013c80120ea2680072040c84001c2d25a400020533f8003001bef8002a2d31dc002208009070bd300801e08079670019ec80480c6ffc001e0241f80032028384004e084d91500008880520b6cc403a40a9cac00b40511c402140f0cb400188649b4001a585988001c08a42d9000060804e08037a3007bfc81f280eb60009842e4b0002a09c1c4002a1c4d88001808017b300df5880727901fc000a1e91e00020089e0bd000020802453c7f8001c0867fb700012080020409ac003012eec4000c0802b1300b554803a18d89000867f88a4027c08260ad0007ac80ca0825cf7000ac88078,
  0x3a3d400061df8c8004808004cf18ab78808a89c43c001e08004b100667880063d97c4007230e598007404dfe000b8b058f0003e03a3040046086e453000168800e0800dd31a44348058504c0c00260805615000b90806c0800df3004ce8802293575400201a08f40082086d363000030825e74a9b401c40908ed100001c829e08021f5000d5080020ec41c003c08058ff010e5c8018059b1c002208001c10800515009a8100300221a000fc68b998003c0802a13003ff080aa080089f06f6ac80060845fe90000b0801015e43000140802eb1000b7880600fe0d8001203827c00ba080378d0598f080240248d8003425920000960f4f5c0012080004f08005d504899100120a22f40002036448002203c00c00ae484b7800600815faf000678801a08004811cb22c80041e8a6c00f808ebea900001c808804c35c05f6,
  0x80006b0359ac800c3a8bc40014080074b04a12c80180801c550048d4802a041d700040093570000e14bfb400420385d0004245cbbc003c0808c5d0001f4800a0800191019500802cbe78d801f2b13c640166b4b83800501abeb8048a08dc5a9000024804808001cf057fcc8008073f940012059d80000408358b10001c8801a020ecc0016089598004808005290033d8807e080000b080025787b43d000e0801537001ff0801205f6ec004c05fc7c007423969c0004080042d06384c8024080034703513c804a08035c3000db8806402dde0003827b510009699e3e4001208009770035e08006170014005a08006d91443a080d216351c030601aff00052269fac00060800e17023dc080860800bb903665c802808497170001148072098700001a2d37fc003a564468000c080184d2040c08032081b6a900037c801c,
  0x802cff0151b8802254df5c0030080015d0adb74808c69b5cc001208001bb008a8880360ecb2400160f939001ac0812fe50015f880fa080025f00d71c811038d364043c992ae400201b81a400120803dc10006f8804216cc34001c499254015e0820ba50001f08042080332b000cc4802e10e330000e1469cc000c08009fd0027c4801608002a501c350801a080023b0ccdc480160800509191a90805a588c0c00120d402800b4080002b08c97080480800c7301ffe0803ca64d4800324d0d14001c956184004a080092500414880bac7d7dc01540800f6b1370dc8534080266503008480d427bbfc0010a5a19400a408008270038b4808208001d3095460800208000890355f4803a080642b00172880440979a0001608037ab000684804808003c7004b2480bc08084ef00037c801659f280003c0221b8001e04a6f400183522fc0054,
  0x8005cb6236cc80b20801ad704023081820801159001b2c82d40800f4d00cfb4802602271800b2080067f06608480180846ce70001748042080229d05fc40802a091b0e100003c803c033b1c005c0800dcd2dfafc80703b7294000e08040b1000440800a0813c99000e94805c080003507ced4803c911c84000c02a25c002426c5cc0024080085145fdcc80880800095018eac802608005c93ac3b8800402db1000b60800f1702879c86be1580880096081929d001be480e00dbe44004c026214000e111e68000403bca0001e94c3a400540801073001e9c8008082973700080c801608054fd00444080380c60d000060811e9300013c8006043f5800ae09049c00a603219000120800463004284800629b6e0000e08a65cb00004c801e9eedf8002e080221b02bcec804404bd7c000a086a3a5000030803208006fd002adc8016080092f00a80080182391300104,
  0xb9898005408018fd0010b0828a07c2ac00280800bf50074dc803812fa34006c13016c00a20800a7b1df740805201f22400421f20d8008c08005e709d1008054161de800ac08000ef080030504950100060804f7500b87482e2192ab0000e84e164003441facc00320808ce900dcd8800a045a5c002408086e900120c804814fbec006008149990002f4802c0e5bbc00420801763000ac08064080314b036eb882be08010210eefd481f408003370058ac800c082443900007c806c0337340004034d340008085b265000044802808e276300002480d414a314000a212e80002c080103d005be88060080fa6d000188805408002ab01b040800a23991c000e9e8eb0003002ebd0003a359f640002080082702df28815408185ef0002d0802c5e3a68004008008ef392148805c0566800004080026b006c78802408006df00a7d080980800d3d0094008066,
  0x80114500f3f080320baca510000048010080f001004644808a05521800500a13adf000008800c0800e71007660804008008bd14c220800608249fb00018c80ae0a1778003c08001a5110ac08096080adff000234802c0802cdb00671c80a2089a7ab0000f880364e0dc400100800dbd030e348044022364003440524c00360800095080010d2b83f100740abbee9000008801c08008270da4f0801a083bae300016c801e2e8e80002e086fd19000024800e0806df7000368803c0a1350023408207ef000ea880420809bcb0003dc802e4d29c8000e0801de10502dc805e8e917001a00801369000d10804c02266800247e0090021208002dd014014810c295cbc0036b80938001a05093c0016080146b027a38800e87ed0400be34083000aa080b6d700136c80400800f0702ba94807a028f78002a080085300de0480060801837005b488064080024b006240807e0bd4bc008a08016b50080d0806c,
  0x80037704bfd8800e08a8c590000ac8006080399b02077080221a394c002c02a484006a080030111aa208066080f07900038480cc02e71c00e60a00bd5000010822e0bb4fc006023db3c029e08006f700373880480f0528001e3ebf5c000c080011504b50480ba08494d70000c0800c0b6b98004a179ee4002459cb6c003a083ea950000a88072080c46f0002dc80600ede94000c08001bb08001c10124450044081018100352c80703ae594002c0803a63000c7c801ed35ee000180800a6f156b5081ce082b6af000064812a1000049151500800219652c00286f776401920803b7b005148805c08004450452f080463c0054000608000ef2bf188802615d604006608000290a636080ca08011c3007d1c803c08010f31109ac806e0271480046080207d002064801a038ae800c40800133071a90801a080007108000b5024f2d047e0666c0005c680ab800100801aff0051a8803c,
  0x4e8310006e08001bb02eff481021a5670009a0801877002d5480b605e93002d40802ecd01f48880180800095074988823c0839a2d00016080540b1ffaf0000088046080247f02549480020800511337f48800408002c504cce08036080022d0690fc8018080157d01e9cc80320bbfa000340841c8003c0802197001440806c08005cb00ab4880d4d42dc0001c08017b300b268805c0808563007390804ec4e19400423858d0000c02ec4800ca080d157003fcc8224038eb400fa450fd801521157fc008810b44400360800641003d08801422aa80000427d638002408002959f9ab0801a06290c0004080102522fdac81b037c224019e083d78f000048805408000bf04c7d0802c08100b5003c98802e0800fa300903c803e08068d7001b8080661927e400100809e33001f44805608003290fe1b88022080013908004fd022bcd009007b84c001241f820002c0800d1f0014988028,
  0x80c0910002c480200802ab908e0e480ac080005908002812198c5019a3203e0026401b6080058041418000205f8c4014a15d690001c08001af00e3e88006080b08d006444801e01eab0007a25dc4400640800af1922a34801e080176304a8f880500800dff78255880fc081aad30021408006080143b0851cc803c13943c00160803a15008430803654e1cc00500d781c00e42097a400280826c1d00078c8020080c757000b3c808a03f298002e082ab3b000a5c803c080008301e63c801e080016f020bc880240cec4000ba0233ac009e08003a904b1d08070253230017c11e478018a0b5e5400f85e6c3400ac4ed92c0014699e9c00ba0802ff90008c080640214f80002080016701f60c8028c852cc002a081cd93001bf0800e080058f023b34801808032ed00f30480640803235001944805a01ed38004e080fad90001a480120806f4d011ef8800c,
  0x801cc9038edc80ac0800c8900491481e201c6c00024135128003414769000601c4f70000c950358002608093d7005bac8048080009d78c01c802a4ed7d800fc01a390002e0800f4f511a94812e0371a8005808042f10046c8804e08dfbd900002480320800a7f01098880420803c6b008d348010091483900003c806cd0ea8c01b2160f2801c810000890800097025389002a082682b00026c80902036b400d88d11d400280800c25001be48026088a480042081328f0003ec80d8080150b0010048064080446f005a3c801e080035b006cc0800c08004c708aac8806009046800ba10e3e4006c081f213000624806e08019a90527c080660408640154036d2c00a86dc5e401140c6c84000208013671487f08052090d8c006208058f90007a8805408003012c9740804208001b700d444802a080497300b03880ba0802fa50a87548028023cf400140801b910009dc8028,
  0xd0820400860eac10004008001cd0aa8b08056080028d005cd4800a08002e700e8b0807404502800183a5b98002a081039100076c807c0813625001254824c0555e40006082a76d000138801a08004e1054284801c0800c6d0211448062080666100bd38802a080094f7b169c8030080006702fd648058166734006808004ff044d34802436a6c4023e080026500d56082880802fb300cb70800e08011ab015dac808208086cf006210800808005ab020860802e080e71f006f0c801a08085db00cc50801e86f2840024078ba4001e306470003008010f11e80908016080003b0db81c8098080f80500030480120d0390000a0800089080008b3d4e75003e644a20004848461000cc0801d871803c8803c080411102d680800c05cc38001c08011d7000e708162080057731ca1c81e608002f55090a0800608002510103d4806e0560780022080059900a68c800e0638d8003c0801aad1418208060089ba000a2,
  0x11d63c003204dac80082054624000208002e776f540801013f920003c08000ad02b3688054080139d00558080500809b450001a0805a050bdc002e0803199000e108036080a1a5003a14808a04b270026c070d3802040800eed006350802808057a9028b608014080273500212881d80800e87013e488066080317300b9348024189684001a080939700040080100800b9b3c8160801403ecd8000a0806703002c4c803639c978013a0800b290099c480ea60aa50008e09279c005403954c000e08000c5080022d015dd1004626651400242660ac0042113a18007404baf000b80800515016020806801ae90000a6c132c00980369d4013807bf8c0346a32a50000c080079f9f7818804414c8f0001608008830a79348002084320d000080805801e390000608037010035c48072080032908006d9007aa1005a3e298c000801ec440040,
  0x8005570048e4804a080025f046cb880f01cccb800f408000df08003ad019801002476cd58003c6af44000320ef7d4001cb34774008c08011a5005674802aaa41a8002208072e3001c14801e08005d1007e48800c080166d00d7a0800c0cbb9800266cb2f4001c08018b907761c802c079564005890ac2c0018083cbcb000084801a01e3e8005e0819b97000fcc806064a15400080c2ffd90000048016036420005439a218001208002f5571ac480420801b9d030f30807808016d32b5d20800e080db67006c2c805208034970016e080121128840024080b28b008b8c8038218fe400460800fbb00973883322345cc040e08001f721fb38805a08039eb00c3dc80be2ddea800260802a5500326c802e0deae000ea081259f0006e4802a0799c8002a08017e100492c80120803581019c8080085e2430000ca2cc68000a03daf40008080017b08540c8004,
  0xa236c00480807bef00ad34800208007d3b9a5688066102c040064080467b004a9481b2119240002408003df00d38880301f779800880805e2d0118688018035d480006080004f120a74803e08061c901fa90801c080045db34fd8800e097f9c00060813045001550802e03cd2c001a0b0360050e0832d3d0002dc80f808008cb8aec5c801c08b86c00360803b5f0243f080240802e25090c188002027fbc0006080b37d001508806008082f90004b880780801ad50015c8801e080138705b8dc80040800f4314fa248036080290508344880b00808365002bd880040a9e30001e080d6c70024fc801208006bb1e06908020c96f10011e56f91c00500a577c00b808005fb04040480301f8e34000c080109d04206c80c622fce0003208000b3080012502d8fd003a34879800420801d53028c74808c218c5400f0080428901cb7c84d4637694002a08054d10007f0801048e7f0002a,
  0x43ea8003c0800c1103717080120801b05000ec4808c0513ec00120800dcd02cbd08010262770001401da980030082b5b5000ba88030080af090037288046080013345c1448012081564d0005e880f0c426780074105250002295544c003c08002d71147ec801a1a0560001208011a7012adc802a2aadf8013e8f1bec0066080070901376085220809a5700478480100800b890037d4802c94da340024180000b5bf2ec80e208023c5006108800c08000bf0a800080420805957020acc80320808321003118802a08119ed0000dc800a0801471083a908054bd1c3800121f899c000221cd6000120348a400baaaa26800341852e0004a08470bf0000c4807e0801e07009fb08082081278b0040ec800208003d701eb48800c046b1000100816fc90002d0802aabb514003c021e04027c08d61cb0000248318080025776983c80720803db5000fd8802c5c3f60000a,
  0x80092300a0688042068d6c001801c9d40036107808001e08000b306f8dc80361db0e00006094971900000c8098a50014003a0cfed0005009a43d300001080160804d9501020c801808011a50caf14809066c84c000e6d1d88004e3096ac0046080007108002930e547105180800329853ca0804608016c300bfdc800e07e9880046080193300147c80980820509000a6481ec7f7854006c08081a700f4c4807c08d833100006c8006080006d081df8802c05f1700018180002b1bcb8080220c5334003c08038ff0008f48012092d60000e4edd6c000a01ce9000180354c0002408000c1161448804208000d30137f4806202f690001008022e1005df0809e390c9400521b135000140215d800240800755002bc0805e2cf7840018423834008608195070006c882b00856371000078843202af0c00362aed780002080325900067c8016,
  0x80bb4f0005a0802a3e0cac007808006df002784808002fbfc003a080732101450880200c18b8002a080215900ac64800a080a3fd000240803808000ad024910801e08002a512efb4800c080151101e79480040814e2d0001148116380eb800064364a4002e1036200080024e6000b401c498038e57df44008a080380502e428833e3e64bc003a08009e30377b8800208005cb002cec803008069b500f1b4801e08312dd0006588064080a3e1001c5080020800cb300521c804808136430005e4800c08009c7747fbc800a08448eb0003f080262aa0f4001e4da1180016128574000e0808c7b0006a080280805bc90209708084084deeb000258802008daecf000038806604de3c003a08000bf01a6b8803c08006110def9080260807e55000334809469cc6c00380800fd3028d1481da21cfe8016ebd373c0168045eb402100212a400f608146870001c080060800c110162148046,
  0x7b429c00860fbfd80120063f28001c1e348000088f4290002e080067f01c82480540cbcf4009c037ac40032346730003c64902800220980e3300000c801e09e628000c6e58c0005008002a11f50e080286abd50003c33a42800360545dc006e130370001e0c1f5b500000480640265ec003002bac4006008008bd75cfcc800c072a7400180c6cfc008a7eaa70004201eb1c000608002870a3b00801e08002bd0297cc80300802b55075354803217bc0000600800a8bae88c080160800c6d00bf0480200ec344001001f9bc001e123fd8000e0800935011f548028744eac00d2019a88002408010210c94208584080067f50ec188036081d6f90000d48010019f8c0030080ac450019d480500f3d0c002a0860359000208804608016ed027eac80e4080cae5000894809008000170ca59c8012,
  0x80013700e420800c0a00e430000088076446d6c004409b7dff00001c808e0805c29010c98800252add4003002042c001ca511dc003c0800a3d0079bc805408000e901cc5c805a0dda78007e098e34d00000c80360802f7d008fa0804e0803067055974801e08000c70ed468801e249bf401f20b93b8038a0803e6505f874813e0800d2b002e0880326270d400120800b93001c70800c0b3660d000008802a420b7400240800fa300c92c801808001bbb106748088080240b00d49480540800de700d704806e185ca8000602150c002a04e4e800580803d970018d8800c0cdcb0000801d06000760800373025254807a080002f08000e512cc8100125b279c002206f258001e120b34009215cff800540d0a50006c18bde8005208c0bab00006c80060d27c8002a080038f523a64803006abcc005c08000e95b44ec811ab2bf58042c37c2100046,
  0x801afb1bd71880488970b8001c108a5001b689763c013a13de30010223aa34008a0be258001c057b400074cacfb8004005266800740801e130023308010132bd000260b15fc00640800e7503a01480060ff45000544e37c8002a0c36cc00180740c40012080094d0357608024086eea90001c880ec0800dd301bc40808a080a291006b84800c140bac00ee08002e308003df00673900e60801ea100083c84ce080563901fd30804e08112910015a4807608001a5140f58802a08009f55c94b480320e5e70006411311800081a8af80016082077d00083480840806fd70032ac801208016af0c7ce0801408014a12675c880160801b91099f54801e0804aed00033080080825f07000140802808014bd001590801e080010d058fd480620803a2700c3b080a20800fb5069604803c080a3790020e4808a080567501046080520800bdd1caa84801e0808fab0003c0804e0800593002ed48002,
  0x3778e4006a080262903615080620803b590015ec800630aae000060800c3106bc9c807c0803b23007bb483e40801ddb0067d48032361370001e0808b07006464801c0806ceb003bdc8038085950d000074802e9893100044080030100693880040cae60005008002570f9440800c080149f002758800609f0ec003608002b300895080d2d434dc005e08017b31d0eb0803808059db0003e08030080f067001480801e0447c4002e4183f8005c0800175109690800c0804c7f021038801c0800067302fa0800c0800283038e38842e06fdac00d80803ea1000a0c80100806947009e7c805a1074d8004208003d7272acc80020561e0005a02044c0030098ed9d000014803a0800db700721880021b169c004e5ee00800dc07a880002a14cae400022da4780082080019903a6bc827ec9c778003a08045c7041e2c802a5c2ce000200800ce30027a080600800581006f208054,
  0x304a30001608077b300ff24802608039830003e8801618b4540008ab0f2c005ec5ee60003608001910bab7c801e080ac9300049880660f477c00e025039c00760800a3d005c40821008003df01ad6080200801d8900ec60808e08001f3058644805608005150467a8802806df38003e02dff4001603882000604fea20009e089299500001c80dc69f4bc02d20802f81000b68802a080345500a7ec80488378b4001805e834001008006552d081c80bca63964003a2d7f08002a0801db714582480a816e1bc000c08008f904abec80080800d2d008b4c804002f6dc003861bf34000c2072fc0030080819d0009ec800c0800259044144803c6debb4004c08034e100bc64801e0800b5d03b2b080720800b9b2caec480029efab800b2057aa400d2083313100012081561d666400d80808d5b000d5c805a080014b0aee7080500e15f00036,
  0x52c8c00780800281ac2084801208282230001e080207467e0005208808f700006c809c080072755a3ac801e080357d00133880502031b8000ca5ed700010080015d3fb19080021256ec003c0800a3d0032b480280803761020bd48032094700001233d6cc00a00db60c01a02b57ac004e01d840040c080031306bdd88024080063d0766e080384b84d0005a235334004064e7ec0014083a6b70001fc80040c153c0096080006d1af820808c67f568002e091aac00620807dfb0002d8801c080658f004830801421e1e8009a03b94c001a0803dc900da2080340800377070ab8803c08004ff10758080560866eb700005c800c19e3bc001e080004908000650f5c8100040800ed511422880060808edb000a14800c080027708007c900617500440800a6100826481da0802ed3009a7880460521940008aa380c00960803b810004d082d002fc30000c08f9c80024,
  0x800fbb00ad3881ae080013d080028301e085021e05d1c001c2054a64009c0800e2753ce9c802a21f0100010080127307cd70807a08012c104f54c800a0281b8001408000bf98a62080180804a6b0018d080280800233080042700a9e1002c08004d50457d8809c08004936bf470802208b5bd7000024800c0805f3b001eb4800c01e84c0008185d4400a20dd938004608b14c004e1199a001f285233c045c09878b900000c80c60800943002da8803008002830080e8807808051a70017e880c203c5cc000a9c59700024832cc8000c0800a7f0118b08014022d48003a08002691d2a04802002f20c008826c73c002c0801085001c54803008046cf0003ac80360800e09487be080060270c400166026e800620a1e587000014802a08086090003b08024080025100b318800401a34000b02037e0008e038a5401080801ecb0285cc81d008058f10005a482d015f1b40040,
  0x804e050005b88024080022d038220804808273a9000330803c080f6df00442880bc7608e0000c5ddd0800c408000470e2140802010000590d4080800c05d98800480ed458007603f42c0002081731b0009288022080150b0996fc805a08079b70003308042080025f0482dc8044039994000a08004fd05bf50805a080594d00875480e4080683f0044ac849208045e3000ff080c2080169f00187c803c038564003c0f9634002e0802e3f0196e0820c025d18000608c0d21000014803a1c2b88002c08142a90000b080162fb59c0006080001308006070bac49004a0498dc00220800ae51bd260803645851400080801357000e9c80ca08133810006f08030c2c3100054080cb29003768802c085b1a5000290800c08025bd000938805e0800301009a2c801e0c4620001e082292d0000cc800801c68400580804121003ffc805008000df278ddc80821da24000f8111910002e055f2c018e,
  0x6538800200b6708001c080008b514140800e0805aa100a8148090080011b1ee30c801e08019cf098ea880ea0800fa707d9148028318d74004846a7b4003802af1c00460800859001ba8800c3bb38000a8080267b011df0801408010af0057588018080025f00771880720864567000134801808378470000bc803a0419100170021cd001080801aa701e2208316080008b0622a4813e13f6c8006e080181d000fdc80461918b000140805e27000938803608003a90130dc80b803beec001408002390114dc8006080031d3643a8800a08000df08942480140b72cc001801aa4c002402a76c0082080388f03ed60804408039cd044d08804c111b40009608016af040c8c81b00800517592554827e077408026808007e160b178806808b9b75000098800c08011ab0050008018a510f000b486e01800060803a51004ed480160800373009090800c08d9c03000018803894ed780040,
  0x80346d00048c81b65696b80026080015d08002cf01450d03042f81f402300378ac0022080715d00786080740800067030f98802220f154008c4211b40018748ae40028080061f00b4e4800284ed88001e5a745400540800c6d00c80c8018ce46bc008208012d1028080802a0800aa9079824801838fde400240824c4f0006cc803e08031d5000c28803408000e9080014b011eb100240801df9012a98802c080adcb004630801802ef00001e082d2050000c480345a8d54005c080062f00918480160803b7100076880600a219800660802add01b564801e0806673000630809c08039250401e8801405fb1000ea0c992c00423bf33805fe05c7e40002168388004e087577b00002c80760b62b0001e080064901ea8c802008268b50001ac8088080570100135c801e120be8000c081330001e6a24bc00c208011f53b513080360800f4d0027948006080273705b6e88010,
  0x93f9c300000c80307b7bcc00260854c25000038806008001f3091a18801e080259d000bec805824d1f4000608005f30057908048025da0008a0803a63009264801e08010a300a2f0803c081eb8000c08004c704d1c0800208c92b90000748016080074f0093f0805a08020ef09219c8032086898d000068812a0814c81001b3c806631ee88001848b928003e0800ceb1bedec812620f0200406100001d08000fb1884b5003608009f502b33880064fe834002c0801d39071cbc80900802ba9000ebc80100800d1f00110480200800c071a91a4800a08003fb02f85080900a77f0003208074b70005d4805ad87058002e08008bd00549c803006945c004a02ecd8004e0804067004c7c807001fd34000619dbe0006008000ad024420801e3196440012080321502a84080da0f8ffc000cacfda400100506940002080470f00f910803c0824bf50005c8801c080003508001c10ac561003e08769c30000dc8070,
  0x8007b509abf0805408002e3080050300ce29008c2c2ed0003a0801c3d00114c803e080329f0052a0820e8c89bc002a3ba87000120800f4d003084830c7a718c02106fee8c0096049ab800d40800d1f003d40804647becc003e80b65800280800b3f058968804802b2d80008092ff410000388042059fe40024081ed0f0004ac802462302c000c166cac003c080069d1ead748012080024b012200800a4dec5c002c817e44001e05c7b80064080685d0008108074080016f173e28810201d2e40048031b640034080055d0282248056a7e000005e02535c0074080007108001af0f745d003c060a0c036006b2fc02be082142d0006e8804c144c90003c08002ab0bfbf8802c080092b5b46c08040080aa4d000e408002080003d5427ac807208018490137488028080011b47fb6880240800fd10012c0806603420c003e0802629000ad8809a08011392465f48018,
  0x32624004e0805689001dd8803408003a90079b0809638f4cc001208001d300e4c0803c080188f007788821e16703c0028080db430015fc80601a4e34003e081514f001b8080fc081ff19000cc880280808243000228801e080f4a9005a248002080b07d009ab88004085526b000270801e4c69ec00140809aff0052b480063119800004124668001a080016f03f424802409455c00e434d47c04ec3fb79400660800a6f0032508004949db80026080010d20fb6c807e077fc00034080002f08002230e90e9001e08001f7927444802a08019450186d880120807dbd006b1c8044080018d00923c80840c6fd400b2029a30004a0801e2f000af480280b0d8400260a6400001e12b89400040f534c009008001252f5df4801e361f20004803f9300054080e995003fa8802608006a300250480640803325060bdc802a082a8390000c080784af7f0004430ae98001c,
  0x8023a710cf10824c080050324e6188040027cd8000e0773cc001602c3d0002a0802d3b0535bc803208061570008a885e208173d5000cac801602d52800260297a400480b0aa400160800fef0f6f608008085fcc5000230802808010512e8240801e0dc8fc0036125c8800120ccc6c000c78e514002642fc50004c0b8608003c080df3d0013808036910a1c006208002ab00677080ca0a829401ca08e2380028051b58003e27ad14004e0803ee10224c0801608552b300009c800208003ad00ecb080100800ed5075210805018f1f00004106548009c0800e27108e7080840801271000d6880660ca98c021201f868007608022db00138c8048080040701e9cc8062cabd2800a608009893a92cc80fc080e851000a148030555dbc004a0800abd9b1560806424f2b8001a08000fb0800115013d15003c0bbe81f000004805a3ece780072,
  0x80189b000a4c800a249ea000244d8c08003008005e7008718801e0fe76c002a6385f8001e08012bf00a01480302611bc003e081e8a5000cd0802865fb80000804235000040f6ca8005008083b9000fb8800a08f0940006405468002a252894003e0801837005038807008017090050e88042120a5c008a0884fd1000120801408074ab000bc8803608024d7002c54801c08023290336e4803c3a67f400a40cbbdc002408051490179bc8046080001708000e517e80102c617968402f26a20f000a43830c80010154e780008081a69b000178800a080ba79000eac800608001eb4ceb58802c028a20000a1834740008066904008e1ab4a0004e0232bc001e0800167712fc8803214495c00340800a851e9f84801a0805bf1001f58804c3579f000800805e2d017f9080ba19fcb40090bbea3c004c0800b471e01ec804a,
  0x5568c005408b8ab300002480680af5ac003c08006f72b5cd4800c08cfe400060a0c300022082d0cb000414806c37d1e4002407ae14009608011f506276080f0a371c000d42d1ec8006c0802881001c40839c08034d300092880642d7d400050080e4d3000620800c11dce8002808c4831000018804ad9db84005e1bf228001460254000122a8834000c180001740f0548070080051508005bf00359500080800083080015d0e85ed001008000c70800125176e75006e080076d67f8c88054019930001c082875700052880c6080006d08001615a5c7d00020800419005d98806409d620000208029050016f4800a6391f800328b9874001608001df021bb88042080067f0a0104802a080922f0007e08048444f900012081b66d000bac80380804e0502c13480c062ed1400fc180604018c31100c058e527bf00022275364000608001c9012fc0804e05af240038,
  0x15db00001403e2880004180570004e02ef14009c736f8c00200800fd300c5bc8124073f5c05d80333bc006406c2c400a402ba24001208c23ff000050802808004d50e7cc0800c085d4190000a8801208038cf000e4c80020809da50086008016080c12b00024c8036729288000c052e9000660854f8b0000fc803ec86bd8008808000dfae6f7880325429b4004e0803be3000c28800a0869e0f000054801a01baf000060805fb301598c804601a298002c126940003008016330099e08030020800008e0cba6c002408242b70000fc825a0800199ac58c880340800a6f94758082c408004fd008fe881fe326f7c000808013ff0290d4805e08009e303e190801a0800abd09f54480720800053043478800c0807105005e00803c1a5588008808001f30171d88068abfde8008a08000df2d7b64803a1bc7e0004408011ef1421d8800a0534240060,
  0x27e3400f015c5ac000c08169e70009848290040ba4002204129801320808cb1001d1c80540802db5000624806208088eb00b15880cc64ad50008201b75c00ea11db8800962749a4000c131154000217cc900012051914001e3353b0004e092f0c0124c618e4000c08000a303345c80080800b931406cc8018c9263c002207fbf0002a0844b4f00030c8020085a53f000194804211f3d800904ce868000c08029bf0da6c0804c0800035080011922daa9003e08078530007dc8394086ad2700011480d4080091d001fcc810208128110000f8802a0998cc0046081a705001158804e0800185080038b00ffcd00a20800dd506baa8802c08000a3090bc0808a0800c070031548060080227300677c802a0801f3900084880640b33d0000208018c1005f84803c0805873000944801208000d3080065b012111001c0ce89800025a66440036475408009a0800dc951675c802a,
  0xb2da80046080232f000b94803808002930902548054080052700398c80302dac64003a3fedf0005a0822b1f0000b4801e080025f0148208500092fe001ba0805f9500660c8014081415500028c8046155e68002008049b5012008804e057344002a08002cf080067900bed900240fde80002a080079f24f76c801e08001c1007d90808803ca200092080546100179c80040811ea300093c8006080003d1409b88030080a793007ba8800804c478000c08027ef0ac220801cd57c08006c08018711f58d0802a0863df900003c8086086c75d000070802e3dd5ec01d608000b3033b08822e0813561000a2480b8080abfb00107480a8bad7f401620800c070179b8802c08010af01bbb08046891c0c002c08029ed004b4c80fc036ba4003c08014710f25648064025494004a080008302eac080960800b650d22cc802208000bf0ff2108060080a32100039080245a7cc80056091874b000014805a0804fb70041c8800a,
  0x3f156c00020808b09013b4080d0182a6002c408010a31f1238836008000c70c5a78815c446ee0001a08002650083e4803c03d9cc0004cca23c0026cf1ca00018173830004630f84c003c0847f69000054800e08025b1007bd080844725e800364e90ac0018ceb2a4003408046c7002454803c02b5fc00140800f170032b480120801f5100080080040802bcd0b7a08804208177a70004a4804a08003a90144a0804878cb30002408259490000c880760800b935a897c8032030e18005a6ba644001802fa3400a66cfcd80068080071f15782880ee080028700d50c8516080970f00c2d080a80800ad90df020817c08018d7001a1880b408008e10cd000801202ed2c00400804031000d74802608000bf0cd730803008033b90739d0807008001fd188490800c080f3af0005e8800c02aa20005408003c7a90788800e080cbff00101c8006081de510000b08016373d04000e,
  0x1f8ac00a6081124f0020d080ea0800c6d00156c827005de3401f4080377505129c82160859a7d000088806c08005b3017570802204746c00060800a75151da080120804f2d0041f480020807d3b006ab88094080463902ac308002beae24000408015b500dc44805055772c00820801a6b00eca0802c080055d004b6880103dcf08003008f64b1000018803e0804a81003134803a61b978007a0858cab00005c816c1a1474069e5765300012080017b4f3f1c802a1f0e88002809f2580014080021d0d34e080480a3714500001080400d491000186a76a0005c08020fb002438800a08003fb080055d00635500322cdf7000a00806b11000510801235139c001e0800e9b4d4030800c01be880030082c1c70000d880380826d890000e8800c68e39000180815d630015a0800a136854000608024290b5680800e7c75c4002406a70c007608002879ccf90800e35bacc0028,
  0x80bc1d009d80806c08041330199c880560803bd100196c816c08004633bc5d48500080019908001b1014ced0016082952b000528804a080060d01b764801822b89c002829ed7c002a080f1070011d0801208000bf54708c803e3762700022080016f0357e48008730ff400060811b31000fd080107ca6d00056b734dc001638e3080080af36d8016c0821db7000840807808010f351af50800608019c700f30c802c080420700bc3c80360818841001a0080101e7c20001408020ff00378880e4081810300017080100801cf9000d50800608017ff0022bc82d80557a402760800883a88588805227186c001a08013df00d430800c3abce80010035088001e39a5fc0090080552b02f04c801a08146690019a8802a0800dbd147cec803a08004bd0e5bc080b4080329f000978801e0a88fd300000c80380800e170028c4802e080285d002490802002e75000dc0591a80008080148d1f5d88801808637af000038801e,
  0xb4a9000606916d001d40c84c8014a080080f15ac4c828201a770006c080025908002b300a14900160800107017e44801802598c00180e415c0036222660001e0800185147024804e08003d10244c8801e080100f01098c803c0876a0b0000b48044028484003608015290026608012080595d00292c80cc0816efd0001dc810e04c80800f40321600002075d6400161f92900042080249b0b6ebc808c080240500088c800c086e53900008c801e05ca8000286d96b000722e3d4c006e0449b002860800ceb0a413c835608034010043788028085f4c70001f8801a0252c400120f74b00048080151f03b380805e080009508005570217d5001e106e78001a08019930157fc803008018e5005e34804259bd300018084019900004080040832aa300040880080801d9512d1a88016080afcf008ed48006080260b005310803e0acc2400b8b6202c0030080d4270008948012,
  0x62170000a08358af0000e4809e081a5430000a08076080dc9f000e348054c8c19c000c08045af0097ec8036087fd170001388060048d08001416046000be0d0164001808000bf08003fd01796500680814b490003c4800608032f9003f2880280fdc68002008009ef06f608805a045c7c003c0a015400520e46a800620802d4d093b0c803c09c04e300001480280802a2501f734802c7703ec0040227184030608006832a76688320154f18001c08001010bc250806208208b70001c48022211668005c0b72900046043944001a08312e9000050800c64d288000a084cea70000e4803008242bd00030c807a02b7b000600800097080047f04247100160937d4900003c8026029a88001008037df0033a8802c0432200010080189d014d00808c21812800242fa9e0002837a55000140815ddf0002a880ae0801741005b6c80d60800dcd015d20803606d9ec0002,
  0x34de50001801c2c00056d4d1fc0006081178001208012710da45c8022080c731000ba0801e08005ad0a1d0c80080800167116d048012441ef000360803bb9000524802a3c0e3000a642ba6c000e0845f23000068801c080018508003fd03d051001a08029d7007acc808411696c001e2d2f08018a23d65400e0081205b0004548028a7e524010808003131aa59480c8036c5c01c8080010112337c8096080a4ad003158809c08001b701b320802408018df002198806c08032ad01f780806402b66800060807663002a3c807401a02c002a2b2830000a53bfbc00420800c6d0e767880360808a790034a4802a04d35800240800c1100b3108030022ef00086087ba370000a4809c092b51b00001c82320800aa9012c788018081c001000af880b4080032b0122d083aa1098c40030ce962c0072080028db41138801808001df01e56880280829c990002b8808c3187000108,
  0x801393004f8c80840fefc4016a0935e8f00001080065d088c0036080092b87c098804201fb04005e0803ebd000828800608d5c61000084803c59d1ec001e0803e2f0005b8805c6040a000a2080051789cdc4822e08000ef09740080344f9fc800020805dc7000aac809a081d63f0001208072377ff400061766700038080110b0bcb00827005aa60016e107194004c0800a85196e3c8020080538100c96480660d03a00004298ea800420805fc500042c8012080c9e30002108024199e18002c05a01000280802aeb09a200803008001c195cd60801801a0d0003208826d50001348004087464700006c80420800eb700b28080440e08d800c4adbef00032bfb96c006a0825c6d0005e88260080f599002668801c74e140037208004c7002f04815695af900108083e95100012080380983de700001080780801ab10380c080060817b9300224c80120800dbd0097d08010,
  0x800727009ea080440801f01002db885140cc27000c810402000a6080401b000e1c800e080038f1fb608804c0804e79001f20800e03443c00300800ef9012304807c080215b0009e4804e080f8ab00099080080bf90000220ab35400b00800eb7067c64803a08000df016ae8803e0ac7ec000a31b8e8004424187000180d012000240837f07000088802a08b11c900001480ae08001c905b168806a4836540030019efc0014080b01b0008e4802806294c00ae080337f000ea0831894eed002b224144c01ca080b89300a6e8800c223a200024367b5800661076cc001c0800b470071ac802c360bfc00a8083acbd00007480060530e000400d42e0000808064490009b0803408299f3000a9880443726200004080091d001ff8801806c288002a229d0400020809bcf000f708088080092f3a5e4080140803eef047ee880be2ac51c0078,
  0x807d39002880802608177c001c796e9c00c8082771b0001e48010099d4eb00000c802c080151f002744807c0800b1b00a2fc801e08010fd019ec08006080006dcca404809808015f719eac4801c082532b0001d4800601cec0003852f850005e082265d000a5c809207567001ce0b551c01b603d888000a08003e50c70ec801e08208e50009d8800c08019991c7b80805aac7694008c0813d5700073480de09d88ef00000880be0816343001a1c800623451000b4539508002a0278f4003c08008216e628c80260800043080014bcd4ab100580803bd102f7c0805a080063d0085148024047364008c083f0cd0000d481b4139854000c04122c000c885684000e080611b000d788028a493e800060835873000534801808000e5018b7c801e0802e03035d3080d8080969d000900801447fd9800880750a80008080c3250001a88006080431f02ea1480e208028490444a880e0484ca80064,
  0x4a0eb0004e4e639c003e07aca8012c080015d024b608148080170f00ea3080a208044ad004ecc8006057a8000360814e4300024c80bc0817c8f000b84802e033fc0004a0824151000f348066080016108002ef0102e10054081a69f0000b880100917e8004a0ea9ec001616d20800440800407067a30801808038d7007ae080d0080474d005a008080080042519d50080ac0800757009b2880de080b07d0002f481aa0197e801640de070009a0933b4700002480020800727048f088012630dcc0018d333040030080138717992c8012090cff300004080040800293012e88803c0801b650d6a4080620a526c0210149284020a1a2318004009ec88007403caa000040802f57003c488042080158f1bd9ec800841f5f400340c141c0026d34f30002e0801b2f01059c806208122e7000ad081720803c0d007aac812809380e500001c801e08051d3039100800408000bf080043f0336d9003c,
  0x80027708509880fc080690d00234080c8080127103157080280800dbd5110e08014085684900021880160804bcb03f7a48014035c5c00540d97d4002e0800cf755236080bc0810675004148805808003479f517880a841074800a4080157f00616082d00ddb0000de03f9dc000a08042d3027bd080ce08001330e0e34800a080817d00d980801401da38002808051890006188032080109d006a0480646fb1fc00e6568e70009408007ed0027188024084b32300036080740800989009bc8805a0800d1f002314806c081a1b9001c64802208011631f6638809230308c00840ac1d400c609c2bcf0000108010080009508b170801a080248502d424801c0f48240006459588005628d78c001c117e64003609342270000188026080083f02885c807608605e9000090801e4a468402be070008000e08005ab0a6024803c2280f400180825b8500009480403020ac0084500a54001e,
  0x80082714bd64801a8d5518003c0800239082f00801622cfec002a1cb480004e080aa4700027c8044055ec4001e2661a0000c08273ef000088802a02a79400ba70c4c00076087234005436bc340044082bb9b0000dc8004080292300078c8038085e98700008c80300847425000124805a081668004c08001b7080023302e5010006080017508514c808c3cc9a4001c230b74001404e4c4004608053470005108032081bb8100019480ca0800199008e088134d30a50017e080038b00e934805c0801cb70884d4800a3cfb58004e2a2d6c002a0b149800260800d5504d24c8048668c24001012680400021437c8006c080075500680080e2836d5400c608dcfbb000030838608000ad0800175035ead016e518a38001e080185500274c8028087504d0001a4809826365c002a080103f001e98803a0df4f4001208009a30466e080a832d330000c,
  0x6aa5d8014a0803e3301571c8264164e64001c0804c0100a6bc802a080690101a3108014033a18002a9d210400245545fc0022070128000c05565000120800a5700c54c8024080353b06a29c800608b2480018b9d58800028c09ec00340336fc0048080092b00212480441e87ac0010080006b1bccb480680802f110005d4802409367400460a074004700800c9d003920817808000e9ad6b508084080235304a92880140f0a40003008001b15fd020805a080051713f9fc806c0803ffd00039480040efd54000851778c004808029f3001b2c802a0800fa3009908801c0862735000060800608001fd1a2af480540811ca50002c4803e080008b2575f0815a080065b359bd4800e100010702ea60801018588000cc0a4508003c0807603004050808c30fa18003a08015050081b481f403106404360800593003750800208031ff003d24800c1ea3cc0064,
  0x80006702894480de080050914e1e88026027224008a0eb8e8007208000c5080024b06c755001c0800b5d00f36c806010620c00180801b2300e60480561e8030003c,
]

theorem S0 : RSFrame.seg 52065452000000 52065452997382 0x410400000110500114000114100000414410014410104104000000110414010004514004505105505144511551400514554114144101045550555501145540114145144415555551551555555454515554501555555555555514115555154514555555555555555555555155145555545555555555155545554555155555545555555155555545155555555515515555555155555555555555555515514544555545515545555155555145555555555554555555555554555555555555555155155555555555555555555155555515555545555555155515155555555555555545515555555555545555555555555555155555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065451991808 0x0 D0 8585 = true := by decide +kernel

theorem F : RSFrame.finOK 52065452000000 52065453000000 52065452997382 0x410400000110500114000114100000414410014410104104000000110414010004514004505105505144511551400514554114144101045550555501145540114145144415555551551555555454515554501555555555555514115555154514555555555555555555555155145555545555555555155545554555155555545555555155555545155555555515515555555155555555555555555515514544555545515545555155555145555555555554555555555554555555555555555155155555555555555555555155555515555545555555155515155555555555555545515555555555545555555555555555155555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065452 * 1000000 ≤ n → n < 52065453 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065452000000 52065451991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065452 <= b) (hhi : b < 52065453) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065452 52065453 RSData.cov b hb hlo hhi
