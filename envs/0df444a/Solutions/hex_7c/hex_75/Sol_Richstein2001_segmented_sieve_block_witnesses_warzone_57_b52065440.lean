-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065440
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:08:03.324536+00:00
-- url     : https://prove2.me/submissions/5c750ac1-ec94-41c0-ba16-f8d86a12c7ea

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065440. Every even n in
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
  0x8021970c07d88216065e4c007ecd2fd0009a08007c9009ec4800617dbd0003e261c340136080edbb003498806008002d7057318802a0802a6b00fec4804e0801d41000c188048080d8d70009d8806e065b1c0064392574003c8017a4000e0aa1d0001e025fb400f40803145067f7480f2a89968000c080094319057080580801b7f01ef00806e0820e150000dc8424aa63c402160cbaf00006080010f8afad4809e0a2642100000880481538080022080021d03570c80b4019ca40026080040f0cc4a080240ebdc80022080795700042c80080850c650002e480540801727005b9c8004080062324cdbc800e03525800240d9b5000361141dc0060ce493400044b48b4001408015431d8994801c08030cb007f44804e0cc0000048080078b00b4f080c06716d0002a05cfc4002405706c0008080443f00f43480ae02f33815f8,
  0x803be101a8c0802808003e500ae90806c4189c80012080065b0cc27c802023bb8c00303a325c003008007cd801a6c8078cadfd4003c1d63240124049df4003e124ec8002a08005ab020b04800a0806fbb0002a0801e0804333007014801212a68000386cdc300096080378d01531c802a0b0f9000ac0800623003438808a2656ec00322c27c0023e080142f0ccffc800601d9e800320d456c0022550c5000d2080052902937c800e080023b00c3d0807e8d813401f20362f0031c27df68005a02b3bc0036028ba80048082d34f00031880080800de7001138801c080016102ae40801808eb5b50000308060d037700002085f94004e0800565021c5080a80240a000e20802a4f004e5480901a9c0401f40302e400e804554c005408049e1037f44802c0843537000164807e08090b9005f38805808008e1b44db88080,
  0x8007ed7509b481d608040870040c080361170a4001002d57c00062c3358007ea9239c001817ad440086060f100006086f29900013c809024b2dc00420802c930908c08024080346d008a988154080011915eaf0804a170abc001008524650000b480123e3fe803da0801e8f00859c800408035a1026f64802a10aa18003e08000e508002bd014bb50024080e4eb0029ec811e082f7a700022880120801d99004f5c8044080271700ab2c802206c648015881f2d8026410000251004008054085a7070000688058080119b003d08809e080159b00268480fa098f58000e01e88c003a08009230dfc6880322379d40016080051169ba488006080201d0015cc80142ee76c002a0806c9100a0d08024600ea80048080032b0269f880ca0831b2b00017481020803e110221a0800253e3e400840f212c0154219114019804818c008a030e580174083343900018083e0,
  0x338be000060a3bcc00140804541001b5c803c08285e50006d480044d2554002a02afd80014080a379007c908012248b1c0016080ac0900036080ce01b364005a080061700a73080120800b890b06b4802894f65c004211359800080802f6f001358800a01c47c001208733090000f080300803871011430804a080005908001150296ed00a00a1c7c01aa08078d30084d8820a080028d1408d480624a1b30003634f83400b2916fe0000201be3c001c080074b016ecc802c0807a4b0003648036080091d038de0811e05dc9c0036057b28020a42f84c00de080170921e358801430694000ac67426800a4a4d0a00024080358f048d18806008013f901bff8803a080033d0bdabc800c299dfc0020063dcc001207d398001208934ff00001c80060a5bbd700000880d6a1aa7403ea080439300043880260a871c000c0897740094,
  0x8013d50059e880124d394c006c080046925833c80e60806f170097a080222c55cc0020066824004e02d200007808ddda700001080100800407076050801855b9c000085ba590001c08007cd00e8c8805418375000840804a890110b88152aa422405ac055f9c0030085dd67000034801608025cf01014080540800061080010f587fb90056031b1c00a603be20008a08009230048b480320ac2c800a24b788c001c080830b002d9c800208009070087c880a208a54b10000ac801c08006df028a6480180801a2d0045cc804a08004273f63388010080062f025e4880060800815001dc4802a084ca4b00031880840cc720001e8dd4f400120800095080035f01b4810020080017f02da40807e080327702a5bc803401fd64003c0801b9d002f648030080003d173004801211f22000320c781350000048154082a2b100005480d2080222100c8d083c2381d6403360e87c000781246300118,
  0x8006ad00f550800a9168240002086a8fd0000f8802409a7b9b0000108034b2d47800501b30c80174529880001c0804bad000528806c092ad33000030800c0801645000bb881040801f750020308400057b1000bc8bd85801b008045490026d8807605e1340006080051728d58080023d2dcc00cc0813b95000f4c801c0803f7900888c803808413bf000124804c0a4c22700000c8026080629f00f308804208003011efa248010080546b00720c802408000c701efb4802016256c004c08006a302894480200808acb00305c80a008001850b6e2c810e080056500b1a88096c8f2bc00543a17fc00360831a2d000228845c0808747011a0081da05d3e400507ddd1c006002020c0010080ecf50001a480020a3e8800600803c0d0032f8806008008e9059ae880ae0848b530000bc815a7da0d8001a02380c002a080086964ab10802e0beaf4000e0ab508000c08011390b8760801c,
  0xcf00c00600a1201b00000c803808016d327cc14801c8f8a34001e714d08002607ca9c0046080044502c1f080961e57e4003011b8240084080312d06fcfc80a408018a70047d480ee08004c13465d8828a6eba2401b60800df300cb4880161772f400120800025386f58801e08039a1018d44801e069e1000d408000df08007610117f900be0800751002e44800c1deb5400aa08002d7012a60804608044290010bc80061e57a80008080010d00d8588022084a97100009c803208066410011f08052080160703216c825803fce4000e08087cb00b32080880800cb9001350803c0804ecd0100388006c2c9dc00480b02a40030a34544001493b4440036654ad800180a04d67000008801e08000959fc29c80480802303001e1481de022cb00174080010d080035900f16900a28c618400484869fc01b608002d7017a18814608011e7000d3c8042047f38001822c268000c,
  0x8b50a500001480040805c09025d7c801e340ce0009e5906fc000a93c9f0004e0816735000bf480320807633009fb080040800295006fa880080e1428002408005b30096d080540802b970acd0880240800827001c0082fa080276d0b3024802204af280038d030b8001608a152100008480143123640048049c0c003605b408003c0800a6717b4508048769d00000a080064d0056f480120800709009348802a08005fbc5448c8014082650f00006482460fa54004443b15a80028080bd95000768805408105a1001d40804808001f7036510801805b380001806bcd0001e080019101d4cc803c0bf334001e08054e9033de080f08fda80003c03c22800201745a8005e0802e1f004314804a080221b0008f8801e080dfb50003c480a606993000360800101017f7c800e770d98000c1a0470000408001cd47f058808408003fd492b40801808001194fe6908012,
  0x6ccacc0006035890001e7fca9c00120800907cf2750800a02061c000c6e5104002003f7cc0088080085d01d94c802c23b18400580fef4c003008003fb40ae8c80ea081013b001c08803e04f64c010203be28002a06763c0672050b60003c5845e80090629cf8004803f598004008003cb2417e8805408006f108487080780802c570031e0800c08000ef013c6880900a3998009c1e15900018080001108000597c0801000e080180703791c8006080ae130044a8807c08002a110e12080360800b2304973480323a0190007608003ad00981c806c0804d0f00075c80480959ac001202b3f8001e23039400320800935005278803c0800d0169c28080221d47bc00aa437578012a01f284041488ca0402400800db70e289c800801e6bc006a08006b95c9328803008003fb1d14f8803008178610006188020074c780012,
  0xe4f940466080120d00d4b88026265ab4000a08000ad02b2a8806274f144014a0e6050005a08002230085348040cda57400080853e4b00003480700800745044b5c8008080594d00730480600508cc0046080009737545080180800305097ec0801208023c901494c803e08008e90731208016080010f08001bb0108850030160aac00380803b71001abc8006080269b020d98800a08339ad00011480140801bef17786c80281e375c00180aa8fb300000c803e0894e0002208016eb000aa480300335dc007a08005db00c838801c3fb550004408afd990000c880b80633d8032016eb18003ab40fcc056a0801fd300a350800c08013ed00a758800c02ffa0003008043e1004b00800832021000660818a5d0011448052264480003809e9f0005e223c4400120447f0002c33ac18005e1596fc0002080006b53973880726dd3840028081181b0005948014,
  0x1139d0003e080214f000c4c801e23dcf8004c0803d1f063d8080bc08000895d06c8825c0800283165ff0802408043a9007c08807420cfe001c808021f5018fb081cc0800e27037de880c60ac76400b001c1fc0046081587100048080120800f47010e2480080805a2900044c8016048f600014083ffb5000068800c0800139106960805e082161700048c804a08062db0268f0806402f59800802c2fb8012a1c586402b414da34000a080038b061ff8802c440fe00010b2bd8000b62034bc012ad09bc001c401c148023808075a7003d6880500800ae508ab38800408021c110ba20801a0802cef044d04805e0803d3f000750801208c22d5000024801a0522e8009c354520009a08027c101c314802001c26400048a17ac000805203400b40808867003b0c800a1f3ae8000805ec18009a0fc1ec000e08254510004a8814208164170005dc8260,
  0x800bb900c68480200d0bac004208008ef18fe008052a6d13c0036528bd000ba08011c5062f348224180000bb710dc81920812c7100019083962816d400240801fa5021d4c801e08082df0011e080180800fa3008b708004cc3e28001a08111e9004b94804c08021a1000a5c8006087b7b50000f0803008018b9006e70800e080d0a30002ec80160800c2599cc18807408002570e024081a2080032906a5fc8038b4bad4003a080092f0b4768802608004a901c7b4801608000e9033960802a08993cb000024808a080009501daa8807e60fa7400aa0804723000958802a0801fff010e148084182744037602c160015e121cdc002e080401b00283880180801639008dd880320800869007dcc80160800fa70243d8800c080c0ef000cf080080adb60012a0814cd10002f48018080002f069f24808c080febd0054448082d35a80006e0800a3100241c80f63ce318007008011fb001c98803058d088003c0234000018,
  0x816b9b00133c80580b454c0008c12d0c000c1ba4ec001c0812dd5002db48008b1d15c001e0801faf090cb0802804b420004a0f818c00300801b05016d3c8054a545ac00180800cfb0a732c804817fffc0022083339b00024080060d95e400080843b7d00020c80480803ec901294480160803c350011288050080204d00ac18800ca408900006080a2f7003764802a01e1f0002a08002f544b2ec803608032cf0007f08006087405d0000ec8072cef4e0063a0801a690020f4825e080006b08000e30279f10042080069d2b1acc80060801fe100fd208008080004908000670904d1004601f134007802edf4000ca5e22c005096d7b4000c48712c002408077e10011a4805e080002b08000351b5101001e083c9670000e480743234f40006080f44b0002f0802408067c10022888018080040702b948801806969800060810ab900232c803002bb6400306e8a8401840800c9172f1748048,
  0x801051000ef4801a0800409d948a880460800be10d3a648066080002f0800083d40d01005a0dda540026080003dcfb80080b40800c77013198800a18e25c000e08003e500833880100800097080035b0790f90038080006b08000f11268d900060800101945f5c800c080cd31000314801001dfac00480800a493de65480300c0e64000e08002870788c8807e080d99100073c807210e0f80058080236b0ddce880782c56c8001427f6a00036080038f008104811808054eb00699c848856d3f400d0080079fa3c41c8230088a04700005c80120803c65007210807227da0c0040080111508838c8020054fec006404f7040008581d74002e15a5d800240800af102fc10802c0806b390055b880107a1c78003e085b7c900003480be08007cf02808080c008067df0108008042258dd4006208003c7d18e88805208029ed01782c8050a2e19401a2da9430046e263f1c0102080146f08511082700da6700032,
  0x800a1f7ad20880226e705400140ddd2c00580806f9b01d2d480380849ff10000ac80a207b6880004080010d164820805a0800c618894f480603fce4c000804efdc0060b858a4003c080004f0f4db4800a2adfb00006080c2110006548036080006108b2a880383b3cd8017a07ede400c014a424050808003b9220014828abfa730005e080b3e1001044800c0810643000114804e0d81e000020804555001e94800a08068570213a8801807b88800320810d81004a8c8016ac546800c2080e46d0020d4805808009890034148008088f6ad000104802201bc0000380800dab00c170801202e36c0040a1724c000c2170d40072082f705000150800c080011b038b0881040894379000050800c0833aff0000b8806408034e100057080320800a7f5f6c24807608027550686a0817608013f3005464854c08017ff02092c822e08004cf00344080700230a00012080544902f4848018,
  0x302790002608001010149ec82e60f3678000c58bc600018081ee8900009080921e0afc0006080010f011300800a0807853005d84803e9481f000781446800010080013701182080ce3aa9fc008208664000ba0e775c004e080078d00ae90846e0800503050bd4802a03bb8000a4133568001e05df640060bf9cb40114801c7c009a080082312ca2081760c230c00188e0384001e08bbcdf0000388006025424000c08077b3000e7480181d6ef400760800751b01c48803c080017f01323080e6021b6c0082028e0000301f5ea000b601aa4c007008051a10019a4816e080668b001d8884880bd9e800fc1163b000100800095096090805a0801d5301350c80180800107080010f00f805001a03be5800067329ac00240803c17023dac8054d7785400fa0800c5b00a2d88044082761d0004c080e208017a50049a48002,
  0x80c731008b9880429982ec00302c5df4001e110e9800264149ac0052137ad801f401a3f000300800455122e10802a41dd84006402d1bc00a207d6100006af7c4c015c08050a103399c80c0080059300fce4801e08003290800377006f91002a08118a30040a48002211f5801369882fc006808021c7007484805481c5b400060801ddb032cc88048080002508000291bd7a9004074f328001208005a70a80b4825445349c014a10b118023e03fdbc00441c4314001e0801ead051428806408007ed0345308032075e2c001c1289ac000c0800065031254804801e5f4003e1851b0016226b78c002a023398005e081be8f00015c8074399f7c00640806db100be1480c208008ef007538803c08003050c6b5080a80815161001960803a292df4001217b0080018616f080012080009d01de5c814c021d1c0046,
  0x80c30700239080f608058b50011cc80223cdc800048b77f5005640e9fe8013e74382c001e08626d7000030802a080015d08001cf00eb8d000e135200002208024f50bed4c802c08f8e4002a080004308000b30408b10036080031d0114bc800602b978001e0803b9b004244807c0800a13001f7480200802ba30203b4800c0800e092648d4800603df0000960800a57009a1c800c38d524000ca2059c006a08005fb0322508006080074b0113c4801e080017f015168804409c800003a45827400a808098a700d70481dc08044bd000a6c803008011390053a484200800a9301a86c81ce1636b8001c5b1f700042a80f9c0018080fe050005c4800c080ebc1001f2c802c080205f027f5c805e0836863000210807415fe080018b0ff08009a0c67d400bc0816f1f00051480780f04c4003c0800e2f00247c8034080451103bf7c800c0800fbb4d90348012629220000208087b3001bec809a,
  0x1a42b80414054690006c3fcd98000e0800097080010f02f415001e08ae769000080805a075ff40072080ac63009278801608071050004ec80d40c1340b000004801006ae54000208007cd01ba30800408000ad017928801210ccbc00f2100002b2bffa0805417c55800180804faf0010d880ac08199270001b0800808c09d3000020808e080161b1984a48026035af8003c7927400034080c905003a0880240800c410199b08068080b0fb00b140801c3158e8002a080025988572c803202293001265aea7c004ca9125c036c08140f30005dc8122080034701e37081860bc14c003a1064100038080135702ab608012081b8770002cc8030392524003a0ca098015008011271e33d88030080cb090012a88006683a9c000e0800115012bc0802408027b3097b98800682b08c00403e5df400921000133018e78802408000ef014000804e080d8d7007e7480220800815046ce08038,
  0x14a078000803ed980006080035b004c6c80040fc2ac0032080008908000bf0913f10036080021d358b7c801c08003b9004524803208231c5000a288072085ae4001c0800283154c2c804431b58c0064080112d00ca44804e0830c47000180800ed3e5540030146a2c00640808e75000834815608003ad0075f08206080702700b054800c1e4c4c002a08001f30e79988024081ad49000190808205544c006e022510028e284abc034808307f10003c48090080a63d0004b4800a3da670003e080f66100044c80520828dab000150803001ca70003c08004490405d880020460e400100818a3100024c8050042d8400220806377004110807e06720c000c08308b90001a4803e08045e3024380821007d32001a808055d900969080080804ecd003100801e081aef3000094801e0b7da80016080848b0032f4803005bf8c005c081761d00066480460800de7153c7880360800ce317ff1c823a,
  0x8000d3016ea4800408009497b7d7c803ccf3e7c002608075b5000b088042432d0c00c4a55de400360800bb720703080ce1f22d400c60801a35007a188028080013308001b70c5ef9023048dfb8006c05a0a003b402b44800160800f5300aa64801e060f90001e082192f0004ec80480f063c0026080a5cb008098802202313c00240800abd01ded480320476a80078081028300011880ee0848c730000548014117d3400a208006653588b0800a0800355007b84801e01ef000180100007f20700081b20802c230008ec80160dc7d000020800175067e2c80580923c4002a080016708003a90253f9002a08039bf02046c8024082401900030c80021285d8004608001e704c05c8012d51998001801ac8800d20801a8700492c80120b4660008001bda0027481ca3801ce080058f02ad8c803209a588001c0800b037c9e008020051f4000180805209022b70813c,
  0x8244990000e88342aa83ac005408000b30822d4800a40ebb800080ecab8003a197bec000c08002a122248c80cc70935c0006080336b000528802c08109570048e0813c080eb310016f8802c0802e5b010b10805813b36000145af47800160803ba70035c4804a080080f005b5880460800a610076a480240228fc00080263ec009c60a4bc004608007733c0ab0801e2ca744002002150c000408169970001448080080ff5b00011c801c08044db003264800c0802969000aa48056033490001008019150346b0803c7deb4800180803659000888821240a1c4004c080039783451c803249ad38014e0802a9d000cb4816208109f70057488066089aa770000248008080234500263c80520803995000948809e08054130004b4802878a04400247b19ec003c0812d250001bc802043448c007c08523a300026480aa08eb50006c08000f1027ce8802408180d7000a3080de,
  0x802c350006b48096030f6000720804be5004bcc800608592c3000030801a080005306034c80b40f332c000c1c3eac000c5fb364007e0baba800160806e15008c4c802608001f3008b10804e2e003c001609337800c6080016f01c4ac800e059800005a083178d0000ec80782c85ec00060816d59002db08022080032bbd6c3c8002080dd0f001948801808009a909287880f004ade801bcbbd6800168027890020a08015cd0146b48030bbd90c002e08077590172e0800208008ad003a3480b80802d070448448038107c3c00ac06fa74004270dd60000208022e500553c803408002ef08247c80060801979003348800c08020a1014370804e0800f432af9e481280ebc0c00220800d2d03c120802408008db83149880ec099340028c08028db0bb5d8801e0475d400260806929003520807033c6c00048080017508002cf0606f1001a08007db021944801e080121d000dc08144,
  0x8030cb0820ec801e42ab78007e04b324007e08001cd02fdf080300803d9701ee70803808000b501a12080120a55e4002a19a248003008004d50772e8800a080041b050904802a0988200018080277f0116d080020800df309d0e4803a019f9800f007fab80270080dbc7000c48802014b778002e01c58400440802d4d04c88c800a08004810063c0803e06f3ec0082080017b1b4a40820c0800d0f1761e8806a0807861016a1c80fe01bf88026a08e9b9300001c803a080033763dcb0806e124e2c00a00800b6f004c2c802a08005d5007860801a08859a900004c800605f9e00018b1b51000220800c9500a02c8066080f6ad0052e080320800481007cac8018080e76700412c806602b0c0000a1ff3740054080260b00a95c80681e79ac00640817e450002f4825802cdb403060832f3b000390809607ca6400020808f6500428080d0366ba000b003f580015a,
  0x948b800280800355221208801408000e304d300801808058a9027910801c0801139006ee8801e043f8c002a22f4280074159fa000a208040b7001c1c80460800923001b908020346ab000540803059017738800604c18c003caa363c00960801877004ec880120809cc1005dbc801e05edc8001e08070c30020848132080138b07ac7880fc9efd4000b4335e2801f8d67308001007cc68006613f914004408026650010cc803408062d5007d04829608002b33c3b2082100c17c0000a080da8d002c7c8066404d6000180813b11000210803c096fa8005a2273dc000e083054b000128808408025f7008d20802803a950005408b9f80002080099b0059748064080025708004fd00cd15000c08108f50001bc803e08578830001e8801c08903d9000030801e0801b7302ef5c802a284640009603b5d4008a08001332c5680804818423000f80800d87003400802e,
  0x800ed10785a0800c080079d01ebe8802a080154100e10c8012091e8cd000030802a08004ff4e8ae4806e02d220000a08002bd02d0e4804408003f17af0a480a61a464801823000c400761392a8007a08030fd009d848528171fdc00040800b291b9c248018064cd40066080150b02a00080e4080177b00b23880ec24a8e000c002cf60001e16150c00302e72040022080035b0b1600808008000c551590080040827c5b000108802408000df05c67080087e2120018608017b3016d0c8010080d279000714801a08022bd00eec0800a080006d091b548014080008904822480581210a4002c08003c7004544801220a14800469972e4003608000890edba080060805ced000dd48062039bf0007008002bd017bb080180800061299d0080904c8ae000860801b7f0022e482fe2f770801504ea9c802e80803eff001a5881ec062d90006c8d496800065eb594001a,
  0x80037712a988801025d118003e32d70c001e080667d00025080300e1af000120800761661dfc8016109aa0003e0228640016326b680078089b287000018809c0935d0007808005c9073aa0801808015f705a9f08006080753b0196a48044080015108001eb02122500060a4420b000010801c0811a95001f0880121dcff400c837bd9c001202a500000c421148000c0811fab003bf081b603b72c0072076a80000a08002d704470c801e08002a1043a10815808004b181ff80838401d6d803063dfd8400580856cf300003c8002c477e8003088b6980016081edfd000b3480060801f9704a9a0801808006fd0625b0802a080a4c300804c803c0800223008574803003e55c001e080035915ca38801a0830fd10002a4800a246cc0005c104ed8000408055a900c480807205a45c0020d0ed3c001c080142138c67c80420800bcb785a60803205447c002e,
  0x7d4508000a080396b002dcc80060804e2b0043388032685cfc001c0808db50002c480060c46500068080293f026ba0801c08166370017e880508454b8000408092e700084080180869d00084080728f000bb88014080006d080019919cee1005408009f52091c88024bfa1300052b6dcfc000202aa18028008013c300385880600800cf10210488002080170f02095c8060bb3f04001808014710252f4806c080214f116674808a08009fd12aaf8802a1079bc02582a443c016208010c9000d60813e08020ab00988c80ee8cc508002a081afe70000cc801a08002dd09df00800c08001df2b5ae8803a0800d693285b4801e025b780072080159b006bdc80240835a29000144802cc9cddc000a08002f90ac56080c0080cbc30008a08026082dba700037c808208008836a9770801a036c5c002209f018003e080040f9ed1b4806a04a35800540801a05000ae08216146934007e087d380488,
  0x807beb0006ec805a6f03e000401bc120002a81e6f4002408001eb00e40c80b608044170006c8802a080f0bb00628c803c084f76f0001648010082183900111c806c40dba4001e0802f5700229880606c5f2800080800b2d022438804220a0c400a004461c02f4038514021c080050b01be6483fc0800c9d10a3ac80242bdf04000e0809d97000358801e0803c6501f03c80120801aa7009ba8801e27bc8400300801127007e04801e0800b4700a870805a08042cb031c7c802808006a10289748002089b7b3000058802e021e04002c080f043000124802e090c2e5000018802a0803fdd00f21c80020800ec3086b6080481096300058021360010408000df08001a302aef9000cc51b00006c0be108005808020650098588026081cb3b0004cc80544d7db403dcbbf56c000c0add6c006c080002510ab4480d408001af00e76483f40988d4001a17a958000a028e9c0026,
  0x8070330004c4802a080013d0fa928801e08005990ad974800a0594a800021cdfbc0036044ac800340b4960000e0cb9ec00220a73400048080c96b000e10805008001cd026b10800c083e6b3000148832a025cdc021a08005fb021ed0802c48adf800640804627025050842e8efccc0006134e58005a085ee0d000064803008015bb097634800c080138b004114806c08024b50045bc802a080017f020170801808000c17cc520801c20c7d8003c08005930102f0801408c2e80016069cb4006cab404400063c565800600808f3f005058803c23de40005408031c7000f188054080028d005d30800608008dd10071c80844996d4038601f1b00078b2762001740807b4f00027880224622340006a8fcd8004e08004fd080080f003aa502000a69c4002e0804067015450800808004930030e0800a080d49300656480f2080419300174881f81271d80072,
  0xd013a8002a0814287000ea4824a6387c0000c08007bb0024188012080018508001f70c10ed0140080413500045481e60862d7300006880640803f37009ed0801a08005955deb34804008093950014c4803003cfe4000211387800180800bb70bc888805e05b6a4003c04fcd4009e1bdc5802320800cf1006ffc81be025028004608093b50002f4806e0b26700016081ad0500074480501421d4004056f54400120800065127f8080981d587000100804c93000690803c08023530066a8806c080149f088560800e01ec4c008a089e6d5000050803c046f7800ccd431a003e8080006708000d30a2c31000808000970c5240807808007e100eb3080100804d830050d080840803095054a38802008015f7003628801e02fe0c006a0801e8f015948802a0202ec01d00803eff000e8c822608001cf4a74088054080b1f1000450801e9f8c34005a373380001404e39800880800dcd002d488056,
  0x801763032fa0800c08196b700010880660820489000c9c812222eec800605078c8000ad21fa400540800a7b008454801208023951018988030080059f0070f8804a080d6af0012f4800a2db0d0001808009a3829da080180a46d001041119c800840812e2f0001a0803a184c440012080ba7f0001688032080067f00346c80520800107011ac080240801a7b0094088018080139d000c7880660801433038a6c8032082122f00009880100800161016c3884f802cef80012519474000808127790001c4803c13336c00480803e330008fc8028b9a3fc00c225de48003c0800c0b089180801e01ac7400d2080580d0060a080224a87dc008c4cbfac00040fd6a4003c0ad244003e08004a3080069d006f090004ba5ac0005a1a1e4c000c080bafd008e44801808005ad00cfb48006080128f01d62880180801db30a3ff8801e08058030029dc82a2086cd970001a8811e080144d00117c8092,
  0x1ace740096080018d04b1808038041090015008080e7004870801008006d901347080180805beb00036080240800061029bf8809608001c1bee2048002099e480550080f689001e1880480805fd500754880cc01c620004a080010f08001d30b71dd00462b02c0003e08007c90f97248024080952d00053c802805724c00d408029a700493c80b2080856f000d2080540801d87000888801408060e9000490800a0800b7b00651c80960800e2f00939080140c7ac8004e084d87b000224801006e25c001e14d8100098110e40000cb9d7a8004e08003b9355ffc80a0080747b0014dc80680ccd071000004804e89f7a0004c0826d890000d880780a5198002a040fec004401e65c018ca8aabc014408004c700eb1c83c002c594026494f46c001645b958001e3f462c004e0801d35000a5080180802ddf08cca0800e0800949d5162480045dbdfc002a08039cd0013f88024,
  0x398f0000220802077003f9c80140512bc001e04ba5800580800a575d7c38801a08005d10b8a8482ee080085100e8e882fa08daae90000648112080d6bd000480800e3e012c0024039cf40076080446500dcb0806208008bf00b89c80660802333000ee0801e4ce04c00520802e0d0005408018054450003c2cdd0800423bd084006207a4b000fc080042508005030035a90004080334700eaf0802a2b5ad4003c08013ed00666c80840802b2700309c805a111558036842d078041415785000480801e4900cbc08028cabed000ae0800335026a9c800608018d70992288032583144001616a35800b4084ad2900033080200800133011570801c0800241010758800c08100f1000a808026080aefd008e3c80160804639012cd8801e6a6c1400920801a21107ea880c60801675182a5c801008107d100296480267f7cb000108319f000066db9540012080031d06c420805a,
  0x802fcf00c044805e08004099c2448807808005c9562ab8803808153490001b8825c10e9c00006263694002c080059f7e6124802e0800265017e80805405cb38004e3426cc001465b43c001008003f1008184805a5accc0008c0800fe9004c28807c08393d900027080da29863c04c60801bef0074d0804483123800300804c0f00b308804c4a2e30000808044bd021ce080060ec7f400220800511005bb0803815a460003408019490a68d880b6080094300351480580809bbd003a5c800c04e47400441c532c004008000e501bf0c80320800dc7001d18801e08671d10000bc80182bef7400b408019930fe2dc82e608005770aac58824c0a152002dc08001151215d880720806e9f00027c801808099c7003b348014085cf830002a4801808150c001e08006bb0e2d00803c080002f080017b094a69003c0b689000c0bfae900076081ba4b000534810e080105126a97880242931c00020,
  0x345ac008a03ec00001c080254f002058817c08010874738308018048ca0003c051a88004c080758b00b6d0831e558b3400f208001070938508412180d2c00f808034c902649480286af7ac0014080ab0d000f648004254cdc003c080dd57003b64802c080004f080016126510d0004080335f047ba4800c080128f0eb32c802608004d50387e0816e020cd4000a3982b000146baf9800541dde60001e080049d025394806c07c4d40036759da000180d2a30009c0d81b80094334770008c080240b053828827c15ea40002808002d703d650800603ba6c00626b1aa0004608030d102226c801e08008414932d8800608011e71a21dc80ce50a4d002888212a002b2080f937000674801211b68800520800dbd00e154806c0813711002e2c80900800827002c7c80120806cc70077b88012031344002a08005cb00a0e080020caccd50000048024,
  0x800f4300d3a4800e035e180096082f01b000254800a40b768005005afe80054756b2000c4600438053c4883e000b46b4c6801200a4f4800760464c40048040dc4001a07ff180004080467f00498080960804a8f00b4e4801432113c00480800b2d023df4801e115ba000040800c410a6098804a081685300032c804608001e79e1108801e59db7c001a0900b59000038803c0800d85008150803414b9c8004404ee6000be09bc23500000c82b80c047405ea08f44630000208022080011b08007130101c5002a4c50a80038078d480030484f58000c039b20000412325800380800665036a88800c08059f301f970802e03261c000c080137b00821480a408f4ebf00001c804c08341db0003fc80186c5db4000e0200f00046080228500071480669bc2380030c3406800141e2e10002a0fd28c0054,
  0x1d79c01bed3f3d8007208ea5b700004c80f008002d7005c5c800602d39800960802ba5012d04807c09fcd0f00000c80086adb9c011a08049190061908064432108006e9ad36c002e08017e9175890801408008bd006428809a0b47ec004e2fda68001a0800a39002f148010080366d0051e4800608009ef027b28801e04f344004e0800ec34ed740802a0813735000384808c5c527400820801021024bd08048080010d02ed408038080181d093650804008001670245d080240ba40804100801dc5003e788022082a7550002dc8026430aa800280800593074bf8803001f6c8007808055f3000ee880a2764db40072080005308000e9216991002c0216e8001e01d11c0028d7a00c002a08011a7004d58806c019e00001e080045d00f5c480ea0868c53000030804e0843903000384805c0800337017a64800c08030b9001154805a08ee10002408031b100c6e8801e7277fc0064,
  0x1be7e4003608003772991a8803831a938005e4794cc00020825ea300020880ac0814d0b000ab0800808005bf004a60803a083b0d10001bc805c08013810012d4801c95409c006608000250cb07080480800419062a60803c0772c80024080026b0b7ea0800e5ce00c00c6a1858800b20804d0500663c811a080052700aaa08252080574d000dbc806e08001f7043060827408098150013c8806208135b300114480b475f92c00360805b670233e08072080534b000d3c804608000c7039ff0807e08002dd023e8c805a080046901398080080cacf0008a080013902298480ac23ecbc000c1170cc0030080138700159c8014085abc00603e726c003c02363c0018311a3402561d10f000bc08004195bed7880fa080031d011c34802a08519130000f0800e08019b1000e0c80041b009c00060806bdb0004e08008c1ec70002e1d99f400ae62710802b4063a900046,
  0x802d3b09234c805a080022308003350197d100260835da300025c8006080bc5d0077c880040805e45000ed0807e021bac001a09a7e0000a0802a13003c3c8026080044304eb80806a03687c03004defd4002008055b7001c64809008041bf00377c8082080abfd000378803e15cc640016085994b000120803008e440015c752dd8001a168e84018003ce8401ea080064700558081aa080655301c794801e05463000080801b31005060804e080018d91cef4801c081356100063c802008012790117c480480877e8100002c800a080505302467880080298d80084039eb0004e837e4400401ca4fc00ec08001f3168fdc80dc08018f5001734802010de7c008a08001616132d080587f5660001a01cb94011201ff0800660801c451d1d5c80624cd7f800e204f79400360801349001c388050171a4800f00800e9509c8f883a216fd2c0006484678000a,
  0x802047006774800e08000e9011ce08078080042d080049d003cb10034080096b01fff880620802da9021c9481ea0801df9002f7081102516f000a812640000be080071f0b2bfc804e02b4580002323794002a08019330017f0802e080028315a914806208007451e2c30800c088db1b000028803408002b30664b0800c0528d8002c0b78800018080249b0459d080c4246108041a5bd0dc023651bb880088080065b5410c8802c08003b30047c0804c08006fb07d1188018128f880008080022d0dc5b880063eec4c002a0800a571863e880280b78b8003c0800f5b087b40801402b7c8006c0ab94000ac080161500b748808c02503001ae08070a50002948008080161301937c802808001f708002a500d31500240809095000fe4801a080083f001d3880309a0988028e0803bd7000be481781f440c03020744b800400805f77006498801401bb00002a0a3a74004208000b50369e88082,
  0x8008db01856880160853bc00a8041f04007a080386f003148814e0800107080024b04296d01fa1ab7f8007808022bd02afb880c69636ac00825de658018c0800bfb003ab0812676a40c01040801639008f2c80760800059080030508241100122158ec002c240e8400641ea674001e2e6050008c0a84e0d00000880245927500018020f00003008002a505fe608036080507700419c802e080051173eee8803e08011ef014134807008010c100314480b004c0cc0064080013308001e70100a505360c3928012cd3b1d00004080775d00ff18804a8b2ca4002e08003d1005a1880240802c8104f9b080182000003080004fcebfe1002a0bcfac00020800f0d6711e8801c24c57001228d85c4003c0843f7900017c804820c5ac001c46fdac005008023dd07d21c801c08199bb0000fc801e0801f910036a880600664080194a829f000ca0930ead00003c82e808003c7bd04a48018,
  0x5208c005408037750007ec802a0509580006080009508000a79174cd003235b808000408001e701fbf0802604f8ec0012127960000a082e53d00012c80ae02bef0009c10957801044d071000d008009eb154c508002080028d00e9fc804608005b365dd80809e081990700078480047ad86400060800281c4e6f080605ace100042080023b1b00e4808a044b68005c130420000c0800e27025528803c080107b0544d0802a0270a403e24c138800a401e130002a044cbc001c08001cd00cf9c8006ba985800c808010e70029d880d6080b63300018c838a039ee800180800f590d88e8803c0800fad028fe0802a0a2621d00000c8086080005308000c1d63b4100180801a2f00193080826328bc001408cfd1f000044800a0803a67006b70807a0808edb002fb4802210b1f80042080158300414c800e080e0b9004868800c0802c41003f20800c0479d800164be4b400da,
  0x30649800ae080107b270e1c81140802dc705e3bc800e080940900dd9880e4b8c9d0005a08009e3c3ff5c806608006490027d0806008008bf002ad0801e2efc84001e080137b00165880120824ac100092c804c16be3400542a68940056080326b0260c880facabf6c0056203e880064bbd640006206d2dc0132080027708002b3027f69018a080060d0194ac82ac024474003c080014b030b7c802a0855600008080327b01c73080120d073c00180583fc001e080f6eb0001c0803608f09c0004601efc00085bddbc008e08060ad00bca0801a0808c1d00448c800408003b907a00480120ba54000260293a4005ac9fdc0004c08fc43900001881529c40f40048087dc1100002c81361e8c5800085bf9e8011e04665c001a8ef178004e03058c010e0800025086030820407f47803cc080206900d570801c08011630038e8805a,
  0x8004930c799480e8046dac00e03b175400b80d026c00480806dcd00021c8122080024102b8b88154080009508000c5259e0104d608006f14e7b94802476ae54001c071d24000c09abfc000808004fd00af24807e080d211000290801808066c5003f80804606f26400240801b8300414c80740800a85011564804c03663c0012778d88000c082a81500087080e008016c30b2ab0809c0800bc3003c28829404d2100214569658001a0803bff0187e4802208057b50045f080300800c9504ecf080a2096287500000c804e080006108001d30ef1f100660800d2d001cec80083d6a4400a8080058100a664807208002330077e08046080128f005304801474d1fc004e049250000a08010a300369c801e080015bc10d40800e0809ea1005f6c80120807507001000804608003730239948002080019908007bb00d311001806adc00028394cb0048008007c90161708278080771b0079008016088e4510000848030080232f01bb04804e,
  0x2e608004e52763400240502a400c27ea75000e805f6400098545b9003fc40ccd802645815f0003a35a504003c08032990006fc803008003f1011f948072080007103a9e08006080125331e08480301026e400d20805afd00f930800608001cd080023b008a55002c1aad9400a208001d302bb3880360cc274001e366a40005a0c92e401debe35f0015c08011ab2eebb8805c0672e000121736bc00d2086073d0000288004944d90000810fe80001c9a9728002c08016e10d097080460376bc01f21a7a8001520803acd00152c801e7201a0034c0804945031ae880440800943283180800a080127101c8e480020886827000038803008b780f00005880304d5dc8004603a32c003667d550000e080402100c244811e08008f9d4c688804208007ed19c47c80140e06b40084080254b004ef4807008040c00a4,
  0x41ea00003a1289dc001e08001b108001c100d89100020844a470000f480160346e000180b93100150019950027c0801f6708590882783d06e8012a080023908003b90122dd0026080561500a918800c6d493000120844905000374802a965ca8028e0b34dc00100844cef0001a4800c66a05c001a1944d0000a3b987400c80804c2d002cd4801608008713ad5e0802c63c2a800587d79d80024042210005a080548f000b1c800e080035b005d4082460800449185174809c11bd2c0346080044350f7f0801408005090355a880ba0802e5700609480040800cb902642480062690400030080015d08bda0802008082d50049a0801c080a17d000cd880380804adb0044d88028080249b0575e8800608001010507248042080a7c9008a48802008059b100b18880480a32513000008801c09237000661a577c001e0809b1d00178880182715d80054080159107c7108048080138b36d7a08114,
  0x80024b00e75c801e2487c8033a6d739400060bbdb800ae08097a5000234803203ad38007808074e1000ea880180800a310301a8807e080f23b0010248040080013d01fbcc8002097228000a03f27c001a0833de500023080180b30e00010080027700780080cc26c4a800061395fc00da0f46b80016028b54005044d00400341bc324005a780e40001e2bd97c00025c398005be080042700378481d2600ae000440800aed05f90880160845733000384800c05cb14002002a4b4002e28cf08003e0800ad90178dc808e0804c57000660801e08005cf027edc80180837f4f00009c801408105f500091c800a0814ddd0029e880540824f29000c90817408013271d4f18800e0b3d4c000c045d1c006c1e3a6400dc080bb6d0020c480ba08108b3000150800e081c4a700016c8048626ac40018087d10d000044801e032378006c,
  0x180e880062080014b24ef148016080e4530002e880f0080071f0a7778801e080152b33ff3c808c0b150c0060081ac0f00047c8466054a08000608002a5008fac8036c17df00068106a6000160800427184944800e401c68001e0803a4b05d16480f0853e7400903b4b0c00160800b9b0069f080080da560006008012d100506080f40ddad8014c079720004008002bd0191a0811c080004904f658802408022e101f16080c402cf8800480802fa503cd38800608437770001448066080035508005ad00b8b1013a5cad9400940396e400260800d0f0159288012080606500b02480720800167043540810c08006f701c188802c389bf00012acd14c000604a020004c08014710db4c8803805e3a8050808a9faf0000188006093b9f500000c802c0560d4002276d0a00042080003db6ee54800c5d053400a20800fd906eb808050ac8fe0000a16fe9c008c,
  0x81700b0003e48078080079f09c8948002082f6090004a0803c1ed38800a84d39c800ba67815403ea08010794f2c7081300800a8177d5108126b61bac0054080dd890008dc8026080006d04489080120409b400d20818e83001148800a0e3acc002a1aff40006c081abff000858800c0802afb00429080c2020c0c00b808101bf000e94800208028d50102e8804e0800a850266cc80de0842175000280802808024b50022b0804a0b04ac003a0819e890006a8802a26ef140032ae18100012094e8b900001c80a0696534005c0813ed3002b6c81d4032b1c031e08016f9001bd0808a0904dc0018058ea400121c20c800b208011d7010ac4808408009ef0615e4804e1b27000018022110000634a4b4002a0800685115cb0802a03adc400124fe8b800ae02c304003c091734004e01e8b80030087d6bf00016880320a4e340016,
  0x2ac300008031c40002a021d84001046109400246b84f40012080097701d0a0805a08001f30b5d1c807e084810009608000c1039a2c800c08005fb04b5dc800e0800a6f098c5080180802975005260805e08003ad00978c805c08006fb2438ec800a080028300ffa88024715e3000320802b3100b554803c0800fef3a217c8016080048b08005d1005aa9004e0802ee7003da480442f81fc00520800851009d8080b625cd2c001008001010800397012895002a08003e54156e0801202868c002008044bd02b80480ee080ab73001920809c36e65801b60f513c02647799f4003692638800d408006fd197c6081de08013d903629480f208086b3000640802a0803c1f0006c4813c08020b9058134805a40000037f64c0802408012530017588008b56448004e0a7b8400700739a400020800481003fc8801221def40024080970f000364803c06ba04002a0307f000523cb31c003c,
  0x802beb001bac807208001c11e6a288028047bc8000e080119b00548c801c08034a500434480300807b35002c04833e082b29500006880ca08a69c00de080058110a7a881146fbd600042080017501761c81da140ec8001403dd800054080c371000fe8800668b43c002811f2bc0054080d3970008dc80483f3a5c0012080110b01aee0804408003370129588036080149f0022dc8036adb540009008003d100ad6080c008028070062e0801047f400001e080179b00b78480500a4074002808a4fff00003c808c08053b90006f4807c052494013a08191ff0000b0802407967800420800959008ad480123328a006a80553f0004e08000bf01d164800421fdec001e04a610003608024fb103c8c803808060ad0020248018da6a5c01423c3de000c6080651100356480360800aed05ec98809e096b21700001480280803edb00477c80120ca51800061fe714004e,
  0x806c830009508060080262900acd0803c51c368008a0808837001bd4800c0800151296d8c80ea0411f800d82f40b800409d18c8011c23ebd0003c2d350800600d377800100830a2b0000788054080004f1414b0804408294bf000058805208029c3000e1c806c1f40c400660800de701b90080268be514002e0802a6500184880422150dc005a0820e0002410ab0800200800359010418803a08000e513c7ac8048382794015c08037df0088a48018080025f0085748006080d39300096080263b37440054098f4df00001c801c08000c7080020b1be8ed0020028bbc00de04d9c800fa082604b00024c825e0805e8501b378817c059dd0004008004bd31e150806e0800bfb0044748040080835100b06481401b8ca401da080059f1432c0802a076ea4002e0802627000ff0805c080006d0ae4d8800a0804531014de4800839c8e400162a7e7800b410c62000f2,
  0x100023b01bf0080261a65dc000c0801877000e54805e32fa600020080be8d005320809a080024148f3e480260805dd7025a6080940f6e280068019d08000a0800757001e54806e5d9f2800d20800b1b009bcc8010b48a84000e26f28800369c4444007208001c1052f788016946a94001e08004cd45af2080720df734003608000df02ea1080800807baf00145083902f8ed000ba0802cef03b294800408819a300005480125815b000301000b6f003ab080560a01b40082366a8000180809a0f0007b083f607352400b40203f4001a08087c70132088004080782b0147c0804208b6641000054800e203360000c2dbd280028086fe7b0000d8805609d97c004e08f44f90000108046080993d00177c8032cff6800018080069d0023b081fc08534310003488288198af800020824a870002448082080007f40434080140c8938002808022bd037fc8802c,
  0x254d60003617bd4c0030080357b00eb5c801e0802849002838801e1fa1cc002008027770007dc801c0800dfd00165c801e080247d038aa880060800a9701017c800c06488400866a476800d00800851009c488212869a4401de08019a90008e8800e0280c4005804535400ba080038f01b25880e008005b36e261880ba080025101475c8082080017f256bc0805c08005a705f708806408000d308001610120c100c8080112d0046f0806c083fd3700026880f404bd50004e186c6c00120e4990007203f81c000830622c0018119d2c0064314bd4010a080009704c3108120080df1f0035908028080101f0015608006080175d2a03cc8104080015d8199dc808a08000a70dedb8802e0b012403cc08609f70000b480a208002a13a35c080c8080089f014ef0802a056534006429c1e4001a08004d50035208058080178d0a93b08066945f84000e08541a300008880060809c1100067c805e,
  0x800f4f0cc8088208b30bc8002c02ecd00004031c3800e60800e350033dc823e08122390013808110136360000604b2e400220803b5302d3f080261a95f4002e0a7988001e420684000248f8c8009408001e7328800801e080008b1fc104800c0805e0d008ebc81020809041000a088074080029502be408022d16acc003203f298007e080226300407c80720800a8b091a1880a0080166902ede8800c080143b04e2a08080176660006408002510195d88188060a1801d491d1200004190188000c080008329fac0804208134ff00012c80480800281010a4c803e02479002ac080727f000e7882321b5d3c016a256220002a083547900007c801c08020e704551c80021a46b0001c095021500001880ce14ca1400060800e090107508060019e10003408007790176b8807e08003d102ceec803e0808fef0005f08016080058f0c9d14801208006790201c080f0,
  0x97864b000024801e08005ad0733f8801427c790008a08072a3016c4c819e0bed6000e202cf4c00ae08001cd02484081280fc850005a09c43c002a1456d800960856143000194803c093f64002e0804bb50013988006080026b02778c8042080025f240b5880ae0a97ee300000c80f60800ef90019508020080591700955080700682b00008080700f003620807e0ff07c00ba080006d080035b034b11004c08330af000438821008088190002e88108080015d08001990105d90002082a31d00065c80580800065080010d527c6500420802c41003bd0806625902c00cc66a734007e1b189000a408036610004e880180863115000238804c054480015c067d2800e410d1000020080044305e0c0803001bb200048094e481000010804e0ceeb4000c037f34001c08021e902b6ec8044bfa05c002417949400183815cc0016224958002c080a4f300022080c607393c004e,
  0x801fff00bec4800402f2a4002c02c014001e3ec8f000167fbdec0030080b309001524801a5eb9700022080151f01d6f4802a080188f0181f8801e080fa3f00141c80065ea3d000b41f17d80098080fd31004168806014609800a208059f3014cbc8004080438d00213c80380abacc009a025bd8018202687c05caae0cb000484492a0001808012af007af0802e080163d06957c806208078a10191f0809408000c70f63d8c03690d6a4000624a770005c0713c800243aef7000164cdfc4001208000e90e44e0801a1a37940010080148d0041dc800c0800f4f04b9cc80260800eed010928800a080038f00936c803c080063d080068500594d000e0800125015f808058080081504d5b080846ab618001822ebb8010a0800ce52c518480580802eeb0059048030170c6400680800337005c0c818a03195000a20800bcb006dec81ca08090af0003f88112,
  0x800359019f8c806c02e97400c80b7d1c04080801dc51b1bc481ba080039768ee78802408000497a27a0800e080c8e7002e0c808a0491b000360800fad05d1b4802402aea4000a08000e9080011907ce49003c273d50002c05f5a8004c08005e702490080124e95f400e00c2d7400100800f0b003054802402f67c0024026bec003208070790005788192080b08700bb9c8030081624f0006a4800a0800dab3ee77080120b31e400369428a000146f9a180028080028100ae18805608007cd00d7a48052080240b0154c8800c080041b04a40080320802ce90018a481c0024504003c08012cd007134825a080383303eb3084020def64001008011d7011a24806047778c000c0801b8300b3f4806008000f10330b4805a0800097b6538080ce51670c00ee080362305ddf8808c081736b001d9080240435b800100237d8000e0800b472a784c804642b52000c226b67c0048,
  0x800c61017be08008033d90015c08007cf21bc6880820801763000b7c804461fa140006080109301aec0803a0800a630036fc800608008530282c080062f7c24008c0800d871f5d3480282f7834003c0b6ff400440c53a4002a0801feb028ad880540806803001910800c0374380016dba97400c04f3e8400a41a71dc009002e1fc01fc08009eb00fa1480686e73740036080204d000850800618811c00060805419000b1880b88552e8008a9b1e1c00d8080186700e2d4820c080214f01040c8142081de13001878800602d1a401ac0823c6f000494801e02d248005a0b7a4fd000004802401f334000408083cb00b274801e08001333feef880fc0801afb126ab0800c0800a85004938808c08001cd5bc30080340800b6f012828801a08011f502e66c803c080061f0083cc800c337864002a43c280009c0802a9d04ed18808a081a3b1000e1482340c195cf000004801c,
  0x54f7f00010080303703ae90803c0a4778005c080240504b6e0801c097153f00001880325874dc002a5a84d000280c13e0004808001c10127b0802608013430334dc803c080010f08001252642ed014a038158003c0f5f0000580d8930001808001af0ceee0805662ad8400520861ebf0000f080360800e0966ea2480b408000bf03587481b608031ed003e10814008099e5003170822c08007db00274880381b41d8000a0471cc00380272cc006c0800c9d00d9048162b4b94800300800d81004588812c080ae8f000190807c08002e7176388802c082736b0004a080844afc1800340800d2d3e77b0801408044db02202880de03446c002e08000e303417080360427ec002c080bbcf00016c8010080016108002810450e500240801b911275b480540800f4d079bfc809c085309900003c802a0815edd0008d080620803eff007e7c802801e12c01b20e70f8004c01e00005d04a22600060,
  0x5172000008057b30002e4ba4dc001a309620005a1631cc0040440f1c00420802e03049188807808013eb13d058808c08226270000a08028080006504e390806e080014b07786c83ae0800cb301f1c8812c02144002a0080887b004a80802e0800043080008312663d002a0800bf50077708030080115907977080180237c00018bc7930000e239ffc0064080085d0092ac8060280dc4004a08000b3286d088070080bcff004008803c2efc80000e080092b1223cc804c0801f1b11e5b4803c028b6c0012080ee6300243080081ae1e0003a2b923c001e08018c70301508056d049b4002e080db23000f78801208161e700246c80140c2174000a82baf8005041196800a610152c00a8080c473001314814608008e900f340805a6666f4000ad2e41800ba424d7c031a08007eb00275081ba081285d002bd480a40800f9500394c800a1c56000008,
  0x3a084006c44952400040b85e4000608272390000c0804a08002ab03c1348154080b1f50006fc82d60c0d380002098ddc008408114c500073c801202b4a800dc0800481516990804807fce0006e08247f10003bc822808034ff00077c80f4409b8400ba0800f5b002958803808009c700e0388054080954b006740804633fa74002c080e1350002a48096019df0004c7d86f800380800d552154f8804e0801d530032bc800c08000c113f984804e03d8b80016084ace700003c81d6080b663000a0081d80f73b0004e0803dbb00102c80680801a7d006854803660a9a8002a0800cf702443c802231c02000300800f0b00588080b4080141b0b83688020080138b009338805808003773bfc2880ce2050cc0088c0b10c01ee08031a9011aa0804c08085e1001008803c02d390005a080029310cbcc802606be100048315400008812edf0005c080ee8001c,
  0x209530004c60ac38005010f5e8004808021b304c5b8802a0cd274002a08003595239008012069254003408008050ea2dc8012080615b01e3908060080001d08007450939f100e0080cf790085f0842a021e4c005010e92c01b01ade5c01980f33ac00100801a5100c9e4801a0802ccf00c5f88064acd730002a08022ed003d74802008011a1002f848042038b5800a856b1c80052080021d02d03c80544139f400aa349f2800249dfc6000b20807f630009548090080319f00302480060800f070490b080420800d2d038b14806e080023301ac3080460800bdd062a2481621fb720030206dd54008e0804aed00d980816801cc50000c0821b450001c8800808277cd000208806c5a143000d808001cf08006f70088010030080049d0090e080120801d1b08ee2c801c081f5110016148050080a22f000304808408054a90068ec825204dbb80190159eb80018196c08003e,
  0x8000ad08000bf030da5003e080e48f001120801c0801297021b88808c0839f0000a0800ac102c0c482ba081dc3500029880d8372da80040080065b025368800c0800b3f8280c0809008038b701f1a080c20813e9b001424804808051f7003a0c8034059e44000c08006b904575c80d8080071fcefacc80cc0802849006c9c8036080229f001278801a0817d490004fc80060806079002a58807c9635a0003808088510050f0803c080029300633880486ff75800060800089cc490c8052080ebed000d98802c080dca900086080e408014a1016ee881840800ae70186f084a001de10013c1f0158001808008273a8d0880300801f0d068c28805c96ead0001c0805c6f02aa9880500bb318002804d448006c39a71000980c8ea0000c0800fb339704880100886dd10000788008080510b000b38800c0831fa3000140812c09a3a800b8080da0b0015488024865dd00008080006b973520800640787c000601e118000c,
  0x19347c00900804997024ffc800c092c94002434928400027470a00010147600006008007c30231c080300800a4900a9e0802003c1600082080172317c46c814408006830720e4817c08000831926ec80f4cced84004e08003df47e39880a4080357d018cd0811808000ef0f2520839808025cf00d4f0803a080035f08005db004675000c080a49b0016748092140b40004608cef3900003c802c2d608c005401ec2c000608002c508005a7005069003a0800b57003e648008084f1bf0001548022080011925ad60802c08f8f7b000038803c3148d0000a08118b50000fc80d4080103900904c800403d134001808079cf00540c80720800e2754cfd8808a081dfcb000474803c235974009e08043a90007f0810008091ed000e7081680809d5b002460802c066428002208198410002ac804e03d608012e9064cc03300805347001294804c08031c7004b54800e0271a8002e0803095000a4480320804819000508802e,
  0x81596700292c804e08082f1004dc0800c081b38500188880a8080082783bdf8800403f4b0000626aa1400361213c80042030e64001a0288a0001e0818f6d00137c804e242e88001233ccdc00542f08f4005e9dc44000180800d030061508024059aa800241000013080006738e681002408031ff02b548802602f9e4004208008dd062b48845a25a1e400ae0c7ff80084080015b04ec30801e0c3d2c0018080013d03ea9c801a0802cdb04711080060800c9d008c3c800a08001f30316508018188820003822033000820472d4006c05efa40002416db0003008054b302f570802a08001cd01122480fa170d18035608087dd000cd4804c02c04c005424a854011c0800d870153d4816e08004931b243881b60800823007b64807008003d10800443014b8d00681e0e44009a0806629013b488008050848003c0801c1308e5d08030048bf00046,
  0x8001b734d9d4813c0751d404c82dacd4001a080092f76ec88801c08efb0001408010930499288054083429b0007a08042bef4cc005e0e1f6002d008000b369f480800208bce4007c080078b3d380c803e08004c700cf088018126c88004208066cd001d248012c7183000160800d2b001f2c802c1acc74006008001e72afa94803a05071800387ab3a800100307c80054080085d08c7c08072080abbb00093c801408659590000348006080139f025388801e080015d61f844803c082be7300010c800a08000c70506a08044083c23900069880340281d0009e087e5400a20804897000a90801202d4b4000c080002f4fbd6c80420800dcd1c0cf080580801d69040f80802029a2c000300813bd100272080a20805b0f002d8c83e286d9d80114080020952d370800e080016f010bdc801c080012569bea480020800283012e3880360800ec30056bc816e0324700112038b2c0188,
  0x2a43b40010215a0c000e42cfc8004208001cf037a3c804001a9ac005002deb4001c26e73400ba2079a800203d5f68001602e74c00080802a250018c480a008003710e004c80080b201c00700c3ec4002cb6af8c00100800281080085f0062ad00180800047249f9c802c06f5d4002a080008307c35880b808002bd6821b881863900b40272175408001e084834700006480540c1fdef00000480460804393006d08806008003736eb6f8802a080014b01041c80060b8f680056063b24039608009eb00197080be7225bc018c020cf400380800425003cbc800a05536800260803bb7002624801008394e7000324801408001a511011480180804955002174805a0800185080026b04f90100300800dd3018920802a01b5b4008408009fd0021a4802e080025f029388800c08011630027908012080048159a45c80fc0800757d5299480b4088f8b7000054804808005090c9f9c808c,
  0x80100300ac848016425748019e08100c10008dc8030083a6e5000174804e080020b009d80801e080008908000e304b12d002c05dd34001020b8540044840f1401c808007c90021bc82d6080908b005708801c032610043e08116fb001a1c80366160c80002071b4c004860c70c003c2de3d4001020085c0036080100f006e70805008038c9020470801c04e40800140806113002cb0807cae0cd800420801aff08c424805c08001c900b6fc80642be9b4008a08000c1015540800c1069c80032045d4c0088080b2ff00093c800cb8626c00440804ce7002d7c80400949740074922484007e7b6e50000a0d7a240050080a46900535480180b29b40016080013d00b220808c07046800ae0807f15001354804e3d345000dc08003c7004cf88050a1e928022625e09c006e087c79300007084ea08010c9065acc800e01aaa0001e,
  0x80055100e6648050081154f00085c804e5d16a802581dab1803042c772000200800d8d007820800a0800e1d0a775480380c8ccc0034d7fd0c0086287708004004cc38038020b288001c08005ad02bf50800608c7b40002080007f080008b882b61001c08024df021678800c03a2f00086061d6c0064080074b00b6ac803008004eb01e63c801e08002690292e080500815c95000b008010080035b057960802008026650042e080960801d95085afc808e60f2b800600299b8025a080be21000334805222f440001416f8b800700800dd3005688801a0fa2940052083626500006080c88abb700078335020005a36f01402222dbf98022212b1c400cc1c1b8400ac076d7c001249ce900018080033b0c65a080060801fe70007a4808608016190547a8800c08013ed00adf0801c080127331efa880aa08587b30001348012080090704f880804e,
  0x8004a308004a9005071009c08000130e29c8809e080035b007cb480520800133d69188800208021fb003bcc801c0808777009a74808a080038f02cb9882a20b5214015a080031d02e050805a0800a6100404480140802b9906785c8006d2ce38000a0802b1300ef34805a08064930029a0801876497000382536c000420807c3700035c828c0804b3b00108c83140801b6500193c80182933740028081dfa50004bc800e23c5a0006a0f3c54000e0809b1d00083080102dba30004404c6e8002e08048a1016074800c08006230053ac801808006fd0b2adc800e024578005a72f34c0018080fcb500097c80a80800aed14378c824c0bc0a4008e0800e71012de0800208016cf005b3c80663adab00088a620c00002081831f000374806c0802903002a1c803a08036b90358b080600815d1b000e70800610b774001208000ef046b0080680800c11006730803408005cb010d58809208bedcb00006480220202e00006,
  0x802d07000674804608000a7016ed880666a21ec007a75aa18008e6067d401bc01fdac000c1785540026080022d007e50806608000d302501c801e09788801b60803cc7005edc801e0e9f0002040800871007f2882f208002b344aaa481100801297147b5c800408012530a4e14804e0802a6b005610803008042730011d08072366324000608001eb87a5008002080a229006ca480840200cc003a08000b502d4808014bc4a88000a1a68bc003c0800ae71e19d48030082cd830005648012a9e76800a4680f0000c648308c03000f65e401ce153d580022080040718288c805a0800edb0272a080860da2f4010808b203300002c80460800067080011b078d09001208031450026ac80b40bd894001884159c007e180000766cd8080140a65b800120800e4b01879c802e0801c2d02ee188012082112d00138c80600299ac001801d124002408089f50003248006,
  0x81bfb9000ec48084070cbc00f80803ebd0426bc80a807fc7c000a080154901d910802a08006d91cf05c80300808dd900165c80540800b29001f448014c883ac002419192c0052080a74d00ac80806c09f79800900802cdb002538800c01b51000e434b708012e0801b470013f4832a08000b3080045501b209019e080880300b85480340363e40014085b93f000064802208006cd09ddb8803008004e10049f88024b1b040002008004a90e29008094aba2d80068043108001c5ead300048377f40003808024b5000e90802a05873c0034080580300039c800608000ef08001eb0917e9003c0800233080023b03cf9100c001b990006208037f7003b6c806a27f4f800060800e8f001374801286d9480014080269f018520803408009f701dda881440b6310040e2ddc2c00380cd1707000004808208383b700006080680a45891000010812a3354b4002a01e858000801a0180012,
  0x8006f7014df48016080305502d1e0804a085f9cf0001ac809a081c8710013c8805008007cf006778857a0d23fc000e0818613000098801c262e90002008ea75500001080220f2f34001e0802fb3000e70801a3f69ec005a09113800d008024af023c288008556ec800120c38e4000c083005b0003ac80120474880264080107b14f870808a4d9a94005405098c001c8e353c005c080022d080052f00ea15000c08007eb00bb64802808050ef03912c8006080440b0031b0803c0800059080006703ed79002630238c0046080014b00e340801a08dd45b00004c80221f3d28002408001d3080034701818100bc0803c85000b08801603a3ec05cc080187117144c80400800af1300b7c802002a994009a08051970083d0804208c51fb00002480300826b75000b94800c13a36400aa08003a9078400803001c820006c080bdeb000a28804608003b903d464801808297d1000114801202bde8003c08000e3035c108012,
  0x2a74d000a40820647000218801e08000c1080018506694d00520b0478003e05303c008a080064100abb8816c08005b30085e08036084900300033c80b4440acc00b0a2bf44001806565c00ea6a7fd8006c04cdb00030072eb001cc0809e0b00c70880ea1f85dc001a08008f5007790802a080b03f00aeec807208000ef4aaf288060080b80f0005c8800c080078b0025c0803a085597b00003c801e083ba9d0000f080201c1d1000ee08075970008ac83a4080b903003ed4802a2aa88800a608009230413ac80124eb4a8007408000f113f00080040803b8101bc48800c1cb7e00032081075d0000dc80a208015c101247880828dad04001a020b00008279efe40020c704fc002a862b680058080050300868880200332a8000c7aec60002e080035900a62c8030080013305b1ac8084080008352595480a808002a10a8d4480f61e3360020401b9180026,
  0x13342c001c82da6c005a08001fd080030100fb71002a08034f1025e5480a2418038018211128400060800c1103417880b2080005308000e503ebed00aa0801aad0059908190155a3003860808b910001c4800605c4b8000a27953400180879613000024801866b6dc0002095060005e0a2aec031e06298800303d786800120afe84001408724a50000d4800c0804faf02051c805a080049d0daed08058072fc0003e6326e4000c080c5ef000c74803a0800287153fd880c28e018c01c01ba23c004e080045503e148807a06dea400f008c61f700005c80660815c19000f988238080006d080009509c649003e04addc00763e92e0013803a2300026080036d00757c801e08003ad0a826880f00f743800101e4cf8008c022cd0022c0806187002568804a03838c002435a8740082080f547000198806008001b110fba8801284435c0042,
  0x15ebb4003c080271701a3cc803a0391f804260e6c4c00080755fc05a60802e1f003a4080340800599158f888014025d5000180817d2300038080b2080f827003c6c808008026b300c47c801e08400ff0004608052080062f0778d48012080007174c2c8801e0e40fc00140800a573fbac4800a08013af0049208018080a91b0056d0800808022ed014fe0800605417c002448545c001c08016f70080dc8012080023b080043f00f2d1005407cf98000601a004006e0800851017b60805208018c10050f4805c080f463000e6c80040804159000a2c811a08003370e4228803208794c001e08000355ef628801608165c70021e4858a1732e800f408027c1055bc08044080154903e158800a35cd6c0026080170f000d488070195d38008c1f2920005a080028d018f5c802ed64730005007a0f0004c4133580038080042525c0d88018080046900375880b236735c015e01e038013e,
  0x87fd000042083a51f00029c806a08008511c192880ae0804c15001a1c817408000c707d334802a67a1900002080e1830066f4801236096800340823bcd000180802c03b878005e080036d00f71480420800655010128807e1b71f4000e08008ad076d3080420395d400300800a970023ec807883d24400840873d8700004480580807e3500942c8008080103d00314c801e080c4010006b88028080003b080038f0a55290066080dae7005cdc8416cc3b900348090818d000020801808111470001f0806c0800af30664b880160336cc002608008e90ee66081a2284cc4001e2d46e000200800233596320801c29c6b80006080359905ba34801a08059b3002648802806736800080cb8a80004080137b00c6008008462710000a081b0a10004ec806208024050eeb988034080348b008070807a217d4400288760b400601469040048080260b00d1c4802c07e454000408001c10086648074,
  0x802a5f00ca60802ada59940004066ce40036161cb800780800167897d68803c080029301299080147eb9080064030240000c08002e70750a880545205000044155278001c0801445001a40806601c80c001e0807759004c08800623796c0024cf02640036080017f0209288050159e9800d60814dc7000174803208008f500ef6882b00811d6700034881ce0854d330002f4802603bd80005808000833a9dd080d40951f27000028805ec021fc002c6e50f400181ca644002a08000df02e730808808027a701c98081085c8c5001a07ab25000a0060bd000085337a000ae01b2140034064f74000838adac006608020b9160840802e080193121995480300801b3b106e0c80140825fc9000094804208012790015c8803008293c5000068800c035920002e27063c0050067e440058657a8c00420800fa72aab908698,
  0x5d4cbc001e0801093005400800229755c00280e97b4000208008a500306880240800a8b52cfa080400346e0023c0803a79000698830c867710001c2fd9180014080019108001e7016b11000ad622dc0134080446f00a6cc801c08000b5065bd480060801085008af0804a0d178c0034309c9c00300802ff900bfc481ee3bbcb8012003aa980072068504004c2a033c0036080943f0010b080181ca5e0000615996c0042179c10002003677000ca08e9eab000024800e090b7bd000020800a080107900d884800c080121f015504802a17a96000240800d790011888084080395b01bb70808c0801fa5000d48801e1886fc005e0800757c68c40832003fb00036616ba3c010e080361100b488823a080242900e41c801c0804f250020048006c2f9a000840800283080068300d9f9000c9b28c00062b13104000c08408a10000c48028062844001a,
  0x13d088009e2ba1d400c60806f110006408028080ce7b0028508126080afcf0038948486080035b0d7a1880d242f6b40012080023301c2f0804403d9e80054080173300f7a0803008050b70080c080120800823b3dcf4802407dad400302791cc002401f51c010825e7b4017e6524a0004208000fb06507c80260814a950037d080160802ccf024504800c080035512a074806212b4e80046a60a7c003008001190c91a480561d7d70009408009a9067b1880e6080832100472484ae08005090699608050022c40003a088974000608005e701674080721a067c00de080006b179ee08014088112100002880520804c73000a2c8044080010f04f4d480483979e400e408056ad00bf2c80700a8654000c08022a301ee94800e32e460000c0856b01000118800408047050036c0801a02bc64009a0b2ba80032080222500257c819e0818e1d000788808808000250763f88036,
  0x8003a100416480b40801169028a6480c664ff0800c2024304001e703fb8000c08005950945a080287cbbd0002609503c0034019b3c001a0809985000398805201bd7400080f4de4001608505a30003188080b2bbc800340800ed1006420802a1e16a4008a08004fd08191880260a9a7401600800617057414803c080396b00852c803815e85406ae0800d872e3388800c080010f1d47f080901485b0002408023ef012ef8803a068bd40066080a9850007f8800e080c75700019c804019758c00180b471400a208fafdf000018800e69821c0060250a8c003a08079b70002b8800c2f5d10003c30ff180008091c88000a0800be90085448048a1f124005a0fcff0006c01ecd8003e0702a40094087374b00005480aa03d60000be0238bc001e08003fd00ff1881560800883852324808a039c1800c0,
  0x8010bb16ac0480a892fab400420525f0002a36879c003608007cd0245d08014363f6800100800a316fc408803649fbe4008a080221b0faa5880b6343a5401181d604c00925c00f804f01066c80242080038b08003a900b2650030080b5d50038a4800c0801945001a0c8046080207d064ce08014242008000a02087400120802e010a97408030080197903a9e0800e08027530015d4803a0809257001770805a088bd2300003c807297ca58000608002cf00a17c8062112b080018066a28001008357790000488032081574f00220c809c1a6474001e080283101f64080c605469400d0080026b0b949c800c50e65c003c080d96f001fbc80265d26180270080028100bc0880e408344dd0000d0848001d030000409f88800185d5d480020027368008a02887400520800f4f154c208038363c10001c13393800383ad9f8002e,
  0x803e29011dfc8024080baf10003248014b8e9c40028080122b22e45c805c3b167c000a0801a23001a408066080738d008dfc801e01f188018c0800a1f00dda080f6021ce400141a800c069a0800f430570d880140800cfb003cb0803a08021970006e4803865194c001e0ca8700028080001f0771c08048cc0c9000020b9f57d000004806a08006470fc048801a034f24004c080d7090005dc808015b714002422206400360321e8000a0807ded0029948020246db40012080b0ed004fa08034700b480008c5936800360ba3c97000004803c02cb1c006a08000c108000ef27471100740fca7804ec08116bf0004908060080f4250005f082ee08049e10391fc80120821e590004d080280ca560002008027e305f5a08070cabb40004801f5f000320421dc006a086eddd000168808a0c573c000e0801d1b0431188010073638000e0856be100002c8034,
  0x86119900020480125825a00050080067f0dd2c081cc61f0f804587a9938000a080247f00234c80080a49d400ae627cb8006a080bcab0034bc802a080035f092df0806e03fc7c008e0933fb1000018805a0808209001d04804448d70c00120813f07000118808e8ebd440062094b1dd000028808e0805bf3005814801e0f2dc000080801a6b002530800a080ca55000384802008072d90078a48042080345503a47880042176b000200955bc7000010802808019450081c0802c080259700062880640809355005e2082c00a526004e008006c501432081623d85fc002e39fe4000783f4ad0001819b5a0004208009f70023dc800e05f6800028080721700051080180800be943c200804a24a7cc001e0805e49016bb0802484aa7800640800c0b00e820802008012b3003ca0800c44a578002a16760c001e3f2558004634e65400060803b1b001fe0802a,
  0xd90ff80002080052901650480342be5c4002c81ec9c00220809203000ae080620802c39002ef4800c0ba014004c2c9cf400200802573007594823210291800c0080d44b0002e88162080d523001854800e099998006a01c5b4005608134090002788004080095905556080360801b9102fa3c801a08127d3000940804808001c1155ef080340ff6480138288fd8014008001990211b8819e08059bd0015ec826404d92c000c08000a718b774807008002dd57d224803c0f64ec00149af24c00580805527003384803c0800815022044800601e76800380800d21604d78802208006550d5c24801e080954b00196880380800a97a98a188108cadfa800e2da29a4003808025ab00337c801c483dec0014740cb40034080b2c3000b048018080037700b5d4801e080ba0d001d70805008231bf00031081840c211800021ea874006a0800e9b4ee2b080680802dc500326080ee,
  0x33e9900010081270001a3fd7fc000a264fa800c808023ad001dd8803633c8fc0082080011500eb688012409cbc003008009716aaacc80120800089080042702acc1004a09336f10000348064080021d069c5480a201e660003c22534802600812ff50001d8800a239b2c009e24a56801200a45c0b000008800a0400a4001a0803fad004db080060804133004b648058080065b1185cc81080403ec02b2048360008c08001c108006fd00963900481c3438004013ee880086080029301367c8028080188505a18c803002790c003008043ed006e4c8032863c780004080078b48fe10804408000ad053e58803a0872e0b00005480e602ba6802aa08010b1001b6c8174080934300782480260814233000aa0800a080063d004e84803c08075b5013e0c8044146da4005214c5080032087181f0000dc801e08017410084f880fa08f178300003c804808015412de8a480f20800115020660831c,
  0x80083f964410808408101bd000468805a55eb1c0204727b6c000208003e500a2b8806604f65400040cca1400540800b2308e374801a03c278000c080023900ffa0807202764c00b404d58401bc0801b9d07a65482680802e0d0045cc8060030cb400082d9154008e162ba00008080041b360e9080884ff4400008c60b30000609d24400340808ebd00029480a205f08803a8089808000c0805a110004b08032080016f01f07c80528de748004e080001d08001a526e225003e0be750004808049030038208006082ce6d0008fc803c08006070030ac800c0804b31008914807e08013bb071fa880064d61140006139ed000164c48ec001e08020770015d8806608083e70021e4801408021b30029d4806c080a23100043c804e08c0f110000a080945e35d800c296fc6403cc0233ec009c08207cd0002e4803ca8b18c0004080017f080038f02706d004a,
  0x805aa101410080bc08005175227a8802e453cfc00b67b7dc002a608000a7080050301577d004608021e5003378802a0804c2102f2ec800c0802e3f005fc4807a0486b8001e0801aab1dba54804e080060700269083c60804831000dcc80400869e270000248132080003b08002e703c54100240804c2d001ea880c80801ad7000ce8805808014450010088024080e54b006b708038152000001e08020ef0009bc80040807357009d14800c0800061ca2bdc80186e835c000805e0f4000a08001150b4cf0802a0eec2c001e080018597b9c0809c08129fb000ac8803608008711029b4802c077c9c00de0800223008c788018b1a498001014bba800e4034b9001dc08002870e14b881d431cf7001d408009f700674880d004bdf8001e080029300be44805a08007ed00658880540801cb7000810800808013ed007120800a08003730463d480a89ba87c0050022ec4004608007c900b550801408009e3002548805e8a561c001e,
  0xe3628004408005110065c080c4193b1800387f38580088080078b01858882e45edcb000122373d4003408001cd04ad6c806608002871bfee8849a0fc56c00e408562ab00023c809a080f7eb0017b8803e0801cc9085b94804021065400180800de55d14f48002369218004c2743e0000e08019b501bd54801208087f70126e0801243950400763096f000ae08008f900a41c802602eec80084080029300dd20800c391b28007c080017f030f90800e623ee4007615cc7800960800e75084a44802c0642d401a20804177049ec081ce080017503eba4837a0800bb902123080c60e989c00ac5dca7400a40bf04e70000048006ce994800061de804007208035810005a88024080004f08006df03df41002208074a7003b7c80b0081c47d001c0c807808096e5003a84800a28e5880020080321d003218801c08000e3036f60800c100a88004e080d981000ce48036,
  0x1ba92002300800cb32e6900840808000b3080010103d5b1025e080016f3d83bc8016085c0800660803dbb0072b4801408053b902e51480122c5370001c04a088006c080008309c420802a080386f0202ec802008000df714874802e080013d01a0d08002062c140022167a18001a080025f268784805808018fd000a2c810e08039250422b88054080085332df0080262527cc001e080314506d8f8800405d330007808001614e4c80800e080078b00ee1c801040721400607c455c001402d9ec005e080044300be20823a02393401d0080341301984c802a357a7800365fbfc4001e08093b300a5d084321cc54c00548236dc003c089f68900001c8006cd1300000a0b6e44007267d508005a0e9d84002034f6e4001c08011452d2244800208802a9000158806a08000d34189bc805a081d43d0000f080260800d5504625c803608005bf004dd8804c08181ab001200809c,
  0x20840000a08052c701284c80120800e3b3c84a8804e02a80400140ac5c4002201fb000012080c4990001a48026080d745004b708004080595701bc48800c083559f0005d08006080012502709c8044050824002e0800943179b80808c3092c80004257d60005a080629f000dec80200806c9b0047cc8016106d40001e4d6b5c000235d10000ee0800d2b1e405c805608016b50371a88574080015b1ff6508300080bc6f002b508026080669b00058c800a080023901ee10806208000e501f78c8018080ca37000304800a102588001208020fb00648c80722453a0006e08015110100dc800403462c008408019a30023dc80140800511003a34801608006790075608020da08a0008808024cb0026708030565170000e08166550019c4801c080059f64224c800808642bb000124800c086b8e7000064803001b554009c08ab7ab00003480a6080363100663080320949e400180433ac00ee,
  0x11663400ec080d7ad0055f4800602701000d0179eb00042080384b0005f48030d4832c007a037d38000433e490001808012290680a08006080133700168c801e0800c77362118800c0802c570021c08002049dbc03b8080025700c30c80ec68afec02760801df90d194880b20808bdb0008dc806607fa580050a7c67800184820a8003c0801df5008ff0804608003d140bd4480bc45c274001c080018521618c805a08000711ea320803c080236301fe7880085b1a38006a09fd74004e0815adf0001c8802013734800782b2dd8000635ebd400040772ec0014086b8f700002c80240800823005bcc8052a1bfb0006208006c51b61248460080d829000384802608013431a4380846e08002a10a426c8030236e3c00300afb74006408008e100d1ac806e0801de10056c0803c08002b3059a6880240801b2300328080a8080035914b150801608018df0e9d0c8062,
  0x7069000058080035900e3d0804e08a17a90000e4800232a5500022085c08900017480c2081782500263880ea022bbc05ca59018000ee1c4004000808003b900439480366d6af800180800313009b188022081d1bb00036c803203d55000300886eff00005080940540a8000cb31e1001e802d7a000c4080247f01ced88024025e90000808038710004008010080023907992080a8101d30001e08a6b4008c0800257055c84801c02fbd40012080026500de60803e095d4950000148016080006d080028109d729000c03ee20008008090fd000260802808003d1005850809c08000e95dc048805c08001dfa36e20803a08147dd00033c802a22bd9801b0325ff8038c081686d000320801e08003371b3014801c0801ec1042a1480d408016eb15e35c80cc5bcc1c004e08014b70077f0801e08011a51e9cac804e0800355004da8809a100003b09378c8054080586d000e1c803caddbf40078,
  0x2e8b800303ea5780064080025905bbc080b0081ba0f00142080720d826c00f608019510406308712145a4c00020800fe90022d88052080022370d1e4802a08001151aee90804259dbac00bc08071210002a4802a0801459041d20800404e558003808224330001b88016080357d05a024800608017cb004b908018080f121000cc080aa1ac564001e081268f000350801c023898000c080006b02ee6080026ea07c00120810c67000128802e08011150127a4807a0817689001978800a01b77400a4691ec401e6080029308003fb006a4103c0033a4001da5eee9c0042080f7b1003c28804602f4540068080925700046c8078056d6400ae93a4200004072a68002a6f5b140024080001f2637fc801e031b0000540806b93003948801808023f30028f8800c0b6850008a0809985002b2c8014080f67f004c24800a0e2bc0000e0809881001e4c8028080f04f00017480aa,
  0x82a8590001a8805a297b5c00420802d43000af08058080062f05e260800c080553d000bb880440938c00036348c04006009764c0066082c603000118804608000e9080032907af1d000e080328d000b60805e814d34005c186e74001808020330315948010080020b05e524803601fe90010e11c784000e080004908001618408a900360337f4001c080002937bdec80208736dc001c10b15c003609188eb00003086ae08045a3039174811c0699440084b19464001605e488001417b640004207e5d4001e023e000022080276d00327c808a08000bf3465488002080013708003a10227e5001c0849f190003fc8050cb2604000c03ded4001271af7000dc08027c1071688802c080018d00c3808010080035b0dc6e08048082ebd700009080140206d80006080022da765cc80b40800a9900234480100800265020e44800601beb80048080246701eaf881321a84c40056,
  0x10000434d9ae481dc0800fb338cb84808414620c00e8174e94005c080074f117a5480220805b19010398804a082ebe50001e4808e0210780014080052f134ce08022290a84007a0802f7d0015b8803c0d3bd0004688b06c001e1eaa28003208000a303c35c800435e08c001a0800c77005cf880c0082a83f0000b881a4080092300220081ea080118d4bd70480660800fd31045e0801e092c3a300000c83c808024a100085482220812f790000d0800c0800c610020f88016a2b5a40012272838002030cc6800880800bc3136728802008333fd0000c8801c080038f007fe080a2080ef1b00030c802a6a8d680020214588000408033d3018fc080207de100004e4c59bc0052080184310dc408050020c60006415e7a8008001adb80004080092b0290d080444ba3e80072085319100007480be1a4dc8030c0800d81010f5084520f87dc001608038d5001980805c,
  0x8e2291000020801008012af086880802008034e104db408030081b5c30000a0801208002dd4a4a0480fc056c8400b408001cf052d8c80460801387001950813a080224f05a2cc811e080059f79c7a0803c1798c800260808a350017a4802208002b300a428843a03d42c029a0800373009b50802214e98c00060801505058f20803232c95400042d2a9c00a809c5c40006080226700e5688024080035f23b7108054756d0800140800101411d40800c08005f30042b88030782f18007c080012500fe70801a0cbc0c020859355c0060c3138c00269a528000469e37240002120490005a08035ef00079c804c11cd6c003008033ad000bdc80f0083f62f0005f4803208001c104910080701a67600018057ff0001408002570800557008ba900581ea218020608017f3153f7480e40226f400220a0b00013e5af12c000c09c2f400c8080b609000b4481cc,
  0xaa66cd00000880160807a9f00189c802a959cb8000232e864004279a680003c17a7280460610b480320080704f0166e8800c662bd0004808008410045a0804206e17c001e041960005434dc98000a08281990001bc800e0a45b15000008800c1e6b30000a08002a501ae14802a0b03b800980802d4d02f7688042080060d1894e4803c08005b30049848018080103f00cb54802e080badd000870801e080d87300099c805002b7b400d208091f3008ed080160802983000b1c8048c8480400720c5c70005606e13400822214c0004e080468100414c809e040ad800a80805db900626882e0080374900fc7880c808017cb04464881200a4dc803b20800dc9002244803e08010c10f85488034080249b10d7c0800c0810639001f988024080179f11b3e08012b1348c0018080618700d65c80020dd4e800460802063017ba4801202d228005a080c3c70049748002,
  0x80015b03492c8012082c52d000a98801a0802113000754804249796000e40869385000038807e24012401d41c364c0168196e7c02c40808c3900240482ca64ebd800040806745014580800c3d73b8002005aab8001027bf8800360821ca30004bc80200800c770062a480be08000b518162080300848bf30001808006080007f080051b02418d001a029d4000640833b0b00004880602d9858006c0800a3d01ec608036260ff4003e25146800ea04fedc002a080018d021bb0804608011a707722c80182080bc002c080121f43112c804069ff5405240864a3300002c8160083f7c020c03ced40018031f7c00183fcb0c00108c06ac00020800c6d052be880280802cef0009d880620800fd9042bd4805208002b36680a08090080a3d50033c080260788e40016081cbaf00013880120370a400020808cf30032e080400800b655ed8e0806008000e39040e0802c,
  0x5c3cc8001e0801acf0024c48046088e9cd00006080a212a50c00200802d610b78b4801008002bd00c78c802a08001c10a91288018080052f004f68806c5a40e00032084ca8700019c80420800527003218803c0800373006500801e0ba7c4000a01ad90000c080296f019a2880300803059004698810e082701d00026480ae08154b7002c40804e0805e21014b2c800e02e618005e2a27fc00b60800d875c8fa082ac5f1a5805d61e4b74000a01e2b80006081212100114c801e4a59800030080460301b060801e0800cb919248c805a080a4ad003f9080d815eb800002080229101c69c805a1f94d800180803cf10280b8800608075fb00152c80ca080146f2a79f8803215493c00940801ab1097a7c8054081e38f00063c80960805b3d016e7880184d3e08000e08107db002024801c086c9a900003c8050063754002a08002690a606080341e0af8002c081c91f0000e080462a3624000c,
  0x806179004b2c803608006f1002b7880180800eef033d78801c080004708000533c69f1008402e848001e08004d5465b1c803008016e50071ac80360801d8700a74080d85075d0000e4d35e40006bad3a8000a72a59c000c0802717010254808c672724000a22023001aa4654a4003e08003d124cac080fa177384015808223c300115c8004d4deac002a0800551bdccc081e208011630012bc80be080002b08001df20280104b0080d1d7008a608014080056502976880120801aab01a324800ca75d4400520800175080036d01afe900500804ccd00b28880300307d8002a1778b40022080210d00cc00800e08130270016cc800608151450000f8803408008410022b08014091432b000028809a49967400240800049080007f07f045004e080027700d8f08014031958003c08003f101f930801e165f8c000cc3715c001c6745ec03620802777001340833c0957e8001e13e31c0010080da710004d48122,
  0x8002e7080040f013bb5004468eb1c000c03652400d265716002b2080098f0cf40484b0051c34007608032350023d08006081eb0b0009b4802408006df016b84800e04f5400006d6220c000a0801169004ce0803e122aa4001c08017bf011ea4800c080111500c57c802a02e500000608003130142bc807a020e0000588ad9500086ad8894002208001c991f800801808e34ad000030800cd225380014080089f012ef080281bd440000e0597d40052080cdf7000780812087aec0009808005d53ea0d0802208035e70027848054089d84002c02bbbc02460800bf5034cc08022405804006601f1d00048c04620006c0800ab5075828813809561c7000018806e03869c036c3005cc005a080c24b000290801602f9f400182cea4c00f608001379b6fb8801ebd5754002c087441700002c806a1179c0000c08012530024488002,
  0x203f4000380421f00024059be8000621389c00541af294001c0a2b4c0024080179f225a2c8014080051b0042dc8066272720014e14c40c004408016c300d7e4801208f138003008067270069b8802e1ecf84000e083d409000040801e0800b65062164805208000df021660803c08084cd0003488726080e68d00729c82c08021e4002e0800a1f0030c0801e05166c000821619400220807de9000210801a0825109000a84800c09fb140064c6375c004402fad4000c080033b00ad5c801e080207d00334080580804f19002d30801409fd3930000088046080f9fd00011480362e5390000210000a30633a4801e084b323000070807213451c001016e81c000e0800cb30012b080400806c290062d08038080af43000920801008005c903288080180443d000380dac2000180b515000c00800175b6e130801eb455b4001e080009502c858800a,
  0x15a5900012077cc4004208012b30075d880b40375600018080147501d9d0803e08002c51e6b4480400800a3106de6c801202835000025a32e4005a1128e800220802cdb07662c801e08001e700dba8805402b29000120800dcd001af480c804bb5403540805707000944802a0800c1101b4c08064027be8001e186fe4004e0825ca3000120826a090f91300003c809e0801feb004d9080880d59000152108a3c012a080006d024798c080080807700a088803408000c12f7060800c01f368002008008514b5518801c080048b024cf0808c08010794855788028026298006e08000ad08000e30276c500340803925000534800e080201b009608800a36ef64006801cedc00060800f290026f88144080438b000790829e0811a2300054c80d4080058100974c80220548b8007e0a31cb300000c800e08713110000b080fa080021d7695b48014025fac025c0801f0105822481e608037a30028b08018,
  0x800b1b00b98481ae08030e5002358800808054b3002db8803408000e947b2f080423da34c01b6080206301b7e082fc01f2c8034e81d07c004202d478004206115c001c0837b670001bc80186485c400120807d03003a9880020850d13000074804608004fd003798805c05eff0003a0805125022e248002080252705e6d8804e02431c00100801a93007734800c0800053b250fc805c08116a50007f4800c082fe690005d48226449388000685bccc00440bd9751000004825e233bb805a608004d52b28fc801608009851a5c8080620a396c003a421c080002067214000aa69b90002c0805beb0002d8800420169000321d10d40082445f68001844cc28001e3c104400120b6f58001e070ecc003c089abc700003c800296076000fa14ed04007808027af04773c803804460c001808008e93b8ad4800a0800b8d0066d8806c,
  0x4c7c000180a0fc2100001080040800f4d00efe88060071d48000808024790e65588024035f50001608004fd00b61c801e7b7cf8002a067434009608007eb002d18803210083400307c34cc017297de20015e08001a3028fdc86580806647013d648008081d70b0001ac8060a5bb9c003408043b50003fc80300715740006080007105529080300800761065670808403c1c8000e0811b21003efc807e08008cb04c6f080180801d63040d608006082451b000f2c8018082d5d50002848096124168002e03783c001a0878c5f000028801c1a27d00024da533800181eb35800740802665000e30804210ba6c01362ddb600026081ec3d0000c4800a455040004808000970b5d10804e0801c2b0d31f480743c9d64004c080f305002b5c80aa0800a8101874080161ac3dc00120806a67000a5080081d85a0003c041878000c0803a2703cb908036,
  0xa2570000c0280680036c32e7400060204c0001e8c6634000e10da98005281306c001ebe0668001e02405401020802b4f0030a880200800593024428805e0800d8b00bfac80601a3c040008086c14000a08001f70ff3d8802c08007559c367080160800ddb258ef480420827dab0009608062080018d16a05480042c5adc004e531fd800ea038604000e7e0f88002e0c3abc010a08038c500048880220800043064c5c80c8080125f0018d480ea0800463059410858808024f700bb6080820801b0505c33480120800167015678800808003b900408880129be8a400160800233080046901975900020387c400840b76f400460801079000e40809e9d103c000a0b5290000605dec40054080637f0004a48078084469f000114803e08017a50021d080282a5700009c2b74d8002008026f5000f98801c07d370007237b3e40056,
  0x135b08000a080003b0a7ed480066c271800240800407029220800c0e6718001208000bf02da14800e081b991000968800a06b64c000e7fed2800400257b800080841b010002f880823aa46c001254fc600066080554f00030c801e0807a93002238805a080d7a7003c3c80d2080022d0a1040834a13470403a8030e84014e8238c0003808b8a2f0000b080280800d3f02e98080205c9540007004e5a000480816b83000b1080d28fd30c00120e353800080bb41800160803d4301d814801e080001d16dc70803802c3e0002a0740a40028080021d98dd5c800e396be0003a05cacc0030095b8c006c08012fd0058748038080247f02cd0480d0080071f00b6c4806e080048b1026b880521cac1c001e0834b5500004883260802c81008624831801c16c01025282080096080022d0a137480d00478d4001408001190196248112,
  0x801b830025d4802463d9d40024080059300594c804a9860b0026a40621402c42b71040334bf1e04008608003f506b5a0800a08001b7080060d014f7d00a86db3540008080922f0009ec801827f5bc003c772834006a127f50002a08116ad00072c801e0800f25007b60800c080493701c9c8803c3d58d00036081368500063c800e0801aff0bf488801c08001cd811f50801e08056710062348002080285d0170f0804c312d08000e080877f001664803a1c64e800080800e7d00594881180ff0a800602339e800321264040022adc0400002080059f03d84c8004082942b0001bc80061ad76800ea080109d02ae94803c04fc7402d8080030500a8a483900829baf000ca4802434a3b4002208008f900798080c602e77c02a035295c00380802513036cf4800a104550000e080103d4200dc801208002b32cb67080b201db140026080d70b000440803c,
  0x21f240000801cc90004c08008a5055188800c080cf9d004b00800802c8f0001808006a10055c0801212122c0022080c6410023e880260800251040e1c8094080006108002590c597d00144d7c7c009608000d3080064d01bad1004610d844002a08002330095d0801a02c5f400189ef6540066034b80006008000bf02f440805a0dacb4002a081187f0007e8803a08196f7000a1480f8257a2c006aa99f80000e53b544001608005170118c8808a3bd504000c080006d02ccf48050083313100010480042ae01c001e08002f501bb88812601c9ec002c01fd540042080051b2fe1008018080374f004070808e0801021042684802c53a014000a4a3ec8005602360c00d002a17400b6081135100313080e468c0c800580804613009b288008080480700f2c8802e1f497c00260802bbd001d20803001f40000280800bfb0293108044080043f00aad8800a,
  0x9e82c003603049800360800035080079f063a8d009008013912fcb5c807e0f8a900006036a5c000808003fd066b4480300ecf54004008012cd00984c800e1ce8a80022099f39700000c803c0804adb03162c80120800049077cb8803c03d680005a08d035d00003c807801b33c005a06259800e427ae600356080376101639c82e008001150a9be480500cca040010164e2c004408008a500220c80763474c00050080358d014d20810e08019b100f06480e8192324004808001a365d264800e078368005a080010705110c800608123190003c8806c2d5ef000300be870002841dfc0004e09e0d0300000c802a08013f30eb7d0802a09690c00380bb396b000004806a080033b08004c70049f9040a08003a900ea5c8034080265909036c80540217ec0014080474b000904803a08077ad005b38801408e193b000010804c0f9eb8028a080006708000e925a3a500100805fcf015b0483a2,
  0x801253076e0480ea3e9fc80426080286701b6a480400db8f400200b426c000408d390d000024800e0b54e39000008800408001a5027f908012080002b080043f0abf55001e616110001e080064706651c801402a54400b208002a591ad18802408001fd03abc0801801bed0007a03d324000a17ca7800720801b91000b4c806e0891e590000f8801c08001a307af10804e08060ad00585c8030080187100996c80480800059075bac806e08015b5008bd8806c9a14700010973d700074080397902ae6881b008004cd016e88801c29b17005ea08016150028048006081eb5d00109080046ee4b80056080128f062f0c800a05b7e8001e01c32c001201a178000208002cf028b048034023274000cce0b1400a415637c00540854ec900003480a21ed910000a02822400c8080448f01b93480dc080006d080008b8d25750018521f64003208021b3026000807c0db1380012,
  0x1ac760000604d54400620905d8500001080840800b2d29a428805808afb43000018805008038dd0022b880241735f00022080c4eb00090c806607dbe0000c1ca6b8000c0804a39001230801e082b049000234809c08000e9080017b2af15d003ea56d00024a0809ef500060c81dc08755ed0000748012083825b000310842a89d0e40032081a25b00236880100804e17002388803003c588004808064f7000af880860a220c002e08000a7022aa0802425e2e800480c96d80002078d940028025cbc00740801ec1000884800c080016f5934dc80160879d11000108801e0fb5ec00069efac0004ea24d34005c0804505004484800a3d28b80008081c5bf000dd880cc207a3000161f2ec400aa864eb0002e4cdd6c00080801ba702d6c4802e352f68003c01cdd00114023208001282ca0400b6080678100af2880cc080444503bfe08432,
  0x8000a729f3ec8022363c00000808010e70066b080ee0800595004e84820c0815ce5000184802e226e600026019e7c00700801e0701271480c6080b56f0096d8802c0800b8d001870824c081429f0000c880460800ddb00198c805c080033b00b8f480520af2f000301eba30036c5fe2d800060807a5f0178d4802c71aab400280a7388100000c807a1a27f00018080033702dd0080a02becc000442bb158005208004bd7e5424801223ba7000ce0809b51000a248070080eb5b00012c80681d5cb4000a464130000e080258100124480422148d00012080382100040c806402e56c004e08006d92ef6088030088e1c3000108802c08294590000b080960218b400ee08013431e0168813a44f7f4038a080146b02f62083540800b150060088028080ddf50008b8800c080029308003e500def1001809a7a0002008152ef000320800a086934000e08008dbca8290801808005271b5a408010,
  0x1998dc009012e2f400d008023830060cc810808a0cc00fe2c0750000c0810c4b001bf8801e0d208c003c08007db0869d4801802404c002e08050530026e8801e080020b366d5c800c080bbf90004a4806ec4c418033403bca001c86006f000324ad23c002204516801101e080801a423fd8000100800779013560806e5dcbcc005e0f2b68020608033fd00064c802e0800355d0c1a0804a49f40c003a080166d1162c880448a7db00010089970004208024170d616480020800a7500279880a641429400aa01f91800040802d3b004f80808408004ff04057880560801837000d8482e84915cc00a80803e8100f82c803a027df8000c080063d0181e0800c0803fe9003af88074023960005208000a7134fdc802609353001c00807441003b70803e0800fd9038f5480120807be900083080040800a3d016278803c08008a50be6508026,
  0x1c22400720800823047010802a08008e9005334800e3856c00024024158001e20000077e5d4c800c0801069020fcc802402ec540082a6e46800860802db50004f480766af0e0005c087ba5d00008880060802da10007048024082eab9000074806c080075509b7f48066083696500071086840801c3300125880160800313067e9c8026080395b00f7108012200000540926480461ffe0000200d5f400010055f2000a40ac67801f216489c001e7e8498001609f990f00000c803c10ec9c002a08003a10089408024080688004e080560b001434805a083a79500010881040b08a0007008000590918c0803608006497f91c4801817fd24001a32a950001c2d0768000c080c7a500012080360b0c1c0072055830021208011050035b480d81091b4000a080202d01ec4880240275a000540800e5d0027a8802a080480700047480540809073002f6481d0,
  0x8000650800097040291001e57ceac001208005d502a33080b40b4eb8001a5c374c00f4b6cdcc00503803d40042096b08003c08080db00395080b401f64800d2080059903b2ac87bc0b3c9c001805ab140004080d0bd002fc4804208001c108007c30099910036080b31d0066848048080692f0016a4801e08005771d4fd8803c0800071030180806c140418000c080004f08001d32c89b1000608a38ad0000b48012cf546000180985b0005a082a76300035480140802f0901711480640803e65016a64800823f9ec0070194304001e08005816f49e08008153650004001a2500014080a765004d78800602b00c000a08005d14bd63880c208002ab045b24800a0fc270002431d238006224c47c002a806330012654c4c400c45e95fc02f0080020bb486a4816e57c700011e081a2eb00090c8030080eb6f000714806201afe001062d9aa400c0,
  0x80019100bf7c80b601cae000840aeb505000008831e08446e9000074801c0bbddc001e0801ec50ac788800208001b174f14c80422bff60002208005e72b1cdc801e08030ef085860802a0800377178a1c804a080233504f70880186d9da8004cbfbc50003808005fb0e50c08436087c1a700006c800808034f101924480ee0802cff04354880240800d8724e7608114080091d04b528803209346c30000148052021f3000200800223009670809608011ef000fac805808008f50676d48096080001f1a2428800c0800269080050b012c91000e08004fd0056bc81bc08003f500d31c800a07fb780006b50f14000e0800b03aff94080f601f4bc006a080014b00dc80838008000fb014c8083a2080076106e21c800a84fbe800660802597006a1480384370cc000c0804b49000d0c801608a0ee9000018801a0b233c001e02bc580022099abdf00000c804eb00ce80048164b68001e085104100015c802a2658780024,
  0x80096b016dc0804208008db0476cc802402f564005e080125335665880f00800e2f001f9883fe0ee91c005401ce14028eafaf480048080005908001bb576b390022080e04500081c804433920c00460801a7b01e9f08030082746d0000f0800e01a65c00a812e734003a08000fb080023b011671001e2cfed400ae08f61570000188024040650004401c828007c082b5ef0001b0803c01c42800d202f6f4009e106508001e071ee4022e5bdfe002fa0800277009fec8012080229f001618804610887c001446a374002846fa04000c0ebe9c0090080c109000d44823a73abc8008602545c0064080064dc54a1480240819fd500027c80240800d0310ece4800c0840bcb000144804e080749b0003c0801808010fd1e129081040353a8001e0811bc70024c4807e08018a7028870805a0802f4b001504808e0809521000180806e080b05100064c80fc0891abd0000ec8010,
  0x802a1d0201e8803008002a50161f8802408076330023208096080141b010c5480242eb364001691464000380d8f7000400804aef000ed0800c081be5d000468805606c14c003c0838fcb00062c80520800e1d0a8150803c08019310010f88044080050903caf0800a18665402300800257051e14809019dfbc003c080c1ff00721c80460802485034398804a08024050009048066080008b68c3d880040800abd59991080180803cd1000540805a03b61c00d8088ddcd0000848072806ec805a27c165400342a74f400320800aed001eb88016080376100e52c80540800b470303fc80200b50040052080370700fab08012083a23d00030c80b6ceb960007822289000761992cc008434c9bc007e080ebb7005ac080180e19f00006080009508002e70cd95d001e080088377f3e8800c0805beb01509080e03a5970003a4a29a4001a1df5b8005a03c25c000609998800e4,
  0x81423d001cf88032080013308003b3018fdd002837cfa40020080000d3dfd24822e0803f79000a8882aa080079d2b230c80965f2008002634477c007008007db00828c801402c7f4019c0802a2502f4e4803e1812e00042087ffab00006480040fd9a4003281287000c608093e5009f1c80e408001bb01219c80d608018770042f08006022a4c0012780480001801fcb0005c7d5d78003a18fa5c009c0806f9b00027c8276069600016a08056390100cc809a08000c50800125060709032008548150000e88064080017f05cbb08006ceacfc000210001d30299e080b212db6c003e08000df08f300803c65f3680042233b3c00040829087000084800808000c10800355025905001c186b1c0050626af400c0080151f0f076c80d60800cbb17f628819a412e94001e080025f423368809408c4f0002a02a5c4000e119f60004c04d08803000801b65028f988260,
  0x800bcb004a80810c0805ea500052882463d3fd4008c081ab9f000824800a0800a9f001d7080380917c0001803889000580adca0002a09995cd000024803808008150067648024a5f07400dc081f84013e080279d0030608032081c8bb0010dc804e080033b6a09a080720800c5f0403ac81c00800cf10014c481ac08013f900178480580b730c00180b973c0050080006b67e94480100a6304d00000c802c115964002a8d725800b84dc868006008121d50001f8800608062ad0005dc8030080082100600c801a1b201800040806a370063c080e608008510e45bc802e0802e1904786882c6080003d082b3481120800419277ed880e008692f9000038801e0197840094085e81100021c80e6080b69b000668804e0eca4c00700800c73053d54807a08004b1038258806608063770002ec82ec08025cf1066bc80020663e0006a083964004808090c5000c2480060ffc9000140fb7580028,
  0x8028bb02a3fc800630c5b8003c24ff00001808005ad093c3080500983a570000108492080577d005e64806015a28c002e063f90004208000d351fe64811608001b16d94c0800a08003a103adc480900811555004ee4803008002f92a420c800c0801e2b006024802a0800641b655c0805a0bae04001409b504005808018b9054714804408001910800251061fe5010e080006b038ef0839c080036d044af8809604846c002218fd980086083931f0000c4803a365178003c08012b500195080ea0919bb50000248036080e2190003f0800608023f9000714804208dae0004432684800360cb93c00461b2b200128081b877000850809a0800fd3000f6c81a0080c59b000c2c801008052eb024834801e080008305d3008062095e0c900001c803008007b50075bc807c0cecdc002608014210e21788012042f7c00dc17ec74015c080204d039e94802a9cecd0000c39ad58003259821c005a,
  0xd512b401580805c0900032c816e080015d03f94080cc08520070001a8829a0800209011944804801c91c00180801b59001b5c805e58c728000c08000ad08000d30299a10020080007f02672080a6096273f00000c801e4be1a800c00800053080023b049459005008018fd009b788028080008b080015b33646900360812253001b84801e08000431c9e0080060c2c7c00544019ac00bc68303c00d05f9c7c00b40800b11090b64804408b62400664a657800ca316f2c014608011830788188040080115f0675a880600820b6900046880aa22311401c6359118003c25eb40006008001330a2000801e080051b023754801e08178030024a8804a080036d007c8481aa23ace000100800e3501998080387856900046b0e62c00500f849400760846c3100004880d4080061f01de7080400801d4b003e1080320801d41016f0c80be1e43b000686877a00016080045d0628a4804403153400f4,
  0xf7350000e0b666c001e080b5e7003308802808039fb000af880060800239080058f00dd050134030e9c007808017d5000fec817438d6dc015603631000340cb1180018653ce8004a243cdc001208009ad0029e08028077790004408032290303888126080684d00075480fc780d9c01141637e401d40802fcf002414804650533800180800449015408800c03b5e0003c08005cb163f98800608012bf0fa08c801808104cb0021b4800e08000a71c3fd081120820d2500009c8012080094f00a0c880fc029c10024213b8d4017a7ba8580028ca0638002a39e784004a08006fb0bf560804c080017500976881581549580042080092300295480340734f400784594d4003c1c6d64004e0832e19000078802a022f44009208022670e3590803408000e308001af01ed990084021600012e067694011408050ef00049c801c10000e907beac803c,
  0x624140012081bd1b0015b08012080810d000604801890ebb4005a080481d0202188004715ce001e003d26001920806949007bfc800e08002b301b5e0805402c6f8004c2d65a0000809133000062374e40040083b8750000e480385d326c004208137e30002b0804608011fb0540e48044080d9450006748006ada3b0006608ce179000014800a0a27b00032080368f00977c8066080013d019b208328080b2150013b0817c081ee950001b88078147c3800580800b65003678801abfb72c0010080179f29b38c802c01e9bc01e6030980017a754e740036107da0002a08005d500cc5c802406395c001804288c0004080da3f00237c801a69cfc800c4080016114bef0801819caa0009002ed400002772d24001608c79000141383e800460732cc00c60800de500645084c202fc940006080061f02d84080d8,
  0x7651800782456b80014188cc0003aa4b20c000608007730066c080740bd958005808084ef00040880060804f8700cd2c807e080079f00ed60801a080024100a564804018c18c00240800101d87b9c80020a8ee0009c1624d800fc5692d001c208055ed00035c82160464c00030041120002e08001f3029214801e0803b710005b8805a0800233029ebc804808077f9000ce4802a60567000020805c3900086c80ee081059d0003f0802a080009744a8ac8060096bf4000e1eb3e000ae08007d3008c5c81423deb400002c6c52c004c0800cf700275480320802807000f40805e0811d4f00392480423bfe800006bb8e640032080b23f00053080102fc1f0003610803c008c5a21bc004004a0f400e60619a0007c08023ef0008b880fc7ece70004a02b58c011810e7a401ec02522402a00926340020,
  0xab3ed300000c804a080062b2f7b488028080349d0009788054080321d0008a0804e4f077c01ee081d42b0017a8849015dc98000808000b327a858805e0835141000204804e14b3e0015cc8f3e80008080c77f000218802a082af6b000104800c065ccc0076080003d08004a31217410032081d9510001f4807c0475bc003c5e7364007808005510237fc806808bdbd100002c80549a66940066026ba8001208aafe900001c803408089fb000f0c803c0800359084024802618932801c808024df01104882bc0800329246ba0800ecf92e4001e0800c0b006668802808001d300acc880a802c4480008084f3550003388072199b2c002808008ad05a7ec802a08018370145b080e408021d70f88c8800c034950003808000650336808034178458003e4f307c008a080321500f06880e408298d5000640837008106000120342e4000603a8f000682cfd20001608189cb00272480ae,
  0x79eb98064008005f30b9c888008b67b78005802a498001401bf10009001e6b00058203fa0001828395001eec3e0d4001008047390020348072080092f016a1080b6080904f0030348028080d49300012c800c08368f9000054804472c874001208ef1b3000010807e1cd2f4001208006bb002510801608000b347cc9480300f6bc40096080010d1302a88044054a10006ca83128016c1be700000218c2bc000608003ad41f4b0808a32dfc400342f6dcc006846f33c02c20802aeb041460844622c30c002e04e1380048026238002408001675354a080020800049070364801c0801b47020574807ab7bfb00040ad8170001e05a8640026d5fc38017e088a9650000cc8038b0bcc4004e080c7570054e080486897500004080139f0110e8805a0803199017d24802c7413c4004c08009a9019c2c803c,
  0x1f49800600803b1b0004888028039a08020c09aa9002ee080013305c9b4807c0804a39000d14800e080044f021c80813214a4dc014a0335f801aa039284004e0b0696d000008804c08012fd00ae00807808003550167708024026b98001208047dd00cffc806208000430800067055461001e40dcec0028045b6400902cabac0036080004908000a304258900840800ddb017ac08102080015100b4fc803c080044fc93864800e58e6c8004e02443c00220801af30cfd988078081c8df0001f880121427f4001ea9d77801e208000b508001bb03d38503842c2ed4000a026b080146bc5da400fc03f52c004e05e2b8000a11eeb400441011a4001808008270120dc80340802b6f003ce480240800a6100918c806e04dda0010c080071f14695880020934c03000014801608010b10059e8803c082f029000060801e0b826c0020c4d5f4004c08009070040ec807a,
  0x8013271210a880e801d538002c05d6a0000a082ac1900023480d20815bef00010882f665aa1c000c395e34001e0c783800d00802a8b0026588014235ee000787eddf000280800683021c60803030a5c0000208065c50017548024135bcc00e8080036d1576ec80fc0e0cc4029a0808f530005e880c801eb980070081e973000e88801808006470055f8801401ad500018080026501588080520800c775a7bfc82880804e1700da94814008012bf000d4c806a2eb13801d4080789700b55080261ee4d4003608022e1000f08801e0814aa900310c801e080023b009e60802e080563f01a2d480180800f1709ae5480ba1adf60002a1a0b1400600812c530034ec802a0804d41002e688012394e6c0006080044504f24880324575d40012089ced100008080120826825000604802a080c09100447880580800265382f9880080c6e6800a227022c00180c9cf9d000004801e,
  0xc7c7680204080bcd50016f0801e080232f00115c8018086063d00005c801002687400060804e9b000438801208010f100246c80420803167003a50801e084328f00036c80920800bcf0016d080220800c61027f3c8030d9a91c003808000f10c205c800a08016f900799880b608000b508000d30530850072080006708000e91ac5a90076c044ac001a083f3b90001d8807c8c100000500821233000b2080e204eef4005047ce64000608072e30161b0803c087b1e100012881660cb94c00f00a749c048e080005908003a90693b10016080570700120c80300801d2100ce94802a40fdd00030080063d5d6990800e08cb503000034802a081672700010080467fb84c022e197d4800ce087604f00004c802e08009070020a0805637cae400660b29780058080064903fa98805002735800480800abd17934880b4080da230020e0802a0f748c000a08044ad039e888006089a8910000b480180802ba907c80c803610f3500104,
  0x8000ad08005c9031575003c799f3c00840c857730000048060316eac000c0800515007c9c808208001150e03d0800c085e5d9000048802a08000e5023274801e0800e9b08a378801803079801a408001a30afc50800208007eb64337c80480955dc002801c02c0008080329904e1c4803a08165f70000a8800c080023901bd50807208002517b273c8056026de0008a043c04000a0800527479b38804a167b34003010ec1c0036080a44d00071882da31b0cc00e401cc7401c841a36c01e6080022d3a140080540802ff5000c788020080d67b0023c8800c0fdd00004e081825300024480465d022800207864580034c0e9d000a404fa6800ac0800c5f0874b0803008003010e17b0803208303050003ec816004554c0030aeb0c4002c0d7c9c0042984a30000c1094d8001801dd680042637b1c0262080002b080031d0675c100b648aec4034e,
  0x80144d13898080222094fc009203c5a800cc0800517008c80803c08007373f2128804008011590094c880301a5338002c08029c3000fd0803a0524c4011408008f50a4094800214c03001600800593004d7083621311d4002428066c002e082687500016880d42647a0001e0807159017eb480dc79521c010408000fb56d94c81b401b7d4004257f768009c0827cad0003c08110081fb5f0003e080641186f8004425a7b0009a5b7394000608008f903f750802674d2e400660800101080010f0863f9003667ab84009a083af510000a881320800101036d8c80068d04c8003e0a9924001c080052f03e814803e038b48004e7342cc00640cb124001e1b5058000e084cc1f00016c80a036903c01d60826bc10004d0836a08044bf005f348236115070001c0604f80008089ff8008a5f0f84005208008ef222f908032,
  0x159810001a454eec000aac0248008c080048b1f5a10801e69f4cc0024080083300b7d4800c0fe0a4002a0804c1b0010c08006080017500f7e4806c0809103001a748034080033d00558c801e3cd908040a080064100296c8012081d341000080801205ddf4001808c9ab50000748046080023900a4a080064cc0d400300802c870081e48024080080f0d5b1c80740800b9b2de0ec81360800dbd001f68836e080d1c300016c80460800107013ef080060801675001884803608000950bef6880d40d4f30008401cf78000c276790000a0a1514001401eb14000409a224001a034138001c080019908001a507d04100d84a6250007a08020ab0008fc814e03090000c8665ed000d8082c61100064082f80800443c976b0806855070000060820ec900049c80120c7a90000a0806553003b048054086699d00002480bc08003e5013b6480940804a5d00068480fc08035510040ec80fe,
  0x80045d00d89480060800269050f6080100803383075300801e0391d400c0080035f0054cc803c07ac7c001e08000a7039690807ecde8dc023008005ad03671c81b04478fc0004080457700966c80b003956c003a080021d08002570098e900060800f4f05211c8012080017b98f7a88012080a10500e40c809626e2d80068038668003a080050925f3ec801a08005bf5783008004059958000c205ce000327b24dc003060875c004e080efdb000280807647a17400420801f0f01cf50801e08042530011dc806008000ad080034704950d436002973c01020800a319a743080020802c41000d7c806a08271f3000078810208096d300033c836001c5cc001e1e5b0800560802a6500aacc8016ce18a000d4080e2ab005a5880120906af5000014803608009c708f128806c3f53f0000608006070230a4805208005270f636080321dbba4001208003e50060088048080243d0006b8801202c80c000a,
  0x800083080013301c359000a2f3ea400cc04c104000208000ad242908800a06f144003c080374901b3b4802c44a664013e08053ff00050880300801e71027448807808dd88010207240400281b1d3400a20820f4d0014a0821201c994013886efcc0010786dbc002a0c7e48003608014cb01c08c805408013af0803c4801a08002cf3bb8d08010127b90001e0800dc96527dc802c080bd19001b8c808808000c1474bf48018b3dc840026753d300190080b6ed000bd080e60810ae9000274827c483a24004c068cdc0060027eac0054075084003ca6533c00140bd1663000004804608681a70000c080aa0800bfb012424815c2da544005808050ed029694801208008270478e080501b43c000461affc400f2080013d10153082c45173780034080038f196fe0803c080004308d4c88014081572d000140800a0801f4b0241bc80543bf244002c,
  0x8001a500a5848024b740ec004e086f0cb00019881e278390401662086f800320807f4003008049e500042480d20800ed501360080180809f6d000850800408bb8a9000018804803cac8004a080545300ab8c800408000ad080026b05afe500c031d2ec003027393c0246080230b0399908350080025700e530800c0802c3902be58800c08029030240a08058080004f06c1b0806c2d0318005a08031f7010f8c80321405c0003c0a3912f000008809601c2f401ce080015b08003b300e381005207a6dc0002080034701e338807c05b1a0000c08002330407b8800e17eacc00220801faf01792880ce322a9c006013368400220814f8017c080022300c97080b8095d600014080048b04bcb88052084e20b000294803001c59c0020be3b7400220358b0003608002830072e4809cb1096c00380805ae5005104812a15f6d802a808078dd00d11880f459dbd0005c,
  0x3ee98c00c003633c005008086d1005134802a9c8fa8003c04145000100354300026025e740046080003d080004f070cc900321d89ac000a01dd6000d40801fbb061dc880c0082c09b00018880b40bb81002c208030cb0004a480cebb56500018080009705dd0080d6030954001403341c0046080161b2bf260819a02bfcc013808018c1008b3c8018081e10700030480460258c0001e098368500000c800c0801ee3039fe4806216a3680004026e20000c080452b0006a8803808006470529b8803a080116f206754800c0800a1f01abbc81080800e5d174a8c81ee080295d0c1fa08240887f60005e846c54007e4015080006087c26100003c800270e7280028080203309d5488044626b00005e08698f500009c801402e4840046080005908001851ef271006808080cb0028c0802e080010108001cf101b8d00c22eee20000c0802b33000de88070080ddfb0001c88006,
  0x80019100b620810001bba000c6020fdc001a080163309b420802808053f30010508054080ec690006d88080082528b000118803c08059750223d0804e26704c000c17fb4c00223d2c48015208003470ec16480c60800773026b88815c0b7410000608011150420ec80060aec68000a08f8a400200800233009ff480ac08026150013bc80600800ab504dea48030033ad4000e080871f0003d082280800e8f10a3c080240b0c48001c08003df00c540803c0800047080007f08c269006e0813f55001a44806a0800e1d0f6c788062080040f0db61c8006335348010001b8b801d60851c8b00007c81ea0800aa9005058800e0211540022081bee70000d880b461938000440800527b88148800c15e3600094022218006c9fe3a0001808001e7007b3081c20811fab00084c8258496b24003e080024100fb008042080baaf0009ec802a08002f56ca5b8803a080001f073f8c802c1c9d6c0010,
  0x27675c006e0810c3d0008c88028395fb8002040dc080042b9eeac00463eccb80018080856d003618805604eb7400526ab10803a219226401e608030ef0233b88074080637d000fe08030ba2380001c0c2bc800e608004eb007864803a0805e27001398802ad364f400860800fd10111f8803072bf0800a60868dc50000248074087c59100002c802438a004001e068a1000040800f07015bb880d2080349d00134480140518d4001e08000bf02db8080120800d132ca7ac800605f65000107920f0001e08001bb021dbc80260813c990011188016080073700366c8026268d9000ac08000e5017a1880ce01ad4c000c627b5c00122f2600005408625eb000058806a9ae3cc00d2080871d00a32080e408000958db4d8802c79e7400048040c10028e02910400f4080a8b5005bd4804e080022303f930808a12c114006e,
  0x802089003028804e0d74ac0010286ca40006080177702e710806e2f3c0c000a15e400000e080035b00a534801608010fd07ef18802008030850011d8801068992800540802bf3002d90815604080c00801358d4015a0455700054080dc510006788026080686300ccec85aa080026500ef88801808003d189f3b880740803f65000f50805e0bc34c009008058bd000c24803808049e7003af4801e01e3c800a8071ee8003a080043f02cb148026080238f00a6e8801e0808cdd0005fc80040888d7700002480265527d80018313688002226b73400720802285008df080140ab404500000880580d621800de08095e9002a54809e0474a001de3d0dac02484c5fd4002a01ac00000a723d440014020f2c0078080a6ab00772c80d005138400d408047dd011144837e0801aa70101908034080002f08000717cb5290008080008b080037104ed89001008008bf02b7b88012,
  0x4f290000290b23c000a080154900d5d8800ccb9dc0000e06e7ac00188511ac0030080004f080026b071175003c08000a701d72c800c0803e050089b4803008016af00bfcc800a080d9450002d0800205135c00060801669001700803484cb2800620b9044004c0803ad5023b5c80860820b5b0000b082500800d1f04cef0836608002232604e4801e03adb8000e089320300001c800608002f9006fe0803c08056710011f8800408000df017220821022a1c000c80e6890002e0308640014028afc0018080028300eb1c802e5e93200020042fe0006602333c0028084d0890002dc8002083e4cd0000408040085c4e30000c080322d4b44009033a814003c08002690fa10c86880826c53000624801808048ef00fd14801e0834bd7000198801a08007c90035cc8010080160700288c802a073620003e081846700014c815a02e1d0009808013c30014c0803008044ad01f2208054,
  0xbde248000c2301800006c036f4003008000fb08419481e4bbd7cc057810e64c0066082be89000070802208027a70c01a4814601ad40004e0803e0f006ed48006514a08003c080db1d000b60800c0f2b480022610fd4006008008bd02bb9c808a10da30000608006fb7fbbac803c0815f85000864804e232230010219a514002c0bbdc4300000480060dab880046080598900c4a48030a6f7c400500805281003ddc8006111410002e0800c0b10bf6c804a7f00a000540f689800be0805a4d00e55c872c08015830035dc807803c33c00060800f5902b818806e0806fe9000604804812b69c00164916d00024054948006c0800fd1018870800c08003ad009ee8808c080023b272900804008009c77ebb8080e008000d3788cc08006080056501a864801c080a7b100020480200800833552dcc80600805bc9002e7c802acf8f08000c6da1b00010,
  0x804831017244800c0800eef00d764872e08066e3001cb880360800c910e57748006083048700052080d608006f10f4cd4801208003c70d485080260c0d24002e7310e8001e9b331c001a09f4e8003603383c002808031db000ccc807e080006508002d710eb41000204b86c001e210e00006008059ff01c64080ba08016d924500c802208004550c0c18801a086d8c00060817b8006408023f3007f808018080007f02a1508006080b4670029f4804403cd6c001008001bb09e75480420800b6f95d55880980801bd1015f88807082eca802100801d5d003cd884e05f719801f8086c3170000d880720802795015ad4801e08009073447d8806e1b8d440052080004708001250542b90068089f5d100006880186b2d98001e080224b0ee5c4801608008272dc5d0800e052cf4004e080008b0be058800a0802c770011648002453b600018308410000601dabc00280800b890390248062073450003c,
  0x1ac0fc001c081254b000684805a022de8002a0800b93030354808a0800295b657408002080092301ed34803a33eef8003c789b7000180802ce90850e0802a083ac670000fc801a08012df00a3e8804008052b1006cd880a802d978000c6afcb0013e10f4c4000608011c300f108803c080163d025b30800221ceec024c09d084005403815c035e080368b0035108044080637f0012b8803407fa40006e08617400a082289400180e32a400c008061c7000e4c80660804e5301af2880d4080007f080052f02aa01026a1918f4001c08024d7002364800c081ca530003e4801a03c788004608022a30019ec80b4021a8c011009a66fb000014802a080028d013640801003a4a00006080013308001b7043585005a080611b000f60801a08019970043e48028080001f080003b20f905005a516cd800080801a4d1f253880540889e3d000070809c0ff00800960823cfb000f4c808e0800ceb18afb08012,
  0x8055a90156a88018020ec8002641832400240816e5b000314802208003b30aef00803e080758900d72c80420803b89008c00801c04f09800500831d4500006884240803899001320802a05948400662e65c001880806d310009d080720802f290066c480d20687f8032257993c00200803bad0085f480280880440042080227f116550800cc36a68000c5437e0009e01a374000ca7b504005208a45df0000188008131878006c080008b0800593033f41002a081423d002b6c829e0800655043b30805a08005fb08006b9003bdd002604853000540801d4b000b988004080831b00e2808006089a75d00009c801835a9840020080341b000ab4801c078a2c010e08023bf000930803c08004c714d37880aa032c14010e079c28020a2b3c34008406e354000613426000400498600024bc9268001e083f6ef00006c800208026d5016c88802a0808b5d0011848198,
  0x26a1680008084d5af000368813e08024a10047a48012401a88009608009a93c52c482820800335b0ebb880640810237004ec0851c14c928000e0afe14000c17c074000a080ed1f000540801805c250002c0a85f43000008805a0801ac9002a34801c08356710000b480500af2bc002243ba080032020bcc002e08005270ad1d88044042ee0001e08044bd01599480160800a4900985880120800c311cf524802a0804d290003c0802a26b374009808284e10000c4801809cb8c002e15a6b0000608003ad1473b4802a080015b1129b0802602e0f400040800dff00c054809e0800fd90098c0801010afa0001a18c71c003a081fc7b00022880142618b0029e080009d080015d30401502d20800445125d50836c08014b10034a880a009b028001208dba61000054801a977c800028248610001296687c000c4d4c9c00061a3bc8001e0bcd5400d2,
  0x8001cf0a71a882300efdc8011e08170e1001af4807a0800833002e78800a6ed9b4012e5064e80130080d53500013881c40815f2b000370801c0c26b8002008001fd0269f8803a17075400020805d4f00082080ee0804d4100248480d808009f5073a048030083e8bb00015c80241e7824001401b9d4000a03ed30001a04915c001c05d9840002080030100bfc080460806e9300582c8062080253d00b710802a080a745000224803608442570001108112080fa99000b1c81fa8f60a800ca0868ee500003c803e08016a9003bc881860801e0100c94484c01107cc000e0666e00030080002f06680080162e869c001e13cc0800320492f4000608479e7000058800a08041e700aa04806e955a78004c08000f102682080b4067e4800140807d1b0030d080040247c80006c37434005450f10c001e048b28008c0e8600001608007cf00db248036,
  0x80156b1fd59c80160380a0001e08322c004208005930028e0800c080021d63dc38803c0800623019f5080780803079062160800e0800e5d3a22b48004080127d007a7c80ea0812947003e2880204235a80040022cc8008608093d700682c811808001c90107c4801a0c0688014a89126c00cc0461e401c20802dc5000598811e0804603000aa4806e0801999000e90809a08004450048fc800608009050f9bd08036aba8cc005a0801393009030804e1806b400de080071f0c9768818e507314010806347c000a144ac8001e080065b004dc4802c08008cb1a36d480460804ccd00085881b20802a2f0113a4806405091c0044080112701c64c8072080402500250081f26ac5ec00ee100006d2d0b4080989143500024084c69d00038880be086b4c5000024801e08000970b7030802a0801e710484a480120802c9f00079880140801b2f02dfb080420cdb1410000048040c6b2ec007e08005a7003090803c,
  0x80061700d8988034078ea0007e0c69e4002ad07a300048053a00002c080edbb00086883b80800d0f002b988032080edfb00382c801cca48a4000c080010f0a82dc80680b5514001008dfb2500003c800208939000b21525d40072081f6250000d8808a1689cc02b28229f0007a298b7c0054082459b000994809a1c290000260802bcd0017fc80040d824c0096019f80001a55a38400120803ab7028eb8805e0801b91001c7480800814ed50001cc84a8080010f04758c805099388c001e0812c6b00044080100801837089fa0801808000ef018390802a4b00240072080060d14ca48802008009a91c1d588004080089b005d9080268aac9400164de45800061a7354005c0cab54d0000048076080042d1ba2d8809e080032b01053480282e41e4007a0800455025aa8805a08016250021348256034668000e0801f39003014801e081819d0000b08102,
  0x8007734a1bb880120a00ec00022cdfd000360800f590015bc802e1c7f28000813610800060801835001ad4800a0800eb719fd88801e03a134005608000e508001c1045b51001816c30000360800a7b070604801e061928000c080002f08003591de841000c39ccf8001c08751690000f08080082106d001030801e08009c70cef0c80700801fbb000a148008d8257c0066056e280136aaf0dc021e0819c2500071081320a906404bc2932cc007c08016d323dc6c808608002f916bbf080040805179000b28800269c1040004169bfc007830f8ac005608008290cc040801801dd70006a71696400a4627aac0024080470f01828c803a0ef898004e0800a81002634805408266f300018c8006082a991000078800e08040eb00a46c8040d3758c001403bd74002208011450202e0800808033fd0005f080044c9cc8004a0850287000044802295dff00014,
  0x8019cf004c8c805608000ef01835880043dc6e0010e05db9400080800119020dc480060801d8701b6588046080023301c8e4802a0e2158002a080204d161ab48008086d69f00008c801c08006b933287480601f838400243f906c003c0800065080008b64c83d0216080505300048080060802e0d002e2c80aa1702a001d80228f004940804193001d08809408071f5003420800c01c5a8001a0826263000f8c80900802659008f8c8042087ce35000050801208134270004cc8054023ef4002a08001c90ef210801808002e7025420802408001df080025705cf990010080079f4341a880020803cdf00293c808408062a5002ffc8046025b6000307702800048030a50002610608400100810b9b000174802408000e5a5630c8042080092b001ab8809001f848006c08006790069c08132080044901770c878208000fb01d2b8805a04aa4c001e0242480016080017b08007cf00bbed00420803cb5006b88802408085eb001530809c,
  0x80062f00390080742786d800a03aac5804040518f002bc08188c30005b880080863f59000028804e1d6b6c009608008f900e6808034126ee8004a0402bc0012186ee0005808008bf007170800808c1a0001e032e0400820755a0002008020770c15208018080d82f006650805a0f85c4000408003d1018a4480ae080006d169098813242b31c004208052ab008fd080080800e5d04bda0801e0802f410233ec81320b45c0001808017e1003d30803407e70800320801d95005d4c800408002410d242c801a080006d060718802e08008830fe394820003f91405d003be340034088d7630000fc8002080165500d4e08010080019900ca80801494aea8003a080771d012684802a0d737000a8a956c0001421a8e80024114370012c09ec8a700000880cc2bca20004008003b900bee0802607ff94001208002cf01c7b080040800fad03ba48802a,
  0xb3d1e803d608065b90038948038cf2284000a9784f800aa20af64001604e4f80008080895700030880d80800071080008320894901300800985115998817408002e7022740816219007400082136dc00a60800e570146a0809608016b5023034803c0804bf100d11c801e0805a95002040802a0bc37c0014020ef4001e10ce0800544aa7a0000608002f500b5f4800c14093c002e099120007a0863440076,
]

theorem S0 : RSFrame.seg 52065440000000 52065440997824 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010411141010400541410555450454415055555554555454414555541515455514554451454415515551515515455555515551555455555554554545551515511505555555554154554555554455515555455555515554555514555455551554555415555555545555555155451454555514554555555555455514555555515555555455555555551554550555515555514551555555515555551515555551555551555551511555555555555555555551555555554555555555551455555551555555455555555555515555555555555554555555555555515455555555555555555555555555555555555551555515555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065439991808 0x0 D0 7669 = true := by decide +kernel

theorem F : RSFrame.finOK 52065440000000 52065441000000 52065440997824 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010411141010400541410555450454415055555554555454414555541515455514554451454415515551515515455555515551555455555554554545551515511505555555554154554555554455515555455555515554555514555455551554555415555555545555555155451454555514554555555555455514555555515555555455555555551554550555515555514551555555515555551515555551555551555551511555555555555555555551555555554555555555551455555551555555455555555555515555555555555554555555555555515455555555555555555555555555555555555551555515555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065440 * 1000000 ≤ n → n < 52065441 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065440000000 52065439991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065440 <= b) (hhi : b < 52065441) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065440 52065441 RSData.cov b hb hlo hhi
