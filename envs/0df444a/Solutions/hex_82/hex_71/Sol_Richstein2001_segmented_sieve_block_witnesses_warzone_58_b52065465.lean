-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065465
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:11:35.397485+00:00
-- url     : https://prove2.me/submissions/325ff7c2-3022-468b-95be-e6dc82a74b12

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065465. Every even n in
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
  0x80009701c1c48126185b68008a8e49340008229fac0036081700b000da8806c08001759958c0809c08030a90202b880180800f175716788012028064004661d5c8002a080028d01f8fc801e1de698003208006d90048ec801e1930a80016169b3c00180848a9100015c8056068d1000100809161007ad08122080015d119c5c803455704c008c0806a69000484824c08001e704110482ee0f6568015c0917e0013208da32f00003481980800241008924800c2563e4002e08112b7000e88800c0814905002dc0807802e290001a080020b01c0b4800a02b038000e3df3dc005208003a90567d88018155c88002a01a25c00260844e3700012880160495fc003008000c108001df0788f5005c08073e5005e24800a1c5a20001e3e4edc008a08016d9005a90801e08009fd0ba1ec800c0800b8d01019480360801279000db0801a1de3f4005403724c161e,
  0x8003cb08004550067dd000a08222730000c08038080067f01747080300800955004d5083900fbcf0039c21b88801420228e400fe08084af002498805807d0b8000c08015d7002250800608009e3052314800808009c723c3fc80220800d811474b08008081c4330000a0801c080486b004908805c08008dd313df08022053ea4006c08004cf01173c80140f1dfc005208e731100001880140800d5500a6a080304800002884c00c15a0d21440252099b58025a03fa7c00a00813e0d0021b4833c58601400080a09c3f000014801c08093b3000b4c801a080293f002cc08036080b2f9006994805412b104003a080a8b5001ab8806223f1c4001808014e700262c808e080008b2d1a88800e08020ed00dcc4801608004692f1a2080120807f610017f480c8080041900493c80700801a930030848008662adc000cc5aa6c004608007cf0260e882e208002ab0e508c81e20852757000190808a02f914007008056e70152ac8294,
  0x800ffb05b328801604077c00083d513c0022081400b000c4880780816f0f000288801208028ed01ad9c802c08005810078ec801e080548f00c5508004080135d01393880140801efd06e48080041e8898001e0816abd000114805c080674500fca4800402706c0018138cb4001208002e3145758802a17cf9400920801d410124908106080ca3900470480327be44003480e44d0000a080b5af00b4b48066a328d00002080e9a10001e48036081387f0004a080be02f55c00540801ff3025464801e080382101980080240800cb900964880140802513000a70805ecd263c006c090894005410ab14006208017e9000a9081cc0802b6d008c88810e5dabb400d20802e39051a98801223bcd4000c08000c108000e502190d00500fbefc001c4caff40012080074b00240080de085b3750001a48002085899f0000408024080060d01ac3880060be4540036080f5db000380800408372eb0000488092,
  0x8016db02173c800a020b98006808005e70483e8802406fe00001c026dd8001e08006cd00c87c81ee080059f012a30801c080bfdd005c5880808a03f8016c088320014008004ff03fda080c43615480036080224b0adcf4807e1a505000d20807d8d000b34814c0baacc01ba3271800114b4d9980020080008308001157e3039000c8c06000052d4f7fc001a080130701079880ee35b764001a242858006a0800d4f0218f48026080e683006e9880240cda90004608002b300a434801e08000e94760b8805610cafc000c080ffa9000614807808009ef030b5c802ebb5a68002c0800cb5040480800608032ad00070480360810181003c68802a297e14004603fee80090286788005a11e5b4025e174798000e375d4c06f6080065b0083908078075da000041c8be8006c0453c00050239fe0000a07f44c001a,
  0x36ca80026080050b0072bc812408015cd005de4804e0800059080032b18fca901022686bc00660800d69003a0880b00a0ef80006080509300ddd480545eb10c007c02e9d4006008001670242dc815e0800abd00c9208258769cf001f00800e7111f9d0804e081d6f3000624803017ecec005c080bfd5005bac801c16cd940032080030103764081da05438c020e08006d95e3ad080200801591174f10801208022b7000d348046080022d031b00801e08008f50ccaec809013a8ec00620800463055ca08010080ece7000e40801e2293d40002080016100a280801207949c003c08000ef020284811e0a22b800086c1078001008028df006198803e080247d045c04807608022ed00183080ce0800cb300e41483d03ea77400a4854a740196080d3550001e0808c1548e8001c16f050000c352a28001e08004cf023ba48014675d54006c097633b00001c8046082a0410003f08002,
  0x80244300083080220800cf10f3c0c801208000ada296a88020080dc9f00036880100a2d68006e0880acd00004480cc23b3e405f8080017b020184802a08000590a52108012080bc5d001fa4800e08006fb0312b0800a01a3040038a3cdd40028a12fd4000208066f5000428807e7c1edc005a08000fb6f216880be080080f5cf0ac8036080009d3e730081a408001c1080049d0261490008087a8fd0000288034080024b009fc08032a06abc003a0802345000f788054082a8db0000c0800608145b700102c813408462050000f48010080016108001e704be050116186d00002a080c9790008448024080005902ec848016409e4800300803c43001158804408014b70032b081aa1a58a400fa0248b8002c08001c1cdf250814e0800e59063da4806c08000ad080016f312aa541d60bc4d001ae08005cf00362480725aac50003208005271f0b7c800608052eb01dba081f20803059000a04800a0800d2d091f688020080b7cb005848801e9cd4fc0022,
  0x80027703915c803208005bf022268800a17b59c002a0800e9b00e04080080800a9900b590808231ccd400860802c9f0024a083c608000a7016d3c804008063c501f74c80b013711c00220901efd000030846a08419e300011c801e08004d50d766080540801223137f98802acd8d54000a08001750654f08036098b2c300000c801e086088f0000a880060814425000564802a0817b87000ee88020c582c8002401b1c0001c45ef58002aa0611c007a02b6c000120800337882e44809a081451300031880540d77c001a40800d4f00cc7882f4080429d000ab0800e9842e400360800107080010f00ea29000c03adf000060a03db9000014801892ac04004e0801d390072e8802a0af69400e40800e9558cdec805a0807e550155f880a80ba74801060ea6fc00c8080266500306481b008007eb010634804c08000e90282e4805a0801d09007170802606feec0016742458003c084d5af0003c08008,
  0x23fba4001808016eb0a248c806e2107b8016e0b07ac00cc0800ed10c757c812c5698c404061c8c00002c108e68002407c760008808090b90002d080a8080022304230080c00232800012080061191c3d48006080024b06c6f0800e0800059032fbc806a05502000ba081906700074480f20801459008848800c868750007c081116d0001c8801808018f500ba48804208085eb000d44807ebff2c80012ac85c4005c08016f9132f44807e08003a901045080ee06b07c0176080025908002ab00bfc9003008c930d000028802a08028df0080cc801008011391aa63c807815b3f4005c4e436405203e70b400240800e7533be7480140800e1d00295c8024080119b12509c803010d5ac00de01b93800880804555002c888008091e58008e080015b073cbc8030080085f02e8fc801a080175d143cd880b803a248000608003e5031b6c800e1138d0003410000bf0272b8801e,
  0x806485000e9080460800a8b25143c803c080a7bf001e6c801279231800180876da50000d8802c08002e70800593005ec101b4081819d0000a88018043608001e08004a90800755005a5500900803ba7022b24800c0358bc009608039cd0005b88152699d3402320dfc80003c080100f0037688198080531d0182e8803835c768002a0278e4001c01a544008c080051b0155ec801808bbb4900003480a225db700040171ed0005a01c1ac00cc19bbf40002080041b08005ad006381006c080637d000c28802a02488c00728ff3b0001082155000ba02709c01ca08004c13ba2a8816c22d73001140bc9b801440800133080017f03834100b013652000fc9ff9e8004808005cfd0fbe880e40800a850023f080960d159c0018029d1c0040771f0c000c08000e9373f5c808a056d48001410efe000a6091c8c00060298380068470828006a,
  0x706314000c090e34005a080092b472e3080e0080a24d0009d083b20801e2f0053ac81d017041401de080b04700021080da08000a30a87b4800c080a35500309480103f5ea40054080035f0049bc80060ab2d00024a90c3800440f0f80000666680c0024080881f0001fc80422c55880016084c5650000fc802a080010d0f1758803808008e1004718801c08021f1001f80802c080602301dba880100802f450096d8800e0970a4f00002c805a08003b30aa4c880100800c830d951880540803f5f01ad90801208da79700003c8012d57818003e08075a700b5cc807c082fda300033c82a80801e71026a0482b806f52c02e219c8700024080da3f0017c88006053f84001c2e0794006611e158000ec142cc00c66674300028032b20001408122d500068880340802b7b09cd50807e0801253052d64801249c3b00042080281f001f8c801e0802665026190806008036d10026708020,
  0x80147108bc008018266390000c6c2eb8002e0825bcd00012c80806dd0d40064339edc0014080d32b0006dc800c0ffc1c00488b627c0028080052702bf148006080002908000e332d3490048080002f08008230543a90096080089b2002ec80180cef6400bc08007c311ea8c80f69616e805e8080076100269880220306e400241505f4001208023dd000f18800c6d998001020800133080062b01a94d005408017d51bb6f4801e0800481015e58801a03e85400160803d430542b8800c08000f112f42080120817ce70004ec80801ad42400100839a250005348006c61bf0004e19571400600800d030072e480240801ad500648c801820d5c400304885bc002a374a4800fe0805fe3008e848006a64740003c1dd338005808002690d5bb880140806ff50002f0800a0809f7d00399c8032a852a8003a080ca07000294805c0859ce10000a4802e0780900042096399d0000248018,
  0xa738f8001a0800a1f00214c800c2c527c00b808001b1017e148018020f4c047a0e3d48002c05f8a000109cb7000042074d9c004e08024790025e080140a56dcb000008804848d2f800580800ae50b8548815803b978002a0801e13006f948028080058f009c3c80064015c8033c08b2b0500006080143ed4a800060331c4003a083187f000048822814db2800a408035410080608024022a1801500804e85007b98808e86a51c00020eaa7800060315c400160800d2d2686e080260a37b4002208140350026d08024080006b1be0b8800208011450068548096080033b01f558817808008210a369880f008058ab012d98800e1b5e4c00a808e78cb000064803c080db1700330481360800aa938533880fe080085d00974c82a408013072d6324801404c2ac00280818b990025bc802627997000180801ab9013f40801c1feca8002008000bf0d41888024,
  0x8004cf04d91c8164080246700241c800a08001cf044880805428e168003808073bd0017088016066a44006c181b6c0042083f33700006080321b68bc001008609c700021c80fe2d2020013001f80000c0038b80055e0805bc900b6f4808a0801583027b708002c23614004e06a210000c0206f8000608007ed01ab94805e958d100060032370003232378c0046080401b00078080021a10dc002e08000530997e0802a1b489c001401b8140054084bef300034c80060803373009010803a575c34003e0800059080018d05f5010082052f440162080023905bbd8844c3545e0001cd88a780038749ab80028036af800ae08021c700284480200807663000c14800408001b70800337016345002c080048100653c8006080947b002c2080e843e9f0016a081538f0000f481fe0803c0103cb0080a60803c1705088c807402e36c003008004c1033304800a,
  0x800db701673c81d81ecabc00020804bb500134080423e7adc002e2e70a00014052598003608f5e4002a083e2810000c88034080b91500a6b0805008056710013908012080092b02722c8030085394009a0801b83000e28803c080285d000cc0806608035c30005948074085afc000a080748900c19880662a0b4c004e080025f012ed08048080004308000830a0201000204832c007e08a70000520800c0b01d97c800c08004493482dc80e4a09a94020a08006fd24478880240800bcb0041a08018080dd7d000db0807408000c7014938803408006f102cee0807a1b962c015485e0cc00c60803457009be88410074708001e01f27400240806d930191fc802a1ab580016033dd40001a080009704861c800608001150e3c8080600800557063ec080041925b800125ca6e40008cc860c009608000832c60c880542ab59000060801d230008fc80e408002dd0055548040,
  0x14f808005a0807ef700171c8038081391500018480060801e1715e518800a08014b11a850c8006065dd8005c6ae8f0004e0808f45001784805e8074f8002611f3e400b216b04800ea44da7400c210000170800059ca163100be0800b2304b984815877f26403c00d948c000606ccb80010080079d3b9928806c683460002002e8a0004c134d18006c0804531000450805008017a50053b080400801655001470802408027170c0a68809201afe401080801f4900155c800a0803c7100ccc08156082b6e100021c800c959cf4005c081d04001c08003130501b4803808170350002cc80a6030ff00018891f60003208015830095bc8010080074b07095c800e09698000100801039368220802c114cf8003c03aa50000a080d2a700773480320840d0b000038806606cd54003a082c20f000378810e08466ab0002dc81ee0828fb70000e08066041abc0450,
  0x20364000ae125f4c04220801a3f12712080820816ef50003548030080741500198c805c082c29300037480460ba0d80002080357b00072480a02974ec0042080c2d5003b10800e08000671b550c801008004a90515f48044080076100cb8c81f80800bfb2fbc2480e4512444008a0812d6f0035e0800c0800e8f41e718802809535800540b385000245b7e08013422e5e00004080a543000fa8803808004451dc0d880464f38fc000608a512100009080500807d5300d030816208081af0001fc816802036c02d65d1130000408000c1080023b01f759000652940400120800cb300538880064d193c001a33b848004c080010f02d5a08030080014b17d000800604d4840018c2ee3c001e0811abb0000d8805c08077ad000370829802baa00140081241300062080580805d6d000270813e080010d080011902259d000c905c1c004e5544c0002604e8ec0040028284001e,
  0x26d80009a6342840006223ec00018066c90001433acb800e430cfa0000a080160902bb9c802a0852a1d0001088020080004708000950d2d19001e0870c130001b4804c07a79c00020802ba500052080a00fba60006208029f3003e6c8072091c1ef00003880c408000493da6d0806c08003b9d44f78805008023450b1f28804208011d1066acc8036090e575000038807018a5d8020a08001cd10e9b480ec16789c014e02a2a0038a12845401d01084f4000601d360003608137c90004348010376d34001a12776000120c762c1000004800a2ade1800440800199080037300bc21001204168c00a208001f70399b880160802ee700de0c8012080042501f3388012080ac1500207c80060485b8008c0800347448a20800a7dc4e400b00803379001c84802208003cb02179880540800c5f544740802008008ef016a80818609a34910000148126080036d080044f0112a90028289ab8018c,
  0x8031b1001e108010027e7000500824e7b0001908036029b4c003c88cdec001808038d7000fa4800604ea30000a1ff5b4009c1d211c00a201dca00074080630d02255884f64ac82c032408065fb00144c80324c51600046080038f00c30c800c02f2140032023ba8001ec17c74005a08054110004188004080831b0008a08054b7f1680008080247900a8e8807809c06800700c8ec8005602f734003c3892b4001807d674005a1456d00028080f50300318080140818d3d0000b8800a10000670b184c800243cac0004261c894003c080008308000a301b83d000a04ba50001234010400920d8b7801900c904800ec10879000ac035a780002201154001e090f08001869f6c8001044f508002608421610001dc85ec19a34c001408953e1000034801608062ff000e108008,
  0x810409000efc8064ab51fc0018055134000c08001df04688480300809caf0007ec801e0802b99009348805a080d57700123c80142238ec002a01cd18000a08002bd00936c80480800dbd3595ec802a08003c7080051500ed91000e080649300086c804808147b3000d8480340803701000fcc80a20801db70379f8808a0800de50e99f4802a084a959000030802c642b1800e80839a6f000348800208016f9007474801c08004d5007cec80120cf7c800a2080193303cce48020080051b02e72480300800097187f7c80644a84f401260650700074daaef800161eae6c0480040d340312500d4800021344d4000a049aa0001a08003971007b4800c0295cc0058081fcd3001164804ad29eb000dc0ef148000c0801a210093c080142a1058002208006f70700ec80840827e590003848020081141f00290c801208010f103e5a8803a08168ef00060c8072c25110001a08010510027148006,
  0x3b10c002a08029870d98908008080250700b260803008001eb08002b304b2810030953020001808000c508000d31f1a51002a039d0c00060802b4f006770801c08010bb3f88f88014257db0007e0806b87003cac80765b9e7801b008004eb020ef88122080135d00488c807808057ef013d0c80fa08018f50438c0801a6416bc005812036c0114080040f51b8ec800e03f8f80018066dd8001c082449f0000f0814a080018508005cb01cc8d029c08005e7476c54806008046a9002b3c812a080095f068070803c082a2090007688024080016f0114f0800208095810018c4804ec1b610001872374000ca56a15c004a0c2f780090080040f003bf880fc084b1570000808150080026b007c6081920839db700019c8016087b14f000030803c08002230319688060bdab7801161badd403840ad33c002a0800f43023230801e238ad4002808000e5080017501988500620800851119f808010019b6000120df80c005c,
  0x802e9d014aa08034051a0800440a66d0005e08056710052ec808a080d0ff006420806c08004c100e2688014081e6e30000a08018080222b00383080e2080071300297c800e080050b04667081f80c46a00042075f7c005e087901f00006080541ddd68002a02b02c00061a8f380072081663f000c548006080040f450d0880660813ea1002eec80b40807f19009ef4804e082be5f00007880140800edb004010802211d264001808003ad019a7c80c0080229d000ce480686ee714000a05dbe800128eae5c00209732bc002408007e1025c4c8064073f1400320808fb3000640801c0805f270277c8800664ee0400560805147000730800aa9149c00123067c8002c0804f85006ec0807e089aa6900003480a608008bdbe9428824c080158f003f6081ca086b71700008c80d60808fe100ed6080f6319fd4015c2c1c0c034e083010900036080380800259122e10801208001cd009a848004,
  0x883d890000c0807e0819c13000d8c80f205f5a0013e0ae314018a080e5a300501085461a88cc00200a2b8c0018080047f00a4a480ca080006d0800199076d4100020800427101fec8012d6337800180800cb50af7388082328c5c00440838389000614809441feec00300800b7b048cfc80020dcff000542199980042080146f11ad648004032e5c00560316f0005e01dfac0060080fcc50001a4803010f0bc005008d088f00007c80780cafc40016080030100fac8818601ded4001e04e75000860815f7f0026ec805a04171000244d4658005408007c92d26e0801e41eff40022080299b094560800e08010bb0010ac807608005c9307938808a0814c8100216c812806a88c056a0800bb9002120803a08001a3098c34801a0811e570018c880780813e650000b880421c1894000c226964002808087c500129c800814fe4c005a0800043080013dd3ede9003c,
  0x635b0007c7ca3e8003c1190a0001402108800060803ae10320b4800414103c001a08000a308000c51ec0d102d44cb31800a80be6980038d368080064195180000c0804fff00043880321ffff40048080675b0021dc812003cf1400640b9a3c003c08007eb858fcc807a0801eef11c200800a0328bc01ec0800277087fcc816e159bb8000e080187d0078d480186f452c00ae08001b11a75f0801608011c30134dc801203324000240c259800680fd2f8004698c61c051e0cd660004e16d794006c0805d5b02474c80de0804847004d30801e080026b10ac5c806418d0bc00020f12b8000676a36c002e094a4000060801fe701aff480da29cf0000068edecc00540809b6f0018dc8022093bb8001208000b50bee24805cb94b6c001e080172300a45080ac78d21800420800805004614802a,
  0x43fd00003419f72800200828c8003608017b9008e3480660801e2b001220808a0800233565334801e0832c5f0000b0804c080095f04d6b88054070590008c043df80066b2726c020a0a6b2800b20805f5701449c8018080c775008d0c83d80370ec010e0812c49000768807408332ef000350804e08001011076e48006081d81f0007b880180800a853f8f08800c080055708ef60805a08006ad0462dc808808001990850d48032049c280004031170000e387ba4000a04590000061ab3a400c808003970f2984809a08e83003980cdd00001616aae40090080102b2c38bc801a0800905004d808052022a340044a77d940004080a6030003cc803c08186790011f4801493172c003a082bc210000a881c4080016700c79080ae1b18ec02c2160650000e080428300593c8046035b98000c019d70005a743fc4008608002ef01ac508060,
  0x80007f38ac788176080c19700018480960434f00072082a75d00079c80060d1e60000a0800db75998bc801a3c2cc80088080074f080075500241900b40801d71019e6080660f00240224080057700b7d484bc0822a8700007480787d5a5c00dc390474005c0803a5b00a16c80820800335005fd0807e08002ef118a64808c0800ed500bdc4804608021c1039d50801808772cf000060801e0800cb305ca54802c9fc2b40004b8794c009688d5f800804beb78000408ea84500003080260885c0d0000d4801602743800720802fe700d704800e2b4a680070357318003c03510000508ab1e00054a24618041e25aa3c03d201ef7800ae080044900624c80502d5044001c08058d3012384806c08018e500459c800208030fb000508801208002d700c404800c08134810001648012080317f00066880280811cb3002328802c088d63d000040803c086d50d0000f8801c09b0700008,
  0xc6a3400400800ddb0032f48030077694001208005112ea56880661e015c002a01c7b80044af3ff0006a429234000e08002cf00b140803c6b7f2800b40800a67001b208160106920010a381b5c003c0cbbc40076042468001e31ec240002080011b0b7728800c03be90008a0875f19000064800c26ea3c002e080033d055d88801408002bd0543e080221e4a04008408042610007748030080021d07baa4802408573e900008480560410800036080217300121c805e080263b09eb08800608006071b32c48006087cc00006080161300128480800801949000ed4806a1b92a001340800a21002b1880880800dd324af0884580800c073416d881bc080594d0023c080129b37340012080080503a4088034080fdb70016b0806611940c002406327c000c08032990052d48032080085d05f68080240380a80004a30b300056080fabb0059bc802e,
  0x80470f0135a8805007619800b401c600009a08012290091d4800e08008510062f0800611d5ec001e5cf07800041b4260003c2aafc8006212dacc01e055652c027a59dc3000361f4d6c002c080040900461c800603ef600016080110b0032dc806808004191bafb4800404b054002a0801159000f788020727c5800660801147000d4c805e0800265028080800608010a32b43c4806208022ed0143b08334040d88002a0800c1108d3cc80d24bd7d0000e09b154900001c802808027d1001f148086080864d000338804c2e35c00020081883b000500800c083ff53000038811a080efad00013c809c082169100017c80a2080a625009a48801c10001077eea00805a02295c00d208094c3009fd88008069278009c067be0010c05e908005008000e5013c2884f80800e352840f880ae0a888c005208012471b56e880305413f80006080006508001c9095cad0038,
  0x1256c400148f7604009408007db17331c8362057b3000ea0800cb904185480108297ac00428ab80800f82479e8001835a17800469e0b5c00440b719c008202ca60000c0804eaf001e48806e08001cf096af4806c091af29000014803a080093500a0e0806e036a5400b819812c033c0800cc7020b5c8014080029501e794809006ce14001e08006b90082a8800408000670fc450802a04070400261682b00048080018d0d502082800800e8f0565e081b8100000b7acbf080780800071058c008094147798002c0cb68000820a62ff900000c801408000e50cb464801c080564b001b6c806e0800d5518c7c0803004a9e0003c0800a81001f58800a7b50f40018080020b02ddec8002a96520000a081cb400aa080033500f3b88012081307f0003ec800a08002dd010c80807e07b86403840a7efb300000c80680811bc70048ac8024af52d4002e,
  0x8006d305b6ec800608001071404d88032080b915004d44800c2f56b4001627a4a0001e34e81c00560800223085c78805408000970276708018080817d00dc60801810000a74564f080be78ea54006604c18800b40803d03000900804a081eabb0003f480045824bc007403be040042034348003c081de850003808006081f675001504800a08006b9050fa0806208227f500118c839a0800e5700106884323aa3dc003208f78a30000208018080742d005ef08004a5e4d800020e9d440018080067985f1cc806608092ad007cd8800408010a50076e0801808011391b8310807403ecc80078080fe9b001bb8800aa6e6240042080061f1629c0805c0802fed004ac880300800d0f022da88034080028d0e43c0800608032ed06239480682983b400060802cff0076a8802a41dbec001e0805071000a28803c0804d9b00e6f0800c080056500623880420811525000fd4803c080010d01150c80222af348008a,
  0x2277f40022136b3000801dd350000a08152ff00083480200803f0d0012f48070021edc00a4080006b0302fc80ae01d42800b208002510f0834817c08016f900f85c80480802a0102ee4c80247487ec009a0804a0300945080b60801aa70017bc807c052bcc002408f61c00300803bb9001d9480a208bbc0043404062800483510f8002833abd8004202eb24001e0a438800f20804e4f017e1c80160800e5d04267880a8085188006804fe3800420800a930ca3b480660838f710000988084031270011e05b02c009603a098000c085f53100009080440873bb5000028806645cbd400422c3fc8004053b908027c080127100132082b2080007107ca0480ec080044300895c80120801633000d00806408003971fb258802608026350e342c80125c6038004609ebd4000e489ce0005a109b74011e0802051016470816e,
  0x80009565ff1c8008616174001e081059d0001188022080370700feac804a082ed0003415d30800e40800f310e54408498080107300c4508222080a1750002948008026d4c00960897cb500007080360810e6500083c8006047528005e16ef24001a080a09d002248803c080017b01fd9080d6080605f00b40c806c1cea44000208c13b1000088801c0f69f0000c04033800620802bcd056054806c094adb700002c8004083ec6300009c801a080052906c1008036897c44001208b0a4900005080280801e6d002760801408001a507bae8802a7f660c006a080cbd10045908038049720016ed8d2f400fc03cafc010e08001af057f50839433f0d8027008009ad031908801a0801eef0258ac805208008dd0edf30806c0cefe8001e01b21c0018320cac003e080144d00d2b08024080c0190024b8801808002ef01aa3880400d942800480810b890038b88054080167500bca08086,
  0xbcdcd401b60a50fe500000881b00802fd100386883b80899c5300001880ec08042430524c0800c080079d0235788034081725b002640801409f8e0900000880124c17c400220800cb50320708036082e50100084c802a2f2bf0004808018c7008460810a8fa56c002408017a509baa4804041b944000208001cf016580800a0ad0ac003002955c002408cc93100002480aa0810a830004d080c47f6ae801bc3d065001580810643000340848401b3d8003c08115d9000840803c9d52280018407e68002c0800f6b0019c0801e0808d2900246480283c6d4400080daf84004e239fa800d60800905013794800808002a101061c803a4e2bc8000c02364000960800a2100362481b208458ff000070803a0809af70047c48002080962f010a0880420800b290190dc8076080759d002118805c02b9d000720e0d1400465ac2a0000e0486440096081d0750000e88022,
  0x8000e344a71080c008001a3048df0806601c10c001c0810dcb00030c800c0310bc006016284c0014247754000608009230034a08046080049304fc7480680e312c000a07e93000d40913e8010e080007f0256ac804e31d270007008051d300a410823403e7480042c5754c00020848c0008a8436a402ec088c80f00006c800e0f3448004cca0560000c082b6af000528803e05d314022e080144502d410803a089372b0000cc80662827b0000c080040f02ba28801408085e1001c108082083e0830000fc80480801e8f002934806e08003a9004b40800446d208001a08000e31c0b94803a08000c5025ef0804e0801471249f3c80fc5c712c000208009c7007f188030081851b0001a8800c0800c5f0bc38080280860ceb000090804402ccd800060817a1d0009348006080195b003d1080285264400050170aa0012a0ffe1c0026080002908fc008096,
  0x172724002e0e67c0000664839c000e08084470079a88006083f68b0000ec8018044a940010080103901ee7c802c086f8b100002c80880a601b900000c80060800427006978803e066aac006a080062f020358802423673001b20801b3700082480040800095289824800208007bb0133408060404980003a146d8401508a0114030808001671adbb481200dea8400600825339000bbc8072139148019c0807967004740802c08141ad001898802855cbd80026ba029c002ab017a8005e0807e9d01439480a407438c004608006410dfb7880120808b2100ecf4801210d5e0005408006c504f2a88222080035b141834800e024e08002a08006fd0657f4805e0897c87000018803c08000fb2a58b0803609ea3f300000c805c07f91c01c608002572959208308080ca9f00061080120801f75001f9c8042082288000a08009c70017dc81da0756600026080085100215c8012,
  0x80681700bbb080020201a4002e7f08f00030080429703e070805608001cd00e7c48036080f635000ad88010080f551000498800607b804003008032f3002f4c80361399e0005a240834001e247e90001e08014e7000fcc80060801de1045a98801a1d63ec00ba231a4000b846e990003208022e10807d4803a0dec480080080007f1266c88532082a9790004ec824c0371ac007a0808d91002468803c08023ad01cd9080a80ff2c000180223900034080095900277880080910b8002a0803079013534803a0c56100026c22a54000c697d2400ac08003df70db14803008001cd08a8c480060807e470109f8809802393800660804bdd0009bc804808065fb000554800a0804f2d001728808c60e47000240800511127c58800c0800d1f00ee9080060801d350d5bfc8034080a1350023dc80262ec8b000240802267001238804680553c011c080f373002f248054,
  0x318b8003c0800b1b00682080ba97ed94001e0802291005a70802e0800101080044303f025001e8bd3e800080813aad00044880600801115001b38804614a4a4007208013430090a88006080a0c9002034801a0f2d0800ea080501b00043480700801229002a6c80261068080028080099b02ee1880de03f00c00546b274c06a267c0e000a8080303b0291308018036c600038083c64900005080360800943069ac48042038180001c022de800420804ac5001a4c801a1f29d0003a044ba4000c081f2290001a48020025bf4002a08001c9080a108006081693f0024f48084080a295007dfc80fc080ebd50002a480b40807019001da4800604939000300861d0003c045db8000a3cf6fc00144446ec00163812100078080b755000b40803c08002b331cab8802602baec02f820490c01a60801fe70805c0825808c7811000050824c0806f7d0002988004,
  0x807267014314802271a88800260673f40036340de0000660bf4400a2376f1000160af14c00620800805004220809c08003ad0620d880460848b4100036c805c0802d1d00071c801e2e51a800460323ac00a404532c006a100001d34788080e606214c014a080006d12002081d803dad0000c0800257018fa8801403db1000040800779001ff880480800de7018fd8801e080689900189c8012028a880014080123705f3f08024058738014a080025f04c84482041305c40082080004f07a058806213cebc00a6081d093000288818c08000355db100800205098c001e080146f04cb40802a080115f292d84804e08006bb173930800a08025f9000a4480480800071026f64800609a1a0000c080279b0a9c08804e080ef71000a14806804561c027608005ad031bb080a806c0a000700804cfd001c80807201e39c01a6080280304619080ee0803c8500d40481ee,
  0x801981000be88006029b5c008a3553380026094196d000014807603504001281d2c9000540fbfc8000c1b733000b80800011080003b0e36410170080035b08008e9004d6100de05836403dc0805e9f00051c8024080351d00fb3480329de1c0000469bcb800f2039e4401ae67fff8000808003df0059a8801623dfb4001408023e300552480060800419b49998806408008c30558c0803046d22000a2108bdc006e0800067024f408016081fea90000848096080156b000c188096080055d007434803808008710c43b4800415c30c00420801951018b40810a0341a4000a9dcab800b017e0a80052080164f0077f484d008013d9044dc4801c080148d005ea48006c8eb30000e56a664002e08003a105cd1880025d190c005808c60fb000084803c080042d59af6c80480802597024414802a08001af01627880b6080296f019394807202ce28011e023db402c0,
  0x835f440072080103f03a230801e08004a300cf9c804e6410b8007a37e74c006c08001a32366bc807c08208850008c4808a1f2f000002080033500ca5480be0a1e800036ae5424000e0bf19800a80782f8000408034570007e0802601ef74001208003e5003f70802a08162d1001394800a0801c3d01bc18802008004a9a37a988046259d7c0054050544003c0808cf300417c80b408050ed00975c802a0814ffb0005a0807201cb5400501f72c4008a714838026e080130702a7a4845e08034010008b081980800fad0f1f4080180800fa302dbf08036082f5a50000f48016080153d002238800c0844375000120802608028490bce9480122be7300052080043f088374805c02ba8c004e881a0800dc08002f5291e40800c0800dc7002dd88014080949f001580800a845c7c003008007ed03933c80de0e3bb0000c083f96d00019880080802f0b09b7b8802e09618c005a,
  0x85e6d9000054801e0833cc10000908012045bdc0030a767fc000608003e5659e808006129954004e0800259250d5880422ae40c0062db84700012922a0c0018080107b2585a480dc0ef544008c0e53b40004080089b0029ac804208000a7080010f03f5a1003008000e5080033b014e81005c116b7803b40f98e0047a0bbc1c00c0085d3f700008c80840800959016e94805a0af9d0003a08016e10dbbdc800c0801a9308c1fc800c0805a7f007a4c8030080092f005e448044080038f00724c801e032e88009a11778c002406d164000ecc9f10001c0801e250747a8801206255c00721d1b7000c208001252d545c80c4019dc4001e69f4f8006c484a7000c62a579c00120800abd032f40801e0b33c4007e11dc48008c0820363000a90861223e7140078080024b0244e4802e4fef00000808e07050000108010885c90001e,
  0xb74ec00180800bcf1ff32c801e64c980008c0478a800dc0810e4d004230801e08006230c408c80b6040768003a12dd94006047552400380ca3dc0028c1fb2401200801e2b078054822a0800ac10c0b808550088d6bf0000608002080011500efbc8018081b8170012ec80100800ae50055ec8024080033b01944c80260800b57073018800406acb000bc0800427053c78803a09891c002a080f60d001d10802a0e0094003e0800eb902c6e0800601e49c003c08012730dadf4803413ce6c000c0809ac700174c80360921d7500003080202eced00096080438b0006a480040803bb700384c8032080230b09a8288090080023b044c18805220c39400da0803623001ca0802e086b8e70000cc817011a70c025601f6f80002203d7c03f008006d900562c816014edf4001408018e50027dc802a08007c906444880cc1dd8800036b79ebc004601d0b8001e,
  0x80594b00277880b0157a9800d610578c000e01ae3001ea080019942879c80d808007793007bc801808162c500017482460809b270002d08228080063d65d8a08032025bbc001c080008b08000c51ba4f50020080378d001574800a08a593b00003080ba5a4fd40006080041b00585080080802cb30babe0800a8e689c00e6080018508ecc0803c080fd51004e38801208046790035d480660def8800460306e400080800a39002abc80300bd1cc0042080005308000a3194b89005a08011ab01117c83ca08008bd002310817c031f58000a080034704a81480361ce138001408007e1005110800c08002e70800373010c49003c064960010e022aec01fe092383900002880700e0058002603f124004e0800ffb004480805a10789400161ce8a000440621680010693ee8006c0800655d53a208056070e440010080ebfd00264c8008caf28c0046080790700ab48800627477c0060,
  0xae0cc0114056fdc01ee08789d900003880f40800713006fc080de38eaac013e080c29f00145880f8080004f0800083280e3900400310c80042081b6400260800f7f024118804c080059906c030802c0a01d97000008802a55a5640052581b20001a08003b30057d4803c09893c00249765dc002e0802f270087f080620528a400180800a3100199c80060809de700d210800a080046312234c802c0802063000d54803a1097d0001409447c300002880a205c2f405ca0738b002c408443210001e880100803fad0475f8802a02bee400080804a45000844805208000e900ff00801408781f1000028803a08051a70009fc80360202680014c50410001c0800a8b004f3880a2080037110b96c807e0561180014080f4ed0001d0802e2467d4004440358c0030097346b000014803448168c00120801f49003660804e0800f4727116480540800b1509ec7c806e0546400034,
  0x4bf9600014080363100b3388048121b38006a0811e5700039c80ba026be0001a0800d0f00d69c8028081a22d001554803c08006ad216c54803e648c580012081e50b0002bc8022082742d00018080060f7f44000808501eb00002c80c401f8b4006c0803df300c81c80425eed8000e6032e6c0046080017f00b59882400831f0d00064884ca080566b000fdc800c080c37f00664c8006080006b02b370802208178e700048c8014080249b01dc24803425ecb400440837f810000d4802e080008b021828801a9a62340028082649700009c80140800ac100697c80c60e63000102080ba250001f4801e08006110058c0802808000b5555c30802ab104d40006c4bab00042b48ba4004e03c090002a082a96b00009c80320803b8901d6188036080022d7db754801e0801655000cb08052054d44006851c11c017abd1dd8005a080492b00f28c81ea0803d3f007320804e0e4354006c,
  0x80429104f77c800208028210027588034c20e80003018a4a0024e080029503d19c806a01ad3004800800853020850813e08001190cbe8c80c20802d3b045c5080068119ac00960df4d80060b577f8000608239d700062c802205ad080018080405d000798802a080135d0b4a1480080375d4011e5db988000808000b32e569880302084d8001c08894af000030803261c03c009003350c00060800b7b001a60809c081212b000178804e08001af02857c800a021468008008016390f2828801608009e300375c803208798d10000688096144bd4000c060cdc01da080c0b50001d0801008001af080052701afd1080c0800af1013e388010129eb80080119908000408000b308000df01839100080804ea1014780801e5dd1e400520800cb50445e08026080337f00094c80040802d1d047b5c800611c4c0001833033000301771b0001e0800083029094803c374f7c004e,
  0x96e9e80044600000291ab66c0c0103d800090080006108001eb3daaa101120801bbf0015b480c208020fb114868803a080ebc001e08001bb011148803006ab78005a0810dff001ecc80c008001a507af1c80e64a3288001c08009f7006ed0800c0802c87008778804e02f2bc00244c6a3400240802e3f003ffc807a507b7804d4080038f1d809080660800a99c654448064080005907335c80322800005ba5078800a080f001000d5c803c2a36cc000c08087f70042848062021d900030cf1af000520344f4002a0803b71000558801a09b9c5300001c800c0802f290010548066031040000c0f1528002808013df001de8800674007c002a02ab58007808030290231a88012080082720628c801e9c5658005a03357c002a022aa000a83a28700054080251901ac58803808001df0d40f880a208a86e300005c800c0800e7108cb6c805e08000ef08001f703d1a1003e4d849c00dc,
  0x14acb00004028ab800205ab018003008000f1080061f012569000a274a64001e0801b050069a880480852595000078805c23c110007e0804d9b003c4c802208002b3038610839007575002360807b9b00035c8012080ada5000ee0802a2863c40018859acc001008031f704e2dc810408004cd0095248154080077301fd4c809e08008e96da5908018cee5e000107d5ec0000232218400647577f40066926bf800620acef401ccd25ab4007a7ce6e8001002b4e800240803cf103bc10800813cd200006080481d03f61c80060818680004080206901cec080668f3bbc0008080050b042a64803403b934008a08033a1001938809003b3b800d4080028d1dd4a0862a2440cc0034076134005a0829a2b000330802c0284080016c2982c00080823e570000a4800408052ff01ab5c803c0810e400560816a23000d108034,
  0x1fe8e800206d2cc800241ee44000349a26a801f80800949096eb8836c082230006c08297370000a8800e08085510016dc809608814f9000170800608130e10016cc8046080023b017118801a0803be1007ad4810e08214ed00008882d408003e5090de080180813c750029708038092bc000a208005516678bc801c082395d0004bc8032090037f00002080462b9f74007e0800f0b001fc880385f6798001c26fdf00048080649f000d20801404ff880022080137b00dac4804e08010c11e439880a808770a500007881e208150a30008bc800c080116f00216480180801c0903502c80180877f4b0000bc806c087e3d7000154806608012310135b8804208003f50e6aac80e28221e00116080cd310003c480100940140060080023b64e42c802c0800db7007bec8018080319f0027d4801209ecc8005a0800ab59437fc8016080226301c6c8812c08003fb01ec9081860e826c00f837ba5400301df4740042,
  0x228a002940802fab00a648816c3e052000140800713003158804808006c500290880f613ea84000a0809287003d68801e876e64002c105f5c0010101c4c001808aaa1700008480240800241039e7c80bc10530400220800ae54a2bc0803208d35d300002c804c08038c500906c800c02ab3400324e4c88003408006410055e0803008000bf14a780802a08034910017948074080142110ed24801008306c1000204801a08032290007d0809a0807361005394815c0762fc01c402486c04f60803a5b006510800e08001b70acab4800cd0271c0030028a0c004c05d27c004a0800aed0154d080360806a4b018944801608023b1001728801a0800f2502f4a4803a45e9100096087a0b900009c8036080009708000e9528fd900440800a7b005050808431d8a80042094c88b00001c800a8eaeb000206fb530000c080102b00b648802a02cb9c0022080042700dce08002528014000a,
  0x802c170020008010080026512b460800c0801a2d0174a880aa045de4001201a51000420801237086854800a0811269000a38800e0802615000704803403a32c00bc0fb9cc003608007610daa5080104257f0009c080d8d7004158803073c9c8004e0393b401380451a400f8d481a400d0150a5c005034e9c4000a30f67800665abd9c001208079d500c5e8800c4842c000503925600090080026936118083ac0802ff508b9f883081d01c800580800cc70054a88014058c40000c0870115000028800a08000e501746c80200807b55000bbc80b208000df021390806222637c00540812671000284800c0801b05003964804e0807357000ef0801c080068393c0d8800c06d500006008007cd019a40802ab007fc006c080919d001b248020a9667c00b208018d7003510807808003f102e38080b408307f7000138802c080122b0013c0813c14743801f4,
  0x850c80006080262909738c80320815b2900054884b60c03d400941a2fa4008c0afc3c013208068d700a23880c40800d13003e70805403b7d8006008113db001cf88042084b6fd00012c80e641264801201c19c80054135250001001ccb0001a08021e902271480040800493117e1c8038952bac002808875bf0000fc80360885e8900004880607c3ab80054081aa9b0004808038081b8ed0000d0803a08059b10008c4805a4a6fb8006008006f10021a880d205dbf400c0019cbc0194355474003a05ddc8003008000bf05da98803008030a300301880b6080172700786480a86dec94001608001cd24e64081102f1920028808000470ec6308156080bfad0005a4801608000d308001df06b2c90012082f7cb00006c804802e4ac00300801ad712a9a4801e080003d192e58801e58de2c000c0a266c0018bf1e1c00320802ccf005a80807e080354100deec84c2,
  0x8019150322f8812e184774011e0b7c6000381f8c70000408185d1001638804202942400265189f8010029c17800e6085f64004c0809c5f00d8fc80a804113c00840e93ac003207b668005a762fc400ba08000e508004bd00fb910064863508005c688d30000601f6b40024080ea6d004ef4801e1a36c0020808007e10592b0800e148024003c50e79c000a0800b0304ca88800609a1ac0026025f9000280800ffb06f12081501000017080006121b1c101bc08003b300526882d20a09ac003a080a52b00def0800c065d4800440fa67000120c326c007c01f71c0026080008304efb8825e1ab19c005e0d1190000c08825850001088074080abb900a0f080400803f6502d9f080960816e050006b48032081ad2300142080304b6dc000ac033d0800140804955021440805e23a594000e14ca880028,
  0x80385700073880b40800cf10016e0804e20ec5c004a080ae59009a908006268a54009002b9cc0042080010f00de808028080285d0568b0801e08001670219e480a23bdc30004204a634000c080085d01d2a4805a08035c303af20804e08006df00356480021672400058ca12b003180800a670131a080d208bd1c0026080017505f5908006068b5400220835017000060805a08001c10c0b9480020858b850001b88028080007122b61880320800dcd00b6e480480800e093c9a84802848d86c012c08082df00c12c8152080169f02dd488052080a3a900222c80140802fcf00a4e4805808002a1057abc81760810d35003050819e01b014004804d92c000a08015cd016e9080981e4b20001007c4400002030b9c00160d1d9000740e4428000a55ac0400f2029450001202938c00040696b400420805449000600800e0800a57001f9481067329a80330,
  0x51fc04004e1191f800940b87d0001a0837beb00064c806a0803373016f08807a0800f0d002af4802abb55200046080701f00033c801e080017f07c06880181db548000613a7e40090080bb4300294c803e92cc000198080009708002b3074bf101b4080296f0014e8801a080aeb900286481361b4c9805de080772d0041e4804c07ac1c0018080906d0027fc801437f18c0030a80b7400163cb9100006080af43000b9480020800125080028306248100280e0d30000e0803e11000db48004557ba4001417e984000ab93d3000a48e8a88005808000671bcc18802a093d899000024803c08005c90cd0bc8042080075500b3b8801a0ffcec0004022824009808004c100337c808e08000830d9b0080920807e2b01576c80820802f0b00f8b8826608003c70050e481860897edd000100836c08886ed000068808808004c10266e8800e4893dc003408000c508002ef06d615003caf55dc002a,
  0x800b47002850805c4c7588008408064f1010a50806c0800e6b0ef7f8876c08013d9214740801e475b0c0042080022d0ae48081d0035ce0001008001fd07dac0801442c62800060d86c4003a0809aff0001f88006080043f00f114806e0800977226390802209620f700000c800602cd600056080430f000c64804c0a49ac00140232e4000a0800685028aa08068094fad900001080540837680016457554003c08273430005648048080095900228c8026511648008a085c2c700023c8004234aa4005c126ebc0010080fe63000a14803c08012b90202748086091e6f700001080f60420f400520800a630021608044080b105000e38808a0de04c021c08017f300115484aa0808e69000478800a0fd25400088546fc0004043b54001816b56400b40ca344002a08000f1020b20803623c754000608063c1025d28800c080003d080006103fbd1006c08006fb0077888002,
  0x800a8b0d2ab8802a5c6cfc00185d171400107ad66c0012080001114d2d080961622dc004e413fe8000e08004c700c3a4804608005d11958a08078080345500e070800e01feac0004237b1c002a080022d029e9880300e46480008080763d0006b8806459628000da59f6540022085f297000048800c01f8f0004208001010160bc800c11c7e4019a078b60001c080041b03e418807208007bb25842c81200387e405be080058100bd78802008021fb024d28807e080062f063d9480460800025080014b286e01000e080157d07b3c4804e06caa80010080089f00fcd8800208003b3068024803608053f500faa8800602ffbc001808003d1006b14807e08001f300e38080ca080090702f61c802a0e482800180952e6d000018801e08072cd000234800e12b270000c0804159004a08801e6d6b1c00cc023ecc0010058734005647e43800b80805b9701bfd8809c,
  0x354ee80078492558004ac609dc0064081f0bb001434818c1cf64400e00804ed7000f2c80a208000431e6e008018080bf7b0001d081f0061e9000aa08002590085fc80640803b9f016a1c800c082734005ad9c578003808799990000b8800c08001b101f180801c080010f02f178801808242090000a8807ec690cc00380866f07000134803a080268100dc9880500b9b78001e080052903136480c00801db300092c801c0802a97000f9c84ee08012fd03b2588178080086901f06880aa08004550053fc807802dfdc0004b1918c00080800bcf00176c80300806b750013c48208080103d53b164800c1b393c0020d596dc000a0806be1004aa0800608008bd00c1d4805408083dd001cec80560259400030050ce0005a0805215002efc80103d4a5400c206d208002a0835243000104805ea489f80024080060700b6d08030086190001a05a89c059a0800dc70164488108,
  0x8002b30506f48008080179b000ebc8006465008003c057e20001c08088d3009108806e080326f037dbc800c082a0410001c480060813e9b001018800c0800a9f02fc50800c08013f31caed88040111ee8003208086410005cc80420973863000010801831e920003c085c88000629e0fc0018080f35f0020548150059c3c004c08000e50788ac801408d1940016a556a0005c080e417003ed88216080918500032c83a2804d48000c026f20000a11ab34000e080079d0e3870802e0696540036b8b94800265f79dc0012a8b498029e08000ad08000c11a6c4d011a08013490ac578801e08015650972e4803e0620f0002241601c001a080099b33ae38804c044340001438fe78009a080004730b76c80740fa4ec003a473958005a04100400200802f05027f4c810c083fb6900006c82fc080025fbcafbc8024080546103161c8006727af00064,
  0x280bc0024111d14011408a4bc00500cb05c000a08131dd000168800208024a100938c80100800de500833480560bd4780054b06d400052a8fffc002c100001fbeb99480723820a0005e08013570016ec839e030ff80264b266a002200800125080033b066f610030944880001a037cc4016208029c3002938801c0816c8b0002d08068082f515000080802e08005ad00a44c800c0802a2f011c7c800608000490f9f00801ab7cfd4004e47e630000c09d4c800180a3c48000c08017950011308046055884006c080febd0015fc802a08000250d1cb8805008563b10000c880040800c7704677080920800067065d4c816c08003730089ac81b6091c3b9000018823ab7702c038a08000470493808060080041900a2c080c80432d000062ac43400160818e630004688014080059f054670804c286de8004205b8fc002c0802af1036764802e08019cf016e008006,
  0x43b6c005008027c1003364802e080051b028f8081f808049ab006d50818c08003a9025308802a30e18404aa0826c3300057080900801d5d0018f08072080a7fb000f2480080813369000884805a21c898001e080266f0042f4801e080042500631080122285cc00400806ca1008c3480380e4644000608050450037308078028a8000c40801f670352c880260800b2300dbf48036534dc00084080094f1bcf08807208040df00e38c800c0800b47008854801e080020bc071008016061f740044d09d3c003a080052902e78880020806c5f00175c8070081adc100032480c608009050bbb48801808006c5043cc8809e0804a1d003044808e08010850011a0803606342c003e3fb0380058081e3590011b881a4080092f7d2e00869202c074003c08000d35af604801c0bab34000e0826c530000d0803c08afc4f0000888016092b7610000248026045d600060d345600022080202901a1548014116cec004c,
  0xd6299c001e08018eb015bb8803c0316e0001e02454c00260859fe100026880c608000d32d79f4803408004fd186bac8230080847700098c816ecac59801da42097402be35538800040f3030002a01d7cc002a08003c7080050300b7790026080008305e2a4808e0800463005e20800208049df0093dc80240d316c00040850075000084802408008050051cc808c08006cd1e977c800467e2340006080ae8b00016880c008387b5000378803c04686000620801c4b009c2c800c0573940096080012503ae98815a39acbc047608001cd450ad880221aa78c00420800013191e50803259662c00480801f0f001a1480645099c40056451d6800520e57f400624ec5e000ea080312100277c800a096af1100001880da55cc4c0028080cd81002cc48020540dc40006081a75b0004e88024083b79d00026080540b082800280803a870185b88018080002908000c50cf169001e,
  0x800755012114800c08007db00684c804a0808d41000458808808000b57567c8808044b65800ae080185507b89c840c03b4b401aa2ab8b0019803b6400066068ba400380804cf302da3c8054c527bc001c2cc5d400480813ccd000c9c80380e85bc006c3d0de400420806cc70013a8802e0801183005eec802a0800599054cd8807a08fa60100003481262b0ce80010080068307d388801208000bf0363b4802608002332f85c8801801f8f800940806a8d001cb08048080fdeb000c6080e4521ec802600805a95007a08821611f88401fe08013df000d30801c0dd80800322c26ac0034080025f01b6b4801e0806b93001530801e3f6abc001e081517500085880303cc2b8006012d938001e0373bc0006080ebb7000810804408009ad05c708801608005ad20870480060a45b000500800493027fb080580c4800005c4c8c6800668754dc0034,
  0x2fa54008a0801723229548806c08013f901e7e080060805047002034803808002a10c94b48022192d2000d2814adc016408001b101061c81ba0803775055380804e0800119078dd4803e3e6f08001008015cd00be088024205200004ac92f7400180b639c003401c4640042285690003c28372801803842e800fe01d93c036608ef70007008018d1001ef08044080119b0d445880520807faf00030c808008001c108001c90aa6bd001e0425d8003c100930000a0878455000024800e03a460000a8da59c00080800a3100175c80700a836c009e0800cb325d1e08028080015d2908b0801408090df000fc8807008004c70534188008080531d00110880940800f5928137081380800035c1c320801e07803c000c42528c0062080026900723880548261200022aa05ec00740800e4b1e142c8012073f10001e080563f007d9c8006085dd670000e8800a,
  0x8d008001c02ece000d8595ad000a20801079094a3480ea0801a1702698882de0822f8700010c80340826ebd0000b480e00800257005eb4802408b2f4004ea618d0007e13b5a4004008038d70056648020080107b001bbc80700673d400260d13a8003c562d90007208898f700002c82f40803f37002c9c808e08000e508003b901db99002a60e18400180a3b840002019dc000220829bc004e08004432f84a0803010001a502c880818808f8f0002a0264a4004e08024df019580822c04195802c00800a1f001d9880523bab7c001e3e1e880044057f4000100826095000a20800608027550006848030080150b02d0fc80267175c8001216481c003c4ef0c404303b94e40098c200d40012076d68001c048360001e3ac37400500801ecb0022ac80060800a9f10af788028080166d00a6f8801408003b9012c80803a,
  0x801d71048e5c818c080b813000bb482441fead4004208002b3010740807404a1c800b248f21c001a08003e508004b10086c1003c3a76c800e216f38c001408007b50693ac80ae08006c5010c0081da0367340286527ac00018080374502a150802c030ce8000a08003b30edc0c803c0800aed3c59ac801a2e96e8002e080170f00fe04802412a23c003c0800be106fb94802008081df00049480160800dcd0dbed0803c080044fbed3288036584a8400420801093017358805402c8e00086080240b002adc81720804bdd0060f0810408056ad00b438804c0801d9f001710800276438c007c0e600400080800755034a54826208000590ba60080802cbf0002100809bcf0001a081ba0302dc005a080336b00f70880aa08003cbc6c1cc802208028d901f7a08008080609d012e5080460fec4c0044239d1c0076093630003e08005b3da1d1c8022b862f000a40805a8500155880d8,
  0x8005770229a48048029cac003609cfd80026031fac0046080017f01ecc0800c0813e8b0009a88036080e7c500086480020ea99800760a4a16f00000c800e082c8250001f080a267fa8c032805cf6401b6080034735151081ce4fbf84003205daf000480812fb30000e08012081cabd0002fc801c164964003203c4600030080247d076a00801e138994009a080095992cd308092064714000c0803ca7058ffc801c08005fb00432c80021b71c8001e18e174000c04c114009c09b004700001c8118a2e514001812b1fc0042080c8f9002a78816a17596c000a0468c0002602e13c0456098cf80022080162518d98c802008012af0032cc806a080136d00195080960807af90115448186790ab8004408005bf166b7080041dd8b8003e07c2dc0046080bea9001020803208013c30e3b9c80040802cef002604805603bea80012,
  0x293e80002028c3c00d008003f1011f0480140806dc10005a4803008025ab00062c8078058d2c00120ebfd8000408005d1a03380805c1ef188001238b16c003c080092b01d03c80460c4f2000243629e80084080546d009c90803625479c037a04ccd000600800905009f108030081f72d0011b0800a0ecc7c0024081538f00015c80540805d47001974800e08018d900211080a0080062f2a5f10824e08006a3b43a6c8292080eb310013b0800208912dd000074802a3bb388010e080349d004d748030021254002403080c00060b28f8006a3103bc006c13e414004a3dded8004c2a5430000602b37400060802ddf0180d8801208002bd0250ec80140800acf11c3fc8042ca36580058080122907d1a8800608002e701305c803e08005ab1af27080400806209003bd0806e14ad3c004008027af04821c802c080bc5d000cc4804e4027c00256,
  0x866e2100008c804683bcb000200a558ab000010802a1c790c0024080261501edfc805208000719d9230803e2e77ac00be096e8a7000018826a0e612400560204e800060801169003e5c8022080931f0055388002081f74500008c803c080aac5001694802a056228004c0815bef00024081042360980280081192f0005e880660802d1f0086c480022d6b78000a0801b3b000e64802008030cb0016ac803c0851c290000448030170bfc00c00812e6900023c80e41bbcfc003a080015b5c2b0081ac1298480028088b3f7000138802a0801c7305c2748012a6d220002c11ed6801d808006fb32743882eac80974002819c1ac000c093edc00e603187001060803b81020dfc81220801a9300568080220a4f2c300000c809808053e900ad5c805e080006d19ca10800e248ce4007242341000288595000008080049d0063b0806c08001eb009bf880ac01eb4000fc,
  0x6eb8ec00ac04c44c02cc080e1bf0022dc810008003f137110c8026151cd000c40800df3001398809808006cd05705880900802ab9000568804c25cb000008080158f119830806a08004cf01758c81fea0a2e0000e08001370bb6c480a2080a1ed001f4080f40802b4f01c7e880380803979013628806c1a7410003408008ad01b55880303036780018a074480008065c4800540802773000ca0802201c77c0462080c937008d1881f8aa1c18001208040bd0007d48002040cc000120be69c000a08010bb00634880620801e71003d7c806c080c739001fe4801e08024cd10cdb080360806fd3004afc80240a37d40024085ad5b0000348024080321d001234809008006113f813480ee08019a3001bf0810e080049308004cd003205001452333c00820829ffb000198801a080152b0cf76c800a02b4a00014348418000c08009230173e0803c036c6800700816f6f0000d8802408002d706c9008002,
  0x8004550ec6508036080037100484c801e0502e8000c109430000a0bea7c001eb7c6c000a808a508b00003080240408d8002408007737483e08060080152b26796080021a620400060953865000010804008003c7250590800c080025f02209880c208000710844fc8066080006108001010a4679001c01a7f00072056ab400260805ffb0017c0805404a5a801b40800af30062708152080be09004514821608036b90005208046080018d02c6348030212ba40026985ac8000a55344c001a921f2003240e619800540800337618a908102051f0400048d7284001808ec8c00f2083300b00005080042d8e98006c08000df02f370802488cf380014080290503f280809a95979c006097329c000c4d43240002342c70000a085f0350001ec80c00803cf70004a4809e4974200094080035901b828805a1e4d94001e7fba98006e,
  0x80385700245880ca08000bf059484802008021a10d36dc800c08123230011548058975da4002aa756f80056ce8ed4000c0720140046020ce80078080ff8f0002e8801208014a1146cac80c00802513027bc48014130a54001208013df005258804e0805df1004a0c803c04a954001608008e90e14388048108ac801b80800dfd08403884e40803d730022508030080634f01a1908006082cbcf0001d48006aba96800804784080078080040905ae1881984f3b980034086254900003080a20800a57001764800e0802479000c50800c10000c104823880340bd1b00008021020005202a5ac001e0894c000300800dd53643e0804a0ae6bc0046043d40000e994ccc0042077ea000600807219001d60809a0801f0f1899fc804e08000c108000d306e5b1005a05da140038b6836c0022092289f00004880fc09f810032602667401f8080042d23a9048252,
  0x8004cd710a7c804608002a1cbc1f080060806a8701389c800208002b3078640802808050ef01ac70809856b340002ea363d4004808003ad00a17c802a0814441000300805c5d3ea800060884b4003c08095b90047cc80040826fd5000984800608000490359d0806c081f3b1000ee8809007e5580024080001f2f34308048083385f0005a08264080008302e2d8817c080c3d3000ee080f00802fab000d40811a12c7b400e2080009d0ec928801808380210000d8804220d0b40032283bb0005a0800371331e7c800408000e5c33f2480420800b153ea3f0800808c31f700002080fc080477d028078801c08025d9000b108014080055d0fbdc8802e0aeedc00c2082692f000a488010245688007208df3c008c5423bc008e216c9001bc0802485005cb882e22ad1c4007801b9b4000808002ab00fc1c8018060dac0076080045d074808802621a3540228080922100434c80060800eb122ec70821c,
  0x8000170cfa44802621d328006a09569eb00002480c61b943800b020577800040444600006073dc4001802657400380806ccb00094480161b0828026408018d712ccc0848008001f3316740801438aef8000608008a53dce1c803a080fb2f000498801a0819d8f00070c813c04842c007808004c700468c80020cbb58001c080062f1bd140804e08003f506a854801e080017f130db8805c080061100fd7080a8080109d001660800c0e18980028432858002c080328d00412080240791f80078027628003408003b90ff900802608000f10190b4805808016e1005f1c800c2a824400300800b57004b548042032cb8002c0807967007130803601a53c00fa573ed0001e87cf3c0032c1f6d000300805297000730801610d5bc000604342800480ed558006ea93364057c209f1403482ea794007803c4cc006c,
  0x123c5c03f601bd8803880802c3500a7e8806eaaaae4002a08015c100462880120800f2903679c8046a6b348001e082d83300014480020a9448000a0810777000834801402056c000a0800cc7008fe8803c083ec350000f08020080070904a1708016021fe4001e0804dcf003468800608226bd0003fc8030080215b07647c804208210590001f8807e01c9bc001e08000e325b84080ea080a0750007d4803c080016f189f3c80c80805ced0031b4805a0803e5700d450807603fa74004e08011a5007a5880540800ed100420080080801cc90ab3d080121d88dc003c15edac04f82aaec4001c080063d0f5ba481e20800f17618998805a04599400840800dd34f819c80b808001af038934801808001cd055c8c8026080010f0597408040da8ec000300209a0001408197cf0000e8806c08010b1070c60801c08003050556388024087de00008d26190002a080062f2593dc809a047d18002a,
  0x5e5ec001e080276b000a008064086da800481bdbd80042080349d056d54802a0e3df000183ac260009e080204707625c802a082cb07000170802808058df01ddc080180806caf0008d080201c9df0004669819c001e0805e6900124880020800dff00e294804c083f2b700009c80ae5f0c10000c08000e5080028301b5b902060808ce3004f84808a01f0b8002808027a705782880841c0800000801d47001060800bdd00851485be52ae38007a0801a03001444801208005150c6010800c08005510116f8804c52fda000660802dd300078c801a023ce0001003d080009e080080f4ffcac800a01c2300012080006b1d174480184940ac000e08003f100d3c0801008a0bd7000060807808b323d000090805408037ab004b4880c808004d5051ef880ae18dc040024080eb3f00055c800a1779c000d408061b5003b38802a0dec0400300834eb900035c806c080282103fde4800c,
  0x5a6c00006080018500a8b48024080075153f7b4805a11c358002c08008db189fe0805432c3d8003c0807c81015d40801e0800e4b0031648048036fec01b00c880ef0000048010080181d25761c850008000c12dfcc480d608003a1004db88012080833500155481680803e87011a6c800e9a8628002e5f409c002a08000df14bdb8803c108870003808001a30a6fa08010038e8000300801e2f0019e0801a080e801000cc480340526d4007a080080500a5b0800a080925701107c802a080bff30016c880360802b6d00fcb480183604bc003c083e13100048c803e08ce855000088800a080db3b003dd48144068d0c010a6f6c58001c01dc70001a080074b02b48c802e0824d6d000ea08012075414006e08067bd00026082d603281c002e0805a4d0008b880120809a1300239480e6049ce8001011aa680098080bbcf00539881660800e27005f34827226ff780030200000b2967e880c6,
  0x8569a70000b880540800623004be0809408005c90d5a98802aa170cc0026083119f0005788018080013d08002770376d9001873b538002208a25b300002480060800097b87cb880a215192c00200a3d3c01f20b5180004e9cec9c007cb448b40272080043f00945883ee080b3f90001bc80a8075c3c003e080aee90002208028c315f00018080119b01eba0801e05fc4c000e0804807000b38806008d295f000088803c08000df0b18b080420800bdd1b1f9c80047b2c7c003e095f03d000028801c0801c4b034470800c08003d702e9c8817c03a7000016077c940012adbfb00002085a51b000224805201d6580500080101f22ea288330041b18001219987c005a4c5490002a081a5cd000104804608007bb01bd50802a0802c81006ec4804808aa8c007e0801ca30093308012502e6c001e080089f004c508006080110b3ee31480121a4a80004209240c001e,
  0xb7536402ae0804339003b808006081d61d0001fc80828392500014079d680060030778000a08076b500ec0480e004af2c030a08081bb004fe0805a0800b99343f4481f23be098001402ed600030026780000a9ef16c002002015c00180a9bd4007c08040b1001614800206d100002823c0d000020803a13001d8c802a0b4b1630000088006080549102d2bc800a0851cd100034880a4080d76b0001d08096080dc750034cc801806b5cc0024082b9450008ec80d60800823014d6082a00800757005be083cc08a180d000018800c0800a7f018bd0804208008bd1c6f74800e1c1d50003a08008e900a2fc8062080c4f10002a8804e3d20bc003c08013930ac22c800a08553ab000030803e2e5dc4002a0a75a000a8080067f54fb50811808000a32c646080a208020ff001cec805007f6f4000a026bf80032080564d0013f4801e027de8001602ec44004a,
  0x28b46c003493146400360c1350004808005811b102080860802dc50087f4809c20966c0048048a84006a0809fb30004088108080493d0008b8805a080211300845484e20800355027cd08052080c73100057c801e1124d00018b485e0018c1469e80120080015b01cab880505f3b1800100873d8003208008e90033648006035468001008002ab0778f8804a080137b0028fc800608032b70070588084022fd0009c08003df307b588006206f74001008006d90da304803c20ac24021e0dd3a8011a0800a6706bac4801c0373a4000c0810edd00129c80741d5cf400ea08006bb0a92f88376081ba0900021c801e08047cb01b5d08050080033b457a9080760809df10003b480f20800ed507a62080c0080bf71001a208034056ef800801589a8000a02c07c0038109414000a047160006608125e7000b7c803c01b8dc00ae08564f70003008012,
  0x2bc9c007c080006b02c33480240802a2502a294803805b504003c081be8700044c817458aaf400168dc9780006080061f012d2c800e08006ad013580804c0813b3d003228808602f354004c034a9400181b621c005a98dde0005a080341900807c815e08036d10134b0801c098713300001880240805ae5028a108006081717700153c801208008e1061740806c0800191045df8801208513190000fc80481000011569e7480ea08008f901692080129598440080080332503b8e480360802b4b001990846846048000847df9980004080132d01d19080060800f670045fc80120800eef4481408020019c0000820956b8f00000c80540804db300051c80200800aab0a274c81a4080015d0162ec801c08001cd4539b4801e0809bc500c6a8800c0da340007a07459c00301e916400040b0e5c0026080813b00a798803a3f8f7c0048060e940030848514004a08320710008e0804e,
  0x800f4f008cf080700800301065010809e3c080c00160805c75000558800c03cab00018080037308003c7017101003e0af1cc00ca080b5df001c508012080017b00bcac80020eb378001e0800751002114803a682158009608015370bc64c80440800dbd0045ac805e0800b8d050a18802a249c540006082576300025880480bdf4800380805ebb001b28802808000710cdb78802408201d700009080a80aa8e000080803e33000b90804808000ef08002870472410016267aa4005aa134600090066840002008001bb484180801c0802eeb00088880060803c8900c024805a0801b6b000a3880060ab41402be458100005a080069d0169d480060804ac3005ac0800608008cb7b992480420801a690011d0810420f64800123ff3dc004c0800737174d2c807e29e410005a08002090133448002356458003403ad1000440803fbf000548820a0801d41000844824c2c45a4029a080b6090014988042,
  0x800445a68024806208790b50000b8802a1cadf4001e0853a130000c88018054578001229894c002808067c100060c800c0802b6f0219cc805a080079f2fd4988024717c30012c0802a730940988054091830005a083192b00014480240fa884001401c3f4000c08281710001c4808e0800257008208827e080049d00fa54825008103490005348164080069d0d012480120a3222f000010802a082d5c003607bcd00028080094d001800800808030fd002bf0801008009ad01d43080e667d3d400f60f41f8009a0800101080024b08187d001a01f210002408008272ca53880dc0805b4901d1f0800c080083fcf4b18802407737000240e0118010808000bf06b1d88036080399500bbec803c080fccd0002f48006a2d7e800060825a47000ffc801e081e9f500054080180d1af0002003b3300058bd6720005c08266a500101884a477c96003c6080ab73007dfc8006037988003c,
  0x80772100a4a0804e44bd6400240802ba90070a480de08003fd0623408030c573600014080031d08006790071c900488c084800a20830e6500005c807e0b75d800f00800059080006b088529002a084de990002bc800a08011834e5ca0803e085edd7000274804e080078b0578c88030081b9b90001e880880800b3f0023e880440807f4b001610826e01d70c0440325b4c00062556f800284529e8002408000c706a2f0804e26c4e400a803a41c000c09c81c000208092d7000c988006081ba390000dc804808463450003dc800c02699c00760801f7b000fd8800c089bb0003808002ef1c97608034080ac4f0070988006080d5350033b4803608006c504788080c02ff10000240ddce8005002cc68005e27d9ec019808010910d90ec81b80a29d4006c080022d8fa1248030080929900a454802a0a6f9000decf541c021a0800223013ec0802608a314031608fbf80066,
  0x113fe8001a020404000405916c0060080002b3c774c806e080096b04d800800432f2c8005008d8aed00005880240803419054f1080120800067047354803c0c32540028215e5c009825ec34000a2e716000360fcf84004e22b5b800981042d803de07ea24055608000c50800269049d41000e0800097098df4800404512c0018081dad7001b3c809608003ad011ac0805008038e101ce2080e43474e8003a452e74000204a1a00048199630006408012d101b4f8800608011a716d484801e08003354a60408014080314303eb78806a0800b993125c480568c2aa80022a1f79c001a0802bcd000be08016081a0c500041480326e3fb0016808f6cd100004080b20800abd001d4c806608000610480f08056080005903f07c805e1c2cd800a8081cd9300106880c218efb4030a386dc00042086c1ff00008480b00801e7103b8b480040802b2709ac5c80ba,
  0xb642c001627f01800240843aef0001508006080a26b0004d48012080006107f38080380807d390003508040080f5d1001bf0800803638000b881f3f000c610ef0c00c801fd14005208f512b00003084dc08005d1047828822c0800dc7044dc0804a0819c5b000394806673f960012a04ebdc001809f342300000c8014207224001e113cd8001c08007276a5540802a08056e7019e6c801a0800035074828801608003df4778f48014ab070c0028020a6c000899e54c00183218fc000c08085b70004dc8010080010700e0c4802a0ccca800424fcdf4002c0362b400ba1017080034080065b10d1f0800208c669b00001c807e08000c701efb0809ab1122400d402d0bc00ee080051700637880ec080426102e28085329f2b8c013808027d103aee4800e080e005000890801e08082070008748028080260f00ae6c802425aa6c006e42b1200004,
  0x8099cb001810800a084964f00003c8012080161b001458812c0807e710119a0803c083d3b7000378803c0800a3100f810800e08021b50563fc8028080189b07dcc4802a07fa1000443305f8006a080062f01698c83fe0800e8f00bd88800c08003470e98008016080fb930047c480080d1ce4001608002cf216e58802408673d30000f082c608151a90005b480b8a63d3400e6080128f0053f88088085effd000078811c0859ad9000040806c080183721b1e8802e02fab400020912153000028801602d804005a080003b0573488008db1e38001208011d1000cac8018c9ee840082080006502d6c0802a06eb4400bc1684fc01c01bddac005c125eb4001008074b70125dc8126023d3002362ad364000a080017508001d30137110092082e6e5000484804236d9b80094d3c80000f00815ac30008a08254080691700c26880060801fa5002fbc801e430d500126124534005e503c880002,
  0x801b250b2620810a080214101ab7c803608044bd0076a0801c3da478009808145cf000268801e080fa0d000694801c03b31c00aa08bb500202079e0c00446eb2dc067808004e10036bc80ac0a6644000c0559d4000608048a10402788020065a68006421f930001e04b0b40026086016d000038801e01eb9c0024080076d5fedd4801e021848000408086a700132080500257800004240498008004701800160467ac003c080148d002e14808a08001e717afc08002276664000cbdaa14001e0800c412731b88018225d880006080092f001f4c801e0810d1100059080a6023a3c00540198b400f803c5e4016e04cc9000100800b9b713c10802c080d6e100017885b6080028100d854803208aff1500002880363ba244000a138d3800aa08005a708dee4806a080004f0524408086080011b01e2cc80180806a91003c7c802a,
  0x8008c306fa20800e0322340052080191506b16080ea0637bc038408005a706968481881eb4dc0022463830000e08255f500007c80062ebb080010c4b828002a0800dc7002ed48098080095f00248c808208043f902b560805008004fd0d57c080120806cc7000aac802a08009f5825358805a080013902107c805a257020004e0267a400520806443000f6080740800f1700d778800a080d2e90008ac80020396e00010080134f0a6080802c08025810a5cb880460dfc44007426c36c00520825a290000f08318080b6830008a082460826add00014480ba659be002be097c14002082d6cc003c02cbe40006a5e060003608008ef003e2480060d7b18001c081a0a5000450807808027950a8f0080020802ce301deac8012080163912c56880cc0803e1d0025c08046081125d000e04800208008a5007090804e080109302b83480300843cb7000064803c0803a2b001874804008a12c004e,
  0x8020e700c990800808198650001c08028306870004a55997c002a2e8c38004012ce2800cc1a2fb000020800815015634806a0800c2f0016f8803e0821d8d0000ac801667f590001e08003d100540c80260801bf7000d18801c0808ee700c3f0800208008c30ef084800c0800ed500129480a0021fcc0038039e2c001e08000a30293d8805a0a2a5d5000014800414433c00122698080378080322902aaf8801408016e500145081d8739f8001a608730400460802c8704f158803204e2a4002e080018d080057700c829000e0c7f1c00580e442c00140800c110028fc802e0f898800200805eaf0048f880480ada08022c0945f0000e0803d2100283480ba03cca000040a396800a8052e18002c0801343001a50804601a274007e08074ab0056b881c2080004708001390528b5004408046df0011ec804885e6ac001e0801ab9002cb0804010cad00018,
  0x80008908002091129d1002a55436c0034080bbcf00234c802a082d5630000c080323ff25400d01411ec01200801cb700bc34800e082296d0005e0801c11e308007a080217300140c80280332dc00080dc0c4004e08003550277b8803c1124c0005e1f260c007e23ce68003c08010c90d3b30800217a3bc00603161b4002404a9ec00b81144a40318081ff010001a4806ecb261805440864d0f00018080ec4d34b80030080a4c500d108800c18fe50001c080aced00019880020aa17400220806ae100705080200800443483cd0807c080334708542880563ee4b40082080009708000fb20c7190018080094f05f8c880620806265000314802408002770800281009e8d0006257180006a432dbc0012080220905641880180a585800380801c551155e8804202719401320800167080069d00fa0100dc03793805fc08149e90003b08148d96d400066083ceb10001148012,
  0x80389901c858801e0bfd640006824260008a40d45c00a84fe64c00fc058c54003a08000670e2b30801808025cf0ac56080120809395010fd4802a095c9f50000188068081e58f0005988010774558003c082a6770000c0800e08009d901993c801008144c10003cc803c07ff740038b5f14400168b08900164081cc8b0000f8810e080836f0015c481aa080028300e63881e40801ead010fb0810a08011fb0012ec801c080011b0b8584803808002a1b32bd4801e08000c5080045d016c1900401ee8c800320f2b3c00b40b071c001c923f4c002a0215a0026403c678006e028d9c005e089fe050000c080060811eff000dec801e08003b3039df8801408050a1001e10803008006a3036850801e0bc4f4002e0800377053e38806e0800e59016b6480dc080114737b45c85000801241087b14802208006bb17c400802608013870c48ec801808182a500131c806008009f50cec0c8028080203300210c8152,
  0x1056e000a63bcbbc002008000a710a3d4811e01db38011cad59a0004608008db105a7481b6085017d000348806608253490005f480ce0807a590016c0801808861000700800755019e308074080055d86fd088066045b2400520867d11000048833e08003d1009f1c80069a2770004608001f30faf14814072f77c00180608bc00045e7364001808076f100ca1480060820ad300039080ba08051d300108c807808009f5014c7c802c080f58300056c80e2796410017c4328c80088623928011a0804cfd000444806c080066546e27c800252a948004c080285d0a66e0800e0471a4004208003b9026800801e0d2ee400340803c53006b9483b6042a90008208001fd1d793c81ce08019fd01053080029bb99c0036210fe00010b1a140001e080715100f54c801a085142500005080c60b1764005a144c70004608007eb05cd9c82300800f470019fc801e,
  0x3a6d40048080045d01f0a4801227a080001a080f8cb0005bc80d00804d1b004d04801a09066d500003880100801a870a18c8803c080114546a6a0804405a90800482de1e8001c0801d2108ce50802a080139d0082bc80bc0801079078344806408000d301896c80b40806c7700299480d2038790002008000d3032390803a0a0f49b00000c801a31b5f80042080139f003cac802808036e906f6cc80900802a1d0795848002080035f01b170800c4e74f8000608121430006c4803688d6800178682c5003060858c45000084822e2a3d98002a08000650ec2bc801a1d0720000c0802417000c08802a080049d62fddc80302b5b24004008006fb004494801a0861a510000a08078104c3000163342b400ec080109d00131c8054084a1010000ac820a092931300001080100eae7000084f49c0001008010bb3ed8a080180803127005e508014062e7800a608dda4004a0804adb000f388024,
  0x8003fb0435a08028080101f29ceb0802a335b44003c08047890025bc80140800dfd1ac85480845ce7a400c42b6b24007208020b9006d98808c08742f900007080a85c2600014404452801840801ba7016410802408049e5000678800c037230002a0805c2f020c1c8302621c2800c00803e0500168881da0802027002e1c805ac99070008e0560f4000c6e78940002080402500059880280808293000fd88038db1ca80186080413b003c8c8016080029500d1a08030080015b08007c300e4c1005c0801319134f388010080fb47000d68802a080040761be94801e0802363005208803c0800aed027f60813e18282c01a017ee440210146c6c001c08011811b0c9c82de30641000042c518800201fa608001618a0440026080c02f000d70805e0800757159eac80d208000a70194d08030083c71b0000908012080554f000384807208000fb080036d012b59004408000c11d9780803a14e704006c,
  0x29a1800183b1b88005a08002bd0482f480260801e951319088064099a500014848b58006c080146f05a9b080187429000100258f000242080181d0079fc804c0b63ac001e0ca9380018080064703baa88066080028d03d02c831a08006cd055bf881800802921011668809c209ec0000602966c001c080211300939c803c08003350e190c801853970c005008003a901208c8052080d50d00585080420801517001f2c804a080013d08002810ae02900100802593001f688012086c077000084800608021950a2a6880b048db68001e06118400b80803cc70068ac8036086683500003080fec70bf4005a1fa38000a608137510001d480c09c9bf4036804f444035e08011e7001a288032080a6f10004ac800a08b488700003080568115dc002826a08400540801795007fd480126df068009208003ad0053cc801067046400720ad7c0002a08003a909a59c8026,
  0x1417a0000a5331fc0014080236300505c800608000e9acdb48804c966fc00030081452100012080e4023208009ec425540022080280d000f4880660e133c00060804627004740800c08003051e56288048080321d00067880c609065403f00dab7402be0802573001cb0819a04c81c002408002f903d684800c080006506953c803007f3340028063ffc003c59fdb40032320fb000480805ced00a000803c05c0f8007008015370712f8800813a3f8012a0804165002ff480141225ac003c03220c002e08b5edd00004880360803b8101005c800c0ca4f40002560140004808086b7004450813c08cbaef000078800c08000b505d960815004b900021803fcb0000608029ab03f0d480d0080487900087c837a0259f00162080cff700031c81180808c9900ec6480120228a8002a3f92dc0026cb9008001e0800c770044fc800a,
  0x80118d08e6848078027d9400160925681000048804208f2eed00005480061ad348000e080008b044e4c802808002ab076f1480060800b990201608018069090003c0800925001ea8804234419c00324a2870003a080ba7d001b9c804e60108000b60807027001b2c811a0800e2f004c6080d603a254000edaea78002a0805f3300091c8028080009d137dcc80120ff8d0004208026d501862480027e8498003a092554b0000248024080029304551c80300800871003bdc804e0ca5300306089a81300002482ba065bf00150ccd57000340807c73000258807a01cb0400122774f0021c087faa7000028800c0807eb90027a0801c08003132306b8801e08001a308001f3016315003e0804a8f0006b080101793d0010494b818000a080306708301c80560b6018003a08013f90065c4803c0803dbb00090c804e08000fb1c8540803e0726f4002a08396eb0004708004118ab800a4,
  0x1a970009208db05f00004c804025a8bc004e146e50002a08001eb091a04827808006fb9bb0dc8396070ae000120829f930006048012153aa80018b559f8001cb2a610006c080125f167a1880144423f0000a08020c301f32c81ee080346d01ba40822201dd04002408003ad00aa448010a657d400120810dcb0003308018080011902de408006080c8d50001448002080038b372490800a08000bf106ddc802a0811a3b001008802008015910e9a28806c03b63001e618d81c005208001df2178c080020800241028eac801608000df12c39080180dcda00042098f61700000c801a08056170179a880400817c950001c8806c3883b0003008002933cd6b08044070b0800100800581005418801a080033b10cf348022086cd000129bc754000c08009ad03f33c8006c593880026060fec0082080f9fd000f4880b40d431000d4d83b78023a08006ad046fdc8438,
  0x8001fd011fe08022022314002008010e7016b7c804e02d0800006085af8500004c80229a03500096096d65d00000c816e1a7bb8002a0800fd355e204806208001a305ce3080900800e210188b08172080bcf300806481fa02e208001e133174002808009d90183b4805404c584001a0800035086b1080060293b4004e080146b040f288010080049d04c908800c0800b3f00159080020800277088fac801c05913c002c2beac400360a5912d000010840c080035b1325e881040817a590000b080120469ac00163ab1e000600802fa500546080b4080173302ce98807a0801949002f0c80120802e33099f2080520800af3006c5480245c231400660499080014082ba69000140806608005db022f0c80c0080771d00023c803c1aa394022c08002e7004fec803602bd8800560800a6f00583480ac0800ed5003fb480260b44880004096a20001a080122300add4804608001510385e08048,
  0x815e0b0001b080ce05fce400181542f400120800f67009f40802e080180700581480b426af9c000e039fa0004808047230040308040080027700fe70845008000e301aaf08120080024100b6d082a86243a000ac08005ab0041b8808a7f41e4004413c1a4000608002390369a0800a6bf1b4001236a39800ce0803c89000f34804208003d70a6808800408000b509e7c0802a08041f3001f2c800e08000e50130f0807243a804003c73336400060803dc10234c880720801ff300a0e48022024840008c0800d2b04a81880a6080941300c0fc810a461ee80036080e98300106482f2080031309a2d8803c08023271353008050aa3620004803617000c609b42c013208000b3020660801031e3c0000608012b91b768c803008003cb83928c802a080007f057300800227dc6c004c08a6cc001e08132cb00031880b4081f35d0006c080489572700374033fe80054,
  0x800ffb02580c803808003b9041794801c095d54300000c805012464c011a080259d01cf48801c08002b300f360801e08135530003cc802a08008f5007530801e03429c00501367e4083208001c172c99080180317a0003008000610567c0800218baac001c08000c501b24c8008ac647400461739e800c82402f8009a19ec0c00080810439003c8c80225f51d000088c80400012080025702236c80461f329000120531cc00e609b49330000208078095a54900001080e852f9e0019e08008db185c6481021aece0002009b2a00496080146b010cbc802c08025130c1064800c080011502f17c8012080397d06d9a0807084b7c00014099ec800220977940048080052905a12c806c08002a5080050300ce65001a080dc9d000598803a01ef2400b4188c64005603d39000541d286800060837c3900043c8054071edc004219a3f00010,
  0x8007c3015c288040022db800181b5f88002a0803a87005c0480320801f9700818080a601babc001208002a1021ab0803c080ddcb004188800c08004cf00528082d008003cb03606080aebdcf3c00f60801619000ca880023561040048080e7c00580801aff00e28c801a0c1ea0003608054e90059cc800c0810d4007e080003d043ee081360800e5d06813c8348080013d022c2c8018149b2c001202d5d0004208024df00dfbc800238e028001c285090000208001a307036480c00c96c40016388620000808f530000c080436901f0a8804c080c1030005a0806608001191505c4819a08123bf002a20819801c61002703debb0000408039bb001b48807a7885ac0030080071f63938c800c080089f03320c801208001e7008b588046037cd4001e0f6750006e080467b00032c800a0800107080026b03bac100243fd788000608012b53ac104806207b7a8006a,
  0x8bf7c03342607e4011a045ee8000e1c95f40004080273700252c801a0802bfd0008f0801e024cec008a083b18b00004080a225c73c024009981c300001482886796b4000c030d7c0004080368b06eacc8018080052900545480362300d000a20804f81001f4480441ebabc00940729fc003c30d4dc000c1592040060929094004808000c5249654801e1c12e0000e08001c108004a30111750342080010d029b00803cccac88002809aea51000018800601b624005a080040f0adaa88006080004324afa4801e08000679975f0802a082ea7b00006c800c9ede3400264c0378003c2f5000000ac4a724006608000ef0800277032e21004e221e2c00060800ddb014e6880187d4e5800567d5bd4000c1e4c7c0016080c02900163885660800e75003874804208cf0f70000288028019848002021acb80006080139f01099c8042,
  0x34124004e08015490011f08006084f59d0000ac802e035c88003208013370185cc80100858f550000b4800838d3dc00520802185008430800808013070028608070ba2e800014080653f000b18802a0bd1e4001c03b13c002c2fbb7c00100804a41001194800e026848005e080da8d00033c802a02eba800ae08002235e4244806017541c00785c349c04220804291002d38801e0800e170aabc4802e0808e150002408024080081508af488014080023b042c70813e0851b7d000194819e2705a802b00800dd506e4d880a80805567008f5880860823e670007f4802e0800e1d077700801408040b100a828800610498c00240802911018de4801c1be85c000c0802b7b011cc4801806cc0c001408190070001c4804603477000240801bd1057288805a249c6c003208002dd049b10802a4f1bfc005808007cd004d94803208002bd1e002880b4080962f000fa080182b19900036,
  0x816183002274804429a65c006008000a308004bd02ca950094021e4c000808035d5006ff4802208000f10117a8803602aaa400021723e8001808013910bb588807c3dafa0003827ca70007c101fe8005607f4840094080044f07050c807a08005d52fc4d0827608a52c054008028670bb964801016b7a400300800e21111f24806c25bc3c00201ac9cc003408005d1373c5c8018080564d00033c800c0803167017e4480200aedcc001c0800dab07074c8002060ec000ba42b0a4002a0b3218000403f3f0000608270a70004748084081224d00054c8044167704009a08007eb0083a08024115d28000201ce4c0028080561700b01c80020806b59001000806004ed40000c0a47f8001001a268002a087688500003c80ae1e4f98007e08001150fd764803008b461700006c839c02a744045c032fac0074036f14003c,
  0x8037df01387c802e08000d3084918808051320801300823b1500013880ec02075000ca080143b005f648008080067900595c8066080017b119e0081bc080284900ef18814e080046377b13480660445200026081bf2f00010c8006083016100068880760355a4003c08011f5007efc8026080337f027178801e47c764003c05fe4c00b8080041b14ac0c811420097c011c3c1a84009a27ab6000021958d4001c08278db00066c8024a50bac0252b63b9800fc1c5fc0002a063774001408011150fee6c80280817455001bcc8020089547900001c80280818c8900144c8074081f06900053c8018082de3b0001c4802464e31c003c066d3c0138080086901b98c81de03f66003e008075d90045208034a9db080056080030500e614800c081e209000464800a02aa2000080be730002808000ad034080802c080394d0402988018080c29f001b6880d60fd9ec00a8,
  0x8000df076f048028041d3c00a808059890003fc803e021cb0001e0800ec3002be4806a908f4000740f7df800a805b288000a080002f139f44803ca3bf8401320ad3e801b01bfaf800305f2a2800420822f0900015c816804c9ec00620800fe9004dc082ec08088cf001c98821c6fa59000081288a0003608028d9006074802a080ab05000160800608002bd005ce4803a6200a00078020250001488a63800240800ed5002b008006022a74001c0352bc00200801a5101066c8034080623b000d4480380c06015000004801ec22438002e7679ac01ca08001c90fbd28803c0800a13026500810c04f99800c00800d2d0bb8a880600800af303421880020800db700df0c801226e88000cc0c2978005808761801800d0ab800327ec7ac00180803f5f05e1fc8048082098f0004c4803c0804451005014805a08016bd05ec188072,
  0x80468d01412c802237d37000a4080881f007978803c0d22b000960811cc500018480040801a11044cac801208018df090948806c10cce00014020e5800240800985019b70802e0802e1f001554800c29eefc000636b2b000ea081384002a08000a308001cf068b6901b2080f21d0053e480f0ce83dc0054080605f000ca4800c080580f0009bc803a0800eed0026d080600800427012c90803e02614c00a0080132724471c8012080009d098b508018080002f08000fb07158100d2095e6ed00000c81f2052c38013e0813f3f0021e4800e08006d90045e0800a1183a4006e02c9500042a69b5c002208004490300a8801208018b308b43480360800a670ded68804a12dc1c006008046cf0008cc822210d3800352080028d2bce24804a01da28003c0828c6d0000b0800628ef74002244bc80001408055070188988004080026509d410802c7e9038001e087b667000074806a080026b4dfec880fe,
  0x84903700003c8086080009d20b828801208757310000f4801c57356401e8080031d027d6483fc16f3f4000ccf33d40082081a6090002588032026d7c003a080c98f00042080f01d7d8000140814021000778802805f4a80018080031d027558809c4415a000500816a1b000d00802a09103c00160c138000120800fef0050dc81043535f40094080107b00a5e4800eae0170001602ed0400382ed18c000ca6640c0016082ffab0005d080122ecd34005c085917700005c822c083ac430005dc804a6e3e2804540800b8d064a40803208996c002aaa88c8000a01e1ec00441fedb4004c0800f170018e4801a08002b34c9d6080241aa6080148080332500076881880814bf3001a18800a0b17ec00123a2a8000065ed784003808abc9b0000648012080008908001f703aae1002e0845f59000264801809ef4c00140bf2977000004800c,
  0x255dec003608014e7004860807e08019fd0d533c806e08005f30d353884c82220980058080004708000950661990030080eb6f0006d8803c08006d927429080065018f40056277fb8003608011470423dc803608003a9006fa0812c09bb12300000880404b0c78005a0872701000024802401f164000608003c781dc80808a080065500fcfc801208107ab000ca88030082d55d0002b8802008009fd019e888022081b5ef0007d4804e7b799800501cda98005808020a107a6e8801203714c00ec86ad0400e4080af430020248028080184300687c809c83aef4051e3e9a100006080d65d0005ec8004080e8e500450c80025b2ae80028080305b0261d8805a08002ef029acc806e0802875001fb88090080823300086881860615ec004608005570045c0801e0803635005b74804e0bbdb8002a080011508001330734ad00ec080044500733c80040801d5d00b37c805a720a8000069e99f4002c081d64d00016c804c,
  0x805c89000dc88014080094dcd44e080fa08b11c015e03293005e608000f108001e700f355003c021e04002608039bb048860801e081656b000c04800a08018550107d081140fb1d8017408002ab0d45808002080015b0208e4802823b25400140802ac505609c802a0407b000045ae4a8001408232250006808040080095905400080140495380096337204002e0840ad700045080320802a0102c15c80720800b9b00dad880fa0ce1fc007a0800cb900146081bc0198c801b0027f3800ae8f593402880804739036d84802808e285900006c8014024934002a9e117000640869fbf0000d8801208007e100555c80260800bcf1e8ae8800c025b40002a205324009608003df007540801008005cb095a608012080026b77c3948006082e3a500027080140800853001f58800a387a2c005a080059f2ec8008024080115902d52880d203710400a4080007f446b94802e3930f00012,
  0x80220303bd9080a208005810160bc83680807dad01756c835808f90400c2374dc8001604076400063459900062121ce4001608001752e4820800c080303705e00880300822b1f000168802cb7c8b0000612212c0012080010f080015101fe21000408000d3022f6880da03f3a4003a08070e500093080380800dff003800807e080025f02a7c480aeae3fc8000a08034690760148054c6e52c00200800059080014b04845501ba15d7e80362080558501090c8046089e1550000188480089c06b000078800808002bd028a088006bb12940036087e85f0000e0805e084b38b00008480200805fc5000364802208005bf1218608006d5e43c003c080044f007a34807e0800511034620800c080062f01b078803e0d65d4000602ad00005a031b640022023838005a080ed6b001434801a08007c91e3b60800a081116700099c80480273840014034394004802af64002402b19c009a,
  0x600fb4004208000c53366c0806c0800f0d007f3880ec08022b7014f908036624d0c003c08001e708006cd00916d000a08013491ae96880860805b010044448016022f2000500800049077cc08006180a9c000a46b720004e0806b390079d4805c0800035080019166d60540040804061045054805a080115f004890804a080033529b5f480420838611000068801203266c00f008215c003a63fd8000a80800a752e38f0805608085cd0001e48046085916d00022880ec033d60009407d71801640800cc70017f0812cc17fd801ea0800c89063bc480927bff2000c005062002280801ad70023b0803a04c43400420cd7e8000c080006708000e9396c01000c080141b03ece880020805f7700ed04800a40c53000065972ac00020584c00030080026b36cfe0803c0802da900bd3880660db244003a08007c3004d588068080a1870004a880a61243140068080030100525480cc88f06c000a,
  0x8001ebb56cbc800c080005908000c50ccd45002c081635b00012480060801e890054888064111fc00002537584003408021c10392f4805a08068030107a08042080027703fad480505ea2cc00540800d55377eb4800408001150111548036772b6000083d4a500094080010700da88818608011fb007aac8366050f7000ea08000bf01e39c8012407bf800200d45e80048b825a8009408075a70007e0802a0a96a4001a08784800360491a4005a1c35f8001e0806ebf0038448018080078b00866c800a047328000208db739000064800c1f55d400300800e5d00193c800a027df8000208063eb0033bc801e0800de50013588094121740004a08023630012ec801e080033d00c3d080880801d530014a0801403a04801444a365001fc0801127040ab8803208002570cfbe48016080c1db000948801a0800c2f00655480300394240010497754038a08003470800419012de1028e,
  0x34b2f400621f5f5801fc0801319000f00808608010a5004d848018092b10700001c807c08007db0ffbc480780801df500dddc80c830588400d87d24d403c6089bb910000b080581039e000b008010af004d0080341c48c8000e08002a108e5dc8004080a0fd0002f4800c0800e5700558c804402b1fc00b80338dc0030a5b9640026032c38000c05cc6000b8bf20b001f80803b7b05e2c081e203f3f40078080008b080032b04f9ad000a080042d007c388048080a9fd00baa880441a752000340810aff000d3880c0276fa8017a0801c550123e4824e0815f8007034c36800a4343840005208188c30010a48008080253d0091e480822006b8000208026cb005b0480361d8108000408000890baf30801a16889c001e0800067031ee080f00f5740009a0df35c008c08080030006dc800c08000a308000b302a9f502560800acf007590805a080010f0801e4803c,
  0x8005812fc910801410000e31fc19880902400c80010486e2800ea0800be101d43c801a380c8000461ac7e402782f24fc0052080024b0cd9e0825a08b7f5900004480300800a9300319480060801ad5014240804615c834011a08018f50250808032080c86b0032b48012080199908d4b880ac0800125029d6080fe080295d024a4c812a0c5d90009e02632c00120361d0002e01ca0400060fa488000e0424cc005e3140100050052450001e0832c4500034480460809d01001c0880060802e970114fc800e080017500d6a0801e86779c005208000612e20c0806c08f1c7900001881e21c9e2c024c0ba49cb00000480b408282eb0001848174080cd090016e4802a0812a800640800e2f0053a0800808002813f0d908018141b20002eb51724001201ba2000a408000b35803e8802e0859f890002dc80180d78440042100002584994880900800c0b0133c88156,
  0x3e8a800040810a830013e0805c08d8145000028805a0803f65011ddc800408032590248f480240bf3c40084080328d003dbc801a0a282350000088024080305b000d6083f6080058f0e629c826408006236f8c2c823432d754001e0807dbf0003c88006081a5c30006f48004080222b0007ec801a0238c0008e0f7adc002408008330474fc8050080349700462480a6383850006c121728000621138c003e08004c708008e10039d100640802659019a2880960801951201804801208000d30111a8801a0824629000574806a1cb150000c0d45c800020800067080013752887500040690cc001e08031670482d080aebfcb2c0030080079f003ad4825a0801e17002f2080946476e8007808070910162d8803608003d106150c83ba08524510002b8810808002a1080075700a309002064b14800280804751000d68801408ee477000020804e5bd3fc002a0843985000130801008006ad16fe90800c081bda90006d88020081485b000f388004,
  0xdb5640022808004a35f6a908018c59c400012095e6ab00000c800217b138000608000e301ee24801c080ab89001ee48024019d64001a0359f8002a080017503647c835807e2c400f004f4dc00660800a13002148805c0812d610003b0801608021b3003aec80080809c11000fa48012080089b0158b0801c08004273428e8800e01be8c00603676b403300d7b94019e080003d6cb1e0807c0800a67006dc8804419942000220197ac0012080003d2fae8880060f0774002457780c00960a77a80036036fb4001e1c7c70001a98214400ba0801f97000988800a080011500e40c8050080026521652480580806c2900246c8014080ddcf000b9c803c0800469004c24801014e824007e08000ef08003a1039739012c3cbe50020008017b30b73708160080b501006a508056cc1b7c009a08017b90099f0814408006f100682880420804be3000ad4800e0800aa93bd2088060,
  0x80230b004db88006080009d04ca6480180865da3000114805c0800ce3726014801c025614004a080215b06a118809c086422500011080f008232510004d080c0055cd0000a08000b50536c48054085f83100018c805a025320009008005ab04e780800e0585bc0042024760011808000ad0c7ef08510098790008c08000d308000e30b85c90030038c3800100800133901338800c208aa00032080151f001aa4800a0ebb180080d42f280046319bcc007e3153600078080bafd0066f0803808001073b8580802a1f0c6c0048080006b2c1c34802246fd28007a0403e400d2080019100e9c081f20375ec01360800029080015b06c9f1000608038d70029c4806c08000c508000e52a7c5d001a080258d002228803c08003b300bba0800408169b10003188008100002f08000c70d6fd900280232f8002008097b1000298843e158414003401f4dc00360806cf50003d8801e1000139032e4480145f00740022,
  0x800853005d64803abf0c58001e082647f000534801208001df0112388050035278000a0803f4101172480b41d534400180b38a4001ad1ab780016046d4c000c603294017008005f304ea9480b208002c51bcba0804a080707900047c805a4d88c80004177330005cc748b8003a01d52c0092040f40005a080468b00b51c80060801813005000806408001eb224d1884740800e9509b910808a470d54003c1417a400182d14c4005c3eea6c002208029e9002868800e1b8ee4004e08052db001d6080e808002bd51a47080446c0638006c0944dc9000010801e0c03bc005e0b90b800fc0800e9b0651c080e6083ee79000044803624b5b800ea08003710205dc806c08004d504a95c831809b8fe900001c800a048c78002a65637c004e0800f47044ad881c2080b0fb0002648110080010f1072f4813608018710717d880140476b00004,
  0x8003f508006fb0040390062051974006a0801d210c72c0801a0803bc301255c8022080010d01282880140801b9100e120803a0806e770012e48032218b180028415a580026203884000c0804b6d002e9c80b406c31c004c03cf24002a0802ae30012c0809607c254008a0cbd000018080079d2fecb0803208077e900032c801c08001af04b924801e0800a974c9fc8809808000e55249d881a210da9c019802096400420800db7001050800e081a6c000463cb7c003e080156500293080762835e4005c080016fbf4184804017b74c000208185870001b880480ad0c800600802a9d013478802408072d9000c50804208000df08001371f417d000a040e48002a080668b00051c80800822e190002e4809a0803e87017310818208b45c003a0d8318073a08158e10015ac800c08004b1018a4c80126815f800180801fe1017b188006cdf4d40022080028d2ae9e880300800fd90011588086,
  0x8002a5053ebc800c06c23400503133e40084021a4c000a08004490154b080780801e07000ba0801803c510000c1c9f0800501b5e1800341143f0001208002d70129e4801836771c0030080281b002a3c80300803607005b2c801840ee7c00420801e3d002d78802c0805a1f00053080760617340044080177b287c748016547fb0009cc78df8000c0800abd014dc080720800e17274914800e08005d500cdc0848c08003ad00582880b209306c0008080024b00824c802806c4a40056235fb8004c080ebed0032a080080802eb1027e30802408210c70001588040080007f080023901bca944ac0a6b5000064ce604005208000b308000e30a83c10008080645d000550803a080fc29001074800c080158300c8dc8030458034000c0803b3900189c803e08003df02b2b0800c08004b140785880e211790c002a6b628001460801e890052c483ea0800f290069a080403354600024,
  0x88e3bb00004c81244db6740224842d3400ac052b0c000e0800509004318804e0800281012614806601f3a0002248813c00242f703c00c6086fdcf0000488098b7cb980088080006d1f80d88002707b6c001203b1a0003a080033b023fc48006080254f0011a0802c1809c8000608075a70001e4800a080043f02ea2880aa0c0d34003a08001cd6ad9a080b408009f5012e28808cc492a0053a0d082c01fc08010b1066edc807208006bb009d508060080024b008c7080020eb21c00041c7094003c0a882c500000c80423600d8005403fba000680808e69007cf080060414f40006bf5d380022080045d04316480320800bb9044b90801008020e3000c30802c08009a91080b88004020f700068afae0000581b747000c80800d1f1052c0800c0800269080073700b31901380983980186080166f00253484f202dc080138172c48003a,
  0x63d7000062892dc004808004e108007eb0030ad000a083f3a70001e0804e08078d9000264800c727194008c6f04b400a80b376401000804bcb000f9c804e08021f10bafd8800c0809c230006308074080678500327880ea0801471000ddc801c1ab1640062ac44280052080017b08003fd02e2b500a20fddd003780800133080024102dc0100240807853000c4880480800e1d01abf88020373f7800ac080033d014970813eaad144001e08007f7007e48804e08016690375b4804a05dbc80024080127100dca0800a045d44007a080b821000e48803c03eba00186a7d04c0076080003b1d422880500803bad023348800c08004b12a5f5080120801e4d02911c8054081e3550001ac8012023a40000c05b468009c10000133bd85080cc0d8b6800b208002e708003d701d2d5006c04f70400f8080427d0005bc803c081e60d000344819e976b2801788ad21800ba5c739c00560296a8004e,
  0x6ae09c0006080332f0015f080140800949001aa88006080f94f0004ac80224cfa280002b31064002a08000f10153a0800a08002591fb18c80aa553b68000a08177dd0019d480d403d9cc00220801cb5007f68800e080b387003ecc80467a6af000120ce07c002c3c0f5c003a6f5e20001e08013af00921c80388420d40004080829300159c824208011ef0057f88084084490b0002e080d2087bfc02c4043e2c0340080004908000530e2855002a1f4a600036085db35000054804802a33c000e0dc40800724742d4001008198eb00093c80ae080669701066880a2080002f0d4ea480262b07d80042080021d02e174802802094c003c08022e5018c0c800e0a2730003606ee1c002e09a5f99000018803608037f7006c9c801208016b500a398802c0800191144e8080120800b9b68e27c806608025f9109510807e0303a40172d5fed003382b18400198,
  0x9252c7000034801083a504000c54dd4c001a08196ed000a58801e0806ffd001ab48196110e80003808068ef000410803608027550207d480280801f99046914816e0804e05026a48836e03001c00060a1cfdd000010804004dcd0000203b81c003a0b3688003c03f8a000360836ac006c69641401c20800b3f0048a8817408078830005d0811408bec8d00001880360800eed00507c802402ec2c000e08118130042e8800c3bd92000120801c2d0ca334802e03d6e0001a2e261c003c080023b02ce9c8018080df3300041c807c08000ef020a0c802a080b4c1009b88800e081aa110018d48036185170004e06e2e4000a01c980000e06325c001203f940005a08004630a511c810c087dd4008a02aae0009229344c02e208023bf013ac881a20810673000e4c84642e501c0028b1a32c000608002a50a5e108012080280d03ac2c8018,
  0x8bbcd8000217c854002e08000654b7c38803c08052bb01662080e0041ea0005a9bb8bc005e942db0002a019a64037e035be0001801c7d0018608001510e2f448048083a54007808091990004ec81b62004a802d602f004000e0a3c10001008005cb0070b0801a7c9c3c009608022e10061d0803607057c00060cd43800162f559c003208026ad053be8800c0802507062ef080120802fdd002f0c8024191434003c080059f00419c801603c3c0002001aa80001e0800fb5003c0480642c918402a808002ef03e024808808003ad03c95481ee08052c7007c40806008005d1004580802e08057a102825480560803bff025918801606270c0048080006709f7d4803c08019970039b480440832e4f00014c81146a6b2c021c080134f05e99c80fc60d0c400180531bc003a080028d00a5c0804e0800259005e748054080302902f52c8014,
  0x98c82401000801d7d06cb1c811c080de1900190c80d076a994000c0800ce5008f4c80620800cfb00640080820800b2d3da1e480c8095a62d000014801608000130d5e40c03808059ff004310806a0818c650003cc800e0cef200004083c347000318803208014cb00202c8076082388b000258808408001eb01698081be02e30c015608006a100bf1881060801d2100ba9c807405c4dc00be080594b00f22880ea080069da266cc80200800cc70013cc8058081256500206480bc127a8c005e4e2f10019e08000ad05ae9481680254c40042080006b06aaa08060066c600008080b9d1009550802a8a785c002a080148d005db8800608040db003d848088be019400500669ec00e4080909d00119c8198080139d01b274800a080010d15cde0805a788bec00620383a800cc080038f014ad0812006b210003405509801f4080083f021280803c0877ca7000158801208006fd07948c80120800e4b0241408004,
  0x803b0303637880020944d4500001c805a08c7979000020806c080207702be3881d808175850004c88072082dd7300098481620fd29000020314bc003c45a034006c2002e4000c042664000abc39d0004202fbd40008080006502aa848018080332f0136f4816080d7ec011408005bf03035482b40f2fcc001e8c9b60005808000a307d5508026bb18fc00043a155c00020a4c8d700000880d802d5c800340f27c0026c080a3ff000a1881ea08000df0f9c24804e70b7c800082b91a8000a0801b310403748020080099b4f1474802204d730002c0c7988003c2eac00005a22163c0004080006dc3a5fc806c0800d5500756c80120802cdb000dc8810e75dc5c00f01ee274004a040658026e08047890004a480e008020b10359a48042020a88005a1e8adc013c8acec4003c456744000e041c380012,
  0x5347b0000c0800ce3028f38806c081acdd000d20802008ac2000c605aa3c003014aed40060080042588e6ac800408013d51ab5cc80201d7bbc0046080032901842082a80800527078f50827008008530041908012080f56b00090480640803d9d0072e480060ce718001e08009250101c4800603fb70006808be3f100002080180802af1037c1080460805dc7012ce4801a084d951000130801608002515ce5cc802a1cbf9000385465c00078080121f001490804608005150602948122080ef2f000800815653b0c400b2081e3cd0001b0802431c458001808000fb01e048801e082875700033c8002085cd97000028803c038cc0001c080040900e41880a28e62b4003659d58800cc08015bb006b4081ee080127d09a8a4817208000b50800557041e8102d808039cd001f90801808285a7000ce080100806791007080803602051400262424c8000c0811e730031308090080092300cd30804c07b8580030,
  0x800827a8ec64807a100002507dba080b202c87400062c1030000e0800427080048100703d001602530800ae0804c0100036c807e03fdb000441d43f80042080f0c50008e480a20803b9b028a00816c0805897005418806208009fd7df7a480a29cdea000ba1c48dc004e0802903002b9081140800e2f114028834c080148d022d10800e080ce47005e04801c08001bb04d454803c0801bc50c0e048012058860000c080078b592d88800c2595f000c008667cd000090803208004c109a87c803614e820013679806c01a60705f800ee080033d2e8a4481dc080b2010034b48042a29310003c190118001602b4ac00121591680062c04e340046080136d005cb8802a0781a4003e3c2c78003c0801b25011090802e081ef130001bc800c0804945017f3480022a3818001c03ed00005a08161a50014dc803e15eef000ee88926c02880276e4002a,
  0x80062f002e1c80540b1b5400100800df303947482c608e9c9f0000588010127488000e080854b0138148060080004708002a104728500227b2dd80062a80154006c080405d00107c810808150e9001c7c813e03022000a01ad660002a05583c002c2255b4001837b1f4000a0453f0001249dacc00320800f7f001a6880788fcac80154058c50000808021dd000d0081307b8a6000140802615000778804c089755b000060811a080a85f001374805c0800dc96e00e480100ac6c9300000c81445f61cc00140802113023a5c8024210cc40016080571f01c6b08086080018508002cf0218750166082e1b90001f880aa39c6c4010c0800a6f003444807208000ef0425888254080025f030f20806488d628004a6ce98400822ffe8000861280fc012c36b84c00460af59000c0075030002650c95c002408000df080015b016e65001c30525c0078,
  0x168da4000e0803b7b0365f0801e080006d02b324801c08046df0198848026080059f003050800a07da54006008072e301875c806248d9580064080566b00129080140800ce50bf3688150098d38041408016cf2b096082104705400138084f487000170800c1bc9c8006a08008290ce3c480620841a000107a59800042080222b00aadc806c4440cc002a019f50003e09217a100002c801671da3800a80903780020295ee8005808005b3014cb8801403e0c000280800e5d0036308002080c6dd001b2c802e080003b072150800e1a62f4005a0801807001940814e482a6c016a08004a3227b3082fa5f6f84004c05415c00480839dc000c077124003c080944f000ad480a808001b74555ec8096b60aa80192203ed4013207fe60000208005b3026b24c01c082e84f0009cc800e0438880096080144d005a448024025ff4009c,
  0xf429800ba08067270002bc818a36e55000180804bf7000f60800c08e31f10000788072d41b94014408000c701c13481760807d8d003a9080580801aa7016f8080480803e810063f0801e080445900077480621038d000b8080036d02358080780264f000e6a4af14001857bc6c0070080011b215dcc80800817407000ff480a60800dab022f6880cc080144d00231080b6019c6c0144080465d00e0a4802e08030cb015180805c080cee700051880840b714000d2081f16300048481e002459c01ae080016f080021d010b0100ec0800c31008f48803c0e3350008e080404304e564802ad887c00042080174117d66c8078084929700003c801201c578005408004d509450080140b6098009408001eb1d6730800c574968000c25f380002407258800964d349c0014080061f00337c802ace6690003409b6301000018803608078fb000f6c811c080b46b00041c80f0080066503b674804c,
  0x3d530005c0808b07001918801206a1a4006a087a800084080139d16960880484a38380014083a8eb000340804c0800b235fbe18802408001c906c1208008062810001208003470b8aec80400800a99001a4c810417093c0042080004919ece0800a0800a751edaac802a09028800323d178c03780416cc0168080016fbd660483d83b16d400c623b8b800700801069020ad8807e0800ae50365c4800808d9a4000c08c2ac70000148034080031d419a6c803e080006508006f70251f100043cc888001e0805f27000f24800c15c71400320383b0002a04d5f40028026f9400a203814800149ef420000a0804133001d1c8090080279501b6e48002080130d0d18a880340801951160680804813ed50003801a180006606473c00be0802a6500088880260800df33fa55c80120808dcb0064d8802ec6d674008c08417650000f481486734c400b6,
  0x2708c00120a6dd8013603f804002608005570d2d4080e208007c3003eac80144d5d2c00ae0809f6d0014f880063f9d7c006408025cf00f93c8006514758005410d6d000140800acf0b5688816e080221b0064b4809014a70c055e0b10700022026f64007e0809fc1004e30800e083207500025c80340267e40030728de4007e3e4b1000b408002650084d880b608001cd00c1fc811808000b5080015d2c34cd001808008bd19ecfc8018080365300c054801408059d1000314805e08002e31c3c688006080913300147c803e2b19200034028db800240811a7900111080144339e8003608018a7216784800a21b658006c080021d4d4db0803e080e1ad00034c800a080069d21cae0801a2cec940066080247d02aee083becda64c01080807fcd0025ec802414651400d40a7ecc01ea0800511027c9080c20567c400240800eef3046fc807608000353e88188054,
  0xc48680042080188f00385c803602ae9800ba080d069007ccc8250080332f001914806219daa001960810e4900090c82ae032e88004e066974001608021b5004bf0800e08a83c100002c8028080d0990013d480380a01a401420823fc90012908006081673f000cfc802a080ae05001d10807a0804ee9001fe48006080050b0128508006076d6c003a08006070051f080420903bbf000024801a032a08001e52f9e4006a080077904e7c88080080f2ed005c98807c5080500150080007f034770836808000bf080022d02576101a2096866100000c82b2080052f00b26880c00800347004c68805a0800a63004bb4808008000d30711a480240807bfd003544801008000533ef904804a08004c1009e68803639a694001840651c00100800b291838ac800c094c8c000e0b93d8000608016971bf1348022080083f8a9708800814c2b80030085e2370000c8802808008dd07e01880149de0e0005e21798c0044,
  0x81ec3d00015c806007a0dc007e01b558004e08024fb00105c80861178c000a8043df003480800313024d60819e08020a1000a6c807c09aa9a300000c800202c588002808001eb01420880a2080b6b3001104808a135d800002086dfe100004c80ee0394e0005a2355b4004e081e761000450802c08038dd021a1880a00800d8b11d498807e08005d5002844800e08004bd018b208048025370000a13c77c009203e5a8002808003ad0623b8800e08054610053e48082080563f000fd8806e031144011208027730144188336401eec02700828c870000fc8018790ca40090080577d00039c80563b77a00018987b9000ba080098500250c805e081f1090006c08020060880001c038aa80008062098005e08d7ae500006c800e0917fd1000020803408000f1080023b0df63900023ccb9c004820debc0060a2e414002a2079b0008a080037101b1fc802a,
  0x39976800b4080001708000710f98a1008c39b008004c080003b103fb0807aa3cfc400be080010f012780801e2a5f64000c0800a1307770c804e08002ef3a58108002080108700a72c806008003d15dea1c8160087d99500002483c00800fb50015fc8224080783d00125c800c080152b00affc802a141cb800180802b55025658800a081d3650002c4801a08d98df0000208042086432b00008c80700800017080063d0f44f5002a089c0b50000a880420800fd906ef648026539a98001628de44007a0802c39051898801c045d8000620802635004d0c80180879c5b00002c80ca08007bb00d42881160801d870129ec8336080107b003ce08108080085102c71080460987a5f00000c81320827aa9000de08116080065bacd13480f0082bb9b0007848150080cc430038d48072080023303df70800a080c07d002afc801e355f80000869a37000220b4d2c001e080058f003270802408006a1004308804808018430cd098800c08001fdcced00804a4465b40064,
  0x8004274e8ae480122ec2c0005008122000240b26df5000008808e1d0ed400148738cc00160801b37035508803ea234dc00f65f23000022519b1c01820c72b801c208055ed0119a480727bf67003ba2e0aec005e08000ad080020913f6e10050080857b00068080a0080082100b34080420801ad702b0ec801a0806421000fe8805408019810f48a0801606a6bc00180800a7f66f74480500801f9701a834801c14667c002008c294b00001c801807ba3c004c08cf97f000024809e0800773004238801c080047f1ce030810801e720000e41c1f4000a0800dfd041610800c0522d8005a960dd4006c0800053080006b2ed2bd02e406403401b05237e4010208067c100e020807208030a3006814803a64e1c8005408476a50000608036080025f019f2c807e01da18005008ccbd500003880420803761016544802a7456c0003a06840c008c0801d950a9e5c80d6,
  0x81ce01000708808c51f9a0005e0811129004944801e06aa88000810fa38008427b650002409794e9000028801e1c541c001c0800b1b00ce6480920b0c5001840824c5900010880801628f8038e0ce25c019e0ada30000e0804be30037cc801e335488002a08000710800089054bb500220988e0000e01e88c006003c8a4008a0804327003130806c08000b5068b288030298e68005a080049d08006c50067e5002202c040003c6fbfb80012080352d05baf4802a05d09000e404c158002c08001cf191b10806008455cf000230805e080b4e500401480800800a93064d6c811e02ae2800380803c970295e8824408005e700810082b20800059080025930f02503f0080d2650008dc803008000bf9570cc80080bfbdc001e0f6a10002e0e2d94004403373c00060802309089860804097a6a000080831427000050802a2db32c001e0800175015700808e,
  0x80cd93000688801e0800a13002eb48034080d96f000114802421f96c00f00801085318c24814c08027b90014fc86060802e0d006b48803a0804325011fdc80120a23f00002080078b04f86480120275d8000401a8e00018c41e5000420818ce3000aa48006080004f0538e0800c8ff9b8004e04770c0008483c0400220803ee7008aa88066080062f36e34c801a088264b000028804608019990211748066081ec5f000840801e0800ef91cbfcc802a08005d514b0b080960801f910055a480c20800be9010f00802a349f04000402cd3c001a3fdf900066087ecc02e00800f0704f5cc8354080115f00218480300856d8b0002c4800e7f84c00028414ff0002008004eb002cf0808808001850268e082ac0800f0d561c488056080031d055c1c80846d822c000a080008b076800804429a0680012025304000601f0d8000a7036bc0008080576d00032c80100816d710000e48066,
  0x801a110028a0804e080028103c43c800609b8a7900000880100800bfb0031388030080836f000c4880360800dfd0bf6c48024220914000608006113ba048801a01fb4400540804f6d00287c80240800e87023bcc801803135400067fb7280048080c893000268804610241400500803865006d6c801208006fbdb7d38803606b5ac009c0ce57c002205c5500024080033501e8e8806208000c5080014b0a8b4500660800aab08f2788052080004708000670d85dd00c803b62c005a059410000c0807781006638800a0854c0500009c8092080055100974080700800295026be082be081058f000ad48014082edff00004c803cb8baf4021c0802d89000a5481960800607014be0800e0ee1e400541beef4001006a23c0050304fc401da08013f9072bf88010080007108003970422590008080b50f000958806608001993baa54801c020424001e0802273000eb8800c080079d94cb608006071a84003608006230047588008,
  0x1f471c004e020bd0000a0814aef002e5c805408002a1080040f008cf5000601b2e80054374700003001e960005408016190010388038cd03e8003008001c116d6d8804202170c007e132f680018080026500990880640df8f0010a01a1bc04080801faf0c643483581bad04001808000e50ad664800c0c81b4004a0800089080009d0e77010010080002f0d8d20804408022e50025d880649bce50000c0e6cb8001408062ff000e9080180d0ba0004013686000420803b2300573c806008060850002dc8038c9fa0400b208376c30000a880500809b9f00cb1880100800ab5083418801a08010a302777c801c67b42c003e0588e0000a4c82f400206744d4025629b9e000085ba47007fc0802cff001a28800c0546c000180810b8b0003f0800e0802d9d000674800a080bc8f000660800808002d7006c7080400801bd1094ef0801e080015108001af11d87d401a,
  0x801f9d00126080e6080a88f0040e4801808017b301c6dc80c0081d3890004dc80580813e7d0000cc806e080402b032228811805e9f8000c154d100038311d20009a02250c0120081c20b00015c804e14bd1000180d4fa000621f01d4001e0de560021a256aac034a0800b2d00312880460815f350000e480da2073080018080914f0006e880400800869031ae8801408018851bb440802ecaf7940012080028701d940800808008ef00bef0800c05d15800a008002090197e8804e09179401a60779b0002a0805dc70012a480460800151012a50801208010213d178480441b191c0046080004313e13880140a2530003688e7640024083b61b0000dc8234080b03f00ab8c83b2080122910aa90802c0d3438017208025810154bc83203b3e94000408002772f253c805008fec2100004c802e2f03700018080006b154e008006119d3c004e50bea80026,
  0x800e7d0041e0807604cc5c005c0c730400880800665039b1c80c0080031d0285b48002080049300f298805260276c008c0800e57002b04810208008210145a8827c3d715004ec080fe4b0014d880ae0807bc7013834800a080319f0042d8804808001611a878880360cf32400480800199016a94802c080034701e22480460869905000048803608006fd0041f4802008ddfa1000014800a19fb1800480348d80062128f54003c080095f00bb1c802201e378000e0800cc7002dc4800466b43c00a80805c8702475c800e0802e25001168808203a344008a08000f101b240820408005cf08008330028f9023c41dd4000ca080acaf0006248026072560004608001c1080022300a795001e0318a80062080439300425c85023a8bd000020801fa50756f480308c7044006c26ca04003408a7b2d00003c802c04f5bc000404cddc001e0806109000f30803809e9200030080012500e0c08010,
  0x803d0d02517c80600800c07009a44800e08001b10743008052080092504bf3c810807d52c001410d7c40024055244000a106968006c08017b3033570804a078bb4001ea5ef20004e082b8dd000104805e080c28f0004c8800e597c6400287c677c005a082595b000288807e0800e1d193ac48074d05854001608004eb00b418801e1a1534008a01cbd8000203bf2c00a00800ffb3b1b64800c0807cf70002dc80bc08001f30296fc80ac21e1b401260803023000630858e0802d4d0004ec8002080151704e710802419ff48000608024c500370c80362cc53000604b9590013c08000bf1c9c38806c08d4fc3000060808608057a90011248046080055d003078803c080015b013ef0800c09080c5000018802c4ec9a000220807beb016d7c8008080079f0a86748064080023301415480200827240006080119b002c188024080041b0ee970803c63782800121cb0a4005a,
  0xa2c0e40006121ce00050023000002803b010002a0801ef700c99c8024080531500375c808c767414002808011c500831c806e0802e85000590800c08046390014c8802a08085b700a23480760804d1b001158806606fffc00a2080360501003880300800373037f9881140314a0000614d0e400380816793001b948078025724022e1532c800a008003fb1290d880664c37f4025841094c020608109750001f0801021ecd0001ebda20c0038019fdc011a0e4b5000461fa2bc0038080229d0010dc800c4b7ef4007c080c10300024c801e0800a9902f2c8804a08031a900d7fc8016d6a088000e5f7554000a1602480014c502f0000a02127c005a08006fd08a858801e0cc84c003c09aee40006080018d0090d8802a08007e100a434807a2ac0e00216aeacc40574c8ac0c0006080010f0636008012,
  0x80062f049fb080900803e650036f0801e523bfc000c0859f0f00003c8012170208003e4debbc0046080050309dad080084d4e6000160800449086394801e07c3f80032080134500634c8004080c499001404804a5190e800480801f4b0026988172416bbc01da080323502d03080c60809127003cfc8098080587300046481de05ebd801aa0889ca700002482ac101e14001a080050b0102c8802228e6540008080023b4feb248012080dff30005c0804c01e138000e080a09900232c80342d396c0018080183b1f5954800e7b27b8001008013f91d1408801408038050014b0803c370c880036080184d0127f4802e028a7000ec080033d010108800c08006170f58a08012080006708000830c9cad001c0888871000024801a0850c9b00007082520800449006ddc81da42b94800a8080115f006838815601b2d402d00807aa50004548132083fd85000038804c0806cc700a4a0804e2555f4000c,
  0x582a8c001e0800067414240804a0802beb0009dc803c0805c400300804283000fbc804c08006d98c8c5c81a634a210007808e30004b419d2680042081b5e70000b4800e08000e90180e880c40800c07027ab08080080325d004c3080720bdb0c0010024924000c08000e9080044f01f465006c0802f1100755480babf158800360800d4f06e6ac80f608004450085b080300800949001fb0802ac9c8dc00120996c67000018803808082430010e8801e0340cc000c9de9640036027328000408066c5011220816408006d9109418803c7645a001141eb8d803180216080060080024108002a50503f90052100048101d04c800c0891e2f000084802416c26c005408002ef004f2c80120c118800fe080856f0001c4833c080c76700609481b608060bb0052588040080092506bbc8800e08576190002248004080158f00de0c801210293000b60800f4701dd148084080c5470006ec802408020890023b48022,
  0x1f458000608031990580bc80860e3980004608006df005c4c80060427f8005a080564b0002ac80183c186c00060cf7c800080805a3b00f8c88034615d8000244e7578003c08004551b2c40800cb6fcb800120d3c5c00aa0800a4908741081360a620c01ca04e830000c0321b80028080cdbb0004388048080102b41bed880140803775001f708012091cdeb000014810e08000a301c0708486081409900100c819c080219509621c80083bde0c00108dfbac004e08055d90258c0808c117b380028c6f078001e0802159009e4c801408028bd07cbf48010080074b00453c801a0800c5f016d20801c57b178000c0800d550ee3b08024082767f000078801481d120001c081ef6b0003a8804a0800641d79bfc80640800af3002e148264084cfe100015c800e0931b8008e081331f0032dc802c19994c0054083fc2f0000bc80420800fa30035a8809c2468f0000a,
  0x3b478001408021b3000920801e05e624003a668af001da056124014608007eb00eab080480aaf60008a080753b000e9c80520801cb503f91880661e95dc0024b465f40012a536f0008408d413d00007880080ae92dd000008800c7ffd00000cd50d2800b2080e6e90006548014080539f030d04812a1e5da802a00800347588888803208210dd00008c800c08003130082f4804609e04001e008001e70d77008132080101f0f09e4800204c6580012080038f0059e4807c2e1acc0050080042510696c80b208021f50007f8829c08ce40002469272800181aa868000a399dd4006e03e518006a08007eb06ad1c801e08017cb056028800e729644001e0805f3b00dff080540800fa7004b88800c036fd0005808001b700f60080080800a8b0181f0804008000fb4b25b0816402c678022e5b3c6c014408165f7001cb4818c13b92c000a,
  0x80025f009528802005bce8005466d9a000060802e330009748018be5c74001814d62c002a0e966000b40802e07008548828e086ac0f00002c82340800d3d01e05c805e080045505c9588060080065501efa8815e10c49c00ea2d6cf800ee07a1fc006e01eaf0000c01ed1800420c09d9b0000048046082d2510001388024080044328614080c808005bf1dcbf08006084318f00017c80340802a1d00a3a4802a01a2c8003001b3d8002001ceb8002e0803cdf03915c80842df354003c08166e10000cc80f08ad68c019208006df00202880bc091aea500001080fa081a5510003b480bc0a1772d00001480f403d9740218080321500ca6c805208007b50184f8805c08044bd0037708012070f24000c03fb44005e0801ca510fa28801408049e5019970804608055f30084548074080703900b5fc8004395c64001e082f1f500022882b24f2bac01a0080089b001a6c8166,
  0x32f1e4005c0800c7796d8048072394b68003c080cac90059f0801c38a2b80024c5fd300002b3306c00280802881002cc480080800ab5034aec814e2c62b000a853dae001f40553e801d40816ec500017083420800d4f0056848048080f8d7001064808808106d900012c800e28d0f00040d1ded0009601d154004a08002bd5fc39080663ee4e4001802932c00a02dcbc40048a32bf400022d3040002e080ec29003324802408508c007208092f3000d3880020800acf19990c800a08006a1005be0801808006ad002c70804a0800eb7145eac817e0805c3900d7a0804408007c32278e8805208009850160bc80ea08053e90025e082101d6f4000960815cb50009e4818c9eb5540014042f640060082289500056c804c080e01700038484aa01c338000801c9d8001220317c000c080065b00594480348829cc003004fddc0006,
  0x3f4ff400703dc89c011408000832132ac800e08005ab5dae888040080004308000d308cb39001a0f847c00240817e37001f04800408000a3080012506630d000617cf2800900837d630001c88006080107b00fb7c80a8091452d00002480360800025352fe080500801003027a00800630007c0040b275ec02d0073bfc018608017f308ca48824008008710024d8812808000c507ffe88018b32fa8000c080061f017110801c1c5d08001a25fa14003a6e08b000120800139373b9c80080a69f400060800eb11cb4d0803c082f35d0000588040170da800b44999b00060084210900045080380800f59003700808206b5bc00fe470200000a05027400aa08000df027868803602fd7400544605c401c208000ad620000839a08b8c3f0000248024247e6c005a08090af001ef0808c0802ae3000f2881420824acf000084802a9b8da0009c0778f8000e081005d00016c8004,
  0xd5ad002a408005d5004068801408004bd01b22081da080010f03f4b481bcc429f4003c,
]

theorem S0 : RSFrame.seg 52065465000000 52065465997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410045044510411050111504515514514141451515455414410504104115010515114410404154410504014451504550154411415014510104111441054414554515414014515515515055514454155510554514555114510414044500515400554554455514511114114555414414514514505145411414554415555514415554454504515555514415514415555554515555414554504555544515555554555154414554554511555515554554515555515554555555555555455514555555555555555555555555555555555555515555555555555515555555515555515555554555555555551555555555515551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065464991808 0x0 D0 7601 = true := by decide +kernel

theorem F : RSFrame.finOK 52065465000000 52065466000000 52065465997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410045044510411050111504515514514141451515455414410504104115010515114410404154410504014451504550154411415014510104111441054414554515414014515515515055514454155510554514555114510414044500515400554554455514511114114555414414514514505145411414554415555514415554454504515555514415514415555554515555414554504555544515555554555154414554554511555515554554515555515554555555555555455514555555555555555555555555555555555555515555555555555515555555515555515555554555555555551555555555515551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065465 * 1000000 ≤ n → n < 52065466 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065465000000 52065464991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065465 <= b) (hhi : b < 52065466) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065465 52065466 RSData.cov b hb hlo hhi
