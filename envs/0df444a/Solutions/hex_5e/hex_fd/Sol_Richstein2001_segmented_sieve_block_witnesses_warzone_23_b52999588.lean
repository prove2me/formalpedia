-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999588
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:24:16.519356+00:00
-- url     : https://prove2.me/submissions/853a7928-6cc1-4848-af4b-9dc9d422b8c6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999588. Every even n in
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
  0x82a791000474800c019f440006080010f045570801a0921f7300001c80720723b8003c084a60007c08584090001c8808c0807baf002b9080300800e7d028190802208092570001ec807408058d302a22480524072e0005c040fe8005a23d71c006c107b9403360800d3d18793080cc0800c2f00c9f8833618183400460800095152ca080b40806d25000528803608094e100d524807e08002871d2ef0804e08029690212c4805a03ab0000060809bdd00033c805608001df022e9880c608000e305c804806a08aaf750000a8802c081088b001250803602607400100800bcb2861c480320801ff303ede08004084078001a0822a050003bc8028080562f005b5c80061b11b8001805fdd80054047d30001208720af0000b4800cb4d97400140806c55005edc80343c07d40018080754d000e7c802408010730029c48036080fd0f000d80801a7ab9fc002e043530006212ad6c161a,
  0x89d0180068081a9f900044880840803fad020b708030080029502dc1080100820bbd000cf080120804c3300072c808c080397900e1ec800c0803379034e74803c0802e3f000f7481de0812b3f0009a8802015d868001e060ba4002e8b71300374534ba804ea080095f0f5a6c801a08000e90153808022084f27f00032480140825abf0001948010301e24000e229348000c08855c1000040801e2b2d1c00302bdf2400520800065176e808006080101f0140648090254ebc006008016f70013ec800e3faa18006427b2b0004208010af006d748014042c5c00782502c400be08000d301c63880360226d400180802cdb0017dc8390080013d2f01fc84da1c030800d408004250ede8080224577f4008c08016b502096c801e04bcc800060887bbf00007c8012ce5318002a08005996d205c800a08018c701b9f080320801471010294802e4294b0000808013f90141808016,
  0xbfb6ec005cba0ff4000a4f52400018071910001e08000bf0800125015a15009208021af01adb080f408978e3000018801e080046901080c800808505f90001ac801c0ce4b400300461c40054081d49100015c808049deb401020898e8010014ec9803d4080e1c1000610809a080067f004b548020033644003c1596a4000a0800be9201cf080140800c5b0b80d8819c08034450129908014080ea7d003128802a06fbfc00060baa18000a9747e400120803c65020d3080240800aab002b38803216d18c00e2080056506b580802008009ad07c0c0827c3b85680004082e1bd000240801208001070f41dc803c08006fd0032dc805060877c0058082baf3000054804220a8d0003c36bce8017a080295d009fcc82f42c340c00ba08056890013f8800e0808f8300050c8040080058109a1c480660802e7900f660801246acac000808015d706e80c8004076d34001e,
  0x1646dc00420833acf0008288026860504000a08005fb01c84880740800dab6a88c08406096778f00000c80248ef98c005416ffd4002408017230052d48008080d4270002a4802401d55400069593a8002401e370001ecc482c00180801a3504c8dc8024081565b0001cc800a07e3d8000c050790005a23b944000c01fd1c001e0804a5d00076880904eaa28001803b298003c8ad1a000303215400032080e37500058c80a008002ef0096b48224080186702f8f482ac08a1b370000a484086308740028098e44000808072fd00023c800a2604d8006008075f5001cc8801a0a9b1c001e0849abf0000e8802e08001190800313022165000c080008326067c8006080028104f75880240b3d0000ba102264006803c4f40004a70304005a08287150006008006080108702d8dc80240420cc00440800f290084ec81861bec080046,
  0x8150b90002c8801e0b7b7a3000004802801b5f40008080036d00443c807e1c0220002e7b2dcc001a080017f4f05b080fa08001e70800443007fbd04860802b2700129080360800137011964800862276c001e0ee3b800284fe6d8002c08049550004d0801c0807ce500e7a880564ec6dc002a08089450022d880700fe478007408006071d1a9080060804f7b00a61c813c080143b00102c803c0cfef4001407af6c00c604e94000b40820ec90015e880640800355380df081b235e624029e0801b5901cfb082f010e7f000280800a9302c640803008001df08003c70115e10038803e1000785b6880004c0818f95000ee8806208026ef007edc801048f6240014ceb61c001008003b911d2f4801a0802e2d02db18803a0949cc3000024802c03c6c4000c0819b7d000194807808097c30060648060c92ad4009419b804002a7e6288000c08028db000de08146080860f0004b48424,
  0x85def500003c80084ad05c00042477940002b20618007ea8de8c000a08003b30a1ce880c6393c2400fe04c780040e0800b99001694826408000bf1e613c800c08009c700393480720949dc700002080101663800030080006d16bd20805a08201230001bc8050080077917c17480700e35d400300b289c000c343af4003208b5d00046080064707974c8018083a2f10002c480660e71080030092a7fb000018802408527ed00006080320800167dbb2ac8072bf2d080034793830000808017e9131ae0800a05e7c400360801ead0008a0802608008a527f77c805e0802beb001878842c08002a103384081860806b9501d15481320e75d002fa081d8b50003fc800e3850c00036bff56c002a080016f08002e700af0100300257e0000c082ab3b0002a8800a081824d0001a480147189b4002a102e48000c0928a0004208019db00143c80580800aab008d0c801a,
  0x43cc8006c0800bf5019fb08008080085f11fbc0809413cf98011a19001400620800269080055700b8a1058c078a98003875765800a80804b3b0007788012027844003a195b7000020884ec300008c801c080049311c0dc80e0539bb4010208003558d635080120801567006a3c801e02dd3000460807f3d00483c8084080011b08001bb090a75005c06839c006402e29c00300800067037c44800c08009890441548002080232700c8c080401785c000180818a87000210802001b0b0004c082514b00025880126928bc000e08b888005ad4a5a4001608220c100091880240804b6d025ad081100776b006ca0803235000e4c80ae08018f50084c08018176250000e0800e710011d480100ceba40054119f94014a08362f5000048803208002410186c4802a9a44a0004208000e90fda5c801e0800647309b20801208011c300126480a099e7cc007e0800773005ac08006,
  0x16ca2c0012082425d0000e880e8080014b2c0aa8806e10c90c001c0802dc50a7cac8026080067900bb5880dc06f810012e0805aa100a4148142080008b075510804208001f700fbf4814a6c51d80260087b0970000588196080082307e8ac804a082e9970003f88004ab80700098084140002808005a7002d30801466ed98002ec887dc005c080069dd12fdc800c8a3c04014808000df14c25c8062080b62900ad48805e080954b003b64818c18afec002c0804d810047d4802ebd90c000020801afb0067548010100001f537b1c800e08053ef00070080480805761008b30801e08a82750000ac82e208038e101cbd082ec50b24802304a81980082610cec002008006a12245f48042188570001e0807885019ebc802e02b2180024080038b269c10806608003fd1e5124803c083ca1f000354800c57e4cc0008080280d00e1ac808409248f100002c801e09ffa0001c70a08800c0,
  0x8045e300c8d08014348628002e0697bc001808008e11358ac800e0bcf600006080024b024adc804cc93f2400440f484c051608005bf13a8a882700800b3f002bd8801e080055100c11c805812990c0024104f7c00060801625250ed880785d3af8005a0800cbb03b37c808608054e9002548811e2d2c04003611ac3000540800e870671288030080020b0173b880320803bff009cf4801208001b708002a506ea41001608286f10006cc800c02d41400080800bb900aa3c80160800f0762db408030080346d046e6080080605f000ae01b86c02c2080bd6b000b1080203105b00004085b8c5000108805413158000fe42691c03fa080af9f0008708008a01f80003c51dce8000408181f10009008026ca010c001e080097700f5c8800408004551685108012027bc400780801369004a0481980818bad00029480140801d710b3f24800409a1f400e0063ba40060,
  0x801ee3000a9880060800ec3000f2480060812e7700036080060660e4005a080c3d3001fe0821ec6d6dc005a275cb002d608001f305b46c806606ffb8001c083c4000544041a80006065394005a0cfe58000602cfac0006080c25d00a1408090120060000e0802cad0057ac8004084bb5f000084800602b23000180800175041c40805a081102d0035c48062d017b8000a080055103cce4800c6ec574000608f2e85000030801423b3180024168860013c0800bcf0aac588158859d68002e87201c001e080016f00c8a08048086368b00015080120266c400a21eb448006008000650772c8814a3294e4021e0800b9301c3b880722fdc0400820d833000a89dc020003c080122b00691880da02191c00d00859ca1000264800e02057800a2080e70d000434800608001070184e8801e04e03400342c45c4002a,
  0x8030ef0009f0801408062ad0021f8805e067bb4002a0d5198001a080052901250c8004027f840090084d2e50000e4831a10e24800301e75f801200806c77000ce882d60386140324043b4c000a0f7140000e08b114b00001c8010080063d059a6c802a080002906d290802008004fd0893b0801c0a3cc80018066108000e0810ab900193480160800c7747f7c0805c0811ef3002f18805a0b7574002408f62c002241a5b8004e14ed1c000c082aea7000204800cb247e4001e22494000720a193a300000c811a09a12800620fc8d403541ee2040028053b7400a8221e8c00200321f4002a0802ff50027b88058056fb800080801c73001c2881420803ad5020544804e080006d080012503820900667d049c0066080026b0a37708038093a95d000020802e10349400ce08137e70000c8828e0800e351a3774808a09510800a0,
  0x672c400643458c4001a0802d4900a760803608049df000bec807008190fd0002f4800605f7a8000c0800a81445410800606a53c003c320274002082b52c002a223b08001614f22c004e7849b0004238f10c003608005cf1435e08012080015b00a53c800235882800fa08000c708005cb03a08d0116682c48003c0800abd033fe0800a274c8c00aa0805c2f015bf8803a08059ed002bbc80060805afd0021d8807208008230722ac80420801ca30ad8b08146030fac00ac1c2414049e053d30016e080038f00ea2480c6a75de8001a1a6d5c008aa00180001608009070056ac8014080e37d00014c800608009fd00d8e080162f59bc002001d2b4001e08045a30019a8800a0804ed100de0c800e0882bbf00012880240801e4d04c300803c0805cd10004e8802e0800c2f16c1dc800ecb5a900018bc1ca000d811fab0002808020330066608018,
  0x1b6e2c00240802a830402ec800a081bfd100009080482000005080002b3dfb01000c080006b0380288008155e78001e1dcc840004081fa6900053480120801b05000bd0801a05f854001e632600001e0802d0700160c800c08001c1110b848036080020b0db940801e080032b00919481000801e890af01480620803e6501e7c080a20800049080008b43ea7d002a0bc788001218b35c037c08000a3088d0481ac08000ad05722480e808003d70936e4807e0802ccf00145880687a193802fe03e4b4004203cc780036080032b01479c800e63a5d000060c524110000048042037300003a08000590b02ec801a99aa180006080017561c56480940942fc005a03d5f0000808029110312e080c60752cc000a0932400002abd6b400120800593005018802e0815f9b000414804e10000179457e080b6080332f000524825806e59c020e080074b0036d8826008049d300143882ca01d284003c,
  0x8011150053a8807e080ad8100076c804e0800295011560816c061e7800a808000e301a74880b60810aff0038fc82320d483800120807d090012e48188086b78b00010c802e089f58001801b79800268ee454002e0800d2b091a40806e04378400e20800e210026a0807e08001af0d9b848012083a0a9000180807e0305c4000e100b68001008020b9002208801a3bdb5c011a080e79100016083f00dca0000c60878a3d0000c4802808002390a814480b44d3ea4016e771a2000bc08b979d00005880060809215008104803c080051702df1c8004045cb4001408011831a2564804808019330300f4803c080176301a6b4801009630c000e08051f7000b308006080152901d6b480160a02d8000676ef24004819b1bc001e080ca00054880a88004208008410487748156080024b080067f00d57903c608007cd34e42c85ac03323400022a72a000100800125056880804a,
  0x80bd9b00024080a20dfbe40014167b84001208008f9005630803c08006b9925d98801e01d1f4003408000890491dc8060080004786be2480022421d0004e0811cf500026c80f4077dcc005004fd3c00ee080f58d00075080800802f4d00299082101e6c100016080040701acac80362726280078733fc803260800347082b04804008150a30027fc800e05f9c000241dc0f8006a08004ff08d66c802608020e702ed08800a08b68d90000248032080003bd64da08004080010702d3a8805608004cf01045c80220251580312080172300488480063190c800123e4924005c08001c18090b4800ad9987800381d61b8000c080007f041540810c1cccf8000e02c8240042260188002a082e46b0006ec804c3ee6d4032694e110003c8167b8001008003710055c880483bfb680056090b74002a0804b0d00d13880ca386d54012e,
  0x5b3f0003408000b308000d30c44590032080120d00238480cc0800bcf935a4c809a0814f810004f88084280e30000e021a7c001e163318003408033b902f490802008053ab0038b0801c5bb6480098247da8002a16c75c00b405482c020e08006470dd8b080b62b3b7c000a08112b10001b0807a0815cc02ac08023ef00465480340203dc008c080348b0081748064cbe74c003608021e506fd50805608148c30001cc802a056890003c060ea800940830a270000f0802608001a313b4e4800408005f30938f480d40801f7b0b549c8198080027700890c804697f5d800140843d810001308028126180001e0809ff5001e0c80080f7f940028a12aac00120d35c0000e080125f3c532c80d01276a400180802795000b4c801e80c3b8004e0800907034584838a087bcdf0000488266088834300001c80c403cf840096080001d287d18803208027770a1e248022,
  0x802e3304e610800a080013328ad84800c08001af08008530085bd00480845ac0056064d48004806afd8008202a4d4000c04413c008c08022ed000a248060080085f028bf480160800d13330348806c374880004a05923c0058080029301c1dc802608047890151d0805e08007cd064ee4802408016e10332ac806c09b949700000c801808008db001efc804e99d8d8000c592050009c0800eb104fb188066080013737c38c80482a1a7c0006468a50008408027a70b0ce880d208024f5008124802a0803b530005d0803e0800b990167e480300800a75004364807e13b5a8000c08004d54cd1a08136052314008a08123470002a08132084441f00015c81aa1c94b8003e080335f0012a4804202639800ea080222b01bb74803408272e300069c801e080044f036b70800e08000c503eadc804209886bd00001081c00801999000990831408000430b9bb88054062e00004c08025130048a880300700c8002c,
  0x800c61108b2c802408003738b8a0c80660800d2b1470d08018d7b3400006826acc001808063770024dc8004081725b00009c80060802cb7002250877611db5c00f68b8418000408067790003f0801e81af4400260860a790002188094080023311f3a0804e08d3501000054800e0802a250018b88064045c60001e2b1e8c00020800a212d52608036081a6bf000ee48042080189b0012d0803a0809ea1008a9c809805bb7c00600801a871b2f748004080064d009e94801e0b1588000e0c7a3d10000048046038160006005d4e000424eac1400e462b5fc002a070f80004408024d7055538802a080279b00238c8022805ce000680800107035690802e080136923a3e4801a080020989ad00800a081dfc30000b480180a0488100000c804a450c0802b82592c801d40805b97002b10816e52192c01ce214b98001c6902a001be08462190001b480a60863c2f0002588014,
  0x801d3505b88480060801d75096a088042084c21300039c806e080078b00299884680684f8005a08000ef48568c80e41dfd1c005208402530000a8801e1f655400120800db70d72f8803201bdb4001c08000fbce10fc80181d8bcc00081be554005203361800626a64a4001c094af400a20adc28020608253d50004fc817e0805e2d0113a08002c7848400420a67de1000008800408001c1149cd086000814665002cd0803204931c0022ac47a800140862d5b000080804c4ceb88001e080079d4f92cc802cc55ad4000608006fd256f58800401adc000240805efd0007988096063324001408042c5000bfc805a0f97f0002e08000c1044eec80320814e8700013080b8a69d4000241839d800141285f0001c08007b557cc7880a801d9e80030080544100292880ec0377900018080019106f320807208041f300197c803008009e314738c800c,
  0x8006d3028ac0801c01f7b80006ad637c0020190ab400d6089840500009080126feacc003808087f7001274807808018f500608c80240e91140024268e14000c5c5924003a0999300008080045d1e9f2080a00800e0901aca080426fb19c004e080006b08000c1052201013e5218a401380e346c02e203db30004e25352400a4cb5c040094080156b0d32fc80260d472800060803be300241480780800577083924805a05d7e8008a0803029003e0c80303eca7403480338ec003a0800175080026b013b91000e0802e07037364802e03778800180806e95000858802a09ebd40044062c440016080020b2cf8208044061898000c080042d036e80805408004931881f880347eba3000503af570012a04529401045b8bec028e7b1e28003a080008308003b305e43500185240dc004a08005cf890ae08010080f2b9000300804e,
  0xf944c00ca0800f470609f0802c080af5d00053880060eb514009608006f78a8ea080040801c19123f488024450c90004807a340001a080f0c500020c8040b318f400566962e000720823789000404829e08002656ac8c08006080037301b23480a408054eb0014d4803a08029ed040c68801408010791de930805ad54d8c001608001b158e39080c0138ff0003c01c0f80038080006104de1880300b73ef7000008832e0800aa90024e4805c616f1c0024be55b4000401e0240018080013d080029301392d014c1a8f9c000a08004d50598f88048080082157b1a88012151b840054aff14c001408022870006948072090680004808035770338b0801808009e30059c08094080990d00a1888062099bec000a3b9340009008002a5122b20836c106698000c67ffb000080bcb6000a2169ad40358080016f015f6c81fa044168001202c774002a,
  0x8004814651a4808a08004430063c0800e4db76c001c080a72300120c802a0829cab0001f8805a0800ce3008fdc801201cd40003008001cf051ba08132082bc51000a2c801e1242c000120669b4002408021c7008e14809808f23b7000064805805cfdc006e0f2018003c0b01e0002a08000bf25f01c800c080067902078c8034088616500006c80388ab25400525a46f800c008000b5172ba880c20b5d54028001c08c0146080741b0007d880461b372c01640bdfc4015602610800f0080018d0ccb388094080017f04cfe0804e08009fd00228c80241ed11c002608001cf015e90805a21ad9c004631d550006e0910d2b00001c8028082357b0005f480c60eb398008c341b60006c188c480022029e44002a0338d0001ac5fe0400340801fb50036fc80200837f3d000364802e080013300f16880aa0801b47005bf48256a54d28037a,
  0x114bfc00120807835000d288058080a3e500ade8802c08013df006280803c026348003c080022300b35080ba0800dc9002b3480540800685378ecc819609ce28000e08020c3009824800601cca000580804e5f0037b0802408001eb078e288104529060015408d18cd000018810a080044f00346c80720802543000f80803a5788440038080d7b3000f5c803c87a6840064095edcd00000c816408ccec010c08004bd02073c83d20815fa100025880544ce3f0003603f474001e0f4098002c01c970003c035f38001602b52400080ba01400241d0ee4002a080025f0d1ce0803008002e300b480802e083111b00018c806e08069bb000268800acdd7840012080fe690045908044080134f12090881740805dad021e2080de528584028601eca8011c54e9e000d2080e1fd00239c82e83dec8c0010080eabb0000fc801a084be930003e8805a0987c40028,
  0x91ac8000a080079f919efc801408bfb61000014801e368cb0009a0806571004014808008404d7000184843002283c04400800655005434807e729d000010080268f0133e0801e32de4c00560354f800700808491003378803c01b960003c08157c30001388006080155f00393c800e0800503041e00800c246848005408000a70c1b40808e47dbdc000c0801e2f181fa48048080143b1ecd5c802c7ab22c004008031d50121a4804474200c0016088171b000030802608001b7080033d00ba7d001208023950b91808022080095f01080c80260b257000ac08050450012a8801e08016191a532c83d210948803a208006470263048144083003100084c8018184d94007a66c7b80012036b54000690f058006c024c400024544a3800340766b000123a0e2400d808023a7002de4800e05476000180800e71003c108030080049d1e3430805a4238e40018,
  0x8002e3007310802a0807669001084801808760a300004c803c080f70900016c801e0800de7071de880540346d00034084f0730001088060100004f33f79881ec95fdf0050a3fa5b400420800a6f0092e8801e02da440038080f96100163c809a08486cb0001988020080042704a768802a0272e400600e4d1c00281d5d34003224eb70002a081956b000b2c80460269d0008626d79c0004021054006e01e4a00016019e9c001208000c7085f50803e3389d4000c08357430000ac8034080038f0197dc801478aa84003c0887d2b00007c80942b9af4063c095688100000c829a0693600014084428b0005188040080006d0c98b8807808017e920f5c880ae080018502eee480121403e8000e08101ed00127480120f8df800340786600008038c50002e070524001a08006497b0640802e080202d002b5c800208007b500236080602846e0000c,
  0x1ad714000647203800a2788f340050080351d04057480288a0084004408104cb001a6c805e75894001ec30fc4802401ec378019e0728ac01bc0be2fc001a048100004c4b0f780020084952b00003880600298e800220957fdf00000c801a0804fd9001f30800c1d40e8000c1cef40008a08008a53e91bc803c20000074586d4c08ac2d1600040080f7910008a0809224800c020408259bb000074801208d11000e205682c000208001b703b5888034080358f0046e08062080003d417ea480580fc20400240802501008154801e094848006208005d51045fc85da675570001808238000561ca7dc00160800bcb009ca8802003cae80006080e749000eec80160449100006083f0cd0003b481c47cf5ec019008000fb08003d7012265000c0235a4002005b79c00361ce8f80028080033b05b278802c,
  0x80004922b5f0801c08009f700b6b8807808002c530c6788038091aa4f000038803a0e96f403c21573a002340804a5d000368800c080064d009920800402f3e8001a0861d6300017c800c0a72fc008e080421f003030800e03b3b4000a084ebd1000300802408004cd01e5e88018080002f0f11e88048080069d03d9c880500824abb00011880700a8498017c041080000a0354fc001ad9f4d800100804801039438805a056334001a358f90001632718c002012190400a00800a9701ec9c804a08003710076f08034d0e648003e025844058008005d511a95480bc0800d21001bf4802208106d90015f08008051040001c084817b00004880540a4fa000aa2a21940030080002b0f73dc8078081b10f00008c802a080914f00c7b8802a0803f370014e480fa2159a000e608001f313f28c80780807a7d008cbc802208a4f3b000060805a0809c970012548002080082335ce888052,
  0x7e6e78005a080135d17835480303806fc001e7b8728000c16a4a0005a080540d00a534805ab3e3580010081a609000258804415c19000180804efb000ca0804c080099b0124c880240826a8f0004808060451140005a090f36100003c800e2e6db0006c06be580042c6977c001e1505c801241457d00036080077902d23480f808000ada0a8c480420ba6b000040806be1000c48801e0697ec000208001150af5e881cc06d8f004220216dc00a208110830013e8801c080181d02e050804401db78007078871800d246e23400847214dc013a0816f390003c8801037bdf800f0069c78001a0368bc00be020b98000c7b02400008080175d01e230803a0801ca5000ad480202cee44002a2dada800420807a1b001714800c080290504969c806408001e7080021d0204cd00980807f8700090481c8080b59900187c802a,
  0x8009350cc1d48006225e10003806a7200004080030106979880420800a6700c42c80080801085001f9c80ac05b2fc004408016eb19bcf48124080052700a26c802c01aee4002e08008ad00a1b8820a080029535f18480ba0800757016ce0824e01fc54021c12b9ec009008016af0a8fdc80300800737003e6c802820072400140801f9900aa3c80340807cd5000c84806c08477b90003848050080107300d444819e2fd9080024080035f08009a90043d1000c080028700de68801270fd140066085cced0001e880840aeb20002808000e50800617021ab10018080044f007320803608068c50023f480140800a993cba8c8064021894007808002330e5d34802a10aac0004e08216b9001404808a080018d07959081980801147030ba082b231d3c4000c0ac4f403ea081aeab000ed0802621affc0030080509302872480480800dc7002b34805a28a6e0000c026f680094091aa00020299860000c,
  0x80f0350021048012080169f000e68800608009f5001d54808223c8380054c40ec002a0080aeb9000180836c061d280020080157d007c48804e02fc74004e0801fe70105508016242d54002c4c81c4001e0800acf009350803008001eb009130807808001e708003a101ade1004e83cdf4002a0801f49000e90801e0800b570be43c81420800a6302cdf08116115cf4001608000c5080017b014299001a081f0b500017c801c0820c450001d4800c08003970ff7bc80082b0f1c00782a69ec002208133c30020708078080ac5b0028e0804208014e301eb34806e45e5000016080010d080015d18eebd00621628500070080007f080013704245100620de584034e075e5001d227a77c005008002090181dc80701cf98c02e4088959100004480880816cdf0000cc800c18d9a4003e081443b00074080300281e0001241407c002e02a660003223b51c008a089bafb000088808ec9e04c0018,
  0x3b4408000e080ca69003f2c8010080424301f464802a080092f012d38802a07ffd40026028a08001c0800ffb00d2f080020cbb5f10000048010080a4ed0006e4808408007092cdb34800c9c789c004808a6cf900002480180800287005c4c80020802d1d0048f8804e4b712c00160801e2f000b4080180800199761250804408079c9001df88058080006102d168805a7843bc001217a000000c080095900f7f880128e19f4002a0809025001ef080122355fc004a02ced802a60800167011594817468440c00160cbf28005468f2500006080582b0090e4807e08003710315d8802a235e6c021808013ff2bc4b4802a0812eb3001c70801c0806f9b000b28804808059b30008e8805008008ef002fa8801c05b8f003420800b930170048012080406d041a78801e6af6bc003208072fd00d4f8800a1d766c001862ac84004a080c46f000a90801803e96000520805d79000f248050,
  0x8075fb003a5080560804bdd0031cc804c08026830006fc8054085406b0002348032055e800016ae82ec0014080107b0204a4800c08090c10001b480ac0af2b40006080017b018c90803c7ef79801b602078404882b0dfc00160800a81004fb0806e0801381002bac8046160a58004e084b8d10002dc80d80804a8100413480120808131000f188012080016f0800251010af5006e130088002802ce9800121cf794000c033c0c000e0807e0501891080100449d000bc082739700023880e2085fec006208049b5000950801208002f900959c8064641bbc002608029e3001d18800c08001f3750da080040a2d980032080b105000acc801208004430789d08012080d27900049c803011ce4c004005e6d4004417429c00a80baef47000004801609f76800e60800a490040c48300080050b1b133485a608015cd000c1080108e19d0008402da0800060803c1f01995c80a2,
  0x8001af0a25ac8012080b11d0003c08062019f240016080003d71bdd0800c080253d0297a88008a4ee5800345a72c000200804e85003880802202fab400ae21b8e0001e0800cbb014f1c802a08007e1007ef081be080b755000a3c82da09a1a0005c0801b31010e9881180aafe80030637f680030081003f0002288002080059500ce2c803c09156e5000014807c0802d650359ac801e0800167020f88805aaf58dc0014080ff9d0003c4805807c2fc001a15bfc8001602637c0008087513700003480066a5bc0005419a1c800a60801fe700072c80900800bf50012b483b62e384000a2181ab4053e080008b08002931ab681001a0dba040004086f53f0000248032080077917a9a0801c711d08000e08009890dd264800a075f480042054d44001208002f50a9950802c080048b0580b8802873f128003ccea6f00030080078d8a5f70800e0834d510002a480b2,
  0x6e80002f4027a18002a0815c310005b4805a08008bd461bd080160418bc007a080011b0800305038a11007c2565a8000c0800dc70243608048197b500006080018519d904805008060e900182c8010d86bf4001e28bf78001e1f4c64008a08011ab015af8808408008cb0549f0800e08032770012bc82080804e67003e3480060800b7b001908806208000e3c42f04804c080157f006f9c806608002bd015bd0803e080152900136482a6705788002a0801e49003ba480465ec3080012080521b000ce480120e5f20001808136f1000990803208008691b56b4800a0e28a800bc08007ed011080813801a4d003ea046694001e0800061043700807c08006f700838880200800f473898e8800a0800427006144804e08214010004c88024019e90000e0802441036b848010080a8c700024c80900aba52700000c8006220068002404fce0001e0800269062e44800ed271c8004008000df5408888072,
  0xb6b7fc0006080955d0095088046880ee4000c08003fb0100a48012080009508001250bb2c1002087d700002203a8e4006208095750004b88028080326b011ec8802a09305400121afb500008085a8bf0000a0807608105670014348002155f900004080011b0169f880300546a8004202417400720460e0002a0b45340036080008903486080060804c670005ac8078080059f00528c802c0800a9f0b422480fa08017b301aef8838403c510024043a790002c0cada80016644394008408002f5045474801426925400120801693001b08803c08000fb015680805e0801a23001614802410f734004a208108006408016a92273a0810813f05001b29db65c004c08052130008f4803208a710001e08028ed000c8c8010082cf87000414806e080017f01568880460801979086d9c8032870d8800ba081ab9d00008c8090085279900007c80c60285b800b4,
  0x21474000c08002a108002ab008ebd0066087d3870000c080420efebc005605cfb0007e08000f1043f1c8058083786700018c809807754c001e0459e8004e0b5db4004201f4f80112100028300cb04805c2383f400640470f40002080521502ce30803a0807b8b0070bc801808000f106159c80360800da32fc7608002082becd00008c80de080075501d4a080fa0807e43000774821e3949d0011808058b5000c0081da08062e90035dc828401a2dc004208000e508001f3016dc1001809cc94f000010803c0804c79004d3880340800e5d564450809205e8bc0046100000508000a38b3801003c098f58002a080199300123c80080800d3d0a20bc8012081b0a1000100809608001b72da07c800c18f77c0004080312704569c8026080b8930027c8807008004fd0047e88086d85c14024a0800407003e8880380264f8001635b11c004e080013d1f617080da080046900334c816803643c03f608024af09dc408096,
  0x80092b003568800c3fe030006c854a98000603f0040148b41d04005a08aa3b7000018801408dba4b0000408016becbe400f00800f59088fec80361d3e0800fe0664c4000a11ca18007408043e10014b080040806ffd0019388026080156b15205c81080800bfb04d5dc83e40800e5d00986c82a0026e24000a025a10000c08004430101e8801259c0940038529d5400280d7c64003802dde4006409273c7000024806853d1cc000a08001071052b880200279e8008e02b95c00ba4472e800020802e39003b248018738a64000a05e320001208cbec007e0910800050092660d0000208096080305b02406480a608020c3009c788024080033b4c1ee0803c1e9df800360800d0100510c801802931c005a080007108005290472390104080121f005d10816c2630e800244e50d000b638c78c000a0cbd9000c6,
  0x52d4840014a9d8fc006005ff8402560800251048d68806c0e9e80000c0800355006e8880780934cbd0000188032059b2400c40804b5900035483922975c8006c0880e6f000050809a081dbbd00009c80083320240258085715500009480a20f4048002204f50c000c01cc8c00120800871cf283880140250f000244145a800460376ec00740802e0300ce54803008015250027f480780803eef00de4c801e0648580004670620007e08004632f5434800608007cf0f03d8801e08001f301d2d4806008008f500e5ec801e27132007bc100001f77c838804809b268005a235824002440128c002c0602cc001201a4a000543e4d280028080089f003fd8802601fb7c002e0800b8d093c0080f008009eb1b6d20801a080025704c3b480ba080179b02a23880161aeb9c00200803e6300169c801e089af1b0000d08036050404001e,
  0x8001910cd10080465a950402ee08010bb003cd88258030c1801e608004fd397044800c073bcc0138246dec0114080020901a9f48020302a8c0012080b7350006f88018cd7bb8001e304edc00520e6bc8002c57b4e000060800d79002344802e25b22800c60800b2d060aec80200800a930ecdc480ae08086cf0004f081006614d00032133ef40018080b0530007dc803602ed50002a08000c72e0b44847ebddbc000a28edfc4003e407000005e47ab04000208005d5043e40805e080051b231b0480180a8f3c002a08000bf0b2200802c080403f0257a88010080048106e89880aa08003470800599006825002a08005a7081fa0825e029d64006a08008275b881081be2fb7b40070080230301e23480080800a13065a2c8016ade21800aa03e6bc001e0a52b3f0000088030028b680046c9183c0018081773b001aac80860802531000e00800a,
  0x1373f4000cc1d5bc000e4b0940006a08006a1c54a1481500824e090007bc802a0a8b580008b8c7980022085b6c0012083e2490001808008081295b001130806c0800f0701e2c8802a08192110013248022080003d08d600801406299800042a1f50000e1340bc00be339a980024214290004808197e10010e0803683f244001808bc585000054803608002cf0058f880f6080166d003b7c83c65cf160020408008510421f8802a3b71d40002088a5ef000080801808023f9008cb080240800713003bf880127e0fdc00100810ca9000144805c095e34005ac99ed800180835b9f00008881080829b6300024880d80818a2b000218801036dc380002d5010c006a0806ebf002370802c063158003c08054190027e080705b92c0003205e544001c0800ac17f23b48044080692f0011bc805a05f70800640800ed5550aa0807a08013691ed3b48096,
  0x805fe7001164807208005577d59e080360800265193d1c80445cffbc005809b0e5700000c802a50d9a800de52ad0c003e0805cc300691080243f9f08002811e33800368a4d34010e080b7c10009308044446ab8021a4f2c84053c080018d0a067c80b82ee6fc005644d2c0002a08017ff0b254c800a029e08001a08005fb3c091c802e97b948003c0800fe908b1d0800e43b13400160800c7703e23880302e0d58001a33a79c002849352400364255c80038080184d000b98805a0a62c4001208e6e2500001080060e012c0016035e08001208006b901d7848050082d4b70003bc8010c9f03c00440800bf59eb99c8082089da80006a042d4009608145cf000f30808c080055d038db880cc08b4a6f00002086b4080035902984880ea04c9fc00520803c89024480803c3fc5e8001213bef4002402e68c0054,
  0xdffbc0056ce4230001675e45400200745c400ae0806ceb001f788016583a040066036e100006080094914d6b4802408016db072b34801a08e9fa100002880300cf4580018080260f02fc1881b008003350800419015539020e080118d082e9c8176080076d5a8ad080be08008f5002484811c11fdac016012e3dc013e5b63e0009008003fb0cd5c08008037ff000120800ab5006d7c800a0802e25057f48800603cbac004e080d9eb000f3080b0080026916cff080540e11e800100805d4700c8b8800e0800761009f1c804e080feb3001810805a080098900489480040ac3bc001802541c00b6080bc5d0006688108081d93f000bf8827601c0e4021c0811ce3001a0c81481f479c008c0ba71c010208158710000c880460800aa9305ebc801e080038f00c9908078080007105af0080500809ac300802080a2080799100201480065a5350002818d5c0000208007b525a954807c,
  0x35a5dc003201cbc8000608002f9008e648046080425301170080780820f0b0008d080d2046d1c0036121800000617004c0008081857b0002a4808e08000b308000bf0298990164035c00001e0588f4000c01bb4400a809748c00a20413f8035208020ab000b34812016515c0030059e44001a0802507001b208028239c70009c080001d5e0a888108080061f003078801a0804c0f0053d480040927cc00740800329080036d004b6500940816f1f000954802a08001f30090d8802c0576b00054080240b00272880ae224a2c00340800a6317c0ac813208002830396c08044080189d0017388006081dc89000a6c801c0b1984001a0807e2b00034080a2172b040190ac31040246080013d257c7083f208011a501d66c804202dbd8002a0828ec700010480120800cc700a790805e0801e89001e6c801205aa50003008000a31e9b70802a080092b476bd4805c31262c0034,
  0x8018670634608036c1384400360800f7f1084a8803003a598000c4f01b0000ab4deb4004202e2d800b03ce0f8006a0850d7700003c809e032dc800700800233080023b08923900de060c6c0050080028702a9dc807608006fd2b43a0804817f4f000980837a00118052b90017c080450503465881e4080101f08af9080fe08043f1001b0480a608006651720f881ee4bf8a400101ffd64003608007ed00dbc080200859341000080801801e170001008f4b6d000030809c080103d0011588050080019910367880360800c9500ba4480a804e6dc004c0803f8b001a64803e0801931000938805232d6e4005a08008338a8430805011cff00102080094900187482140800943001884816a08046f90143f08012022e74002a58e8d802b608001d302d4d480f00800a570081cc80ce07a8d0001e0800acf06f83c801c08000c50800151014485001408169fd00011c80287af8740024,
  0x8009850127c8801424cf2000120800a3d00ca54806408016f7216cb4806e3fadd800e84aa4980138080189b1be2088114863f1002a008004cf00ed30817601c384011808011a5005a9c809e080008b0ae278805802dbb8006209283c001e02dd2800900250d8004208bce4002a0496100058080008b443a00800e6987ec002427f514000a029c58000208e2c4003a0a98f0003c036078003223ab3c016e035d38001e080a3af00b3d480902c5a14008408072d900c364801cb07054000608000b308001910140d100060801c8b178e3c8096d9cc6800540886e2d000030815c08147bf0003a8807e080fd31000d1480cc063834031208000c50800223031b61020a02e464001e0827a990000f080500800853012a70803608016b50151dc80281e24b4003608003fd004ff8819a080003d187a6c800c0803ee7000884805a08003d1be70a88054,
  0x352f7c00360803091019dd88084080521f0033d0801e08009ad093c1480724c2f50042080b91000220325d4001a08082fd000fe8814a088b9c10000a481025b0160023a24fb24002e08003b9009f30803c080059900a8a8806008096c1003dc8805402f43000245a4788005a04310400060800d2d004e48802c01f430002409c33800540800071057020800a0804faf009b7c8006080a757004b008036a2c24c006809588400220805873002280803c08033a30014b8801e0831e4f0003b4804407da8c00d208000ad0800281061ee103ca0800da3018024806e35525001260800cf72ced4481860801fe701b33880941943100074080031300d1c8807c094e1e30000308008080049d019dc08040180000760e7c080300800d0f00b2e0800c09394801140800047080044f073aa1000e73abdc0004080d7450001d480240915de3000024803c0dc38c00080801bef02945c802e321b100084,
  0xa970700012080ac57002994800808031c700256c807c9cdd7c015c086461f0000fc811608004c7051e00817408030d700c0e882dc080262902f2a08030054d00001012a620001435e9880070087ff31000078802a080016f058f4480140be295d000004800c08267e50009bc8004032484002a0f4308000c08011390379508026088fa49000064810e02a5a801d8080215b034d88804e597e64000806208c00363ad4e0006a080004908000bf42669d006e0f5e9000b40801367003d588130080296500094883bc0efdb0000a099e4c002a08014211273988012080263f01899c80360801c3303da5880380800425780fe88028080222b019218804a10000e3060f8c807001dc64001e08b4b8000e080048b004aa4805408023350d1b048048077e4c000439ec7c00060801ba7001aa080ce01d09c000408170650004a48080080a37900166480640803457000e04802a08000a317fb20800e,
  0x512a3c005a0802b3d0052c8803608008a57a32ec802408009e3c8840480ce082b54f0000c8802208001a3070bcc801e080062b010098807e0811cdb00120c80480800cb9001e54802608183250011308046080006b11727c809e08001fd080073700dda900660802a250542a480040804c8d020de4805a03b760013e21a95c00082ad3ac0084a03f6c002a05d6f8001e080149f0d2754802e08008bd08c0a08048080161500aad080f240867c004cb5809c012208012470022108064080020b6ae8e8806208054370078a4842008000b501b9648018080220902b664800a08222cd0000c0801a0c241400dc08001df57390c812203113000420826579000424800c2d16c4002eb34c1800146f93d0005e0810cb700171c8060087eb9b0000fc800c0801381000ce4803e1e30a0000a080073701c86c80bc278c7400161cd2380056c0253c022c47d6cc00087bb0fc008208043930008d080c0,
  0x3da04000208e6780012080095f0017d480126708500100080078b025a70802c080159b0012588100080157f00b8088074071ed00054131e58011408007d302af808174648f28027c02e2a0011408000e902027880a60806c5b00fe4c8036080083f01d94080140800fb300111880b8081a0f3000af8806608014450e61cc80140bc69c015c14dcac005e08151a90000c080240806b87000d088006098714d00000c8056080017b010040803a3264e4002a0800199161c28807a0800a8b00172c80300e1e9c00b2081bb950000c0804a0800de528aedc81fc319d7c013a11d4c0015008027a70091a080043c39d800081ce478003c0800fa7034f70804605781c005a1ec8d00032091ecf100001c84cc072f9c000209b67b5000010801008007e103eeb080183d4b8000120800f0722518c801408006850039bc8036624ed80040080524b0006488014022760006a,
  0x8029a10354a0804611112c0050080186700509c802e0804df9000fd880140ee010001027f0f000680837e7d00020080060837bf100004c8004080089b9a461c80200801091001144800c021c94009608074dd000bf8802a08035b7041c2480ee056c28004e3b0b8c0018080055726043c8080081916b001fac80b2080001f0730c8804808005097c3308802a0af854011c2bf4ec0084137c5c001609e27b300001880080497c8000a08033d30022ec806c3d478400666e541000481f7e2000b405d828007a0805fa10037fc8298081108300084c842e0801ee3000f98800a032a24000e13c14800e2080170f00cf54802c0457e40028080cea5000414801208026dd00c0a8805c08d500001e2c52c4000c080a585000284802e080023335d2708036080348b000b64815c08003b317b944802a03d9080012552384001a09b9800010085f6e30001208042,
  0x826a170000848012080551b000f90809c0d9b7800381d0fa80058080774b001db8806e1ce16c00ca0879a8003c08005030188108152080b98300806c803a0209b8001208003b301d07c80383aaf2400606c32d4000401cddc0104080b28b008a94812a0804d6b00e160801e0844ebb0000848024695e2c007a0800e6b00633882943d3c40018a03132c00ce0e551000b839b5e00030080230b0018c0810205dad40026080474b003a90805e08271e70001ec801a0806e93001c00803c080141b0466888018606bf8006c0801025540880801e516a6c00043282cc009e080028105ed0080dc08f9b800e4045d80004406e638005a21d2bc003c08000ad080025702122500640804c99001fec8032080029310546080040800517041958803c7af16000d808960ef00003083442b8a580024ca7f60046008000fb1a9be0800208c0a6d000044801e,
  0x386eec00ec16120c001e080006d04a3e081e608018b900148c800a034bc0003c03cd9801400801f8500287885340435a0003a02b7dc00544dd39c0026080023b01fc28802a29f05c002e08011f50028c8800c03f9f0001e0800409187df480420800083131670800610000650d883480e40451bc000601c350002c08013df007408801c08002cf03390080180801bd70040508092155644015608029e3001f00803a0800137080030102225500900ee6bc003208047ed010e38803a08000ef018cb4808408034130007a480c8080214900163c81aa8d27c8021015df4802140800779003de0800208022a30c892c801c96263400180802231004e9c801208003770a4250803c080006d37e07880269eb4fc00044cd91c006e9a7ca8009c0802485004f1081125249ac00c6080149901ddc080ec08248d100009880040802db50422a0801e4235dc0030083cd2b0003fc8018,
  0x2c40a000844e3ea800183a5b6800ac01fef00248080023901c94082589c7c90003a080004974427c80a8080a98700981c802a08007bb0199c88044227ef00012111f94004c08004a91055c4800808012970019e4801007f6bc00141a6f84002e058e000018108ff00054080040f5f19d880b40807c19000240804e15479400e608009890df958804e0c72bc00720802b270051f8832a08000c1025b1c800a08019491c7310848e08013c30222ac801608001eb01ee88802a0800a6f057e4c801e33739800060800f31065de4805c46ba7c000a080153708c640807ad1794400060800b2901fc4080460800a630026c48090080063d018c3c801a08003292c9ba0802201dea4008a1000029659208805a6eef74003c0800ec306d68c803e60a5a0000c080d51f001d48800a080109d153624801e080269b04900880563c1054003a080041919d4788032086558700013480a0,
  0x80157d2889c0804e080283d03ebec800608005b318d308800c0800059105900802c02f45800b208018c700174c8134080024b5a2c2480d608063eb0005d0802424d8a800300800dbd00e41880d41460e002700800223055c0080583c1bf0002a4a1aec001418df3c009a083b5b10000608014743ff8001804e478002a080232912436c80d008007e1003ccc80300818a7b00012c80a21a93d0000208028ed00347c80041cd5ec003c025e3c000636c8a000620800b6f001e1c802801e504005608008230039a080ca16a274001e0801181049e30806c7986a8035401ec3001800857ca300003080ec1ffa6803c005d9f8000c020d20000608003b9004594800a080035908003e50193810056080b32700610480040802417053e2c80060e184000080615b0000c19139800361ee14c00343a9a1c0026a0b9b8004610a8440086,
  0x8000c5080033d065a490120080024ba22628804e49649400b009b7ac001e0800d21092c8080460801ecb00f714800e0826045000a48806611c95c00840800e9b2183e48030045fec001602a01800c004cc08003813ce28009003f8980006305e9400de0800cf70025a080300233c0001805e6100018033fa000540813ef10039688078080067f0a3a188006080285b0013f480660a3f70001e0b62c400640800d8564017c80c88d6184008208002870c163882e41bdff0003c15a97800521be64c0012082a47f0000f08048210240003208d7f4000608005a72c8e5080044c7658007e08053450042e4808c08076b5001c7c80160800fb5000e8880080809319000388802e0816087000d2c801a080cd15006158803c08003a10ab6d08126080010d08003c703b9bd02160806d2b0055a881800802be70053a880a224799c007c080783d00087c806e08000d30671e08010,
  0x80c277005f70800608007d3008064802404077c0096081d1c10000f0800c08000174b5fb8806207b494000408009350018fc8006031920003211038c00a87cb4cc001608001d301338080a808007730061b080069a5ce4000e3d359800180802ec30a2298805208671db0001bc805408024dd0049bc80240801ab10046ec8062056a8000dc085231b0000d882ba235fb401560dbfc80016059c34004a08001d33665488022a4f5d400b00800fa10d36c4807847d37c00223dbab0002608004490096648030402314002421b28400b8da169c002074c23c000c321674002a5467000018080c4a5000cb0800a07aab400b008052bb005bb4805e070b60001808001f737d310803225ab24025608002c52f03a0c0a80bc6d00048033180014a0800295080032900cf6d01740aacf8500000c801ab2bc1000400e5050012c,
  0xbc182800e05dbf68021008000ad05084881380801ce10011188582030efc005868e1c400141bebe4002808021f10023dc803c01d04c00440800d4f11fcb480040800e3b00117c800cc17acc00ce187bd000164823f4000616ac28001495149000540735380010087408001808023290074288048080006d08000e52e5139003c0f6b70003c208a8803740800b5d840950802a10a98c0036046df000420d017400dea313b00094123a6800d4a410e0001004c140000c04c7e800ae080147500bd84801208de05900001880120802051000834818608004a914b6f8806e36e00c001c224a240014080bea900050c801608099470002d0800841ab000040080008942c780800808008cbcc4d9080c07b54b002a0081e9a90003d082a408001510390a8813408000591b6a0080f6157604000608045f5020dc8801c,
  0x865db300019880f60ecff4023c0ddb6400c0080013d0cc58c807c01f68c003608013ed07d5b080427468440032083d5bb000268800a0804289002004802a0800ffd013740800803bb7000600b2450002e23c4cc001277cf70005a089905f00006c801808031c300068480023e9d58002e0801933013bb4828a08000ef0800419028a7903ba079e0400900800a1301ffdc800a080e43b001350806608003ad004a4c802621eb2800ac7d9880000c14ab58002a08005ad036f0c80380801da503767c800a07c830004e1baa4c0048239c0400300361a400780800df35e6164807808000170d002c800c33ff54000803443c0018021b0c003a07fa58001e08038e104052480361c7010000808000b5080023b026361002e6f555c000c0ad3040036021e40000608107db00407480441917f40016080150b000f00801408066b501ce588058,
  0x5325dc002808000bf0b796c8020080855d007d6c8066020b10001806056000060800577b1134c805449f18400040254c40038874b7c00f0081437b000124812408000490800955035fad00022492d800965e31cc008202845801c208001010800337093f25014a062c4001dc08009233b18f8826808511070001f880260801e07000d64803a91e858002c08205ab0000e0801e0807e2f0054f4806a080f1ed005eb0804850cb80009c0832e550001f88002080046902024c8036be5ce800a6b60f1c012008037f7010ca4801a52a188000a052764009208011e72670a0802a107cd40012d59d78001e0800269031cf480a81da9f4002a1529f8004008006d30e8ea880180803e33000ee880320800ed1001a44800a07a2e0005a08033a3000dbc80b608017bf000dc08300115ac000f6497f5c00100b12c40044da943400540801c730008248016,
  0x800923074ee08050080110500248081200800bdd002bc08048c2261000600800a1f00c55080040801253168d38800608003b30569c48006080008b024b10804246c1ac000c08032e9055d7c803c0800c07303bac806e080027731c8e0803a08029d500b2d487760800cb50f4880800439937800060c7ca4002c0800665009e24800a08000590d7400800e0809feb00254c812c08003f1c88cac802e08075f500381080260804e0b00704c8024399e6c0004080440b008b8c8024080139d00e10c8048031efc00140801d7d009a24801208059570018d0807008003d10b3d30809e08003f50045ac802205a330005a051084001a08003a90ff788802a0800425008e1c803c01f00400721177a8009a55bd14016208025d9004f8081a408051d3030ca881d60801faf11b54482aa08011ef00ce5880f00439f8013208014a100378c805498ff64004a2a75e8002aac957c0028080129734899c80020804eb30003108012,
  0x30e1c003e08032a7083fc0807087b52000148aad08045a2a5a5401e608011c501e13880423b4f84004a2a752000420814cf500026c803a093c86100001880840ed4e000200a17e0000a42d65c004e081a123001d1080801a1e3000e81e18600012080035b056034800208107150003e8802805287800140803f5f03a0c0800a0808f6900cfe4803e085eb4d000290801208014d5001bbc808e080020b1011908078080099b00468080d20437f40002235978003c08059bd000da08042071a5c000c18ae7401ec0802acd00112c82b208016550b22688324084d2930002c0802e0a1de4001a080022300c490803a080273700063c80420801df9001968806c0801d890076e0804e0801a1700af8c802a0804813000bd080120802ff5001a04804e04e330000e3fcd6c002e080871d001a5880180809929001098800c0800a6f002310802c08003290083a8805206df74002a,
  0x800097080009d9a01f5002a026700000804dbd0005a081a609001fc480a6080163301c1d081fa08265b5000244822608003ad08005cf008f71009e080bc770012ec80f02dd1cc002417a644024c050aa4018c080035500b3b4800c0800a3909f7cc80580807fed002fc4801a01b4a0004c750dc8003c08000b503c2d0801830666000062b7dfc0012080480101d6d08036081c40f0002f4803c080815300faec807e03b7f0000e0802dc700b4bc83360800be9001bc881e001e248000a080008979f764801e0804c2d001a88800e088ccd700004c80466d7670000c08015830044e8807201e44400c60800af3229248804e0f675c0012311268000e0804f2d002464801e080061f0029508120046ff0004008af98700003082601693f000ac580f0800240800a9f3edff08086311594000615dfd8003a1783bc002085a32c00160808b0700028880260801537001fcc8028,
  0x800191014604800c08005d5002f04802a0def90004a0368540036081bdc1000dd080a01b0ed0002097e3b00198081f20001205c83c01300801e4f003edc808a0698880168080c109000228852880bed800440800cbb07f76080222514b40008080067f02584c800608000ad02ec0080160800eb10069b4803ecf3058002a0808ee700d69480060805e31022448800408023270042f08006080091d00477c802608015cd0012c8801008000b5019c688140bdf3c8004e080881900065c801c080125f0015cc80261d7d18016203811400f06c5fe40048a2ac6c003a0819a270020708012080dd53003f84807a0800907004b3882042cd41002a00345d001c203361c003a3327a800060801da50451d4801ed5a7700008100001d7a498080b261bf0c000c11dd14001e0831b6b000048806624c09c0012080327705c8988038476f18000a,
  0x17e0f4001e08337b50004a0804c08018430762d8804e0806a750011348050298b7c000a045f4800f224129402ac080036d004c3c8006080150b005cb08058d74300009617757c00660800593005658802464f1400002633c8c007e08001150419c0805a080ab01000c4c8046080857b000480809012f420006c08003c7960618801e080004380e29c815ca6a22c0306b68728000c08007cd00309080380800071025300800c0815cb5000bd880a635e2cc000e0808209006880805a0806e950006448094080052f00abcc81380300cc00deb61af8012c9c26a0006808007270042d0805402de68004e0802ccb00466480303f22f40040080916100033c805c08045bb00061c80be080501d0035888176081ff9d00022c8018082d9eb0000ec8064438fcc020404880400320800e7d001ef88114273680004e5cb2ec0016080378d008b988026082595d00104c8058,
  0x188014001e081439500022080240b4f187000008816e023d74001008007e100bacc80a808099c700060c816e08000c701bb1082360805dfd003c648030029bac000427d2b40096080011b0976b080080800053080026b04d261005a7af2240040080236b000c8480901830b402cc174a0c003a08001f70e340080da080457700049c808408010e7008b7c803002e7d4004e080cad9000688800a080013317accc80f2080ca01000190806c08001a300c278800a08003cb316c74802a033f9000080801f0d001d0080701000011747a2080800801d2103b620812c080565d00078880a6495e4c003208007e1014e5880240805e39000550801c08010910037988090080157d001c0880560286dc002a094138017a08005e7563c0c8040163a1c00ba9812d0030e080098901309c830c7e9c1c00828b2f18000c319440000c0804b31044118801408000e908001cd090e01004008006f173e78080180802051007890801a,
  0x49bbdc00e43dfb9c002a0800ab5144e70806808c0c3500004080940803109002b68814c0800ef9001700823e080047f006bdc804a0a577290000108024029d98003408098f50102c0800e0bc8be5000004806ca8d9240066b39180037809f190000c0304d800060804b2500125c801201d2a8010eca382c005e4b2bb0003c0827b030000a8806e022c6c005208005293f2e68803c0800871026100801a0802a5f00058c811213e5b8001222f14c001e0833abb0002b8800673317c000c948fcc0012080214f0114008050080008318cb608040938a600062885fa402ce080008b06858080de08124ab0006cc822a08219fb000790804c6b965800a2080968f00054c805043b9a402f8c8e4f4000808008bd0fc134803a08243b3001080801e05e9ec002406cd44003c727854002c5875ac007e456a10004608000530a67948044,
  0xde0fb805ce2292b4004a08c5a800106969780008099d48008408012370118f0804808000250800355152681006408500d1000048801a08005090120dc807c08135e500087c808c07598c004e0800013080014b7802a9000a080283f00102c8036073c9800540800b4704d5b0801408001fd0384e88024080061f8a6140803a0808261004c14801e08010730175b081e617750400901955f400f808000e504318480ee08005ad12fa3880660804cf300990c80960809751000d20803e0800a75575944803008019db00afdc8054713bcc003002d09403943f11040002081c59100131081800304700024082d1f7000848805208030d7006abc8056080155f059e1880160800923018204803201bf58003c5942f00036080430f0006dc8094080115f0044648150080130d038b74800e09caa0001c08007373d72c8800e0800655007394802e080010d055b908098089c00003cb92e58004602930400a8,
  0x8139c9001b008072080016f08002410803c500480864ea900003c801834158c000e0804021006940801001c6200026080079d4ceb1480100a5f80700000c800e9c9328001012d96800180adbf80102085e6bb000294800e2901b8000ab533d40014076324005a72a598001291e34c006c08005cb1fc78c80a802ad9402f802861403542800003648ee481a608b35df000038803c13e1f0009c04821800de08001b138fdc4800c02c7ac00160c63480024173e50002a08003d100408c800208a8d8002e08fa0c00140800ad906e7bc8018715634001e081108100081880100cbef8004e0805803005e14803802c35c003a2d010800d808069710006d880360a551bd00000c801a2657f8001e080373f02716c8070080061f4e54e48072028cc8006c0b9100002608010b10ffdac805a080059f02c6008018034510012c,
  0x805bb100075c800c80aad400480a784bb00000c801a3e7a90002e0800175b5c284801e080022d080067f0098b9000608013f901f2fc80a81bdbfc00c201f62800b208018df10926c8450083c72700011480140802d650097848532037608007208008a50071c4800608016cf019098800e04424c004858a96c000c2c1b9c00065155e8002208027ef001974802006ad5400460803fbf04ba98800843f6b800100861831000048800c08019c7006f908044080016f56e2e88006082aa400180803d3700a0ac800639f880000408080ab00e598805c080013d012ac080220811d77001f8c80181702ec001411bd6c001e08004270b2058809a1760ac000c095f1d3000024807206598800540801c09001b90806e07354c0262105cf0038c08af76f000028805a080169f02cfec8018080076d035ac480d20804229000fd0801c0e1048006e400dec002a15b9780334,
  0x162b88002ac84024000e7a9968002408021f10557808018310690003a146f3400c60800c770a0b908212098d79f00001483900801c5504b01c800a96adb8001eb3c844007e085dd670000c08038080002f08000430fbed1006a080f0010042548014176254003a081a3090013208006093e43d00000c8024277914000e086f2b90001d08072080127d02f21c80a00be23c0092080089b02fd88800a0800053297a7480720809a13008eb0800c080028d182fb8805a08187b70000b48018038064004408002ef08004490097b5002a0801c4b11ef588060080141b00999880400899553000018819a12967c044a08066e300a510836c0800fbb037688800a03a104003808029d701342c802408009eb014e24800a04b258000e08c2fcb0000a48004080006708000a71430f5001808035410006b4803e080b885004af880549c35e000100819867000300808c7755e800100800125080055d0152e9008c7472f0007801acc0003a,
  0x3f3308005407e500001e08091030038d480340945fc00c20801f75002d58804e031e940012280c5800540802a9703ccb0801e0800b29341fe480100802c9301c9bc8012a6a01000d21f61940132526128001a08009c7207d6c80520800a130075f0812c0817b9100085880d408132eb000a9080180800709074020800c080007108000ef29f7e900822931b4005409c984029c08077f30010848132044680001e55c2f40066c63d8800540847da70002b0805e0809257000444803e08007eb037f288046030da4001408273b90000dc8016197cb800d80800f3103d03882940253e0002a080397d023fdc8002297698003a228ef40068101d7c0018468ed40016957d38002c833f3000041c99980020a049980022c5463c00b4080175d0047dc828428718c01680877a7700003480040849e110002f4803009a0ec0012,
  0x89b9c3000030807e080017b00a3ec808c02a8cc000a0805723000408804209f03ed00000c8012080048b08c760800ca0c8a800121cf704000c08885c50000cc8054080220302937c80422812e000320805c0901728480f4080b50f000174800208006ad125cf0803a08148df0030248056058a5003c008106af0021d0806a080026508004c7007a1d00300800f170015b4805a0803d1b01cf68806808135e9003788800a0412a4000c0338ac001e057ff000360800623002934802a129b700036081def10005f480b402802c006008072250070bc800c0201cc00a808018f500099c806608027af004f688080092372b000028802a07161400c6080319f029018805a1000025826b1cc13008006f74f3f14804a080010701d0c080460c345c002a08000652da320802605244400540801e9500211c804c96eff4000ead9d9800be0819ba3000324827c149b740312484ce00132025cec004a,
  0x66262c00064b12e80078083a42f0002a8801e08005d532d46c8004038544001a080004308002ab051c21000a080055100ee5c802027ff940042080082301e518807808056230005f8821605290c00e801ad84002608008cbb8c2b0804808000e503f4008006082aaa900026c8046080c63500070880e62bf17401920829dcd00071883640800287013a1081620800089080017504ca65007208007c30093d8803e049e94000a3a135800540809c350081f08012080485b02070c80b40800cb500e994804258b8400078080281b000d5080500800d4f00cb308016954ffc004a114170001e27da0c000405a33c007448f0dc00d8224e6c0120080c2cf00196c80062684180060080074500359882100800b9b015e9882dc08004cd036010818624386c001c080121f00356480020800c41316b6880120800371a5dbd4804c08864590001148096080109d031c8080140851a57000388803c080024b080033702b4e10058,
  0x803ec5005f34801a04887800ee08129e300024c802a080111505f5c8800c3278d00048080011900e700802c054cc8000a02ccac04260801e4d0ceb088050a96f280018794c4800a8080004f08b168802e080c8ed0005f4803808012af0ecc14801c203fac005001dedc007e0e54080034080041902f3a08032081bee7001054804647397000500800151068150801e08018d1000adc800a09bdc000aa8fdb6c00120802eb706f988802a054c7c003c26483c00580409ec007a0800a81004ee880fc88372002fe55671c00240807d030026648060080205f0013ec801e08003df52e7208020080075152cd60804c08302e30003a885880816ba9000468801a0e450c004e08021d7016f78800608044bd006d34803a080080f181e48803e0819f9d000704801c0806193015f248042080025f3c2cd080540406f8002008011ab01ccb880220803e410016ec80183ef8ec0020,
  0x8008dd59ecbc801a080083f13d060801c080020b01d688801408003a9005440804e08001fd01f9dc805e081181300010880060801b371b8fdc80260bdf7000060252d4001e08009ef0017c8800a54e094000808035330096ec803a14f730002c39d538001221466c007e0801f4900323880880555a8001a082d7bd00044c800409371dd000024809608007f7009cc080ae080d387004a1c81047b925400ae08022e50ef480800c0802395000bd88018324d8800d61278cc0002068c0800b408001a302ca2080100800071080049d07bc01002a0809bdd00ba3c845e080909b00631082c81570e0001a02b21c0024081e8bd000434800a2df5d00008472e40004805b39000040801c8d0085c8802c0809cbf006af0801c08020c50e4e58801e019e9c000e0813f0d0004408040081ca7d000540806008000df080011b020a010030080b2a9001f20806008005110211e0816a93628c03369b8be000ca,
  0x8000833210ac8022021450000609defc001e15ab48002a080269f007e54800e091391700003880540801cf90b5430802204caac0012080065b1aa0188020080041b00432880ee0800481162aec80b40b7624030225364002be27758c00a61cf3380110284e480108057128002e02f2ec00505c213c005e02691000560802011024784800a08016970ac8f0801e1a3b8c000c081f0bb0003e480500806073000c34801608002d7102f9080500f67d00046080b2ff00200480120801ca500afe0808c062348003c08fe647000010806001aa5000b80f306000a20801d1b158f0480620801d69005e18802808012b911020880428c3b14003ebbf738001e0800151080025900b735007080c7b4000234ac08007e08004b1045cf481242252340096080b747000198835a080010d09bc1c806c01c0ec007e05a150008618d2bc0028,
  0x678d4c0034080f2b900014480a2080028d00955880fe080057703ebe4807c028af40056086f4a9000148802824c64800841e40b0023c0800107078c3884b639befc002a06dee80078095343d000028802a08019b1200cd4801226647000040210a80006080003d0be80c801e08006852bea8080b4082dfd1000078805a052fbc00125ae04000240803c1703c5588012080592100608480240801b6502eddc800608003fd087480803808bd0110000508076028a9400f2286f40002208c874d00006c80360800067080009553b5910018084f7c30002a080140806f1700021880063d586c018608322970003a08004082e88f0000a881320aa1e400cc0935cc1000024806285e8c8007008006534c23a8809849ddb8011e0804b1f0076d481d0081d86f00070c820427345400c019dcec001621bb98000e4d434400220804633007308806e02cb9c00fa0800cfb008c58801a,
  0x39da4001a08017e101c288802208022bd005f3480b60803e330028b880d20302d400360823d4f000088800a0810b5f00051c8084080303b0397748018082841d0000fc80260800071082060801044754000861fec4c0046080015d09dd88802608003ad28dd7c800447b95c0018080028106882c802a0800d1f07995080360a506c003c0805cc30188dc800e08e1f0000c08000b5d086f8800c080025708004a900a7210034019e78000e085424004c3809ac00d25980200162087edc3000024801a08926810000f88072080f96d0014fc801608003fb0044e882340876321000030815008002f509a8308540080066500a110802c045058000c077f6000a20267bc000608021b30d501080064cda340022081e9730000c0801a02960c0012023228001e4072dc00dc081c0e1000114801ecffc78001a25fad400a61e2388001a08005ad080069d004de5005208004cf0052208026,
  0x6d3adc00442ea3ec007c0800869054f0c83960807e010024f0802034147000120db23c001014202c000e0ba0d0001c0800e4b024e2880180454f8003808000fb080021d0904490048080aa47000508800c191e7000040800053070ba8805c080009d0309d080120417ec0034080444501ad9c8062082296d0005c080160800e59104c94827e0d54d80046081ce0500018c8092086f41f000088803008002410c38f8801208000ef0386e4803c080a22f000334801e0801e3d0383b08244080042d08fb38834a4925fc00660801a6904c6b88036080091d00d10c801608002837d1090809e48b74c00040800bf50032f4803e080049303c9d0801c08022730481c8803c0800f5b12654080127535dc006e08659f3000140803602d694000a179c40001408011fb001198804008001df00f3a8803c06b22000202706a0005e08486f50000548068046f24005a11186007b6ae8c440064,
  0x80b31d0001a480662160a8008a080704f003804820608011d70015c880b40808baf0010a080041609f800304031e800020804639027e9c80a89252d4005a0800455008cf0803408008cb004e188026097f7d300001480dc080269b023ba4801208002ab668520805408017b310ca8880d20969c1f00000c80780804207003b7c801a08000c5080021d013cd100360808bfd0028cc82220827b8f000e008004080068509f078800605b17c003808879e3000094801c086f76f00002480081af20c00289ae80400721dd000002408005930036d881ce080305904e03c81640801d7b0ffea483a80800a3d003efc807817a04c0064060d5c0036cc4fe0001e075564003ca073c4001e7ce030000c080001da6dad8800201f02400307116640004081097f0014ac802c64d51c000c183f940046080037300fff080a80800035080003d408721008c09270800820800463011fac841407a37c01e0,
  0x8006790ce8e0808401af58001a0800511688e7c8040033b7c004e08058d50221e880ce08074b9008fec80e808009e31a5194803008027af000c3c8018080550d00da7c8066099d80001a0802bf30252748036042da0003c1e684800240823d710000a080460804601005fdc80da187e2001da0805e7301400c82620a3f38027e080037316f6848016cd9bc000a8bb53f0000208055b7003934809c0bd1a9d000004804608014bd0acc988072055f74005a0800cb3010350807a347a14005a0a67ebd00000880540801cb5012740802e082d3dd000a448042080018dad0160807808014710075308026080109342bf74801613a44800547b7dd00026a47bd400060af7241000008804c16a2e0008c08035bd00314880ae5b9ff400161dcf400018052ef0007403eeb801ec0e7010044e08001c1010404801206399000062c15f400020a87000046,
  0x31184c007c0801e0710b8c48006080101f092d78802a0800b1b0102fc803c08001eb18dbfc800c080051b67647c811a08014b7082c2080d20b7e4c000e14dc200006080112d0a3b5c806c072ab4005273e9a801a0b829c800fc0aa020009c08000c1080024b03a239048a65070c002c08181b1001a248004078d8c00500803a670095bc802210281000062e16c4000c080fe0300102c805c0acbf400300802ee701ab6c801e1a94880036222b74004006ca44002cc2735c002e0800cb531117881b208066b500448c80700800b03029574801208001e719b8d0803c696678004407ffd004060800397007044821e44a668000608030a3001ce48022114cd8003208000ef080edc801610de080006080009708000e903e545005a0800481141b588014080034705a8c080820801d4107119c801208001250af5d880a208225c50003fc80da0355a0003c08041bf005bd88004,
  0x8015bb003d3c806c0808131001a6c80120a3e58000403f7e000140d6e28001c0801da5004e0080263c3ee402ca080127d00202084e60803c5b00194c80040801b8300bb5c803001b8dc00364f4280001eb34f6c00180805a9d004c5c80780808bd9009f6c80426eeb60000e080296500ef14802e191718001e197f34001e03fbd00042080089b008cdc808c0a1cd40022232c50001e6f0a14001e1884d8000608006790b7d2c80980800dfd43af8c801c0800713006a2c8032080006b0800493056181000c076918001c0800043778530810402451801200ba2180040080d9a50061988030080072702320880149507e001660801349004a3480560b6308003c032bd000be04023c01e815853c03541c040c000608028970405b0805208053810011ac80840802b97000c8480249bbeb4003e08005b3045980802e087de9d0000fc8014,
  0x2cb8f000262efabc00100833bb3000174802a0b5590000c49aad80006080b06900054c805408004fd009e4c808a08005b303273080d42889c802aa8b59b4002c142ad40004065b14006c080013d019f1480442119e40028083c373000204804808007e1090bdc801408003f51589d480f4080026901e8f480424b7080000c0800a21008bf880060a2d7400501318b4002202629800140800ae5355db0805a1ecd7c0046080116301b87080241c6968002c060a30002408000610800107034bb9005e06656400b00635bc02e6561e40013a836284000608006fb059ec080480b5bb0011e0804d8d01641c803c11403c023a0800305004ed8802c20b2d0004608000bf08001bb06d31500020ec4e0001c0d0a58008a0801aad00fc6c802a080247f008580800857deb000be0801807014d0c811066b18c00b208004e100cf308086,
  0x800f95002aa0800a04f8fc003893110c001e080013d03c6208042082c06b0000c4800608006070027b0800a02cde40018026d0c002408028df00198c805420787c01ee04474000040800f3100b868821008015170255a8803e267d94006c93a27401c00a9c5c04440805b87001734803208037f3002378800c084094f0004c0808e080016701e684800e080863f011f98802e08002ef00d91480120895b390000a8801a08011f50c4fac803c1ebbc4009c08027b9009a348046080055d0211088008080063d45f2d8801c08004b10219308012080139f00717c801a081f463001378800408011ef005310807a024e14003c08016250dbf748120b5e9bc0022594180000c406008001e0800883007b548036080025f9d7940805c0801093338fd881bc080034701e6b08180021830002a0837787000064801220b08800040813f000660800977a3170c826c18c424034c299c4c0042,
  0xf6c9c0038af1b6c001e08001c12289e08018080832d002410804c2644680078051a680086120b8c001e0802485006ce080180801327008ef080dc6622380356085b8cd00002c821a08013910028c8800e227f3c006003fe44001e04c40000180d25b0002e5afd5c0014a28c6c001208004c70103a8800608ec64003c081f7690002a4805a0802077000710806002fb7000180803383027500802e0ae36c002a080006b06819080980802f7501b92080a620d6cc0026080154300443880280b60e800380807f7900fec880be19ffbc0008084b94300004c808833a41c006e0800277008b9080fc3c5938016c08000171c6c8080263ac004005808001a318798c806805b1fc03101e7254005408011a10049448074268d44006a0cfed0020408002cf0190c88020080082105b35881140801139035a40801e449adc0072,
  0x80823f000b4481f608600b9000168824230ae5c00ac9f180c028a0806c5f01344880040800fad07e2d0801808002e30b6ca080060802e3307dcdc800e16ead8001002878800443ba1900078080010100f560803a080011950ec2c80027f4a2800e408001fd0b82e080b4081a4dd000208800a3935dc00542e5e940044080050b1603cc803a031380000e08018fd0020b4803001a114002808004490559a48014080034707a36c80820d639800e60800251007534807e27244000ac08023dd03cac88408080906d00121880f89451d800be080095f3785ac80260806f3d004ca08088039630001a08003e51ce47c80180c96d63000004806c081600900052c806c13633400041745ac004a9d7ae00024038558005a081dfe10002ec80107a961c000e0811eab0000e880a601a2d4010251d458018c0802ea30884408008080112d0aec1080300806c970039d08022,
  0x8c36940002091097d000028801c7f2a8000600c48c00012637944009609a4d0001e0800ae55f35ec801e0825a2f000cd88048080065b0225a88102280a7c04982852040132087ccf7000090804265be54000c0807fcd0042b4801e42f0480008a815380012082d5f9000184802a0835bed000050808408059b30010788042d200d400240c1b9400060ae3d0001c0dad78003808003350800371004e59002826bed800080807f63012b6880603977a80042368ccc02a6a86e680222034bbc022008008bd900054803208028210029f0803a080fb4d0043bc8032084488d0001188012080021d038c2c800a16e300003608015431babb4806e08178cd00171880dc0810000084080056503f2e8801225502400660802c81064e7880080a43680012026f5c002207fd70005a0b9274010e08004431425c0807ea47cfc0008,
  0x2634f8000c0804243029d4080100389a000484a15d000123640d4008c083fa450001cc8070239fac07402b911400460811abf003918800e080083f2c91ac800c0802735000af480460972a800300800757072bb8800c0804e1701b9f0801e08251c300104480246fbdb4002a17b1580002080033d04823c805e0800fb30653b880180800ed500b508800867fef8007208010f303e4d48072082db530000d0800601c2940018170dec002a080b6d7008480806c0ad33800180db0580006079604007cb012f40080098f985000014817a350380043234e83c001008004090117848018080207713b72c806e080233510fed08016080059f00978c801a080009513d350802a0c67fc003408000bf025344801e080014b093b28803c08081b300156081280804ab1002030805a08001c104054c802a080383306ed2880120828d40198024d8400100560ac00cc,
  0x8048ef007f1081b0100003b7efc7081a2081f4ed000ffc80e008018371ab6cc820808005116f9ccc809608020c502ce50803008001fd02e7708018080281f0c408080861dad6400fc9ffa4c00e8080011b011d248006086c41b000060802010b760013ecf0484002214e9e00002029e94006c4a8714002e0392280018080ef2f0012d8806c08001c904a2e0804a05ddfc0010045a740036080023b8d00c080500802f2908702085d60cf93402b23539b0002a0800e17001f7c801c080254b02d5f4802408004eb00a7ac806008016c302dbf480f2087dabb000088806408063d901c3b0804202c70c00020809cfd0037288028080594d0009d880268d139c003c0801f99002354800c0d915c000c080fb2d001c24808e1e8e3800720800053030c9c805a080abfd0001b080060807c8b00066c800666eec800a40801f51001030804208001f708001fd0751fd014a01b6e800be080020b0207248002,
  0x235d800400ea9a8002c1e4de000c00800e0901a62080c604f6ac00a0083a83700009c8114295434009265298800d008b8a4500001880ce094d8c00e8080020924d164829c080022300770c80700800ed100bb448050098665b00001480dc08456f70000b48054080055d0339fc804e08056ad003258805a096d4400c8080017f04bc74801c0c303c0008081b9050004b4801858ff4c001c08013ed007f44805c0f9a9400e830866400860802acd0280408174080033508fe58813008009ef076248809e08008ad062ec480660354500018080186706c640818c396e18032842dcf8001e056fac00b40800eb107365c80300800eb734dba48020134f3c012c1144fc001c080017b07e414803c36036c011603e0e00010080d8cd001bc080f808ac10002e0804f6d0105b4805c084c5070002bc8028080241910269c802a3798d8003008000ad09c1f88044,
  0x3cdd8002a2db28400040800a930024848050080016703be2484781b2994002c08505d900004480244990ac001e176800005a08390050004cc8082391e78006808010bb001c58806c165b20001c8f2638000608006230435b480e60800da300a1b080100daf70005c9b58580034080006d08005d5026df1007e15fb94017601a2b80076081a8c000608015c50e553080e6085ffdd000034819ed04e7800160809ff5004c5c801e08020b900c9008030197ca00008325eb0003c0801bef0040d8801c0e26e003c2080b3090005b480160808fb900459080145bc25800a008b908006e080111501837480f6126a0000a20e74dc022601ea50005008001f708003290088910022037e3c000e080f89f000b508028080375d0034e080180801d4b0047d080a80801a870376e080080802d4d002e3080e808000670b61c0800c080844f007e788024083ec530000608074,
  0xd94ba8021c080156709e2a081a40802f5700066880ea071c540004b4216c000608007cf00e2b0804e08001a5022c5c80322ed7d0002410c20800042181600012212d84008a020ec8000c080024b080064100da71004803a4400020080068516e80080400800709010980807a0800aab004a9c824c0359b40022021ab0008a05a92401260371d00006186ec400981b629c0076095cb8006651798c0008081272100116c802a06e038002819dc880042081e1ab00197480540821a4b0001ec80b608494cf0001f08288082611100010080582701500116077dd4007c04668c0080080561500161c801c080dc750015248002050c30001608009c70762fc8038064c4c00b817bb9c006008000e503c84c822216cb6000c67e134400740805dc100665c8006d2dee0001c28e43800841c57e0002c,
  0x8006fb012ed0800808008e10395e0801008002cf0ada0081222e8134001292bb68006c4a0240002808001750202b082dc080058f02086882e411b13000821fc824000808080c9001c34805a267118001809fd4800106d44a8003c0800083099a2080360604d400860804dc900699882a4080006b08000e31c15e100ea5ebf6c00500803463030a1c80782e07140006080a7d700155080123b558c003a133f080110dd721800be080815f00027c8060083d4b70000e480020800727038e28801e082f42500094c809008007db02efac8036080691700161082a402a588004208000a30170ac8072045540001808001fd00ed908042080013300c93c80240807655001cd48086246ce8006a081c6df00012c805c080e753006d7c8012080145900b1f884d814e218003008000c708002c503d1e9000cd151a0004410cbf80052080018d01ded480440c0d81b0000048006080071f0a56a08024,
  0x3a00c016c080065b04b33c80740806553001cac80b4033fa4033c02b07c0064080392300162c801808021a1030d748074080727100043481780822af3000204802408075e500de6c807221481800bc08325630000808058080006b02b6b0815e08128150039448090180000d74d674808808001c123b11c805c082bd3f0006d4801e08008271d89d0803c0804a7d02ec28802e03e1e4000608006a1ce4150806c07687800a2080540d0005c4819a0800151031540801c04b048000c0f1d70002c0df388003408178510004b0803e080ad3f00023c804816a7dc013e08003b9be1368826e0366e401d42c8b6c0098169da400ba08008590d6600803606c40c0004080134f03dd9480540fb12400240807d3f012054801e080314b036d2080742e7e78007c08077410073808020080014b0150408016080af2b001e9c80da0800ef90687e0802a055fac004e05fd7000301cd8700070,
  0x2422000a208025f7000ebc800c080336700045480180bc93970000048004ba45540026080164f0026c08040080232f0303c080260313ac004e0f04d80028080050301402880b60804b3b00031c80f008113dd00023c814a080064d0085b88148086863b0000788036080526d02cb7480180800be906ebbc8032080153700b488800408002b301c170802a04ff14001201a4a800380866adb00003880de08beead000014802a08019a901f418801008032e900295880140217d0002209fb4c0024082caad00018c8050611dac0028080017f030954800ed94788075a088daa300006c806e080011939c958800a08023ef075a7480442a717400ac08003291b82ec806c08001913dcc2c800c01f95c003008003f501fddc80200fa2ac0022320ee0000c08004b1008fe8800e06ea44000a160128006e0811a3d00247480420469d8003a080028305cc94801a080232904aad0801c08009710254888062,
  0x8002b3016e188020080a10500366884d4080008302e3d0800c0800139080016f011dc9002808169030019c88020080089f0a62088012c9223c0016084a0b30001388012080007102ae7c810402040400042f59ec00180830e510001ec802c5f8b1c001616ff500032080286700fe14831e0806bdb00031080e40800083020968801c08006f100afb080600800125037cb080321776dc002e467850003c03cca800140804d830009b080040812d910001f880121fbd740006048408004808000bf02d25880020800e75617bfc80d008004cd807b7c8012159cc0001e080002f0ce8a4802c08026ef071f6c839a08226b700091880180802185036978802013c108001c080b4c70014d080e602ef940046080d4a5000648803808002950252f8807608006a1002994801a07a6080466080187101e1bc80386acf0c0004080247901331480062f2b78000c7c1d000062080026b0083cc80b8080058100417c8056,
  0x8d54e400aa0806d610009c88052086dfaf00003c803c0231cc005008002e70109dc800a08006ad4ef408805408017330009f0808c47cc9800be080934005008016b50051c4800a08001d3080045d01db9900060983640072080a2a9002e38800608066c5004f74803e07e3d0000c0462e80010080016710033880782865180032267154020a0b4a10000622bd9400f043eefc0196021d38045c080284900aaa0810808000c52c40f0800808007b509e8c080780800d4f002c30801202ecfc0046996060005c3d2878001c0809e5f000870804e080014b0bada480201cfbc4001608026c9000df88044080356f00406080120801349016e448004b05fd400a86665ac004a082076b000070812c0800bc3003f68804608022e1000ffc801a343c5800160802dc70129fc80d408061e1002354804c023e7400960800ad9002b2080f00800af387ff0082840e6f080010,
  0x3a8688007008017bf000b5880da080065500610483ca08003d10455a0801a080725500022c800a13249800320808bd5002f84808438fd74004ed1a0d0011e080085d2ea724826c6b18e4001808017770d895c804c080e87500177c8006039cd8000808000e90153e88040082bd800380aa2e8002a080240500085c8012080017f84743080040807baf0008288044084ad1f000320803612e63c01140ba1e4001608000c1024f6080305a4ec0000c0805f7b005bc8801208098b90001a480a408290cf00009481c80801a03006b6c8016080d3b100210080b003506001ea081f4770007d4802a0804e05006888802008008e12a21f8801c080010f110d00801251330c0002031d08000a0802ccb09360c801e5acfa800c20803aa5000dcc80b4dabd3c02980507fc01c458a71400be080102b10c72880020836df700004c801c42c69c005011e39c0028426a440030,
  0x800bdd00240c80660855a150002d08068080a8c700bd20802208001a3c611f480cc157cd40008085df790000dc802a08008c30078e0800671c864002e081551b000198807e0800b1567a37c80c803ef44000c03200c000601c538009a04224c004809990c006849cbdc00d208092f30040d08168877b400022044e740024080005305d2ac802a12eb20002c7401e80036081314000609958230000108018101de000b83531f000140fa5b8006a08000f103c0cc801e725a780024080003d0c90f0820c0777e80178d8a488004208039ef03d6bc800c8ec6740014150304010cc1c2e4027e08340070003108070080004f080006510fef1002c0a66480010082db89000258800c01d520000202e2ec0018083df4300028480540800f67008164800a08006831dd9f080660e3004001220b74001680800b933615908014,
  0x8001990f9068801288b1fc0022400d7000120811ccb003c9c801208002c5021d688018b8c548003c0800223008b20806e080059300757c8078d1fbfc000a08000e5058740808c08016bd00537880586b2098001408165b30000b080f04cec50004208a424022608002a506636080840806dcd000e88802a06e46c0008080094f273fbc80ae440af805289addf8001891431800420835cef0007cc803c080582b0015bc800608001cf08001e70900110016080004f04ac1c801a0894d0006ab24b740012080012508003b901a3b900420800805010674802a159d2000022015bc00fa1a70a800660800151080036d00c99d001a08011e738a8388004080df2b00012080440e55c8003408030e500ff9080b008043690220108004084454b00010880a803eb3800f808009e30048f8801c08a4a350000308006082b7e70004bc80f008006df01e54c811485db44005c0800115d2d1b482d04cb6740394,
  0x4149000120802d7109180c80447d83e40046b5c3c8000208050e3011cec800a210fc0005008005cb00a5a08034080236300169880120800d8b00cd8c8054304344002471a1ec024e081684d00075881ea154adc02ac1a5e84009c07155c00c00824193000cb4800265fb6000420800ffd04f2a4802a09f0f2500000880c00801ef700206880420814fc009007142c001808eee8900004c8040080080f0020348002080d5c70022d0808a08030b9003a3c80ca2f8f08004e74f58c000655b5a0003202b4d4004614acf0002c3de62800a008009350fbc8880d408002f50349f080123d5d04004c08005d50037bc814ca1570c010c08000493185c480de70177801e80ac00b700000883e292f01c003008001bb904b24800808009d90265cc80641e5a24001a02c5b800060806e7b00646480360800a57001f10802208005650083c4804a,
  0x3bf1c003c080013900fa74800608003d700ee208026047114002208019b504ec30800808e58000183ba85000363f20ec002a083600d00023080120dd2540024080134508f7ec801008cfdc00020800971067000804202364400100800acf1d754c808004e2d400b40808ab5000214808428d644001c080025f080029501095d00140815f850004fc80760800b8d004ce08048068c7000625a4984000c4ea424004201d3b0004808154090029e080d0080008308000ef1fde81006eae44b4021c081500b0000ac8052056478008c33257005f40835b21000278801e0802e5b005594801c082bd050002dc805a53a4e000027eb4ec004008021c7006dd4803c08089630024848078076344002a080a8b5000960800269e17c001208004e1050ac88082851394004a1be9200018080049d051d7080340c8d480030132a38005408025cf01fb008078,
  0x416cc000402811c0086080d0c100023880220800eb7647bbc801208000972df00080f817ddd0005e033e34003c080428500a16480ce080c83f000340804c0800a63d55b688468080105156c328843a0b303c003022730c000c4b48dc001c08002590086dc802608004c71d6668803c049f70003a08035ef01520480240800ceb014a84809c36b49c001e08002b3371040806c0800e170095e8801434b7c0000c15f6f8000c0817f00060080150b120670805a03e3fc0072080315d00404880eea6055400a808008ef003dec82462eab8001380822ca5000f9080a80800b9b005640806e53d0a4001c0800e0904373480500c75cab0000048048202a24000408006d91512cc804a0804b0b0030e080c00801cf9055be0806408058ab000bb8800e08063b301051c805a080259f0584c8809a0833f7300009c85340806845000294803e080014bc49130802408002a5006ad880ba8dd7440028,
  0x9131e0002e0470ac00067c174800d204f44c00741edc3c00ee0234f00114080606b00067881800d1fe80320955d7800b40801bef00e6808018080013d0720d0803a08017bf012e948018b4804c0032080325901d04880820a3cb7300000c803c6a3b54002c0802a89048a9c8024085bde300004480182bda1400280e97fc001e0824d63000210806e05bdb4002a0800151080017b00c4410028b2bab0002a5d4d1c00a208000952c6568807408001d3023230800a0819ab700030c801416a92c0090019ef4014808001610bb644809e5c7e48003c080047f003a70807c083ffd700004884a6080fe1d000ee4830c1021e400f00804bdd01eaac800408002d753112c80180807c31006a5c80120800aa90453a880182de568002608002e3071a44801008001155fe0bc800208000670566088004045ff000d8080118d008160800206c88c002a081741d001d188006,
  0x800067062e508042080544901b63c800e0803995000fb080700801b310460b0800e41834c00400800ed51354748002031a90002e08bfec004e125388002c0800b4701358080240800dff04ec58802e080016f0100ec801a1f03d8003a080055d0030e480a40afbdc004e080002f0c4c7080968a5a5c04a808059750030b48008080395b044d2c800411e59c000e0806f650006208034310c6800e40829fe100015080740806539000cc8800a080421f03e484807251fb70000e1b70f4008e080a59d001b188050908c6803fa081fe4001408006f712f5ec801e080ae59000da080100800c7711ab40800e080159b004cb4803c0801e49008a2c8010866d2400486bf79c001e0800035080019905eec1000e22a104001e08001bb00da6880780dcc1800100800e87006c48802a080060737148480e442822c005c081533b00031c80640802ff500a9a4808c08006cd03fc5c81840800f25053a0c803e,
  0x839abb0002d8800a1bdc2c000608020b900f078800e080008905579c8018087d44d00004c800679e80000100802e250050a0803c08023f3018498810e248fc4001e08002390c3870800e966fc4005e0b64a800740629b0005e080057712795c804a02660001ec65a538057408000531539c080e008002d7032180804204199c0078080018d080048b02be45006c0850be10001dc802e083c0df0002b8800ea11ff4004c080c81d005a0c80060801c9906943880021f97b4001c08001b7488ab4803e91ec2000460800e6b14ccf480660813b49003bb8806808054c500c84880460802cb300c474806877ee640006038290002401d638003008024290981b88016215ed400565aaff0005e05844c00120801f9900f810800c3249d8007e20673c010e08001c901824080323185e400d208ffdab00002883a608013eb31961481ca01a7880232023bd40102,
  0x811ec9000658803c75fa40002408000bf0800175028a0900b4163c90046ea3529c004801d564002805430c00901c1acc00560806f2f0038d8809c08bd300034021c180006080051504f4f480ec08024df000afc8046da8278001e6ca29c0026562ff0005808065a1002940802a08136db000234830e08008830074f08078be8d600010080003b08002090954c1002608014712a4c9c802e05ec98002c0800c9d01bc40800c08036e9000c0880300801fbb003ff8805203d2fc000c5f37e4015c0663b4001208003f505ad5080600319b000f008001b10800233093a51038c04d8580070283c38002c9ed3400024080b11f001048801c08366490002408044080f865000488812004e6b8008e01d5ec0174c5f34c00bc0507bc003c096a507000014821a087875500009080020800557b14f54808a022598000a0ee29c000c081434b0000b4804a,
  0x30840c00081057b40034080d8bf0057548012080018508001b104bcc10030213ae0002a0801ca5000804807438d8b401d81bf1d401204183740192d827f0000e0800e210ec974804c080033b07c68c82e8038184024c0801a2302469c809608003770dfa88803eb1ff3400586a72a400200803659001a5c801208020c300e78880340825f6d000150801aad776c001e08007ed7a3e6080c60e0764004208000b51b02f0803a0e1ef4009c3ee9a4002a1761f000440800abd6ad6f8800c089b423000050800402dc1800fe0a043c0096080005908002570d900100060809caf00041c80360a28881000008801808074b9000ea88058080fc7900016880a8083404b00037881bea3e8fc01a208005cf2ad698802008044c90034288094080a8050004508002c2ffbc00540802947007b7c80660807d390002f88028080001f080003bd91e09001e082be7900030c80140232e400580800035080009d06ab3d000e,
  0x80349d0037b88004080ed3d0003f080420800dcd029e2c8054082407f0002048026080098f965348802a080a4d10007dc80240d4dd404d40820ab300018481445a163c03b808758d100012c80628259c8002e08006470035648038a6039c003c080068564cf9480460251e8000c08042290007b0800c02b788000808100490000e8803a080909500d2b48014080b37d0001cc8054041864001008000df08001af01953d0012025a40008610950400101be304009601cfc800023a4cec0048080226704f07c801c08005d50556a4803008032f300302480b60810d3f0004108186086614009402f3c401c40814f5d0003ac82100c36bb3000004802e0800a7b00865881ca1362ec00640a059c001a0800cf1011348801031408800300804963000468818c0810da5000450816408015110b1cf8803a08756a1000114803806d29400c02ec4bc0066080187f005f3880420817e43000134804c,
  0xc4aa14000a8a64b00006080042d0056c4802408024c50063fc80146389fc000408053b90018cc80201c3a54001e080035b080049d013ab1000c0801357003248801c0800397402900802008000ef08001c9092e41000c08010730b99788004080f9b9003f60801889d1b0001a81ea9400180800b0300244480ac0802807002e748006020aa800480800959007128800c0804739013e00801e084edb500006c80140bdc7630000048078265f7c038e08004e100ab3080800736f000a20800c9100610480221d58d80038080247907986881140853ccb0000508096080684b0042f480c608003471db1c8802207aeec0116889208000a0770c4002a08001a501f560808a19187400120800419004ba8801e08097250011c4800e08045a30008b0801008021fb0058b0800608006b9960edc801e08039dd001ed880d20b1dd400620800fd3041d808046b5167c004208003fdd47030801e081b40700009c80367435680038,
  0x138c14006cd863dc0036080183501e290834810d800038a08386db0005b4815608010250073408010080008b086ee0800608001a50c2db4800608008ad016e1880262675cc00100803c8902799c80060800c910a34d0800e0816f6f00149c804018a62c00142b5e0c000a08035e703fd38800c080205f000d20808a0a2504002a0803925031308802a080cdc10003cc80844320b40042080179b0244c8801e0800d8d01a07c8012615ac80032080713300691c800a0800c8981018080323b72bc007e080014b1daee08064098cd4b00001880900801ef70d4f88804a080a55b00628c80ca47d9f0000e08009eb001814805e0800eef03343882c40800e9b00e9708026080095f02ab3c8516083bd4f0002f8800a0800d79041dfc802001fa0c007808002a5a7ff74811a0800277007640802e08d98d300003c804e080036d0201d8805a08d710d000024801a08019b5051ca08042080093504bd84804608027a70013b080260811cff000e0c8090,
  0x8023530006fc800c7a736c003c0e5d1c008469984c00382d811c00040939840048080051500d6bc8026db0c8000847daec8003a08006c510cadc814a024ab0015c084437500025882d8080d21f0005d88006237f5c001808010a5002b6c8022080aabf00d5188044063b0000462d4f7400260e0ff80046149d3c00380800af1158bac8136030b4003de022b6c00440810843001034804e0893e170000a0800c0fcb0800640800e8706c300803008009eb3b24a080021d73dc00601aa9d40004080013300d98c801a080032908007b5006321009a0800641003594807e358710003e08035ef000974801608018fd000d68800808011fb33be188016080669b0099e480de0747f0000808143c300034080f6021c3400429fdcd0009a08072d7009f548002080011b0132b880300895b8000c02d6e0001606e7fc002008022090d42ac8030,
  0xbd07a8001201a73400e85f679c00020800a21272f0080ea08079b1016dbc800a06d458007e0b2e8400ba080095500afc8807808061c9005d488702486edc011408e432500003c802a8b8c1800020b5664004208005570217f0806c2c2328005a08120f50049f48048078c94003a080078b0061e0803e0fbeb4001e15c278003c085a58d000050801c080006d3cc67880020809f6100305c803043b8740078076f4c005a0801b23001cd0802808029ab021ba080380801567005d10801c0834343000138803c08004fd0b6c40801453e6b800347b57900024082fc801584e2338007808002dd02c43881e010bf98001001e7f8006e0800a3d0044fc801e08133c7003d9081080802033013e408132080258101b7248202021468000802ba1800100c3dc80024080c12b002ca08060126ba000b60802b3d00775c829e0704e80006,
  0xa72f380066093198100000c808408000c501a6dc805005f1ec05bc080015d1b524481a60800923078d1080280801b9d023e20802c4494c8001008040a300d2a88030047fe8000625a7b40020a810c400042d1a94001a29c200004001bd80003c0800e2104e1f8806c0800949006e70801a0801a4d01fdd4800408002a1080075700771d00266d1348003004af98000c6d01f0001208037ab02131480340800c31034cec803c083ace50003fc802a08005510156d8801a080069d01896480725074c001a40805dc1004c2882c834f7b802ba08f464300001c81320800bc3001c10817408001e7b81758800a080305505eefc808acc1800003c0800bdd004d2880240804fa5000e408030080227503cba0800c0249d8007208133c005c0803df3001c34800c052ce4000640cac80034b531a0002a0d23cc001e141510003808000951fca608004080954b000b588050,
  0x801f0d00e7f4804850a3640096046318001e082619d000164817208027ef0335e882b808004fd00c9488068080028101919880600801145000f6880820802f4b03a2e4808c963c4c00824c2fa80018032148001e0803dc10204e4803cb3f604001a0807d630057b080600851895000130803c08001af1572f88018c1c4480024172880003a0e352c01700813c1500058c8082080378d02e9c8804a08053f5009cac806410d7fc001201b4c8000c08003c73bbbf0801a64204403cc08389bf0001e482587edad4002e08084950051d880d80800a990024488068080020932cf68801608008cb067d7c80720800bcb07ac2880b40800a8502b8c0803c195fd8002408002ab028500800808001b108002bd00f6d1000608faa40030080232700088c809478b694002a020d48004e0800c5b002db48080083a94000a026da8004202dd4400780bfae4003284a880004c,
  0x8091030028d48012080010108002e3010e31009608003a901407c814c080824f00a6ac80760800869007ce080b4127d2800083d7818001c0801e3d007b30800e0800815c7e1dc801001ca7c00063238c8002c080a85500025080180801ddb1020e0806008004439c7fa080283f69f000d80d8420002c080055d187648802208120b3002c34802411ba040032316af80036080035b009bcc804e080128f1b80508012082c74900019c80be08002f5007290812209278f500001c80701b9054037208321370000a8815c080110b4cf590811a083d45900005480980802f4d000c0480062452c0001808107770004d0803c07b87800305b5e6800700836d9d00031881467e258400123ed748005a2af8ec002a0804e9b007120803a0d998c001a0800949004828804608c41ef000024804e080881900045080c00800f250585908026080abfb001534802e08001b718d278807a08039cd03b6148058080014b00aee48020,
  0x11cea8007e080b49d000344803408db9400802863fc0006158368009aa13e140174080110505814c85f408054910009548036047e38003c1957b00014080e1710011d8800c08669010000508040082a7a9000090801a3c148c003a1e49f800020811713004c0480124f4680009c08095090007e880280800443012528801809c64800020807ba9001fcc8012027d6000783889d0002ec7c0ec00080802f09008aa4801e08000650ed3f8801e080a4ad00172c803c080b4c1002bcc80067c2b1800c4167340000805ecf000060802c69005cfc802408005d50222ac800608156bb0005508048080c18b0001c0803c0804159021848806004e32800beada09c0006230100000e080838f003fa48090abf56c001c7a8c44003c0828fc002009404c00960b56ae500000880e20802b3f00075c81be254f98032e086d87900015c818c,
  0x80690d012fc8805e08003a9029db4801808027af011b8c80200801a87045d0c8046469680001a60548c003a54202800c008000a3080017501e9d900780245b8003008017c901b7988038080d6af003a8880129b2dfc010006663c002c08717cb00005c802e0800115018cc0800e08d31c009608017f5000a58800c0809a130018a080d20800b510fd5dc807289174803161f1304008405db4c000c0800d0363af5c801e0932d00024092c607000018803e0800e35006784803a08035990005b8802a107bec0174080204d00b4cc8138080072700afbc805003550400360800137037720805408098290023d8801e0804f7b0157c4800c08012af0016ac803c0853e1f00029c8060080002f08000650771dd0058353b2c00920f18980042a57d3c0016a54908000c0939c9300003080141377f800b808016b502da088126080698300386480c80800ed500e144801208000b505dfe8803c0800e093a0480800c,
  0x80ff7100027c80f208001f310ec58802808a13800665fc40c00080f5e4c0252028658025e0801c09014834800c0800fd1002d7c800a08001610836a0806203efe4001e3039a0001e080e37d000e9c800a080142f09f8d080300807e6b000510804a09390d500002c8076065e50010840eae000e401f57803e43adeb00018080a8e50004e0801e08dfb400420800aab0181e08006080056500552c800808001df11824c805a1b299000240801b9d060a58807208006b9742f2480700b78c4038c0e434400340800ae500384c808c126bd400040de5dc0002080050b04a06080180299b0004c083157d00025880020268dc002a0802afb006d408036023c3c000c047d4c005408076db000704801e30609800280426d8004408005511a0480802e08006ad03c1d48494080035903940480a01735a40062081be690014a88024080035f004210803c,
  0x1b15005040802807000c488056081c4a10004cc8006a33490001c080141b0177d8808c0533000042080a9930002ec8070080063d0ddb448026dbf8f0004205938c0012080026918cfc8802801bee8003e085f99b00007480421ce328000a08010af06f8c4801e08003a1095e98801834e408000608007c902a51c8026080008b08000e56cce81004c08036f707d8388024184f20003e377d04058816eab401c80800dc75152c481181ca1fc00560800883008318800a080391d01f37480544b82a4003003b16c0008080056500321480120b487f7000008802808002ef08003fd007579000c032370000c1fecd80014229630002e089de4000c085f3d100003c80140800557002e0480ae0802173005798801008006f1005028803e06432400460801b25002070812870edc0035e08002b3020ae4801204e4e00038080328d01391080461835ac004e6a2bb80006,
  0x80032b0b67f0809832a64000160802e85000ef480560800c8909d9a8800609daa4001c080059904eb64802018f0f4004216012000700800011141c0080b408008cb003be8800608019cf0039548036081ceb50002a08012684f0c005c0810f750006ec80760ea3a8000808001390aa4c880a00805d6d018ac880de08001cf027ccc801e262050005094fb10017a0808411001a5c867e04538000180802ce3000530800a08000a3080016701fe0d001808021f10025ec800e0a369000120c58b4004010000350980dc800e08083210046108040582270001e235e5400a21b20700030080064d506490802008012b30099d0803c0800eef015a4880180801f9700135881129b187c0042080002b080002f33d2c10042080017501806c80060800d810417308002080710500416c803ab7559800080ae5480004080161b176ee08050174880002e412824000c23ee0c00a208a87a9000018845c,
  0x828a57000840802668ec64003c080002f083f5480ae24ce600012685db4001202924800542428d0001e0825bd3000194804c08003351b9b9480320803745000a288048080085900ba98800c08013272bb2f08024080038b021fe88052080ae6100087c804e080e455001338802c0805d1900d1908060080413b0003708028080009508001a30b8ce1002a081c38500096c8014652364000a080300d008df0801a0819f150023a4801e0800ce5699f20800c080bbf9008278803c08000d301a1d0805e080006b3d8c9c802608003f50c59c8801224334400b8095533b00000c80d208196b7000090800e08012fd001f3c805a098fc00024099ad8005408003d10087d0800c080138b12b03880be0ab48c0036021330000e0800761005d7c802a6e06e00028063ab00062080175d0056148052029928003e0800301004f34854c080250706758c81a849cc5c004e070ff8009803812800300d0e080094,
  0x3ca62000180d053000ba105c9c000698b530001e381bc4001e08019331bdae8802415b670008c08025f707e428803c5321e0026a0805ddd00082c82ca0800d810208b8805ac5d6bc004c0a014e100000c802a09e4a8000c100002f4deb008038087080d0001f080040800e27010818803e1fc31c00f0080c9b5000de4802208004cd860ec880a20c321c001e0800b3f004038802a7c779c007e080413303c64880500a62231000008806408440530001508276080003b5ea904801a080229d0008f08006080015d036d94800c08372dd00004480460800f4702c16080120829f8d0000b48014da1ac4005203357001020800a61019f8c80200800cb5080e3480160800047080010f0e658100bc081702d00038881cc083f10003e080344503bd64833408002390ee16480fe0813f6d000430803c08051cb00d94880ba08003a1011234800a0810f730006f080920800dfd02795c800a084f38b000168800827a8380004,
  0x24f3c001e08107e70048d88014080044faed700804675234c00362502780026cb4ea4002a0428a8007e0812dbb00013482be0812900462080067f175a6c80d27abb5801560802b3f004c24804c16ef5400083b6fa400164bc91800181eb3e80018080385302fc28801808dc2bb00001880a2050f1c003037ade4004e0ad4a80018b0818800240805db9005640800c14a49800260801d391a0edc802808003dfc14f1c802601fb4000400815ec50024c08002085f76b0000ec80585d914400200827b290001c480462151c00102089c29500009c809608001fd00d590802008001cd0800557010191006008000a703bbf08336425614017e0802d0700088880e00804ab100ad08812c01c19001c8028e8000041381c800020dba2400160804121000498805a11e9bc00505bfdcc002a094497d00002080280806ee90129f08018,
  0x1b084000808324f500033480840807a4b001024803a35c4d8001e0372e4000e0894df500008080b803aa10009c0800fa7002298804e080024b6bb89c808c38af8c0100080089f001cbc8002081663f00082080463f6dbc00120801db7002a90803e08049690189ac8058075edc000e0a2dbcd000008800608002a509f76c80463d1b5000841a8998000c082505b000f9080080800851099ca080184a29d00082264f3c001468357c0040069a4400a245b640001e08024af000924809e01d27800343501600206080089b00ccf4844ea9b16801d602876c003c080075506b0448018b9c5b400428da7200142080004708006bb04f05d003008004690761c4800e0800be1122920801e07edac001c080010f04560c8002613ec800360800a3958cfe4805e100001f0e0dc080740809da5000ab8807c150f60000608000c1013944805a08000ad020e20801e,
  0x54fda00088080d4e7006210805a0802e9300233480c2084fefd00008880c402ae10019a19a23400400804f910221ac818608029830116108126081d4cb00054c8354080055700d3ec800e0803f5900520080341ca9580020080ab0b00c77880300a5988001e020d14001e4b2a80004e06d2d400820800a67004260800e080091d0100348028690e640002059210004208002e70119a4806408002e329886c808c0260d40036080089f0372e0803608013ff00335c806a080013d076560838c0b1d88002a0805e730009a480280801c4b0067a4804a08012b900fd30800c080005302d8488048080030100b8a880663b93e40054084d1e900034c80420804bb30006708006080d7b300058c806408006071c72bc801e08000df4cc3e0802c425e480364660cc0002604ad1c005a0802821015f408018665b90000a08000bf1b94a4810a353978001c08020510bd5d080ba36b484006c,
  0x2d3e0001c09ef88006220a224003a22ef30001842ff000020080029505f5c08088080009d02ad508036089037d000054802c08093a700043c82b6080044502a18080ce081551b00014c82f82b88dc004a121ca0001c2e1aa800140803923007d008022dc1c4c003c0804c1500267c807204c620016e0b199c000809458c00fa08003475aa380806e10b6f400422ae9e000900800aed034000800a0800a6f001aac807808000670683dc804408000b302c68c80ae5a2db8004208c83400c60801bd700108880700800067223698806e080005908004490606bd003408000c10212c4830c08081af00e82c8138089fc4001e59f3a0003208121af0035a48054039fec000404f89c00381b68fc005e0800745063120805008008150097c0802a08006551dd1cc80360808a5f002d808048080011508001c90365b100365673ec000a389f7000140802975001b388054,
  0x59f884001217e2c8003454eee0001a0a2bd4000408070ff006864806c080e29d00027c8056085485f0000e08538080033731eab0824c0800a8b0deca8802001cb6800040800f4f03c9f080380a0d60001c08068450240d8801a08005bf0cd84c803c080120d00719c802a08003e5004448800a22cc5c0044080b3a500014c80060b3bc0000410b108005c08001e70e7e00803a11df9c0002072358006c17227000060800bb705548480242dbf5400040813a1700089480142bccdc003062390c0052357378001a08100ab00017c808a0800e7511bfa08064082d4ff000288807401fa50017808000ef0120c080e6080037102c09c859417bf5400780803581007ec4801e0800c117ffd6080cc0800097d641f880100800b111d99288014080031d00e6c0800c082a8b3000848803a08003a90ad15480360942a8002408000a73aa4008090080061737f4a0800c0804e0b0005888014,
  0x800e570092f48002030d780096088b11100004c804e6d89e00094021fa8038a0841f4d000054803808242e7000c94801c08029e900381c8042c59fe8002408004b10087f080b4c33138005c01ad70003a080002907641c835602651000100800b6f269490800e080d415000fa48054042f1c0054080199700778c803478668400ae08001150919e080b4036438002c08018d7008f60802a54550c001002c5ec0008080010703829c80ae080008b08000c51610810084080001f080040f148589002e080b9d1000834800c080017f0d4ff480801ea94c00ae382ec800c40802e030032a0815c0374e802360b89c400300ec4bc0016080128f03ec7080ae0803847000e04801e04c84801bc30ace0002601e3ac0066080371b000ab8801202272c000a0800047080017f916d11006810fe40004e0803a2700075480ba05789000180801c8b008500800625c8340024,
  0xac2618000c0800377009ab0802608000e98513cc80520c4fe0003c0801bf70063d880cc08009e300729080681a2d80004007b90000bc0800ae500e2b88424080001f14dfc080480800f7f1c7850801a04e284005a09dc58002208002d7005fac81144fea14003833fc7400a80851d9100004c80880a230c000c02edc4005414c2a4010a1624e800760807f150015e4806e0484f0001806b840003a219c24000c08023530234b4800204cc9000cc080037700d198802e08000f10d152c80ce080008b08001b107fee10292080775d0119c480c007380c02de08002a507acc08180080a2430007c080280f6990000e06262c00460675a8006208045bb000794804037011c00c806748c016e5fb928002a06b39c000a080fa990014108008080004f03b42080163c77f4003c057ce40060080107900fe1c800c0e2824003c,
  0xb874cc0044080289f000b2c80461c8db0000229ac8c000adba6680008080016f04c478807c055ad0009e01b84401180803d19006264801a1d23f000160806e1701e03c8002080307101d260803c0800bc3008e78800c0800133013990801cc13308006c0801bd70030c082000804dc9002d40800a81ab240012080006d08001370353b9016a080038f017254812c081ba3d00055481de0806fe90005a08008d1171001da0802225003de4800602597000d608009a90339e480268092d800180883e6f000068800a08001e730ff54803c0eaa2c0018080194921fdd4801e0812db5001230800c08002d76e21e8804808000b32925a88110080250700132882d4080018d00a7408024080cff1001c388122080036d0b422c816e01bc38000c08013d500ca4080589d5210001808000c115dfe0801e081352300087c8006082e3c1000078801817182800c81cd4980096149dac000a080122b004c388018,
  0x800f4d00138c80de08002690800935005ee1014a01b09c002c08739eb0001348066080074f07a008808a08566f50002b48018065d8c002e52c66800b40800bf50070e080365f0cf4007408f86c001608005db0497a080aa01bd64002aa00c78000c0896ac1000020806a080035500a794802a0afb7800302cd648002c08128a10044808148080001d08002dd14f49101640490d802520cc273d0000048186080015b075dd880c40840bbf00015080de080226702f9f4800827afdc001807ea24000c0c1f4c001cac652400023faa6000040800425b0a9d8805c0800c91060860803a07338c00560801c81000bc0802808000350480f08032080141b00824c801208018a7000f8880640b0ee0009608003290202448038080597b0014cc80280802b4f00090c83ae08000fb03b448804808203e70001c8820011576801804fa69800a237ee0c017e1a0d780092088c7a900002c8040,
  0x80023301e414805a08155030001808014080090585e90881ae0a293c018c183d740002080098f002620800a02259c003008002e70992ac82701bafd40486a9038000120800065080046906573d003c54435c0056081434b000d188006080143b0747ac8022080035b02d9a8801a080014b2572f4803c080002f9cd3e4805a083d6250004888012474ae400180800b7b01ce6480120723d00028080055dd07640800e72ece4003a080085d019a70801e27e874003e8f3af8009c08010f3001540807c080c719000138801401b0a000640801c8b0a2d38802c0800cb304870080a6080471700bc7c80a4080048b0042d480480803095006acc8036025ed0003008019490193f080520802e970177e4804208001cd243c18816208039b30054b4823a08003a167b690801a0a45c40012080109d009f28801001b10800140812983004030800a08035a101410c806015bf1c009804817c026a0800f67001ce8808e,
  0x4e6b64021c080015b02f72484c28c500800020800ec3530f0c800a080011b080023b0c29710026044b7c001622d32800020814f2100041c80247f0504001e08046c9003470806008004fd0040708012083ffa300016c804695442001700526c001488b5ff00014080033d005c78802406e9c0001c08024cb000a988020080153d05f558806ca036f000300f889000040802c23001a5880540801645074ee0800c081d95d0019c880020811e87000274800c653f0c00a608001e78599e080202e5b2000a63fa37400ea08008e178ab0080e601de7c0076c05aa8017c100001d080004f233b1103ba08f89c9000034806a080279d0f3e58801e069bf4002c08000ad2b6cc48028080118d013c74801a33b210003c08001bb00eb28807008008290069a88020cff268005e0847fff00039c807e080033d004c20808a08001e7020c64805c080531500b4ec80786b497c0036081480f0001788022,
  0x1e1b1800d8050e980014080069d004af0803008083b1004c10800a080004708aa8c8008580e4400186730b4000427e2740042081bb5d00075080440801337019b08802e0b6e5c001a08005f300cb18802e082e8cd00099c807a5155780096062be4019c08035b705affc82e87da96c029ad6dc400036d9398c000c080031312de3c804808024bb09ba848002027f68002808950570000188056080058100ba7c803608010b10af4c08012052624004e135b00002a080481d0050fc807608004812c0c40804a44651c00240800ac15984cc8018123e74004c18c75c000e03c400003c0802c41024c288006408f440058080202900ed9c800c30d734008c07acec0012086e5ed0000588018074e180076a4f4fc01800800ceb496d048054029a24002008037f100080c804e086f680084242ed0010c080051101bf48802a,
  0x9fb2140002084678d00005080282266e000ea082569f0003248080029b7c000c0800f070019f48004084d31100005480ae61d8b000080800089c03a00801e0801fd3023564802858fc14012c5bf824004e0800455a31e80800208001df0cfa6c801608003fb005d9080aa080058f00fd1c809c085de63000214838aa6085001d4080993b01005881249a674000ae30fd5c0032080060d022900800c097b72d00002880360800469080065b0074bd00240ff17c01680846bcd00008c801c01c5cc00d2081a7370000a880200807cf700c0f88040080017b269bf88054093ea0000c10d718002008287a7000188800c01c7b0002e14bdc4002a08074e701a100800c4b274800ce08001bb188a1c836608006d9b7c28080cc082cdd30000b881bc0470b0011a0815df700026c80641c9a9400a208001af54f57080665c75dc006885b20c0106115c3800180803cf70004f88018,
  0x81104d00083480300800257060e7c852a08016cf1f2b608022083f4cd0000cc800e0801d9507100080520800047080009708e9a500080b936c00160c666000320801b65002bfc819e2ceb8002a61c78e4001e08017b90935788088080020b4a41c8801e081798300138c8006080011507a0a0803008397190002408008087910002a080051705006c80280800eed45ee8c806c08003f50344048090c39f84007401dbdc0004080083f8628e480320800c310013c0806401d7a8004e08000a3349a94802008047c3002b1c807251b188000c2a4220002203b244018c08034a500ac4481c2081375100384080c0080003d0753c084c205e0ec00fc08048cd007c14801477029c001e080df01000160803c08007c30f7d38803008004fd00bc9880163ba0e400260801a7d0f9f10806675b734004c088bc070000cc81280818895001f4c808808003d104ccd4800e0685f0000625bbec004e08001611a315881ea,
  0x58350000c081c0fd0002e8801a0def440004080296907a19c8036081eb7d000c908020d5b8d0004ecd4404001ecacce800046f1a70000608018b90b370c800e080009503e2e88058235fc800f008253630005288014080b69b001a90800a182f7c0044824e24002208002ef035c1080240800fd307cc9882f0080010f08001250b62d9001208000b308002bd08f525000c0a97a402500804369000abc80980801ec7047e048360280ffc000cd7be14000c21751c001e08000c707efd0810c08003df09e86880020800fa3012b3c80162768b80012080037705594480302f7bdc004a03c970000a051b4c004208003a100697880202f0848005a080bb270005bc81ea0801e13024f308156080064d0064448080082eee90002ec8094db2f0400029c0e38002e2434bc00180235a400740213dc00520801d1b040740801408eea6300002880700800b1b02ba288012,
  0x803f91020f4080620802077000c64801c0800bdd1816a4801e08003b900ddb880260805b490007548004ca9ac401aa08048e5001f2080380800c89098570810c05ad0802e4080356500dd30805a15ca4c0016080007f1c869080180800265010080801a08005cf012ae48054412a2400700801b25001914821208011d71e28a0816808000e90126b080220800b47075d2c8006080c70700168080d20812f83003da4816203f0a800a40800493009e50800408005d5008148806e03042400a24334680154091800011c1aba480130080111500937880660800de7066ce4803608000a30174f080240213d8008c088ed00030640a30000c0817c0300023880224832c40018a7cd840038081146100136c808e2e8a3800724a98ec009c08013f3020cc480da6e56a800ac08000293f01b0804e0800c0b034a0480680804963000b8c821070772c00cc08004bd0dec2c82d64e2d2003b8,
  0x81f2bf0000ec81de08000972e3bf0820ca07a2800460d40c4001e080108700363080060802c090307148014cb1c7c00820802065011d7881620800101415d94834e0802a55001428801208000e90800511040d35005628d0d8007e08062db006a5480c007d23400060800cf100c68080281543b0003602061c001a0344300048080232702bc0080460a84440098080513500118c80643c22a402f603c9b00046080015d5d0a5c803208015c5096fa0801803c53000220800107174d2c813a260428037009dd02500001880da08009eb08050c809a08245b100063080aa08003d7008dd4801c89c01c001e080002506c3d88060080f7e700190880240800aa9001e608060098b20002608005d102a9bc80fc0802f0900143c806c02168c006a1f57b0000608002410247d4801808022210911dc806c01ccd4002602bf700004a76e6800080846a0b00027880d80800cb900585880c4,
  0x8021970b7234802c0800329007e8c803c99a57401660800c2f341f70805c37a78800060a9ff4002a11ad78003001d96800403ef44801be059a3404307167540002020bb8004c0804c99000ba080365159f40024024f240014393d9c0006be506800463caf5c007201a6b8007abaeb04044205cdf0002c0468f80010081c14b0011588122080a223001c84803a080000d117120801401d4380016083c34000c0801ebb0225b480600d665c0006080008b06dc38803640ea8c00365a057000386452600004082c359000288800c08000b3113f408006083434900038480500800f170028b4800c081260d000f3480c609c1d0009408000651832e8803808673c9000128805ab65f9c00780802e57003274800a08006fb76056080360800827004104809203553000761456740020083601300043c806c,
  0x3dd0000c64f6d8400360488980036019e340004080160900f68480480801b47006e1c80140800287012fec80120857847000178805278a6140038080011b0800233027d1d00460800ab517716880360968bff00000c80740804e370005b48016d9999800140800c8300667080600301900010440370001e080674501cddc80d273f17000e616ebb4004c080a243001a04806c283164002c0958cc0046100000b9afb9080800804f49000cd080663bb01c007e779698036c08002a50806f0821a08003cb15f9e482605ec7fc005208001850375a8802403729000480886800008238d5000c4080215b00073880500800fd90088e8802e08002cf08005fb00506500b4080138703fbc4800c10cc2c0026927ca00004094dd1b0000188024080015d00af5080860800db7003334802e0800a3d00c468804821d2a8000c080007f02394080780802903023fd0800608017b304833c806c,
  0xb0950c0010080071f0025bc806ed3892000f0395a80005a0800cf11e9754820204eee8000e080013903e17c8040a1c31c00ba0800119033648800c080023305dde0801e080006b08004550256d5000e08cab800640800e270e77808024080009d21eb9880ae02b77c015c080e98f0043ec80962a724800080809e9500c14881e408000a304626080c208692cf0000948072082e105000a58805202f3f400ce1303a800acd237e0002a0fa4640014a3ed4c00241fa2fc0072080066526fa38800608c6947000064800c1e36f4004608003290123a8800208434400940948e4002408003716ab81c8006080bbc9000be880aa0805705001864832e0800b99002658834208009890f861c8056080fb75000368800c080003b08000c5194bf1004808121db0002c0802a0802bfd000a3480ae036490007008006f7016710800808010250063e0802408001010abd1880040804f2d012090804213f26c0026,
  0x80015d08001af025b89008808017b9010008803c080001708000e519e2d1036008090950001b08008080028d506540800ad93c44002657626000060826f6500056c803c08f9dbb000044802208000a703ea78825e807cfc001a1adc68007203537400240801d9518365c8118091dcd100003c809e080067f005c50808404ac18001608002b304df348110ad2ad4040608012c1000e7080ba037cbc00840b2c740012080010f0413708002035b5400280807f5b002514801433efcc0016080325d000888801408002bd11d7c0808a0f65ec00c040c444001202de48003a08008f59c4c44805409861a5000024806208001a308001f300990900dc075a5000780802e97062580811408b2480050b8b628001008003010dc188800e1dba84001808000b3080010d3c4e6500b20800a6300fe88800808054fd0004e8806a08022f700947480da080156b000bb0827c194468004808718b5000118800408101f90006c08032,
  0x800b992feac4807ec9c318007a082557900028c819016cdac009e927cc8000c08008efb78d208106d1ab7c001408007bb124894804e0200f00016080052902363480240328d4000e0800a6302d800800a7a4444001408a60400286d58ac00120804bd90009908008083b1f1000140805801f8f000f20809df100017c80406adf64001408290ad00007c800a973110015210867c00648edbbc00320390a000f003b84002da02cf0401c205ee7801e267acfc00baddce3000b22c5d04001401be74003613d4c8004208001fd2289448010080522701857c802645dee8004e0800cfb003b74803408000ef0445a4802a01eed0003608003a900cf84810e3515e8000c2d9ab0000e0a8b0c00dc0b14d400d202233800c80800c110029c880280800b5d010ed880440803b5f000530803c,
  0x800fa30505c8801e0800025084ef480020800829002608801c0c70b00044080061101fcb880225c2e9c0020080008b7dcf8c8054080428500ee54802e08051a7000ae08062037d7400068953d0065a0800d8d00454480ae0802975012040808e1f8f9c000c080009d09201c808c08009a901e19c8034080469d0004448060080e7d700029480020811183000ce88034080001708001cfb8ffe10026c60b6c000a080687101aa00800c0800d2d895bd880300aa4a800d270994400120b25c000080815aa50000d08034022a88000c251df0003e0bfb240024080122317f85480580811087001044800c08038ff0277a480120801e2f03348080240803ba5034ba8803c08032ed015e40807808cfe8d000030801e080346d01a01c800e08230a7000088802208004d508005c900903d0014083adb700025480880ea48c003c08001f300b91c8002043a80007c08005d1003798819807027805302a07880084047c900016,
  0x19990807400800871006ce880ac3ccdb000020801aff000af4803a080014b0111d8802619afb4000408239ef000804800601e168000202e1840076080026b0147a88026084798d00013c806a08000530b4318800802e358006408507f50001b080420408fc00020800509046208803408002870061208056024d9400180800641063104800c080152b153ba480240800f0b0349f4804e44d448004608071830022d480de080013d028140806c06181800744ba18000548024a8001e100026b08646480540802e2d006afc80e208e7d005fc08013f300e3a881ae079c5c008c43cc0400360e7a48001e847e1c002e08002ef009240801206693c0032233a08000c01afe000361fc4cc00b208003cb036ff080027f558c0006054ec0005e08000e9397b6c806e031388004cc0c8d000545db2f8001e0baa140042,
  0x800aa90319a8804c0800b65bac1b080b640ba8400060825e1100054880103674e8005a0800edb004f5c804208007c910c3e08020080352d037a2080160800e1d21be2c801e08a6dd70000a88038020e180052093077100000c8014021074001e0809bcf000800802e0bc22c000608001c9c517f8800e1774ac002480ef3400c60805deb00044880760800cbb04070480de04cb000186080883700c72c8218c9364c003484fc9c002a0802f11007d58800c081fd3f00009081e008004433886b0838008010bb3beed08018796000002e0800fb54a41748018908d24001a08301fd0001408064177528000c024060001408c0b53000068801201a2fc0036b7501800100230280044022f00006409f9f07000018801a131e94000608004b1021728801c0800d130018c0807408ef401000038803aab162c003206da00006608001750c96f4801e080c8030001588208,
  0x1bb1c007e0a4568025a080049d005d5c83ac050b2c015c083083f00018c803e06efc8005e080037700b57480262c2df00046056a84001e0800bf50308288024b71440001a0803c0100ccf4801c028b9c00982440c400280800515010ac480300800d030d9c2c807a0800e5d1f07008082080591b010b848062080013d0b1ef880240daff0003632a434007e080291100a1f880a20800737002404819008383890001a4817609ca880208049518001a0d11dc00762bed3801c2080122327cc6c811a0800fef0011d080083a31c000360aee6c000602ada800400805387002ef88008759fb80036080a4690006ec80b80802ec10062f48024025eb401142e4b2c002601fee0002208004190b2374804438fc0c004e0afc4fb00000880fa08006fd0597fc805c09f124b000014815608000bf0f9f2080660b9ba0d00000482f40801e2b01f4b48252,
  0x90794001c080262700438c8066081b433000f30803cbd84d80038505208001c0801345002eb08048d37700001e0821b810001a48012086b78b000060801e18312c00d808001c900cf9c801a0800233786b808120989b4000160800529008a8482a829bc9c000408000a708000b30c6b1d00123151980006080669700071480601009a4001a08017a50b24f8801c08004cf20b6e0802c0211a80088080812f000b2880720800511099e7c81040800fef0232dc81020800cb50012e882c4087e49d000080801007dee0003671049c00186400bc00ba080f8dd0008d080ae080892d0008648002080d20d0009d08150087118f000050802808000890800133033901004408003710065488028092d357000018801a51662c00300808af50001fc8016080017b012d0880181ad228003c08a6aa10000c08074714388001008a0c2d0000788066bf77bc0020080727100253c802203ccd8007e0350f4006c,
  0x577070004608031ed003864807e08011ab011bc8800c14979000320803bff000884800a08073930071e8800809d6780064085500005c379a38001e08008150021ac801c69bdb40320080038f08003c7004815018c080159701317483d208050350006e8801e08238c300124c804c08021fb001c4480240841ed500033c804216d3e80014080095500c67080040800923005808807408007090245e081ae0800377085f5c801e081da4d000ca8802c0800bb9003cd080280810d27003ea0803c08095390004c8805020fbb80022b6fb44002a080002f0800061419d31000e08738df00004480c6080071f00311880a273a204018008063b3008e548052080399b008520804ec26cc401040fcb24010802fcbc000a22480803b608005510881b48006080788500266080180800b8d03797080c430edd8001e08084a900176480720800d4f310ed88014d00820002e051ce4005011b5a400d2a98ec00006,
  0x8000ad080029309a4fd00d60800d1f0033f08006080158f01f19480aa08008db001c7080d6080f9250056c48092030e80004002730000500834dad0000e0803c08000fb080032b010d19005e31307400aa130ef8006408019cf0ef670801e08000df1d877c800c0804339003bc4803e08001b108005d100fbc1001c32e7b801b8181b68010c0cb880005011c3600070080008b4b0f0080a4365e28033a08001612024ac80080804cf30003a480420801247095530801208133c300023c800a089ac1b0000a880600801147004de8809008003715c07788012084a3a70000b4802602f188002808038cf000c78819408005cb00671081f272923c0036c4556000180808c8f0005b0807001c4d000c60c1164003666dff800a80847c7d000348800e2b873c00c608003050189a081200808ad1000e60800408424310000a88144081e5bf000d50801808c2657000060800608001d33184ec80420e1030008c2ec46800e4,
  0x1401cc003c0817fb300021c817c67b43403be081ab370006a882480800a810b10988030086b531000028802209509fd00000c8032c14a70001806d16000162984ac009e085c03900026880101285f8000e0dfd6c002e3140a0006e08033410005fc81a2d936800020080083f004f4080fa15ae240116080772d000e2080d0080046308688080de01abec006001d69404bc08000b50fadac805a6f5298001208abd69000054803890cd0c0028080043f1e0bc4801a080020b00bcc0801e13fed4000c10f9f40042082d63d000128800a080017f080065b00984d003685d6280020080564b011f9880a60eae3403ce034240004e04a0bc001c68991c001808079b1006024801260ec88004401f310000c08000ad080039701ef0900d2051a0c002808002410103d4809c15c3e4000c0cf8dc00d403a744003c07df24015c,
  0x87a8c00120956e8014c0800337069af0801c080010f080013917ecc90042080187100095480245635740014094a0c001c082287f0007d4803c28ec0c006e03a71800de08001f701133c80b20584b8005a09b034013ab4e35003be228c240134080063d0053bc807e0680f0000a0c13d4007e396660003008000c5083a008038309550003a080076d0027b4802a08000e9436ab880ba080188f00443480360804465005268800e866df400b40805b79000b4480480bf50400820809ab70002d080e0080013708001b700d31100180806539001ba0802a7be33c00ac0800049094d9480145a8c6c00520cd4580050265e9800280800fe9016728802c0288e0000a080006b2130b480420800d131baa888036051b7c00383e6f24002408190f7000b2c803a094ad00038080463301f580807e0e3e7c0018080042512e6cc808a1d1d400076,
  0x8019a9023f6481561a1c00000608015410e325c80140800d3d00176c809cadaac4009a085fb1f00012080d4081c11d00011880b209773dd00000c80aa05b10000f00483e0009008016eb1a4200811a0af534003c080138b00826c805e08001c12c76488014cc02b0002274d42c001e08001f3313d70807a1490d4000401f4ac004a0801d7501efe0801208759d900008c808249711800480805cc90006a88024080002b08001252a85e10006080e6b70002ac8024,
]

theorem S0 : RSFrame.seg 52999588000000 52999588996954 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410404504514515515105554111551514514554514144105055055515515554545555155544145550154515155554514415554545504551450515544555415555104105515554555555155555455555545155555504115155551555555114554555515555555115155515454555555515515555554155545554455155515555545115515555545515555154515545555145555555555514555555550555555515155555555555555555555555515555554545555545555555515555555555555555544555555555555555555515555555555555555555555545554555555555555555545555555555555555555555555555555555515545555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999587991808 0x0 D0 7621 = true := by decide +kernel

theorem F : RSFrame.finOK 52999588000000 52999589000000 52999588996954 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410404504514515515105554111551514514554514144105055055515515554545555155544145550154515155554514415554545504551450515544555415555104105515554555555155555455555545155555504115155551555555114554555515555555115155515454555555515515555554155545554455155515555545115515555545515555154515545555145555555555514555555550555555515155555555555555555555555515555554545555545555555515555555555555555544555555555555555555515555555555555555555555545554555555555555555545555555555555555555555555555555555515545555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999588 * 1000000 ≤ n → n < 52999589 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999588000000 52999587991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999588 <= b) (hhi : b < 52999589) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999588 52999589 RSData.cov b hb hlo hhi
