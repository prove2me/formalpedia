-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999966
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:50.041038+00:00
-- url     : https://prove2.me/submissions/3bfcb7ea-5480-48b2-936b-051d0a2d70d8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999966. Every even n in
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
  0x55e1c008a080015b08002bd08a591000c0ee8880012089f4fd00002c8010081a02f001efc80180846efd000174801a0805fe70004d080100802c2f050e508008710180001c08012971db0c8800208168f1000e5c80760800ceb0073c8805a08700c300003c807a080033501b29080d005b95000180800035080004f054d2100620802e3700476c8064081fd03000084802008009a39c107c8022080007f0500d0805a0494f40042bc575804a6080011909c23c84182dac8c000208014a10068c8801c0b44e0003e43da340024080065b016bac800a46b2e8001e0b0d24008a0b266800380802c93006058809c080dd87001270800c08024cb0050a8801c080048b0dee40805ab8f3bc005002114c002808015cd01d8bc80261e49900016038e8c000c1cb7440006080a3fd0028808002080c23f002a44800a0803119078e88800202020c001c0801a5101c1c480261fe2e000ae8514f415c6,
  0x8103db0001d4801a12ef60000a41b7f400060800ae70e4fc080d245e5d400140803eef02f7c4800c0801b5900692c8046103950015e03fdb4002e04a868004812f13800481ab8a800080801f67004628803c08000590e7d108052aa451c00e42a696c000e08013ff000dd8804605772c004408005ab005254801e0af0d800160800679008d0c802c06bfcc000a050ee001500800f59008100827e0801b2f041b4c802802e8fc002054dc3c031e080043f1b002880060f8d7400220800409004488802608001251353948066080024b124c308070081957900027081820816ed700033480ee0800b11040230801e07d13c0038080380b0014e4800a01e5d0000808006d901894080100800c61283920801404031800ac080035f0c17a0806c0800c5b00676880600801ebb0041888006082c4d1000294801208010212aaab880740801fa500a0d083b208c326f00003c8284,
  0x3b5c08002c25f7c0049c094f38004808010af005cb8803069fdc80026478eac0018724154006c5df0bc004601c5d80020080904300581880060815ba50004c4805e08063c10133b080864228b402620325e0006896c7d0012a080e7550038048032d1b4d8004e080010d080045502389d00160800de500519080360802627047c7c80140800ddb007cdc806a08000c72ca1c880bc10ae100046085ca400b003b2e400880e2eb400540863f2f000054802c0457340048080026985dcfc80be616f980048087f48d0000a8806609d4c401205ae1fc00068ea88000980801c4f001630801e0800fad00e024803004aa1c002a0da2a0009473468800680345c8002a5c49bc01e0080363b047da484986d838c0012022c000010038b20006008001154aa420804e6ef5a4000c2c72ac006c,
  0x800b11017dcc805a084cb6b000168800810aa080018080006b234778804e9a2b6c0036080399b02c96080780800c9d02785080f63c970400220807a650035408008aba0d0008a0801147058ad4801e08003b3d32520807c2919d8005408001c108002570216c1003808005d5036a7080600800241039a308022080417700045c801203ba480008091898002232a66c001a08001a300f320805e7a0f040236786428001801e298003a21b64c045c05d15c0264615a4400e00e77cc001c08056ad011334806208039a702799880a008001af09de18801e6f363c000295597800a00802351000798803e1c9f54000a27ff78007e5730b4001e081667b0022b0800247af94012401cd640008c1f4140012312d100054080187f0390688006346124006608041150477508006080065301f2ec80d20806ae7000260801801e3d0004c,
  0x1b2c70009281308c0016080070900dd4081200d008003062d7e0c001404b194002408010c102fc1480160801391228fa8803685430400500800fe90014a4802411204c00960275d8001c1043a000240800b23003018806801dba8004c08192d3000990814a133efc03560944b00072253394002408351d90001ac803601b638006c10d9c000460813483003ffc81a63edc3802045a30a000520804ed1003e1c801404d40400520800469007830801a080511702b04c80100339fc005008000e308a0c48010080e4400c010cca4004e08006bb007bc08014080476f000848800a0800bb757f774800c17043c004258e0d8000c1bbf7000b4080025901c27880c809008800660d83d40048b063bc007e03890006ac0800233080026b00ac39002a0928be100003c8026627538000a1ffd34000c,
  0x8165b90002a0802608188c3000cf4801603f558007e0c2e5c002667d060005a76e0040034080012508005a700c59500480e9f4c006261eb300084077ba8003a4aaeac002019b40c0088298044001e0e011800600800869001c08803c0b20b0004e33afd4004208040f703a470809644a0b40074083431f000464813c08001bb19ef9c811008005091f5c1480a8080058f8d0a04819e097a9800640468f0001807032000140317f8002a036c0402d0326c840004080002b080006b0bcd0d001a081a561000398801c0800e6b03c030804a080149909fcbc800c58e554000a023a9000300ada30002a29b014007ed7cee00078080581502463080f20669d4022608007cd0c5280802a0841b3d000084800608010a300456080d408127a3000e9881b60803fad001a5480583ed2ac0014da90240004080266906276c810e,
  0x8742bd00006081e80800bcf02f390844e0b736c0030d261ec002408071690004bc80021d32d80028080e5a50016088012080100327384c801a01bca00022080028308006fd00c0cd000215dc18001c584460006e08542b100007c80ae0e9df8009403d68002c6bf507c000c6d8c0400ac08008bd6c414c801a08013eb07b2f08046100001d35cd0c806e081933f000208803a9087b4005401e2ac00620800151010108801e0802fe700fe7483b41a242400040228b4000208002a134d79880c644d1b4006a080149f2d7a888020080035b0800977004b2900160804e1700275480a2136ea80008100002b9abe1880760e66f400260a3100016c0800abd00c498803c0803e11002cd0802008000fb029330801239ebdc003a0800455b7d8d8801e080009d08000c17eca5d001801ff8c001a0327f80522087e241000074836c346c3c0030097abc00240515bc000a,
  0x22b68006605f2c4001c0800fa70bf40c8006080022d468c48801e3bfd9c00020801997007dc88066ae487400703ebbb4003008002ab08002b300620500206d3f4c002208017cb001db8800c8d4500003602b3ec002646e1e8000c060430000a0251c40024080c7a5001554804a120040025208046d5002b1c8022ba71e8004810f5d8001aa22f9c00ea081190500274080e20800355005a3c801207cc38000223dd0400163c0228001e892d6400ba0c3cd803b6080c109000a1c823a0308c80106989bbc0014080bd17003d7c800c2d958c0046852840006c501978005401d040000603870c00480587c4002608006797ec908802208059db0218dc804a08018350022008022080224b02481c8020080c88f0003a4805a04c948002209f270100000c80b6bc9af80054080b8b70049908028,
  0x8219fb000074801029d87c003808262a9000d0c800a080019920d69080440e5e2800840800049080026b0669e1000ad1e0d4000e04c1900028b437e000441a2b98002eaf2744000e16cd20001012bb8000240807b9b005178800608148310000b4800e08010c1001f70805e080db1100813c80140816d270004cc801808047ed01961c80280800c9100a374801208004eb13f8a880180803c0d003a388032080f0ad000574815c1f4f0c018408001f77ebb5c842802d314000619f9880070080035584679880120800593003714801208001071f869080841b1728000e08017b900cb9c80ba081dd5f0000c88034266f7000380800a931c3dc0827602a41c0028081357f00069c802a080227f003750803e898414001022ecfc000c08074dd000c6c8012566c28001e3b9844000c2030dc00f808194c30008cc804801bf940102084bf9d00010081ce65138c0336,
  0x152b5c004e066810002a0801127373344803201ce38000405b830003e074aa400120da8100018080060dab7c60802401ca38000608006f71ee4dc8064080021d6d845c80060a1a18008cdcd3e0005e08003ad852bdc860808052970022dc804808005fb3536bc814e08f0d3d00001880060800be907acc4804e080005908001cf066f01000e05f69c00a862eabc011803b664007a08000f1117b308010088a973000030801a08029e30037ac802253cc880014081ee530003b0805208246b5000f3c80c8080016f0d622c80180802afb0014cc80041f3044003608018490fb598800c08ae7b50000c080141fce9800180830c8300006880060d571c000a080315d00de78809c0962d0004a3e977c0076080008b12015086a4056bb800160800bc300abb482ea0800ac1003e08801e047824003008024a102393c80040dee6400600800c2f06119480ba08027b30006f0800e,
  0x801df501da0880600666e800280802573005e3880200816d7b0006c8802e01a6c400060802ba50262808056080062f00283c805801e96c057c0803e57028ac4826c0804243013da4801608014590195d8801a18ff74001808001c908004a300895d002802ad44003226bb70000a0801e9500078c801e08d9c0006c0800b93030eb8800601b1bc00180800c7701c47c8014100033704fc3c802a080c895000170804e01fb2c002a080045d35b9408012080049d4bad8c80840808143004f0480be080110502c9b8801a089e29d000064801e080a2a9000c58804e08013af003224800cce566c01380840f270000c480700800f431a52b4827c056acc0102a563a802ca698664003208014a1000f708012080b639003c14802a9c098800100800985006ca880ba08000ef03501c805030430c005a08237d10000b080d0080113902343080f808002e39c02c08048080db250004d0803c3085a8000a0800853b1a08c800c,
  0x3f3c580136080052f007f5c809608012b939618080b6080b1bf00430c805a0804133000b2080460832cf9000714804208006830031b0806e084852d00008c81a40c1d54010c08011c30076a48282080006708000c70606310216080046909e48480080800371152d94801208024f500c2b080640800355042888804808049e70003a8805603d384006608003f502cce0809a0801f4900eafc80e4080010108001990a4e7500fc3c962400140ffd04007608000c50800257024139007408020ff001970802a08001c9009d6c801c07046400aaa6e49000840ab65800340805f470062a080240800907c70008801a08006cd0040b4801208006a300e900803c08007cd01b6c880ba240814043c04fc5c0012084173b000078806808040eb01613880a05d57a800505e395800220800b573015b48032020c200054095f78002808016d90013c8803c08000b508002a11370d1012e0800199080033b01621d00300800a85012a6c8028080130720af848066026b080050,
  0xf17cc003c08016b5006d8480340267b4000801f264002e1569f0001484dd680036081507f0008a480363bb9d0005a080296500b7c480420802e9309f5f8802e03c51c013e0800443079e60809c08029e3001578802002b4f80018082d563000868801e0d051c005e03d5c0000602f1240024080add5000b7c808c0285dc00b408007e102fd64811a08acb6d000038802a867cbc005e0aee88003c08021c11278f080c20802a1d085f1c82940800ec004c09cb37f00000c805047ac1400520ce83800020e159c050808000b508006bb017ebd001e973308000c0809dc3000cc0803204f88c000a222a9800260802a9d0016e4801c0829b4b000b4c80420801273006fc0804a080730300203c800c0826ccf0006048058080025101812c802a04eb10001e080095502754c80a2384f300080089d50005e02c10c0068084bddb0000348036,
  0x1b8534003a85c1d0001208098e30006cc800c02abf400500623b4002a01d0c000100800b8933d5608002080089f00455c80be367b6000201164e00096080069d2e648480dc080230300386481da0802b31035dd88054158760009c0802c7704c488800e09911c002869c6cc00500802507002f2482a60bdd3001b0080010f18839081c008001910800425023cd100182919000012020c64002401a9f4002008002b3016db4801c11292c000c08039bb0084e4800208011e7001600804204286c00160800313c747f0802a0803a4b009c6c80984c031c001e092a2a9000010808a154904003408001cd03b004809e026e88002a08f48c005a080686900079081660851d090002ac8168080bb3d0002f4800608021af0113b880380410f80130080038f080042d00cb89056408005b30179708020080038b043210801c08001a508003b901cd590006121af400503533140018,
  0xcb0490009c03169800c208002ab1a79f4804c54822c00da0800a6f065878800a02a78c00068b5e88006e061c540024080157f1b14ec8046080011b052ea8801208000650a5ffc80421515900032080d04f0051d4802e080095f7a1e10805408011f519a958808601b49c001608dad47000030802c18abf800600806947000d788006080a80500161c804e082e6b1000470843e080f5cf000124830a692f40003c0801a7d00ca68810a0800407036b5c801e0801763003f088016077de40062280ec8001e01e9d400420802a5f00351880e220b76400961bb6880018080166d000fd88032080175d024d348012080267b010520806a0329940002080031d005cf88028215868007862b21800de17885401a60800d0300458085e2080425b02bb74807c091914012805be8c00b408794c000425ff2c00080805fb300038c801cbcc244002c,
  0x1b7c8014608013df0011b4802e08003a18de7f080303a2ab0003c5ad7b8006c622c8000080801d3f029c908004061d580014087549900004080120803e7701b1848012028d78000a42b7b400200802881001a2c80406f05ac000e8f4b3800b404b9a0003635639c00fa08069f7007d4083b60b8812f000004802e1132c8002a0800f6b519d5c800208eadbd000020800a0800119620334824c080038f01d13c808c08093970011e4807608012b5399ff080fe144404009408009050d490480020cfc68002a0a478c00600805da301976c810c0848439000114800e083532d0001008024a84528004c0cd4a0000e08023c5038924800408016d3028f5c80660338d000320806dc300049480180833c47000134802e0800e8701614080aa2d4fdc01e608018c7063e20840608037c9015b9480cc08007e1024a4480620803b59009bd880840801fe70056f0802208029230009cc801e,
  0x10f7e0006608019a3015f7c801623173800060812f9b00345c805608006d31efc70801c0804f3f00ad8880bc0800133046780801208131290009f480060801a170096d080280800053a6bf00808a0802a6b010fec802a04f6f800443c72d0002808038cf0393c0806208050ed00e77c821c099fd403d20800035046ca080160807a9b003e94800808810c00049dd0c4003c88c7340014081b6a30001b4804c080137b0034a4807e0806c7d0060d8805a08293270006848026084305500003881b40800943005040800e0801613003e54800c0800fb5136cf4800a0805aef006be8802408000a308004550649b1001e08000ad01aff4806608001b702a4f88006080041b086cdc80cc022ee400120800101021a2080123ef22c005c58730c008a080206500263080840800115022d0880640efa600068080189d011c9081a808003d109ae00820c0800871007d48839a72288c000e0800449761368800a01fc44000e06ec180028,
  0x82401f0000d88038a0d3a800d808006ad00f758817e0804ac3004c7480800802f83002fbc81bc5d42dc0030067774003404314c003c0469a400060801421004c688020080ddc5000508800a08011270058a480240804ed700735c80600804e350018e48060186294004a39062800880800e4b006c4882f603a40c013808000bf7a1fd480ac080fcc50002648272086fd3f00004080780801a8700a250800a080491f0083c480061bb2b0006005d1b0009e0811cc50004dc80de08006a106a38880ea080af8b00022480220834c270000608006094cec007808001f30cc0cc8018024da4005601a4f8003c0807e35000dd0800608069e3004d6c80a2080157d003440804c032e080048140208005a08009ef001914805c6e0ffc017a08000590800337067b3903460804c070011f480aa08012230010d880e208008c3035004800e1218880040080019902e5d880a808001910ed648c21e4246640006,
  0x80222506b3a08002080007105d02c800c08010bb006fd48022049500001e08002cf01734c808cd6eff400220802e37000e588014027dc0001c080c8f9000258805a077b8c00202bda1c00240801a0301325c802833dd4c001ea1a9c000380800ddb01523080b808005bf007e6081c20808f530095648054a5cbc400a20800c41338370800e0800bf50017b480248d0fc406d0081f93d0006e4803608000e32d1f80802008005c90041c0800ab755a4004a43973800160819283001644805c13b5d40016080158f009af8803c0800e75004c50800e17977c00100b87dc000e7c697800180828ca50008f880ac07e030006808006df008c608024080c893004e58800a21615c00606612b400140a5e9c00480800ffb04c6fc807808015c50067cc80c003bfcc005e080017b01a82080183651300012135e34005a080164f00b748802a0801e2b0bb2b48006,
  0x2f12cc006a0fec7000d2084a8c00021ad178005a0802ccb00ff8c800c0800e271e3b5c801c4cc94400440862c110000ec800a465b280036080cec900017480140804f9100b5dc801208f4d0002a57ffec006004134400c4080790100045c804e31f578002a851f1c00fe0800de70013e8804610c824003608000fb112cb0803e0805c51001424808a0346a004c681678c014a0802fcf017a00802c87d7380036080410b0012ec800c08014bd001e04803608012470027e880d6080011507d52c80440801931161764801c0800e9b21039c802c0800cbb1fb7e480c4080402b009fcc8144027714003c080085f7740b480120832d6700016880960800713002bd48050642d3c00184753040004082d59500009c802008004630f20e4810201a50005fa081275b00085481d80812be3001284800208014b7001228803a04a7cc005c0800f4f201c44803c193edc012a,
  0x4dc40003c0dd44800261faf24001c08000e903986480020800b8902dec0801208024af00404c800a08008bd129378801e08053410105cc8026047500014e0922bc0024030aec003808030fd005d4481fe08005150088d0804c081b65500061883c21cd21c025e08006a30033088036acfe1c0016080637100264080260805a0d00052c800a77aea000320872c3d000034800a702ac8000604b4a4002a089fd97000078805c03d97000820800d2b00185480120800277070968802c08001a30800427027fd100d0026a3002c6080565f000614800608118b5001738803c6bca200034909b88004e6b492400200a8bec0054080299b005224805a080328d068f80800a4db4340008056924001224d0d8005e0827f4d000414800e08002f56c2ae081ba11da14003008055790004a483fe1cceb001d811b26000120801d350012fc803208312470001b8802a,
  0x80266f0b6a488012080259f09dddc80c00825885000c24800c080132d000e348056aea1f00018080f06b000220806a08000716a109481da080f89f001d2882063d9964017808004d562556c83660800277ce7ff080240801a8700316880720298d4008408000c76f79bc8008416ddc0036094f17300002080060805abb00b1748018080007f08001190422ed001c08019330a0c4480080849cf9000374802208006fd05c56880300860dbd000078802a470cdc001a386c30000c062818000a08015c5000fb480781930d4001408000c1016ea4804821c964001e667b20008244345400b608003fdade9708432081a3570000c4820408003ad1cf4ec82d608017e10f09388004080123113d61080120b0c4c00487e341400749e13440016087880b0000d8800c11f970002c0800c3100236880340213900012080143b1ea3a4801808001370217d480e45700e400d4a9aa14000ccd849c000a,
  0xd509800183836d8016c088a6e50000c0800c08009fd0869e88080bb13c8003608003ad03667480880800d218dea54801840b6fc0038080df3300014c80229831a8014a0804be3000ef4812e1d54f8031c0849bad0001e0802a081df75000d1480b6080224f00772080422066ec001226799800601598780004218b5000a4081d95300018880307aece8000402214000120801cf91c827c800608000831d4b7080540800d850de8b880260800137069ab4803616817000b80801181000cc0803208000e9080028301fb35000a08022630cbb68801408004cf05dda080b80800269007f5083bc0800cbb6cd0288180034978034008127790000d8803842dd08002808002e7005208800e04bcdc005804cee4002a091698003808008bf01e208802a083b3f500038c8024c3f2cc00060815bb10007c080460747240006083686b00007880860804bbb01c2c48060080055d0032148052,
  0x45981000265975d4001604b588001265745c00421402b0003e0802e7f0006a480660800e9501aed88046092a80b00002480ce3a0d6000700803217001e0082102ee7200018085b50d00021080560801f67000b0c80461f3b18005a46626c020a023550003e081c055001a44800c0800f95260c2c803608016e1041cf080060800a81851abc8076089596900004880aa5021e400ca15d950018e08a0dc000608000df313088800a0265740002080e56d000af080d068dff0001e080176301d19c801a053f8000820834781000174804e080107b35c6a0805c026e7800a808001c9080042d016799022e0800c5b001b4481da024ae800a00a30c80018080094f480f78800c080012501f2c08138328470001408009710028a8801c13bff000660806e33006804801a08231010002f08010080e83d000150813401c88800b2080667300bf04813e0800fad088a888020,
  0x5feff8002408001912b94d0802c15e4980046080151700c48c80440806d7f000244800c08090310052fc828809de04000c027e9c00160800a1f0198a88078110e08008a09c02404a681b5580052779c1c001e331ea80012080022d070e3c8002080008308001250473810046098c77900000c80305785d400bc08025e10855d48046080010f080025f090331014a2848bc00207763a4000679b2f0000c080108731bb18804804bcc8008208039bf00153c80960800883049c08802405af90000e080c005000284802a08065e3006820800a080b4c10013448006100000ddc50008032c82454004608018c1002fd082de0a50bc000a4c34400092080022d0743248052100001d080006d44a7990008051338001e0815d4500017c80de08006c554361080244f73c800fc0802c57002e9081da07bc940046cd8f30003651027c017c08c9d400d608000950319e08138,
  0x8003fd0b36bc80063e5df0003c080059f3637d8800a036f9c002aa9ec90005a02115c02cc32255c041e1dc2f800560cb1ac00283730a40056080bcf30009e0803c08003050227388046080e91500020480360800581068430800c0800053032f28800e08009f701dedc806a08015cd03e7d880200800c83007c4882ee080c5c30058948064080023905a57c80260806641021958805eae79a4001e08003cb003f00800630a1c4000e08046130077188022d760ac003e0800a8b0f3868801608001f308009e300750d00b603a28000fa8c5134001808769bb00002481b208004c100c9f88006b041840022080a9c1000978802608000711199b4803608005cf047a70802203bb7404c408c718d000074805e080422f000e2881ec6c8010006e080035f025ebc801c0815fd90002dc80080ee034000a08027e3089508800e087e6f50000a48028080538f000324808ac3dab8001a0801d7b01123480d6,
  0x800b11079f9880c8080003d0841b88144082a0d30001d081b6080986b005bcc804e0802ed3001328801002fa4800bc080016708005d101ea9100481c9cc00058080002b580bf080380801a511ad260802208001c905169c80020d4458008808003f5003e58801208016af008364803e2a7ee800040e48a0001205c0dc00500800455003f8c805808064430205bc831a0a5788000a082364100117c8078080025903fa448038b33e04008e01f45800200801517009c58802408006170146e080460800d2b00558c80180800d8b01db7480bc080b9f90056ec8336a789c001de044c4c00c60689e8003208d89c001c1db05c0020080417b00a2bc8018097b49f00001c800a08008e101af588026845944004e2898d0008e26016c000c08000b5080038b040945008a079fc8003e05cd4c00940804d2900141c81be850e6800ca08006859ed7d4804a02ef60008a13a99c0048,
  0x80328d007ff8801e0802527082e2480a208002697d722880f60b7c240014080c56b00770c8022080021d01d310807e080c019002d54803c0800e570770ac801a08000c10368d8804650a114012c08016f905874c8042d58400001408065390012e88070080a939000e28801e26481c001e37c6800032083f9c500028c801e736c6000280cefd00020080083f1ebff080a0080844f0016b0800635b254011c15a3dc001c08012d117e59c845e10a428010c0801c0900414080f20800f6b007cc4803008001c1008fa4802208004270a12c8804e08030230051cc804459c29400a0080032900ce94822a4e718000160801a2d0094ec800e080aa47009a18802801ef48006603a494003207dd980018189398003a7574dc00d4080317f00086c801008075a101a78480a20800c73005b088074080017b1747a0800602ea6c022608008c3007548807e08002d705c10c81d40860aff00006c810e,
  0x8016a9000c6880180799e8005a0805deb001094808808158710027b480541f40ac0044081d9ef00035c800c4d98b40016b38b0000260804a3900644c805a0802f83004400806008001f308002bd0137c100d208476590000448064036b7c02ea0800c77001f00807608052090254948020080045502b8dc814a080051705764082bc080178d0b5a88805607b3f4002810000079a086c8012080cbb3002598801a0807fed00d2348024021b24002208001bbc33c1880381b3c08004008054b3001db88012086a6eb0000548012662d30001404ba7800f4080017f0184e0802406da8800c8794ca8001c080007f155550808c037238010802012800a205df6400120800083151a0082260804115012654801e097b48002a1f41240054080d42f001ca480c8088bd8d00002c80360cc98003c641bf84000a08037610017a08056080013d0319dc803608004250046a880040800d0f008940806c,
  0x8001252c5cf880440dc870012410000c72490a880f203269c006a0b9370000e187204000a080079d094fe0804e04b72c003e0805b25006c6880220802303008bd4803208002230f1460805e08000fb07fd9483c8a4ba3c00520803e650030f080b0dadfb000e2080031301d00480247d402400320b806001ce53c18c0102049e8000120806a8d000c04807808001b166327480720800d4f03765880280802ee70278b8807a08046cf0009f4800a08008ad27e6d08042080033d005334802608007ed064a2080160800fd30ac40480a20800f173d4fd0803205ed14008a09244e1000028801c7206c0002c080215f116248803008cbb800280801d410228a88450c0769800560903ab900001481c03a60a4001e080233301fd70803666bb2c002403c42c004202b578007e082be89000a14808c2db3ec002805b0a400c2061790001e026bfc0036,
  0x34a64000608220a500007880180801ead0019988054224b5000420823a890002dc803c08001010810e48042043710021e0373f4002e23380800ae0ac0ec002608006f7049d90848c080aa390091e880d80da1380090b795d8000401faa000142192a8000c0801fa506a72080642c3148000c08000df03c900804257ee5c00480345e4000208001d3016c2880a003b95800d408000ad08000c5019701004cd5f7c8006c02307000181877a0003201da6400e2080004908001f32bd50900361efc84000808002691c4224810c080002f080019108de4d00c017280c014a08531a90000f083fc08034c9043698806e080b263001784806c03361400060806079009dd880240801b3b004510807007a130001e080078d04f11c8008147404003c08066b501e014803023821c000c1a29940012088deb70000b0804835ee40000c080bc45000e688028,
  0x8036230063d083580823687000b40807a0af9f4001e9b57b0000a0801ca5003aec805a0801697045a0880240803d9d00288080140802ac5005a0880420b16640076537cd80042081503d00072c801a080166d1342308010173e50001e5efd94001e083663b0007f88032080220301930c801c0800be901284c800e08016390255a08012085af7f00010480c008fb91100001c805808045ad003f0c80e0084af40006080c811001f408438080017b069eb0801c08032c9001278843408219eb000250802e0801c8b0284c480720802b3d062c70804e080129701d3ac800808006b907abfc805e08058d50022c8800e076024000a4c5dc8002a0801597004f74809e0800a21008a08800c9e4a3000160800241028ecc802a0beef0000e082f5bb0003bc803406f84c0026153320002409e9e5300000880280800aab062238800607efcc00140800fb3001c0c8066080017f012998805808007c301d448803c03f2a00036,
  0x1ab18004e08456470000dc80dccbbe0c00360800c89075d68801404022000060803d3300134c800c08015290012f480a808025010c7aec80700800ddb01d34c8120080217308e9a48026a90f40000608026ef00601480240803e81005e9c806408000c1853a7c80020801459009aa0801e836eac00240312bc002e01b9c0005608022db0494bc80400800b8902802c81160816ac30000e880d00880d53000078800e089edad0000ec807214ff1804b60aafcc00060257b0001c0217f8013858c668000808007735ff4b8809a081089d0004a4805a08000e50319b081380803a150024c0803601d9f4001401a11400c00680240054080b345000214801008002ef09584480120345c00006726d2c0036080085100f7c880cccb7510004402235800640828cbb0001e0811a025554009604b480001a080006d048afc800c08001b100b89c808420390c00de,
  0x8053410004cc816008002d7041eec835608005ad01a1988022080015bc6b1e48054354ccc006012da1c0042202de80006080006708003a104c6bd0096080007f02508080f26e507c00a80fcc4c01bc084b5400180801945000d64806408007c9006bf4804a041d2800280800d69006bb8802608006cd0120ac80584bff9c003608018ad02e830801a0800c9500271c80520801b91113898801821f828003001d208005a080002f12afa4804805045400ba08007f700ba90822808068bd0003608032034ff4009414ccc4019208014cb003db080260800d8d001d9c812a3104d000ba504ec4001a10a518001e1195f4001608005930186c080480e9b500014028f480036af8914000a0816217001c38807a019f3c00668cfb5801cc1bf33002be038fdc001203d2900026080015d2bbc2c80184d113c001e100004905216880a8,
  0x11321c003a080010705f53880680800dd32d4a78801c0792c001945e0a98001e0800fa700133480101dbadc006e2b8220002a08010fd0017ec803a08001af11578881d002d4e80010080289f001ba880180815280018081a99f000108800e033dac003a0801345104d48804e08078fb013dc4808c370264001608000ad0800175080fe90098053b58002a0800eef0011b480060809b8d009f8880941289d00056080085d01c24c810c178a4c015e35da7000e20806ff100075c820408013c33d608c81ee080cc910005a881320ba2d0f000004815a08000b30662108048958980000808016eb0016d0800a0808a5b000a8c8014b9585c0054020a64001008003590c9b1c800e0800e5d01d2d0800408a2b23000018803e0fb194005808080e100cdbc80740800709004dd480180800f5300f7848010061614001a08001b1020f3080460801d8708d32480540800829070bb4802c08007bb0088dc8168,
  0x3c6e4002a5feb60001a080044f0131b4809608004fd0107c081205ae48000d860295001b6080268f002c1480c062921c04e016cae40064745104004808004fd0166ec80180801af303a704800c372e04002c0811e5700166480120419080010668328000c08005cb0a32f080189d7160001208005292116d4801208001b120dd9880302fe848000c9f402000da1648dc001008052ff00540c80182e4f4c000e084bef300044080640801ff30b5ea8805c0803f67002fc0807c0801efd008f2880068995bc00600800233076a34801404207c00dc080b2fd00038480ea04048800b01949980030d08058001019a32800540e364000665808cc006205a4d000e8080013d0140a080126bae4c000c72b244000e0802e6f00749880182a563803165f316c024601f4a000080800db7022610802a,
  0x8001eb01b4bc8066c60cf00018080122324a080802c0586280046d1841c0038178e4c00dc08000a3acca9480e60855481000088819ec9fa9c00ae090ab0900001081d409eea8019c08062d500c510801a08763610000c4800c080c2ff00026c80360eeb08016c7df8e000482f4270000c08026f5006438808408000bf080035902fe51002437804800667153d4003c01b05401348723b4008a025898009a0942d77000024800c0a96a4005431b06c000208004450037f0800aa5e13c000e08001f7a489c080c60804a4500c1b481de022d5800202583280292357ce40372080854f0003908026131b04001e08004250f5708809404938000068483f400360805117000d38801a89533400420800b47028af080820a73dc008c080010702ae54800c6ac0cc001e0800871033760804608005cf00492c80de0f22080012,
  0x800c5b04795081f6080a9df000324803c1837bc003c0801849002a24804e50b428001401c7f000220800e2101b7a4801e084be69000030800e0811489003adc80600801b2300181c80c608000a7218dc88064022980003808012374650b0802810df40018608036f70185648032225af0002e198e7c000e080d32b002798808408009553162d0802231f98c00081e3c1c00960804f850040d0806004b7f00082080069d050e5c847608017bf03e8a081ea06714c00aa09bca8000408001256ffab080420800065035034800e080025100adb080060801a7d00602c80829f7a4000a203ca7400d8080135d0080648042081e0530001088032081ab8b000214802e08002410e7978800e080062b83718480288933c4006008011e70d7d84801811aa7400868620a0000c08008330f7918800c13247000060800ae50ce9448100080df6900041480803f86ec01860818101000418802e,
  0x81dcb10000a8803e0805d13015404811e080576d02ae4080f2080042501130c80c40803e0f00908480320800b0300ca10801608050710167c48002266440001c08115d9000168802a09542d100000c80e408010c10026ac80260800b3f002ce0802229ff34004408060df002fe480160802755000b88807a09e34400e20801639017f70826a080037304169480e602249000cc2399d800a023ee7801dc0d3ac00072080085d0bd634804885ea9c001c0800d850af284801e0816f3700010880267ccd24000cb93c44004208018c700a8d0800c0803ec900e3a881901346880072098994011c143f14028608006d301d910800679101c008a0800e71254b5080f00801b0500ac5080560538e4009c08009eb002ef4808e0804031000390801e16bcfc000c085853d0002648026029cf0006c2d494800a20c81ec005a08058550004a082bc08002cf00d068817c08468550001308030,
  0x8005c9091600800a080132d0056648090310e9c0032d857f8001e02f5fc000a08aac650000188012695244000e01caf80076080438d00069c80d208002d7113dd8809c08003f5162750802c0800869001da8800cda626000420802f4d010d2480041c27ec0068080f93b0000ec802e042af8006c08047c3023970802a0801d9f013854806e270f2000cc434648017e0800175012624827e12d970011ecaf8cc00ba08007ed08f520805a0805419021e9480200cec9c00dc61f3bc01280a3a8c005208003730a9b00800c080015d4066988050266c9800340ff7e000360809fb300708c806038aaec00ba0800b990918c0800808016b500cb90804838f4a000f0080059fb26240808e08015410737dc807a062dd0004008021a103c6f08098081548d00050081240620b8026c04d9600282080018d056dac80240fc45400049fcec4008a,
  0x135c5000043b0b3800120f666c007208001eb029520801a26bfc4003a0802a97016218800ccd3b60000c08036050034c880061258d40006080099b00225080420801b9d0661d480180806dcd01e4bc854c2c7b9401d0083528b00013c80040b6ab4000c0803103038d2480304fce9c003e08003d128d138804808046450014d8802a080015d1d3aec8010023424009808215ad0000f48078116e34003c084d1b500014c80160807a6900a200809011df60002c17f488002ab68cf4006002650c000a08024cb07f620806608003fd0079bc804408ca1a1000014806681734000240813951000c988054080103f0013308016020a84001a083e6e1000050806401fab801d608001b76066ac805808008cb00228c86c6081fcd5000fc0801a080420703e0ec80460800f53003d80805c54e4f8006608000fb07d28480580800eb702538c800e7844300004080158302adf88014,
  0xf76740098080f66100080c81b68c1e3002580ac40000a208eb9b700001480164221f0000625935c00360803aa5030348802a08043390355bc80300200f4006c080857b00030c805408095ad00228c802608392cb0000e8801c080003b080004707f9e1006c0801093001008802c0801c4b03e270801c0800b290dcde88012d6d0f400a208011a700465080d20800419003f0c80fc06abcc002001c9ac006402043c004ead4390000c4bfb880038080107b092d8880540453a0000a081683d0000cc8008080083f00ed7480ac080738101ce0c801a080269f0403308058081165d0009c08164080f04700029883e4080005307e310802a29e10c027698c03000300844bcd00019080584a9be00014081b713000778804005c1d800120816147001554803c0812d6f00012c80aa439298015c0e2b700024080060d55913880760caaf4000c0801d3f02b53c803c9c7b6c000e,
  0x8006c50dbfb4810e080ace70081f0801a080007f0800557038f5d0004083bc0b000114801208000b508001eb1c4df1012c0273a800bc080038b033ee080425de1bc001808094b5000b1480d60e5080003c03f678000608003350746ac802413dde400721ad630033e055fcc0118021ccc016408022a30ca04c802e21cf00000c076788002a0800db7465d44800e08006b90088e8800c0800b5d2bf160800c17804800287a9238007e0801273298b9c802c0800d3d0164e4804804802c001008001071d397c80480802dc5000dbc807e0802b9900235880c0081282d00043880fe1fb194001c08019b10008c48026080649f00c5f880340802a7301aa0080aa114ea4002a0800d4f039448803a053a6c00020225e00004087adbb0000d880180803a31002bc882302b1cd8017a186c940034180001f0efc4c806657f720001e08059750276cc802c08012b304634c80360323e0006a,
  0x164cb8003813f1680100080138101f84880ae0279e40038040d8c002423718400340800595006804800608017f30570c0805c0514780034467be00026322d14007c0803833000894800e080a06100cec0801808023450026f08060080144d00179080040435480020792ff800121b60c4004c080079f0177fc800208b139500002880a008018eb18c10880f8080465d03cce88024081763b00031080180cf5e000240801127203f18805e08003b901559480f208004c108004c700458901200802e2505708881b00800abd09e318854002f158004c080121d000f00803c08005bf02bcc8802a0e9574001a0800a85058000800a0801c8d002664800c0841ecd00029480300809fa3006ce4802408002f908847c8014053aec0022088a0830000c08054161f880008080189b017138804e0802e01001dbc801608002c54be4c080660800b5700546c803e15fb48005808054f7003be880d8080005302c5988036,
  0x28a0400684512ac00046b1f3c003e03dd500004087fd80032117d0c00280800a3d024354800c094c14000e03562000040801159000dc880a40800fbb00da3081c8085c9ab00004080c402c5c8006c101160029c08097cd0068d8804801f8b800be08001d303930c81fe0803d750004e08150080181303768080f24e14fc0094244fa40002125c50001208000a32937ec800a080e6570001c880061009740060080025f58f14c800c080007f02e5e4801ac36da0001e0806bbd01229c802a0800061080015b077a11000c0801b230026a8807608005cf05ee848032080226301d7b88004080023306ab6080fe5e053400965eb4480036083e33f0000bc81fc0804f6d000384800e01b1780010080292303b62881f8080010d011bf884142142c0000c086b15f000078803c0582f0003c08000f106a158806c0800025080024b09d02100021c48b4002a083e1010000588028,
  0x2acd8015239850c00061605b8011e03f96c00020800517011138802a03ac4c001e0801343039dd8803a080a0c9000234801a08074fb001e20827a0811f05000c3c805c08001a300be34801eac8fb8006408163003000800cf1003d5080aa080060d0dcdec801009df90900000c80c0080968f0061bc8012080108701dc288014025cf0002e08012cd0077348072080326b0092d08038172e80000608005bf0060a48030063194006408000f109c96c80ce0801247033df080a80526a000100800283007d408032080602f0003f480160800fad0773d0804454a0480052080bacb000834805a0fa5f0000808008590047c0834e08233290004548168080d60300523484000800c6113044c80180902e33000054801408023530f57f4801c0758dc005402f7e4005a080024b080030500a0f90024082a3850001e080f80809af30019108010100001f501ab0801e0801ac900180c8038080432701bea48016080283d00bda8802a,
  0x80004f3b32b0847c09df2803cc08068d10084808030100002f0b10a080ba08001df00e32c80041ab974002a1a91900014080072700449880700858733000048802a02bfec00500801c1301f3ac802e08024410d8f18803001ba68008cbd5180004008018b3000c0080200800955337b40802e09621c00c20a63a0002e3c9204000e0804adb001c18801c080062b0059d080440801b6b199588808a0835a4900034482620855e05000030827603012c02160382c802280801565001488801a0801a4d002404801208000d30800821015eb1007e4e9cf4000a0800b3f057c0080322df4fc000608cf253000050804014f0d000240473880026364594006608005110e8fd0805a0f9fec001e0801b2500104080049814c8002c637d20002a0999d7d0000148046023280010808013af3d5690802623d1f40076081f43500007880260a108c002a03f3b80028,
  0x80247f086c7c816a539f18015403b22000b00f16c0001e09053c0036027688000611ea440022080227300997880781e2568001a080f08f000a348064080046394a6948054087dab500006c80f808002f50d3acc806c02203400460801c8102be60819e0541bc0224080e0d7007864800c3b80b40006083cf3b00006880880385c800120808cf30121a480120815115000d20801e0a1cac006c0809a1b000bc481441cee1c005057bdec00101100ac0024b27634003c080065b1b04ec81340800fd3001a84808e172440002c316468005a1cc52c002e080026b02dee8802408028db002fd0800c76b3d800d451697000ea080f24003c0dbdc4001e3ca1a800420800c310015bc80241d7be400168909100002080503f0020a4801202aae8005a0815d9d0002ec803c05babc004c08054eb01dbbc802a,
  0x8001f7171180809235e77400220803001007488821203babc01e601cfe8054408032e907b8a0804a46654c003408063d90151a4801a0756700048081c3df000620804c09ba9ab000018800c078a500002776fd400a21288e8003008009a3002e4880340801003062820803c080013308002dd04d5690006084b6d700030c804e080023b0075008024193b78001a469984002a044330002e08055b100879c800e0226b80052080028700c48c803c080042715a9d480c604f35001dc84c158002a080064900510481260800be19daf9880940802ce904455080140800b7b001f2880162be5f40012080bed9000648808408004eb7e3c3081ca0f074c013c080169706c38481ee08017f50056c88010268d28003e08030ef00cb848004080a76b002c0480360804633003d08803e080003507baac803058e28c007e02b240001c150af80030084f40b00007880540c2a000132,
  0x210864000808000e52ce9cc801208000b3066670800c034718008a0801247243164813608002e710e078828a13e14c001e08004091137588066080029301456c80161e7a1000300dab50002408320b30000d8827008016390014e8800ca25430000808d32000420e92e400060c58900012c9418c004e08031ff00f370801608017b92b70ac801a04d4700004990828000201a8e4003c083c9eb00004c80dc02c9dc001808003a1080047f0056c5035625a3d801960806d27005fc4824008114dd0016a4800608002230fe6a0804a08023dd01e37c801003636c0008028c5400240800e210b797c801e02d3b800d2080c8db000acc805e080363b00a6f8801423afb000608238500004080036d01aaa880c20803d6f001ce4805203cba000320802429001a3c801c0801159001ac480260936e8000c0806d3100026080428941b4001808029e30059a48016,
  0x7ac598000c083baaf0000f0800e25174c00be0800419169968800804f2f8000c080011b9e54f0807e4b6cd4002a1b2c00006608043c70085f480040825dbd00006c8038080146b0250cc803a0f6288008c1287100150080062bba2450816e365014001e0458980004173370009608011fb0031d480e002479c031e1871a800ea0a81e400c40c5184004a080050310fc5880104b83b8004ebc3c94002a089b5610000788078615eb8008408002571526708012080390105148c802666b7e00040b249a0003008001c1718e00800c8b3428002008000df0800427041e29000408023bf0026a08006080493d00261c802c08043eb00064c8022552978001e08001e70f7bcc801429f51c003a0802f6f02b7a08030080003d0800053099241002a080122300288c80180852a83000084808a15ff48001408015cd014600806c0be7a8014e0801a5104df348294,
  0x8012b9144a748018019efc009608035b70054308234080a24700c3d882d60816a5900072c80240820a290015cc802c080026502e034811e080016115fcc082d0082e1ab0001e08032b59f640078080028db74c9c800c080551b00185c805a0809d01000b80800a081cb3b000ccc803009fb64004a08002bd068368800a097c8c0086080064d04f8e88004080157d01cdd0803e0800665269cb4803a082f9ad0004e0804427b078004802286800f01000053340628813e08009a901b5e48090080c9af00119c80c60800fa3003dc0808208002e308493c804e080080509ff6080121609bc00380803481000ea4801e2659700012080095f1601a48042080076d002458800ab9cbbc00740c9cb17000004801c22c0ec005a08001bb02cdc0806e0668e40096080645d0257f8800a080076100fe1c8020049e4c038e0801d7b191628836008036590046f8806608000bf08001a302cf4d002a08011390084d880200800a2101fd4880186e76680028,
  0x8d084c04820959827000010800a081c835000c3c80120800a754ea938805a34df04007e0f8268003206e7ac001e796e08005408037f101c420811a0802a9d007e1c8096080028145e140801e0804577001a0c8036214b38000a08000a7019b6c80c208012df00160080100ce1600006080228507ac04801e0800a8b71224880600814e13001ba8804808024f50032888048080b9e7001db8802408016c300da70803c080036d744ac8805008013570723588130024c180140080015d1b3b38850e65ae9400ae08023dd0552008026080082138a554803a08001d30174c0803c033d6800e009177800ca08013d501beac801811973c0014080031da57d548066080a3fd0005508048080c3e30019c0801608009070035dc8014020bdc008a1f15b8000a01abd4000c81f384001e081bf130004508024899dd80018081510f000318800e8e27e400607ae21c007e0801a6900b360800a,
  0x78d950002608003130137148028081f8cd0011dc807408004c70046fc800a0805c330002888084084741d0004b0800c57b988002a08001996069e48068080038f0c5dbc80840804819026e1c81420802ccf0006a88320082f90b000ab8801208018eb002314800a11de100020071f30001c459b88006e8709c4016201cb6800a615ab6c004482ff040010080ef27001cbc80860800713021bf8800408145bd0001b0816e080653f001314802a080065337d700828e023214012208077e10003e08004081b52f000738802c0ac640000a08028030025ec80200800241008e04836072a084003c0834f5700088c805201ec3000480800443013f808026025cc400160cfc48006201adc400941769dc00380801aad1ea6e4801e04a4d0004e06baac00ca0806d390009c080360b3ab4009c1b3594000e86dc8000dc199c3800fe080567100403481fc,
  0xd137440028083e76700018c801e0801ce1006be880420a7064000e0313880082085557f000114802a08174070000f081340811a730007788004081d1fb000c60806c08011fb00c0a881220800a1f15e8ac828e05ad58003a0821b7b001164806008018b904989c80ae090f65500001882b808001fd00b868800e0801c2b016084802a0801445053708805e0777240006080619d0005108038184700000ab85e3400541c4eec000eddc968005405cc8000ca52c464008c0802881011dec8028727b84000e0817eaf0003f8800c0800a13018bf080280808cb1012c00801447ca9800940800061059c1080484f84e0000e074d8c003c05f11c026a0710c804a24e633c0038084f66d000034804e02928800460a92cc900000c80081d1ba40072081f60700015880120e227c0046097764700001880500803995031b5880165b812c0012c46998000c,
  0x8001b7026a6c805a0805b3d001278801e080056506a0d4805a6aa3e80006681a14002c0e975c002408004551e913c8046029d60000c080076d0049088056532de4002a080687100bf68806660a1d40088a3fca4042009d0a402ac0a9adc00ec0803383000a04802808005cf2d2394807475ed4c005a08003350063b080164755e4001a080065308fd7080400804bad012690809e48443c000a218d60000e01f1cc000a08000653190b0803001e8d0001e08e43400260800a570093088012084f04000407268400b43289ec002608253f70001b880840813af50001608210080b25b00604081ce08003f108a95c84ea0801a2300177080140d4918001c0800191026b508126081b14500009c801a0801885002b108004645d08004217922c000e08009eb001988801605400c0068065c3c001e080024109ab1080168ba9ac0008,
  0x805afb016c2c811408cb479000024802008002ab0f08d4802808088510004ec809e1d1ad0018602625400468c38f8003c042120003c02b788002408000c70527a0803006924000d8845430007e0800edb023bd4801201b4b0003e1271140004081152d0001bc806e18a0d000f410b3d80008083066b000578803a080063d27e34c80020801709021f208016080001f08000251190c500020393b0005a08029ab001024808a08125cb001b88801c0298b0004808007f70be020802608087470001f480c00801d69000ea480520800265378450800608000fb0800137020d3d004e08006df2227f8803c05d990001e4f578c002a3b22c001eecc4b0402d4081042900062481500800a390020c48104080041b00731c818a060000003c02e728002a0800f7f32e86c80020ffc50008a08001a3032fb480a2c733b8003c0800fd9011fe0801208006230065a48030c308e40010,
  0x8a2f5400400807c310002348378080150b04db5c801e080014b02850080147d1ce801de080103f00bc94813a162db8001c1099b00008d214e00070080004f0f9d80804e080141b02ef5c8014afde64002a0801d63002b48803005d118002a0d7dac00180801a6b001864803c358b8c001008008cb001e3c803660bb800036076fa40050194234007c080058f003bac80200803979028dbc806c253aec01aa08024f701771080160fa71c00267d6d0800fc854260003408015f70070c881460800b9900d8bc80ac0801609000b04803e08001676f52d882941295f00204081548b001a98802a080206301a7ac80522d1f50007e0497ac00060961f8006807392800100817879001c388036032964000c0802afb0543e4806608003b3005358801e0a1505d00000c808a06ce58002cdde9c0000a080013900c6b480620c4f580082,
  0x8086b30048b480140800df30013f480100800f5302067c80360800e4b008118805c08036e901f4b0812a0810133001c1480560800b8d38b9308016024234007284d440001a03076400220802011031a58805a08001c90d0524801e080004f0372d880440800139757390803a08005d5040fec80080800265080028300679d00360800277028ba080a8467210002a08016390641fc8028080037702cb2c802608013df000be080362f6bcc00d608018c7037a88802c080088300373087ec0800b930374d88004080cbe90023d0801a08005ab07e96480401740b4000836556400783c5cfc0016081fbb3000ab08024080002b81c6a8801e0809f7300030c801208000ad080017f032569005c085bf6f00023081380735200102596564002a04e658000a6d2aec0042038910001a08000b5013fb48006059dd0000aa6a5a4003c16e57c0054080179f00addc8032080051b015b98805eac1b44016ea5da40004a,
  0x81c27700016480900800265102b1480a6080510d007f68800c55fe6000180810ed9004410807808001eb0660c0803608019ab01784480b4218e74002a153588014a08000531c06ec80260800d21391448801e0803ea100092c80a6080383505f13080ec01e0c801a2080215900d53c80060805bc900364880e02d47f80042080103901706c80f0197944000608045bb025eb8802a2e3d74005208072d7001da081a4273348026a4023e4004e08012cd36f9488002084b7910000ec80241d4c9400340240cc0008082483b0004b48054a54144003a154ed8005c6babb0002a080aaab0003a4801208017b9000a4880060808d4101178c80060803bd7033280803c0800d810df448801e081514f00025c80780214cc0010080022d007e548014033784001c51e96406b0080019918f04c8048bd0e3c003c080085d858b24800a1a0a60002a080023b00d464809208005cb1c5db88016,
  0x628400003602665c00a00807bc7001a4c80c891c84c0004100003d279774804a1106c8007601a964002008142bb0024348006085392f000170800608011d10039ec8028080006508000a705ae650012080121d057090801208022db000744821e08069e500bad0800603559400340250bc026a0803fad001e4880d85c059800301705080048080006ba039c88056080475100346c805409c244001208091c100e810802407c7780042080042d05f5ac80b86b0e14004a0801e2f018d608094080025716ac88831e0f85ec0048a72fec000e3075b000b2082cf350000848056080006508002691682c1017e17c7e4003e2014d80016744c9c0068a00bd4001e08008f5bca770800c041758005a080299b01a20c8342043ac00058086c70006e78bc8c021c08005ad02eb34804c16089c009c080abf100098480420fccd8004808b6935000018801a,
  0x80023905df0c8002080002b08003b906cdd10028040c2000020500a4002417efe4007c01ade400804ef52c00a00806c830005348062cb5598001e0801933004934803085c9e400cc0803b9b00520483b40722a403f4080050984357c804e0800d8500520880360801b2501b90c8030080002f245a248042d880e8001407844000361d0da4001608001a502347880387f587800280801e4d01060880543444c00024170e08000e9b5acc00300809ebf00078480160815dfd0005d08006059f4c00120800035080015d9b50e100020972a1700001480f0133634000a0309a800141fb58000541fc438002e036c54006808000c508001070340650094080051100aa1c80a80800611003ad483500803c0d00370c83040800295bbbffc8078080023b0191f48030063654005402606400140c03a4002e08004cf0057908138d6c0e0000e1c65940042,
  0x4840c00640800cf7021b648036080c14900027080120802be7000834800e080047f01ea708054770f1800489c74a8006c64eb600024080026b00866880b20800943001bcc810e195018044048d7a8020239a6a4018e087cdb900008880240800b1b73187080163c2e2c00262e3528000c08024850e2220800408010210012d880185da6c8002a1d1a140020080008b02b8ec805a08005290183e0801612e25c00304632cc00020803df3000e908012075cf4006a040d28002408395c3000570808a2708ac000208000bf080045d03ec09004c08000ad025da0801e28d55c000e0801a7b004438801001d53801221053ec02080818413000dd480981edfcc04c601b31800184a58d800140806a07019ac0801008003cb1a68e080a80801475373d7080ce0c94c40118a50324000e0c1328002e2662bc0006080045504e0008006,
  0x80adf300018c8024081604f0000b4801201b70800ea352ca4000808003d1085534804e120c5800160800059041424808607bfa0001c08000c108003cb0150a90524080631d008ea080460ba7a400a40802185001384802a080064d08ab6880ae864b0c000a08c8bb5000018803e080085910d114800c0801999004eec8012080011b0381d080b22890a4002006b7c4000a080094d00d9f8804a039964000a080082704bc9080560801529000b2c80160520c800480df008001215c8ac00b002b8c4008208006fb13c140809608c234b00002480141e6fec000602612000102bc140008a0802c2300428480060800be90b71e08038082d121000050804602f88c00a203cea0057e080254300097c813c080116908a30c801e02793000084f9e20006a080137b0010bc803e92a4f000821bf42c010208004bd7ab3f88018c8bc680002080981500b45c8018,
  0x801871001de4804e080249b03cf08805808007db0192a8803c0802353001ef08296080312103187c83b80800d8505b044801208001df0800551016b910056080118d0200ec80403357cc0026403cd8001c08003013a79a080f60803f5f00a7048062080685700173080880804dfb018960802408001c1085c6880081197f800d80a1677900000880221c935c0032082110300043080ee08f5b3900003c801417bcf40078b0827c00700801145003ec4806010329c00723d4bf800380ff7180018097c58001c08002416d75e0802004f4e00064036f48005a097aaab00000c8002086f3370000e0801e0801f510008bc809c249104019e260ad00378047d80004611a534002a02bda0003208441f50003bc801c080363507967480780868c6900009c809604798800383a87a80052096d5c00ea94230000e00cc5c000ac080006d0351d8801408079d900d0c0805e,
  0x80ce8f0068908004080842500e6b8803008022f7021f4880d4081abe1000100814a080080500f5a4840808008c300203c801008139510017ac801889ea9400687853b401b00e29dc00a827d394012c0803eff000e5c80040804b77013df4800c08af3c004e0a62a8007e08016cf0075fc8090088344f00006c807808001cd00be5c807a1842f8003c6d7b00005e027ce400d201db200176027acc0058080103f001be4800c08007370024b480566dab40010e0855c1b000194838a0823f8300007080fa080110b009774804e4e2e8000600808cdd00e040803808021b500ac1080960809ce30039a480187ab60c0004080003510ade48060832c44000202d75800a008011ef0633a8811027e968000c093430003009fec970000108058080f3050001e08066de02940024080090700192c812c7b549c003802b814002e0816f1b00034880360242dc0014,
  0x8000c70800737019c81003602f43c0032080a1ad0030b0805a1ba22c0058080e53f00165c800806f52c0070050f1c021802096c019e080899b000c5080a20800a751a918c820408001857e1db4810801f98401c89a9a840012031d2000220800655009da480960fd1d0002408017b90ebf08804a0800209013f7c8010080098500f354802a08001373935a080121850f4000c0803e2f0005dc800202996000d0080ac0005a06b01c00300e3f04007202b0c8002608013af04c0cc80462afd500144026cb801ac08029e90064708076080038f2e011c8096544bd8002a08070e500339c819a025570004236c2a4002a080158f060568809410bed001be049a44010c0803a6700707480f21ae9b80082080abd700194480c608003a10452888002080052900cb6c80400872ea100018c801408019db02b75c800c080137b11e054805e080096b04fae8802c,
  0x821b45001408801e24f4840016080024b2b4df0803e08007b502947c81d842b2a404fa2ad2700036080316105eb44801e0803821006778803004ab28000a080013300eb8c80a20800035080023b0ae691024c08004490222188032031aec005a07d1e0006408012b30d65d880120804ab100045c801a080159b04ab408022080044f00b13c800c270dbc0062082ce010007a0808401fa18000408080cb006a50802c08005ab03fcb8803c031b40008404bed8001e67a4bc001c0409440132084afe1000060806e0405bc057408027550af35c800e0803f91001700808a080069dbe32a480100800883001ac480b0043e340018a0514c001608009c700429080440801b4700b75880460a3d3eb00000c8056de0f50005a0800b5d003e2c8006080a649000b908036c89cb400540b051c003608023830010d0800c0577b800041e219000202809100028080007f02436080f0,
  0x800269006504837808015b51fe3e4821e0aa9b001422a96b4002a080025901792880780800301018e58800608046d3025bfc806808092ad002264801e0803cf100b2108046080006d03ebbc8026032818003408001eb0707d08044080a64b000218806c08000950800097021c510034142e48011a35187c00e4080034700483c80200369f400301e139400480800b3f0020ec803c0822b89000094801012393c00140814ced00024480a803646c003c1db894001e080006504d21880241554b000be083486700006c8050080036d00da9c806c9148cc017e080f7ff000420802408000b501d8088252080055135f3dc815c09d50c015097a76c011408001d33d290c80080804e17000724804208002dd017ae0800a080789501b03c800e058db000060800dab00443c80160800b230cbfe88072043c2c005602a2d80096027e0c0022080685900bb38803812dbf800120988540096,
  0x801acf003d508156080009d08003770528e501dc926d6400283e21dc002a0800eb9198258822208001b730faa480424e40e00024080c577001ab8800808694730000b880221bd46400d8080029308005ab00999d001408018c1000d9c80180a49b4001e01dc00002a080012508002330237c500121563b8004c080001f080033507bb710032080a351003e848114080540d0013cc804c08005f300f384801208060d900091880f2080386f00a7e4800c0d09fc00fa05daf8027ea6025c0342080222b0c189880b408004fd08006fd0054d1007e093b9f5000014805808000c50800371046915003c3439bc000608009430211208030565740007e6440dc002a11d870001808015430041408008092e1000340f5928001a0a990c00480829cab000cec8010080017b02becc80480a7f1c003c08001f7100af48084080008b01ef84802a080136702af0080ce01ce9400829e6e2000da04d80c00ae08024d7002050803a,
  0x639cac0022438720002002fd20002405039800641b85500030080087118e3d080140800b99001af88006084e3c00ba08037df05610880040803daf02cd00806008a84000c208e2de300001c8028cc206400c87a84fc0042245608007608228d90002dc80e003286c00c003415401027258d8001208000b308002c505c24d005a0801ca511855080160800edb4950cc803001a16c00c20802c2f0032c0815ab543ac01261a91c00114083097d00007880a20546e4020a08017e1006b4081f80800f29294030803659cfac000808003a9020b34801e0803ca7001478807c080094900fa208068080483d021a30801e5c7f8c00180803f8b0215a4800c943d2c00040f2e74009008002a1080031d033ef5003247da40006608d9f5b00004c806c0800053080047f0b827500123cefd801ba080518f0098dc800228010000a85c8a30007008107770001508210,
  0x80020908003d700888100480e3550005016b7700024cecea800e408141c50003408024b67e0800d80256e80090080bd190006c8804c08156fb0000f0800e01f21c00f6080044f0039f8801c081a56100015080420800101027a2c804e8ce590000c08002e700c0d8801a0cffbc010e08008c30165f8808e080064d3e1fcc804e214cb002c0a9e5900046080fe8f0005348248098c24500001c8208081a5af0001748066080003d0614b880cc1f6b000090a7dae00072080044500c4d48026100002f7e9cd080180861451000080802408751d5000028802208002510f4224806005c1fc00e60945e8000a080276d06b97c80620484f0005a080524b007f24801e2edda0004c08000970800443028d59002c080025f08a470808408010af0013d8808a080271900253c80dc8c613c00c209992800520800ceb14b9a480bc083c2fb0004dc80a808014e3003c6480280802dd307c95c835a04e2880122,
  0x800d4f6ccf5480547e1b2400b0086ebe10000a48084103f9c03520816baf0000f082fc11f458000605378c004801eb6c0006080b3c5002ff080880808cc5000240803808004a934ea90801c037f98001a0a0b4c0022028920006608002a119fe24800270c7b0001603a704007408013bb11abd480120805315001e6880283f07f8003208087cb0040b480a24e1e20002208106d90002c48018d20b64007a023b18001608002a508b194802a1e58f8001a201a8400c001a80c00a008006d308c99480440800a3d08292480a02aa74c00202a6334001c0b357400126fd620005c08174970001b881200801159004c88802806397801a408063d901b330835608011a100449c81cc080243d1264a4801e0801da50017d0802670be6c001e0802a55023ca8803a0232740032080e90f0002f08052080594d004a4c802c0834ac003a,
  0x829d3500069c80180801387285bac81b208020ff01edf0810010f6b000ae02b8fc002a2431e0000e080327b0067dc802a048fd0006c080a3d500587880280807655012dc8801a0800f0d059d7c803ca4746c0004080abd300018c80200427ac00840808dd300ac9c804e080011b040ab081860803b4504a3e48090081427f000434828808081530051c48214c6b334000608025f701e3c0800c01c6f8002408d0eb3000060801808008ef027210800c0269b80014047c90005420cd6800c0080094f08009e3001929015c0a43d63000010825206761c00426b47d8002a08031d5004114800a080153d00b40080500267a0001685fddc003c080013d08002390ccabd008008023ad00224c80f408388c001e1075c8000e39a6f40018080010d01271c804c01a8a4005c09739c00640ceb4401200801813000abc80900273fc003008002b300837c80663f6b880042,
  0x8006550038308024076e8800220802f4b000c84803e0800f47005758802a0819f4001208ae6ef0000508004124de800180800709576bb88024080295d00a6b0810a08002e300ce2c80d041127c00d2080b00500076880b40807ca300b1f080560910de900002c81449cfca40124055e2400540807d330046bc804e064a10002a0a1756500000c804408016ed000a94803a0801a1701da60805008002090634c08064080094900a938809811f438004216fbec02289b4e8401ea080021d080038b031561003201c80400040801c09000cfc803602f898002c08101f50002b0800c112ca8001208001fda4ff0c80a20f0bf000ae0afd14005e384be800123556740030080446f0074ac801e023a18003e2b4e540202080006119531883b4a0e03000ba08013070092ac8090100004f0e5d7c80020805ed900e8b880581ed428005c081b4ff001c1080243254380022,
  0x2d190012418d128003808009a30220e8802808021f10049c8801edb714c00720801d63029f28801a0806b93001bac809a049fe0001a0a994c0124752664011c2e77f4007cda02bc02400eba7c00b4080259f00999c8038081538f00139c802818f6b4002a080098f003f78803c081831100054080f001ba20001a080f605005bfc800a08004cd1309c8807408eb38500007080180837f67000100800a2f307c00f20808ad700a5c8806634e48400ba0804f8500cb1880060851c290000748042272068001c0b46000188080008b0d363080cc08000b508001bb0693b9001c080726700666084881eba1000e4087137d000028801208074a70005848022577020001408e6d800160a68cc00120ce538000c080007108002bd069151001a056f2c0022084b22f0002e8800608e4ff100003c801e0874edf0000f08032080010d0bc9bc8126080080f001d2081d208004bd34b0848206,
  0xabcf4005e08d62d3000060807a08000ef00f1e481980898c7100002c81e6080059f005710802e08014b1002a3c807204767000140eb44801b408147d10002a08050080013d793a00801c0800101235b4880500801a21000d888070139ed800e00800ed129889880040812be90001808380080038b003f80800604214c001208000a793fc50802a15bc54000a08013f3007368801e3c9c8400180801fbb000e1c80360801183001fb080d424b5b800220807a2300fdec804208001b12e1a60803608027c1009c84803e0c6ea8005e0802b7b003c84803616ec30015008002e30057f0800e0490e4007e0baa28001e01e97c00a80800095091864800a08035770005b88024052bf00086b5b1cc02e2080085310f360806608007570072bc8366145808002808000a7099468800c08004c7004260806e08001150130e4800a0acfb0000608036ad0007bc806e08000b50b7cc880041fb9c00128,
  0x8005992faed4811e07d0700080478f3000060804a41000f74807c2a1254004e9e6d30004a7da74c003c10000a70f2d94847e3672a8002408018e5037c8080480800ce3200130802408215f500085882a20851ee7000044816e080095503b7c88018038878004e910744001c08042890238bc80020800301006680800408000b502f4d8804e0800af1052c2c800c0d791c00b02cc0cc0234b3104400880805ba300666c8020099b36700001c800a01e9180006048054000c080127d00675c80121ef510001a09101c0082080090502b698804e08018c10080f480128af8b8008608046b100273481b4626e5c001808020630641dc8090080a1fb0045e480b407acac02700800623899f64800c080201b0f602480500800f0754d13c809601d8e8002e02e0a400262f0cc0003c08047510302a8804608007f700207c803e9cc340000408000c10c79c8800e,
  0x80042d4e42f8810608001cd00819c800e0803cd1004bb0807c057d6800720803a87033d2c801204c59000480801003004bc0803e17b33c0112d108e0000609786c00540806d3900033c801a661828004e036d7c002a296678005e080035900ebec801a0819cb10004e88046081c003000084808a5c8d28015e1c8fc4007e2cea80009a06b34c000284c9c800e4080010f04e58080f00c6c20013e03c1f403ba479a70003a3242dc0008542734003c0804eaf0174448034080004f080015b5c0c1d0030024d74004e08079910080d0800c059178001e0637a400360ee05000300838d9d000090806c080a24300e538801e08026c90d875c803c0800191014f64800c0f15840060080358f0014ac810e0803c89041490807848f3c0008c08034e1010828806024af48006c64837000a00802db3037d108062080529d00a3348030,
  0x833bed00056c801051d944001a0800c0b06dbc88064083f2b10002d0801e538cd400843bbbfc004408000d323c5e480b20822c61000540805608029830010b480360d11580228071db800040804577000f908012192c0c0048080a3e5000174813e087a3db00012080c86aae90008e098189b000024851c05997c00061c05900020080063d042ef08012080299b001a748070080017f059c7c804a08019ed0548188012040564001c0baaa400301f74fc003e08053ff000320804602801400180f105c0012082d493000240805c172e28001c01b450010a0a4c6c006608001999047f08084b50c280088ae4308004801bdc80050080118300b01880c61d16ec007208070ab019d0880300941299000028801ccb0820005c08001b70c4d3880301be5a803de080652f00244c800c19ae9c0094179f7c00140817383000e0c8276,
  0x8001a3080033501952500060dda78001e65d7bc0024080421900a26c80020801091010fa0800c0801ee3000968802202ab1c00360808ce900046880d2351f54000c1076f400240800b990d0854804e080026901e8b8800627642c0026080050b005de0801c2db658001208006ad00a47c804208000d387bd00807e0802ae30793ec802608003f501cb08807c08210b3000fc0806c0800a990106f880800808b57001498812604cc04012a08000fb03991881c2080e807000a8c811a08001a3545850815c080035bbd68e880180808d85002e9880e07d8388005451b5c000a60930b400cc08039e5001adc80f80bd39400180807ef701781c8006079810001e0bad4c000a08046d5037aa0804451a7f8010608002690800443009ccd00140801d950091b48018087b140004080101f0017dc806e041d1001a808001cd0df8c0823c01fef8010808005930819f88018080811900038880660800fe900a1fc8018,
  0x802a55007d0c80160800425075558800c0800815cae48080de28cf2c0068080d08500076480d62314f802be30666c001a0800e8719d7c880722629e400280800e351371cc868abfaf300002080229f00233c805406541c003638706800180801541062738800a0e0ab400060800067080036d022879002c08024f5051eb080880800cc7013080802c12d078000a792a44001402e604003008115250032148064146784000208007f75d2e40807e84278c00ba0800685003a9080280800509021900800e080e6b700289c80400800095193404806c2b07dc003e16cb70003c982a6800a2080689f0003c480ae12ba08048c080f1930002e0804e0e629400400502ec0030080528100179480300801e2500f0b4804e08048310331c880d408001a3047a4081e009bf00004809658ad00001080340801f670010988072736d7c003e08001eb047e788018208f880022,
  0x800e8f00c600802408000c108000c52942e9001e080136711dd14800e080004314f9e0805208014591c0d4c8036081e58d000990801e10af64001a0c45a0001c08029ed0080b880123edce4001e080038b019848803608015cd00584480180802fab090b048006ad21a0004e094566900000c80020800593066a0080220800a310aacdc805003cf4c002a024fb800ac0219f0006238dd6c00d0af3974014415a0bc015008001df0120cc84dc080474d007edc800a0801d35002298803802ad880024082514b0003a080226e0cac00140805b8700029c80a62d8ad8009610d28c00800806a2b00182c800a0258180014080059f825940812a029004000e125e70000602338400660800fbb419e28809408001a508004e10149110026127fc4002a080184902f170804e0800fd90029e4802aafb7c0001201cabc004c080052916b84c809608202bb00058880146302300036,
  0x8002c501b7f880480800ce300d6f8803008052130088f880121ae17c002a0800cb9002160804208043f10007748006124dd0001808001b7095ca0802a0800e1d00fb048014080280703625480b20832297000240803603243c0062080214f003250803404f698004e0697bc0008080b39b0004ac802ecdd22000ea0803aa5021e3481fa0806b3901a9088030080016f0ff41881aaafeaac021694710800340bd5d003840b6ce8005603b43400040800dff00adc480060801139001ab88062107ca4001e080010d0143188004080058102fdc0803e08005170083e4805e15f5e8002a080319100c60c803070cfbc001a08f990100002080b23cc3fc000c098b6b100002480146ea5740004ce8c5c0002080bf5d000d7080dc44527800200804505001498804808001b108003050089790498080065b3f86a884c208147790004fc80600a8acc00120800a63006cb0801c0800107080085300ecb9000c,
  0x8000bf08000e30b98a10036080134f000be482da10ce00006008007ed2ddbc0800e24e5ac001e803e8800040807f330003608048080833f00bd908032341e3400301013ec00a6080042708004d5004bc140248ff2f8003203788c00360896ac10000e88016077f4c008408435b900033c804408043570319848076080185502da8080b4080238f00772881889a9d6801ae4b765c0536080227f0af0c0800608072cd0150f4801e0868b01000028807c17cd00001808010c900dfb0802408001f300a4b8801a0800b3f00a2bc80222381d0004408004c7154418806408005ab2553c08024085fd79000048800c0c2a60005c02e35800420804ea1020c3c802e080229f01a598809c5efdd0002a080405d00258c81d60802ae3006350801e0800dd300325c8042468eb0002a029be40606d7add0003a08006df00ad34802c3b3284001008003b3557cc4807a0800e3b201af08048080047f00ce00801c,
  0x8000bf456654801408005990055b480300222ec00360801ff30023f8807608016e501da9c81b20802fe700dac884b60805a950079048018096b9c005e0237c000860800727008abc804e031a38005408021950021d08004080d279000df8802a08001919c54b4802abaef40000c08001cf08001e7053f5900300801f1b016ab88012080076d015c8480aa080032b00e0b080a8080f499000b00812631bd24005a08001c1024a00803a0800ddb02385c801208060e9027978807840237800420801c2b17d42c81020801d5d061bf08084043128000e08069e50088b4807008b3bf900003c8008080585d000afc8028088ac7700008480680804e8502f9448076080345502f670803220bad400700587040026080222b0e77c0801c1000115146808805c0808687001c70803408004ffc9256880080808f9f000cf880be0807edf00792c806208036b9014ba884a81a56f800500801b2f00f118801e6d2c5c00ac080aefd009b7c80240800abd0014c48056,
  0x348d1800422b5fdc00044efbf4001467d4d400041a01fc000608043a9029bb0800c0f3a980068a81d78000403402000500800097063c80807e1abd44006a157a7000804ebc5001ae218cf400c2080010d015f5081680800d69001a00844e9b67cc001a08052a50020308048024ca0001608145070004448018086184008c080d7ad0015dc802e080049d00c39080ea054324004808000fb0800355057865008005a13c0010069a44007245c348006e021fc400043d2a2c0012080071f4cf860808010322000600800469004ee08040081a94d000360803225b8bc0066a44610010c0802ce300fb888114889e300038024a4001c0080003d0800287047341007a3fc244001208007ed12b198809c0810751005ab08046080022301e8f4804e1390680188556a38000a0b38a400060807a5f000438801e,
  0x801e010055748012086c9c50000f0801e2d864c008a0815221001920808608000bfc848cc80e802759401520635e00064080d427000648830e724e1401c208002d7023b5880ee080092b001f5c808a080002f08000430bfbf9006c05fa30002008014b703f4d080181901c00022031eb400200e994400300836b710000ec8036084610006a4cb30c00480801c091a499c801401f1e400b401d86c0046080309502a03080080668e0004c1d7c18001201e204001a0802f57006f50801006efd0004a01bd04005e080041904c200800602d59400a40fa57400640803b11000c0c8006080991700f55880aa0809cd900069480820e2980002008023f3021340839c080010d080019100e319040272c284004e0204980046273bf400847ff47c0078080023b2cbcbc805a0873f610000f08048040020004e08000a701c85480b42c06640062,
  0x692040002080eab90003708040053e50006008000133dcc50820a0e001c00e608025930239508402080634f0017b4822808000b301f4b480640802e3f000654800e080115900d148800a01e9e4001a405bf0003c4aa218004614e1dc00360804e1d003720804a02e55c00060fee400040080011b1a13c0802a08041ab01217480300ad58c00027b0b380016080340f0004bc8032039ae8002a03641c00040800841ccb99480a20800059a156088072080aed100207c80360800259cf49f8809808028bb082208816208001250cfcac81b40810b8b00288c858a1a9738004c08161f90006008074080e5a3000d488082114e64003208031090029908058080011901890080366364bc0056080018d05a368800a08047ed021c6c80a41904a4002a59165800242ae810001e0800bcf001e648018312224000408013690303848032081c037000a48801008009a301a1788012,
  0x8015172643f08048080008308002ef0b8141001e7088f4001e08043570011e880240d6c8000740800151080079f00fea9007c08269bf0002a0812c098028013a01db2401a4080263b0190f48226080bf9300354080c853729000122e2f5c006c08bdcc007e0ef468001858dd68001e01d57c0016267960006608013f924dd64801a08006a102fa208006887974001c0800a752a0c6c8024068094000c038c3400120802089000d08801e08001fd080023300c26500361fbe10014a080147100e274800608004c7172a7080860800305004dd48084080b9cb00025c849c080c385000504801208004c1076ce0805cb919b8004008063ef0024d8824e026d5c000a08007cf26c0b8802c8e8c20003c0800c5f009fb8805850c6e8006e65500400540339340046be5978006808005d5015c8880483e6278009008013c30d66b8801c4b7dd0007a08006856f25f48004,
  0x8003554ea30080287c8630007e72891c00240818fdf00012c801808049ab0003b48032080006d1479088004182850007808cbb81000060800c08011d70025f880121a1ce400064146d8001202c6ac000219147000227a43b40024081d491000084801e080044f02ab28808008000951960e8803a0827e8d0006cc80025412500052080d523002424806e0801459150290801c0c6768004808175910028f8808008004192a0bd880940800029080002f071341000e0801c33000bb4808a151550009c32baf8007c1eeee003c8020ad003849313b801682930d8000c080015d121ee0805a020f0c00280800371024aec8012032f280008081a64b000f88800a080096b00537c80243dc77c0054030cfc000606ac6800060800259060b94800808031db001b5c80700841baf00012c800e080058185e6808040612c0000f6cd1604000808054fd0006dc821a,
  0x8024fb06b6c480bc04ca54001e08012d10046008058249330000e0803acd05f4048028049c2c003208038c5000980801c08006ad00b388805a09be7400260922780046303744001484e24c000c08078e500247c80480800d1f06d15c8178bca21c05a05513f40072187db8008c08002bd2e534080480804483013430806408006b96c7c9880262feccc004208067cd009f5880060802eb102a4ac80422ffbe800ae0832e690000ac80060801bef003160805209b70c00080809f3b00a564801608008bd002ac0801aa3b34c006a08030d7022578800e08289f900005c806a677628004a080094900259c8004a54d7c0026081f23d0006e080180f7970004008004e17bd6b0800e0b2ccc008a0800013080062f0d340100cc5b4c780082044b5c003c4db11c0030028a34009e08f4315000050806628ee9c022e0897e1d0000288522695abc0072,
  0x801727006be8809c0803865002a608002080025f03ab7480400800c7708f49c800e04b5c001240a5d98003208c12c00e403391c018a032b08049a1000067054bb481a801f29c006cad049c006c08092c300279c803008001a50193bc801a08069e301ff70809c0f1e280018080491f01004880400812d9100100880b4080069d7d106080420821f1900024c80620835d7f000188800c0805e210005c0802408066f50174088028188148003e0800223080038f01f275001c080013d0596dc809e0802441002b1880060849ced0003c48042829ee80048174368000c08105cd001300805823a6f0006e08003b9094b34801ec34208001208c0ab100001480a80801b5901d3d4807e88773800820cf114027c0863ead0000b480d208003cb0091c8800c027090051207e5cc005e080157d2536b080120daa24003e13b290004e083154100021480423ae1d000180800d2d4083408046,
  0x3e62c001008001f7036804802002d35c00661b819800b20803ca7004c2c804408016eb000b4480ac2f745c00aa08001d30d77d0828e0801ec7000ebc803608002ab62f6f883a2cd4af4003c6d6f04001002751c001408056710017a48028089fd5700009c80188dce34007e14b5480030080a3a9001e48803e080271700f79c801e03635000a808011d703cf80801c024978002c026e9000100811cb3002490808a0800b6f8879c48218bc74b400b413fec4000408ab84100009c803609352c300003080020810ec50038e4802808006790285e48018080d4c500059480b60801367045740823e080098500251484b805f8c4000c0a05bc000a5cafd80030042a08004408002f50184c0803c0802047008c788016080122b024ef4805a26c4180008080b5a3002f08800a08002390fe844805a0800d8500d4d08050418070001208067c100100c802434a36c0076,
  0x800425080045d01119900540818181000830803cba78e8001e0dcb1c0058080127300273c808c08003c701f27c81a202625001440388c801f408010af1128208010080116f0954c08156080109d00123c80b60800c070ef57880180804ac3001048800419a0d0001a085fc9f0001fc802a08213c50000c880be4766ac001408008bf04cc3480160935b80044080cbd7000190800a18926400de08012fd050ac083cc08003fb0ac218803c0806ccb003330801454713800300800ceb007408803c0800251013e5080420970ebd00002c8016080004307bc008008080017f08002b3037f91008e080f485000474802c06387401c00800d8700302481e80802c77001f5480708da254003808182b100091c808e0af140000e063bbc00180801bd1004ea4800615d5f800240800139188620801c0803235028f98802a08057ef00819c80c00b0d3c01aa080073701c2c080020800815048db480464a385000320808c1d0005b4800c,
  0x80017f0b13a88036a8d9d400ae0815aa50008d0816e0801b370012e4803218203000220807e2b000354804208006c500a0988024d604a0000e044c2c02800804603005f9480603f0a1401be0809d3d00395880180801de1000998816e0803a6d03756480fc03194c012403237c0006ae60f000aa08011c50070e4800c217a24001e0802c09000a5880160b2464001885116c000e08020c3051370800a28ffec0042364ba8014a058e0c006808066b90002ec80240880c4001e0801c4b01cd508040080729500c93080080800833033f40802a02011400640ae1d4058a100db000d60800a570064ec81b20802eb70008808006082f62d00007c800408002230417848060082d39100023480420800083bc6088800e12be640042050f78003c4d3870001cb71368000c0254400068629cf00042081143d00143c801c0805f57001a94803e,
  0x770b04004008003973e73fc8042080001f07b5d080603c8a30004eddc0dc02ee01b2280098340fd800a60803e8700486c802c08030c70005bc800a08002ab07dc1080141000685002ee880f6060a040066083acd500061080b20800871016ddc806812254c0004bf790c007e0800a9301c9c8809c080442302b980802c98b3480012c1121c000c3efdbc002801c284000e080049dc75280803c1f08680036970e7c005808008ef3bedf4805c081c44001c080074f0f83f4802a0801a9300829881c401e8e0006c49a878030c080c6dd00737080480da060003a080332b006d44811008062e90004fc801c6847bc0008756afc0028024b94009008008dd014d9c80260800c950fb258801c0a45b000320800edb03b72c80de01d27001866200bc015a0812e050001b080060819a4700017480600b511c0008080045d08374c802e,
  0x84f043000030801208000bf08003c70787a500920a66243000008800c0800fa71544b0800c08007450174688028080af2b002a7880020813bb30005ec8012089990100002080240800e2f0594c882ee0802c57043b1c80dc4cf83c00f2c62960002a0828d1d00013c8006023ec000100800ce5196e608128206930003065825001b0245270000a080ae4d0001a4800e037ba0001c0801c1308fd788012080028d006e64808a39345000200896a5b00005080125a5084001814d56c002803897c00320b4f691000008800c080032b08b3708148080129700c000801e09d6ec00f60893bc3000048818c080162501c440820408017ff00d54881b2080048b037804801e2dc3b800240804ec1001db0801e2119ac004891a83c004c080d88f002574800608019b10059a0804e080118300d7048042080077303a44080f024b52002302b720000ae025a84003c0816399000134809608003f10371008006,
  0x61e85c002408003474ca4ac8036080975d0037e880060cbfb400180223dc000a2548980008080030107a00880169ba75c004408056ad0002e4806608013af0eef88807e0802b310b06a4809c0b7f4b9000004801c0801c2b00087c8008083234003401eedc00060804541002388802a10bf6c00e008008590f50e480c6cc94e8001cdcd160006e08005b3042b6c867c2475fc000c0800b892427e4801e0802ea30009788020056498002202ce74001e0803ae10015d8804208001df0079bc80540815511000ad48056092060002e0800071098ea4802006a1140084092bcc0036080ad05001d508054080160f061cb8803a026f3400a802937c000e08008bd2995b8803a080115924228c802a0802f0b010980809208005cb0037c4802e21240000301042e0009ec6f28c00342a44ac00200355dc020e08f160013e080254b00231c81aa,
  0xc5b4a000480f5eb00624a81368003e0800f530012648006080024100c800806c021c88000a080d98100015c800e02138800424ddaac000a0807fed00282080860808d0b001d8c802401f99c002801c824006e0eba60000c08afa510000288012080089f01b02c80dc6ecb44000e080b08d000670802a3706fc001c04737c00321114a000241d0f7800180348b80012c004f4003c0809b6f00044c802a0803c35000b48806cd53220000c0804a1d0041988064080ec29000fc080260265ac004808014e701ef04801c2208e4003e2ef7b00006031d9c00246969ac0018080259f07453c808208009c755f6f880860801871012c448012283408000a11c04c002c07c064001217aa280024525920010e2eae4c0160080056500459c832a280b9003ba084fe9500033c806c08009d91240d48014,
  0x800151057a2c8120080092b0666fc8012080009d020190803e3ecc2c0046169e78004808000bf38842880302b3158007a0812ac700013484da09366af0000108004021588001809c618000808000e902307880940f4f80000c64c0f8003c08005ab003b108012081a53d000264809c081c477001b54801808035090049448002238520000a0363e4005a080099b001ba880840811bdf0001b081ac160b98009008789cd00008880300810999001198802e081d72b00141c80181f78ec0026be0fa0003a0800065035dfc801a0ac0b800240abe50005808009eb075fc0801808001cf01c4708024080002b08003df061e7900a40800167091d808150a200e0000a0800d1f03e39480921f8608009a080028d080030500cda500d2080035f0118b080ae46a07c005c0c172400640806449002eec805a56ed4000140803be30007e88030065648002abbefbc00e2080040793fc608120,
  0x8064db01349482a80800e750866a4807c7463340092032c1801060800053044cdc806c01d0ac002a08000fb027e708104681b18000c080472f0250f080581f7ca000bc08099310005a8803c11a9d000600802329001ab0806c080c22f0008d8817eac1904002c025844000401c344001208082cf0071e8802c0800b2300a90080b40847713000148800a19d8d400180804273004b54802a080009d01d10080d20800b8d3cfc6c80200800829cc20fc864808013ff0125848064080004304dbd4805a080175d144ab0801e82800c000e0800c5f00be88803a08026b30b0214808c08019fd001184800a08000b3022f68800662076c005c0806731001cac800c08001cf02923c801e080844100020080ca080281f082e5480600a91dc004801cbcc00260804be30066d0804806f44000a20893259000044800a08020c3000a688018040a5800980226280034081333d00066080147c5f080082,
  0x8012370be90c825808020890009d48036080c6eb000ca0800a14ca3c00420800be914a0a8800e32c69c00161f344000303e862000600801b55001260800c0800097080010f0ae2b9000e080201b0012bc80282b593c0038080051b019334800a08000830463988036080035f26708480563a22800036083f90b00005c80fa0810ca9000420807805f49000121b438c007e0820315000e7080060800a7f0076bc80620a1240002408006f1672f9880a045b5080138089c88011c11b870009c08021d7132ec880ac0801639012a80808c639e7800340802867001b0080542c02f8000c0da34001a40237a8000e2c1ae4011e082be050001e080a2080017b358e0c82fa07dc28003808010f100278880301619d8000c0801c27020080804001c8000008080061711b1f0804808001eb0a1620803a03f99c00c8089ebc300002c8060080d7db00061480060806fe3002830805e,
  0x800f290070c080300800f6711fc60801608000d308002b304227d0006080003d05fb988092b35a440054080d715002fd4800a089b24f000018801e08018fd0269dc8072330a380044080006d0c986080521bf00c009cb0961c002009723400460881dbd000078800e08104e70043548018080050b080064d0035450010080035b00f60c8128080cef500139c805e08000470f2280800e07966401f8088220b00001c82104be9fc028c08115a900015c809c0dedd4005c0a0d0c003a0808f4500a308817c7c3d2000a202e2ac002220791800fe05ead40022080035500baa880121408d40020062c8400120881c290000508022080042d0c5c7c801e146430008a032bec004208059570003a8800c098b20003e084697f0000f4805832ad5c0018080471700090c801e08000fb0e5b1880ea59f37c00020225b000a80922a0005486e74800f008009d9085678852e,
  0x91c7480004100000d08000293e8801007a082551900088c800a0853e570000488024080357b000e10807a080135d0036d480601916a4004c049f7401040d8904006008038b700044c806c08131ed000124859a08004b10035f080fa4b78cc002a0800823171f78806c3cff9000201000035236d70801c038868007e08008c302bbfc800e099e4d3000020802819623000120801d8714312480c608009431f992080b668dddc000a08000f1019aa08020055660006a085222300039c8084080010d05a654804a0800e57007f70801043bb1000120884a1b000024801a0805ddd01d458800603d34c005e08047890173d080124b0aec00200809cd700101c801806e86c001641b3b0001e08009a30095c48012936bd0001806ae60004e03107400503d7714003c034e2c0064087bc0d0000b48120080026b00f0e4829a08083410003f08452085c29300008c803601b5e00030,
  0x8001250753c8801c080055d006ba0800634a9dc001853c43c0056080e7dd000158807e2d0014005e080098973608080442da4080100024858020a4e7f1400c88c89e4001208187d90019d0801e08020ab028a5c805408002a10221fc8028080db43001c8c803c26d864005a08002f5515af0805601c724002208009710a7220813428dd68003408015c1015e708006080326b00540c801423d9ac003c08002dd005e84801e0800e170455f8804c0f2250004a09933401320803d7905e048866408137f50000f0804808013f30a5fc0802a71a7bc00aa08032e905db1880c40800709047c70802a0802c2305eb9c8074080b755009dc480349bac6c0066080009d032520801a0819b790001648016027240003c0800e87668028804408000d30c86c0803c080d0a30001288024a35580003c08003a1034e588012080020b2a1024801008008dd013ecc80b6080f08f0001b8809431d6d00014,
  0x8004b112af48801608015830216b480320801a1100096880280800eb70c3e58800208000c708000d304f745007e08002a503eaf8802a08002f55aad6c80280800101b2c9a4800208ada0009a02523c00140801ead001b5c8024020f8400ae029e600084080036d0ca288801c08034d3003420802a12c3fc00140cde4c0018270c8c008208bb9b500003080c20aaf54005408412a90000ac811a50f3b000f0080083f1836b082ca0800427b0747c81da02493801680b66c800fc0800107048e6080b80800e9b06399080020802fc3000c1c80a00817deb0000b4803c18d8b400120867e5b000030801e080b50f00077480249a698c0006080002909fd808012081965500129c801e086b28100012080020d4e7c00520800b15b6ac18800209464e300001c80421e0af0001c0807901003e2880180ce7a800200802395024c88815408004b12940608128a2fad003520848bb700003c8030ac1874007a,
  0x81e4e50000e08138087060d000130836c8edfc800227ff374005008019b101ee44800a08006b9005520804a148d0c0004029814003e5bf598000403c600003c0477180006080085d00570c813e0818cfb000300809604f56c01a60a63cff00000880b208003ad072c84800c080163d001a4c802c041f2400c4a5683400360800b6f0968408128055f1000300d003000061880d4001e080266f0158f8800a080011505976c8024212d54006208006f70500388124021ba000f60805fbd000a1481624732b0045608002d70a1f1c8018080006505e50c805038da64004608026cb0031988014080654d003c8081f608002cf181dac8018260544012808628f700006480120791f0000c080009d05ed0880180837b2b000148801808459790000b8805408005ad1644708078080e0e30006208010055d40002a0801279002f1c806c0802635002d6c803208a3b1d0000b08084,
  0x8015cd017bc880126fd7dc000208000e50515c08036a33214004802f1d400040807705000d14801808025e1005664802c0839ec900059c8114080013902de3c80fc082662d00094c81860801549000cf8817404b3e000160800b650a86e4801803162c001e0815065001278805a4b3e0401080801f0100252c82d2080079f3500e0812a08005d56cfa2c805008116510039f4800a08021f1021078801208019ab0cd01480180800e5d0010d4804a1e69b0005e02a5dc001a0801b7f0011c08010080006706aaa08014025d980010080044922b8e880a808003470067088176080110b45d3e4801c0800dc7005dfc800205e2a000280800119223230808002a0d000120824d07000bd480160800d81426e40803c0c64f8001ecd21d40048080045dbd74c481160a6270019887bde000a61c2c0c00180801ba7000e7c801ad1195000f60806f8f000ab48064081ac5f002184802a080d7270075d88104,
  0x80b249008ab4802664b9a000040374280026080020b02e00c800c1e7744000408c6ac00741caf9c0042691180003008099ad00086080040800bcf00139880123b2f2c005004264401ae0800ed140d5f884140c0b100402978984001408000c1080010701d45d003a04f4d0005c18ca18005a11fbfc00220801bef055680800e392d4c00420802b9700d1208012031b2c0030d698a40004047634001a080063d06f860801609e8d3500000c801208026c3009e708054080293f06f378800e2bce140046085d167000180801405e9a8008810ac58003c5cb170001e01bc0c0026733bf800f007d188007e08152330001b4801608000d30567c086da0801e2b01540c81440800bcb022384802e0815fd900283880a80bfa480006081894100011480680848f0700019c801c0809f9500021c8018080017f028d4c803c0b664c005a,
  0x804285008e5c803208016eb0bd388800a42aefc005c14d8bc00580c4a94009808002870058c480ba0802ccf02b6d880303eea980022273cb400140c9e51d000004801e0859e6300008080648c5278002a08005d105fc04802c081cc250000ac80160727e0009ec3b15c0004088365900008480800800fe916ee8c805e24c5a0001808001a55dd230803e081937900044c801608085090123d88006d1538c00361d7e70007408004a9086f188006080568d00a16c807c08476f90003548014cfffc402f20243780044082fa790005f080160800805584afc80a8031434003e0801393007708806a09dac7100000c800e05f048006a08002e31f43f4802a080006b08002230690010030081320b000c6080f20800425cf6f5c80b20800607008cb8811c07ff6002ce90e82c004a0801d750a33d0801803d9400048366b900058080220901a880800604c224007409fc2c0070,
  0xa9b6400180c795b50000048054080b4c7002f9c80880800167b98d3481e8080141b2bf1cc803a0806b75000f78801e05ea4c01b8100003baa431c801c083843500009c80320800d79018b808028080012505eb9082124d6554006a483be8028e080244d04d7fc801e08000650269a0803208000890205dc8006120a100028080003b08000c1047b2100d80266100032b2cab40054063c8c003608051f502a6b88024080018d08001eb02ffb10030d28f30001208012b9084a1c803a080028308002dd00fa3901680800ceb018a6880f00c8e68004202738400929613600030080846500040080220804f3f00a52480200839f070000f4802e0800445210a20829408068ef0007f8802c0800a8b004de0801206ce24000608007c90097f08054080067f0067a880840630400042080bdd100017c801e08000170c710080300f2860000c080f0e9000668801604235400480801d3f15b6c480c80803c650025c483700daae400a8,
  0x80023b08002650099e5003838605c005e195dc801e20894475000044811424e5dc00040801a5109edb480080800ad909f98c806c08000a70ad9e480280801af301ad9c8002035918000a0802921013cec80960836bab000048800659d9fc03ec03b2dc00e25a4aa0001808002ab02499080024d1d3400120bb16800280865c4700013880a80800115089508800c0800bc30dd91080300accb0003e0803a670007f480160800581034a28805aca51a400c80802467078f1c806a1c19700096080d2f1001b6c806e08e43b5000028800c08013671acdb0802e12b55c007408000fb215ca4825608178bb000120803c080148d291888802603c33400542db0fc010008079d900c77480d404733c00de08036f70025f080c6080065b02c08c826e081984f0003a88008080d0ff0007188082080c9170009e480600800f43002664800c08036370022ec804e0809127010ce0805c08000535896e8801ca8eaf0003e,
  0x8008e1044368802a0801d2316615c8028080687100a3bc818e08005cb16adc88124ba4740001e468654002a64821000ba0800c0b01971c8012083dd3f0001f8801a08b49cb00004c801217fa4000600800047252580803c1ea0e8000a08092d7000a2c805a08003c70309c08164030e68053a04a5fc003430e874003209aa68001008012b5004038803008bca53000048806e1373fc001e091ef6f0000208064b5b01800c80801885004918800ad386e4001808003d737a66480660800455067d58803c0809e3b00204080141ee6d8000a18fd2c00380800be900c63480042f922c004208000c74fd7d8811c080035b0ae77081081425400268080006b08000df0b48d1001e080013708002ab0270fd002416cfec008c7eeb5400f01bb2b40076082166d0000d8821208e4625000034801e0b61b800a2b14a5400fc673abc003a108588000e0804325018cec801c,
  0x760b8001c0080004303ed008030247aa0001879c290005a0a746c0008080052701d164801c03f834002c08008e934edcc8016080e61b000510800608050ef0021848072080addb000600801417a4480148080024159e66880ce4d70ac0066080dc610006e0803c2e1a0800a02c9d18000861c10802b6080bc410075cc807a0ab4cbd0000088012ca98a40030080186721a124800a080539500096080180499b00054080036d0102a880140800cfb19562080060801723039de4800a08016eb00d500807e01b68400300359ac00ba08006a3003b7080ce0800a1300995c804e7392c8000c39ba200064080010108005ab01e079000c5a9900012e08000c50be9fc82a4080fa510003fc80f0410d0c029c080663b00075480b40801d87007414800408a1ddf00002480502fd5fc0010083f1c300005480723b733000e4029568000e080b98300034480405a17940002,
  0x9f74f00012619334009608004d505588080100800e3b004260800e0800137080015b0109c5005296ae600044080061f03003880360800de70326848006204920001629fc340008048bec011e02590800860800a7b0044a480245141d4007c0eaedc01b218f93800342fb5f00410080532300e0f0802408008f527b708801e1bd2940030073c54002a0af168001208099490002ec80180819be90006348030083f5330001cc8292523ce000ae0812e1b00366c8002080c3e900068080040abcd8000c08004fd0113a0800c540bb8003208011d7000ed48034ba5064003207761802f481fbf000222079e4001a0800df3147c8880760ba3fc0042091308004e093d70d0000248012b22618006c08008c30101108014a3ca4800345f1ea0002008028df0d576083300804f75000f80802268a92400308d1a94012e,
  0x8221d10000d4819201d51000580f8400007808008bd5f6cd080980800e87020260807c081e5570000a8804a238a7400960800a97003988805e36bcdc00140a400c002e4dd108003604a12400260800eef01f4f08142084da3100039c8074659d640024069484001c080375d00432c800608005e7003378828a0809b1d00b6b48018080b087003acc80120878f61000050800a03564c0096044d90009e22538c00d6088b4b900004881d64932c401cc667bcc026a0801525005730801e082c64d00012c80080803b0300827c8010080017f06608480080804fbb000e0c8010127cec00140802add0068bc80840800a7f00283c81540800abd02394c80500209a401740800b6500167c80760484680020080bcf30002d880100807dcb000ee88060080009508001c91ba6f90072080112700438c803608001a3031818800c080006d08000c70854a1005408003fd67fed88032797054006a1debc00038,
  0x10fb1800180d1688002a08004ff78faec807e0806c65017688800c087cc250000908032080164504b574800a0800139066d388038bb25f8000c080092300e65080541724f80022021894009807b9bc00780803b2d000adc8016208308002608004c705efc4803408004491ed2548020080079f00219480300a915c02c825296c036026d924007a0800655002e4080ac0803091003fa880123c3cb400c02b0434006009a938300000c8014080fda900052c805a01c8c8002e21284400e6091700001802e1b000546ef28800ba2c541400280800a8101722c8038b305ac004c0253140002080050b118e58804c0800139018e40801e080dd6f0005ac8032272560013608059e9000c54804a0812faf002320800c080366b0016488028a55928002c12f9a0000608030fb01b50c80100800f5305b554822a0800607008e6080fa080332f00687c820c,
  0x800a8100297480062070e000160800ddb00f474800c08000e508001a50114e5005a132ee8000c0800c6d0171f0801208432ef0001bc80300222cc001e0800067188850802c080002b0a4818801c08000d308001076c5a0101220817f09001f3c803a03c16803060807c3700104484880809ab70053b480dc08070510029c48044021094002e080240b00093080140e4ad8000c025210008e04ed440074041804002a0800a2101448880822bf854002aca8ba000440800329006c98802a086564002a06799000760aae4d300000c80489f5d9c0018080163d0061a4802c0807907005cb480301bae7c00ca058c98003c080059f37a400801a0800617002914807017ee540044caa4ec017808065b90015fc83666c7b780290048418002808002690129a8800c21a920009202cd140070080074b00cef480c877c05400180815bb9000e0c804e0800c25004540804c,
  0x907c80024081090000608a65400600800ed50dd43c800803bc24006008005d13453ac818044caac002808001b1095c4c801e040008005603c7fc00222873b8037408007f7003b50804c606c78002405e89000240cd668005a9f34a400b4080606b003084821009db2401b008000430e26bc806271a4d8001089182800140800d8706ef8080286cc57000261abc0400d008034d3000564805401a6ac0026084844b000070800603f89c002a17ca500058082d589000240800205d3a400ac08203a100008480207e6c1c003608003010123088016080042d0af6a48020043e8c007e08009430ce53080be03e25c02c608012d10245f880de080187d008e1c805e0800259130e90808c0800b8d0029c8825e05639c02be01e700002e0800359080044f0096e5000205ea60002208033ad0654fc8086084bee10000b08072,
  0x30ee6c00780807267001664806c08014e300832c821c2d553c01180800265095cf4805a062e080066080b2b700216c802a08033a305224880da09f494001c0e06640050084db400340800f25185f648222077220037208002f589531480080803d33034e14803403465c0044158e24001008387fb000054803c081221100360c80080938b5f00002c8010931554000e080d69d0049b8800c080058f1eb000803c321cf8007808049ab0007d88024080c367000410802a4aa994006a08008ef003828800c082d30b000a5080a408039fb034f788094080146b0239a080c64702d402300800f9559c4148070045ef4001a0261e0003c0c34b8000a08d5c4001a07eaa000360297a401001054a400e49ccaec00dacbf408011a1cf1d40186080163d045ce8802403bd1000a2080011b080035f074505006c080c5c3001a9c803408000a73273b4802a,
  0x8019930053b8804219e69c004e056c28002408002f901d34080600805d41016e0080060800049080059909ae85008608032750005d884060809c650001bc80300802333025bcc80800841e6300008c802a080490d0032f8800c08007d34266b08058082620000208010e70011fc807c08011f512dac48036080118d068a188042083124004a080041b01fc60800c082f221000608807c0841f89000210801e080006705bac4806e080136700fec88096080035922ae64801603d860004408005ab018bd8806401d730005a8626d4003e341f2002b20801e4d000bcc80729b600800c6033d1c04fe09a97000660800bf5017894801037cfa4001808016db010704801208093b5000c3080447501a8001e03281c006a08009a9281f58803c0802ea301c8c0800607e23400089d69cc000c084ea3f00006480702d6c54001208041e7029ce88066149ebc001281b3e8003015ee08000e,
  0x853ed9000320800a069ce400180813b95001854802408002a1006fcc804a08083e9000800802e08008bf001be48018536cdc000677aa38000c080008b065250802a04ef9c000608599210000f08078041a00028e389e2c01a008003a90245cc805232f700001e080f8ff0044c4808c01e29c002a82a87800f40800371007950804a049f3c0426080006b021550800408000ad08004fd024c19000e0800f474f077480160804d590084c0807e04752c001e08006550dad1880800813ddb0004b8800a0291cc001a0253c0002208000a309dd04802004138400360878e8900011080100801a3f002670826c0525580066090b32900001c80340801867000c0c806c07bc0c003208005b3073a688060185338008e08061e100a8fc80500811b401980876b4d00002c80065be1f0000a080637f00101480a808f8cbd000054806008708fd00006c80861ca18001b0080c487000860807c,
  0x3382400046080243d01c67480aa686e60003411b0f8001407a770003008000f1080035f051b31005e21a40400860808c8f000658800a513084009c05f454007e0802f290014a0806208036e300d7d4807208004a9059198821431f8f001c20813927002a0c83f00802f830024b48038080b8c70001b4807205441800241f57100048080077900230080340800af3002658800806f1a80064080061700294080501faea0001c5e48f8000c02b110000c02f1d801ac080277f00ece08030080022d1ff100801008003d7b5d520804a08027e300096480220800a973f5418811483832000b00804c93000380812c9f276800a0084eca7000378863e81bee400a808019ed1be48c8012073558004208001e702abec800a080d2e9000360802408029ed0160f8804408000ad655af0801630bb8c000e0804ed1001328805408025d9001ee08010080035f07cf8080ae08038dd009da48002,
  0x8003a101907c80460800277008a308032080160f005774808408004a942cbe4804c0804625000654804426927c0028044364001a3649000012080179b23bd54806058e4c401ce050c8001740823add000218807e082c71f0001c4806a08002e3013518802c08346d50001d080160853a400506d108c007c0805f0900ae8481ac080031d0347bc812a080002908004a9078001006201af5c00660800b8d009d308012080052714e3fc80420812be90022e8806a08023d50dc8fc8012aaa570000c0cdcf8003601d634003008022250060b4813408008e101e794804008122d50000fc807e059358004804dad80366027c8400c6080308500582080440b1868000a080022d039b04800e0809b93001148805208002bd02e2b4804a08067e501b050811409c1b8010e0a857401b60800e09063b80806008004a34c06c0806a39af74001e0800823045f9080067c7e8c0018080832900f9cc801a,
  0x8421f10000a481f20a73f0002207f1c4005a080952d000978803244501c00461c0b7800120807939000ad480300fa6a4001212312000540c2e68003008000e508284880184a023800240807d450023a080e00af2e00046080118d01b444813208118fd000a50802a030474013e080366b00aaa08018100003b0bfeb08032056fd4001c080004908000a33a1d5500063829680092094154001e9eb02800360ce35c014a08942c10000f880340c4a40003e08009f702540c801c08003a916425c802c08021c708405c800a08002930634e08122079d14004e0800cbb01ef4080420802a6d00056c80f00801aab005c8c843e0b7fa0006a0801a691e68c482a608008f9094ec080b4080013300f4f880680276e800120802e0d00060480ae03e4f800780800ce302a7a8800a7fd4cc00062f2038000c08001d3018c60801e080011b6a902c80c8d6489c003c,
  0x8001c10e436080360227dc0024825f24003208015c50090988090a5d4d80024080079dc424608022c68ba4001462057c002a080062b05df20803a21e7fc002401c68c002607bdd800280cf16800740800bfb2a42a08028080970d0019b080b00a1b1350000108030080184d003c70808e08011ab00411c81e808527ff000304802e080d7800746ce0200196080030117d5f482f60806631000ef88190087f367000048829a6135fc000e08002a1008b58800424129000061174440002259f40002278603c002601ab70001c08003df2391788012080002906dcd48086bdef780028057e28003e100010d01d314801c80a03c00020a00c00010080025f08009f7006721000808004fd003170807c0800593012c18806e12a15c05aa080127d0073388056026a74002408000c108001d308d82d000a0dc4a0007408000fb022ee880b4a4a0b000de,
  0x80c1ff000728801808006d983fa98804601cbb4000e0cb00000f004316000a20804b43000f4c800608010fd463610806c372488003c08074b7004a8080b4dcb2f800460828b0100044480200800eed004664800a2b6998000e08107ef002b6c803a40df8800f6d2018c0074737f3c014822937400da327530032e08021a10006fc818208005cb00ccb0803408002230184f8800839c26800340c669000a208011fb03c0fc80180801c55002514801802ebfc003c0681e400020816789000f108078102ec000580817c75000bd080020803ff10019948010080260f0007bc80c0023e8c001a09f4b80010080d099002568807408000c708001df0590b1002a5c4944000a080060703325880440481c0009a080158300e54480a802b374001a0801003124df882e808002ab21eac881cc080035516362080b008003ad0e53c0833a4c4874001408322f10008548082,
  0xb5434006259a8080070198d380048a64f8800bc0807877000430800633fe6c053802f754000803f74c003c0801fa500124c800a50d5580024080062b0d34708006080700f0003cc804a080042d007330801070fb30006c0a18f8043418af90009a4b801c003024a73400320800359968408801ea93684001e075ee000120804bd90005fc808409865c00040b4f840044082ad9f00055c80280800853003c2480c8c3db7c000c080015d066b24801c08000bf013df48066080c21100019881a001d768000c020dd0003a08042c504c644814408000c102ed0480ea547ec00002080041b09833c801845b32c0088080028d01a78480b402a1d402c40800841009f5481a608018a70094c0802242b5d400087868d4000607b0a00024045548002808008e96a7c58809c239b5000680d99c000b4,
  0x8a2671000018806c0800a7f00fd80812e43fc940046080016708006a300c409011c0c916000100c2ac0001a08077b9000604806c080089b07b89c802e080403100073881080800f430e22a8802c06c9500354087788d00014880e408001510296008178095370005a024bdc0018080434f0043a4800c08411af00024c806208001c9431fb080600be8d0000c0824d87000de8800a080041901368c80de01b3a80014080007f0800347051f81004c30b29801a0080036d0d54188060087c757000028801e080275500f794809a634c3800720800355004494801897a06400a208024c5003420805608000fb0ac88c809608066cd003458819e080185502215c804c995f3400360e73480044064b80020a080015b0ac70c813c080269b03bb1480123b77b000060800d21003564800608000b30800335096619007808018df020aa88018080384103403880540801319226110807a050794000c1d40bc0006298a08005e,
  0x800c738eadcc809208004270db5f0800c0a81880052080134502921480380c7f8a300000480069d74c80046161ab40044080044910dd0480100832bc001ace35700024080008b035f488022a8516c00e4151d94022803f38400a8082496500027c830e12bae0031231c75c0064080835700189c8098080187d000cec803c0802231001354800a049ff80038d3d0f8000cb3f47000580800043091b00802008006f72f65c0801869fc700064155cb8002408003d701338080500c12a0002808001a308003f500a9b10014080055d0220d88034080177b038a0080140e89a80030b0885800f004b6b8005810ed6801a408745b7000060809203a05402b807d3d401da0805c470082a880041678b00048080055123064080de027d8c008c08100a3000efc802802021400027d56e800061a032400160800133167ca08084,
  0x818f370009f88036080051b06ebb4803a0803497046b18803c0a42e000020d133c002e0800cf10de3c08002080619301b97c8048031c1c002404fc840034055b54001e08060e90030c0803c080b7a9000e8880c20800527026cec800418675c002c0800fa7137e54804e08008273a22a8801c2d7b30001a0e853400220c9ee8001808004fd26d6d88014080020b120940802e0707640032124280000c0808ec700101880400b6bf8012008146a100022880068efd7c01e601a49000ba1e452404aa02d91801c202cbbc00127435e0005c081da950008f8806c0800fd910d690801c056928009e020b94004208043c70073188006080115f0d5584800c08024cb02e45c800a2dbbe0003208001b108a9f4800c08060df0043dc80d0080018538ff648014081a9f9000d9c80300801c3309bbf480160803215001170806c080020901c6388008080325d005b58809a,
  0x8052270013508260100001f99dc1081b608001cf4246cc806c073f6c001e0805cc9000d1080061ed3dc009a046e900018361ec0001206e514002c080281f0024ac8040080092500a11c802a0802441004830809608004fd1dc0f480144fedcc0082603d080032080fd0d002044803403c954003c0805beb003d5c802008005a71d119c80d0080095f001f44800c0c63fc00a40baa14d000004804c081741d0012cc84c41387fc006a47496000a87ae05000680837a1d0005808010080c4910043e0801817a3300056aa7b9c004208009f7005b008180080016703bc0080ea13b2cc007805995400b24a13480086081e9d70001dc800a0421c8005608008a53dc6c480d09c654c001e059e50004805ffa0000208194a70002ec8016080817f0002108018080122b03d140800c12ff4800260800115080050902050501420a4ad8039c2f42a00554,
  0xcb6138021435091000e00803b9f0079d0808402f78800040928800044080fe7b00017880480801cf3000ad8801c30c5100026bd7964002808001d303744c80260843961000338805a0ef4640016080019902b548802c08002f900e530801c080035f00d3c8803c080309504f0e0804e08ff3400080c3da67000004802204887000c89118a000a0080002f0800151093061046a08091990011b48052080062f16ef7880360a20a5700000c803625fb300066080170f0a8a2c831208001c108c820801808012c1015c3080241acfe8008c872170001c080314300b23880203c57f800400800c9d00b11880420859bc000e082250d000ff88006081f3cf001694804e2696500084be26e8006c04aef0001808016f7000b80803008002dd038ea080540a0159f000008807e4e14840018085b26d00013482b043ef24009c0ae15c002a08005f39502e0816a095794008e,
  0x804253000674803a0800f29048a0880480801cb5093ca880024d8c3c00120800bf5006e30800a0800a8bad264480320800821619b28800c705d60002e0813d2f0000b4800e05f0a8009040a07800164680840062080041b08005e70091e900100bcec8003803cd48000c32f95000c008041210140908094082a259000b8887d0044798001ca13d30003221a1ec0012b48b78000a036c84002030bf24002208e890003c48fbb8009c023fa000840801a3f00136880240806d0f000ab08024080585d0059b8806c08000e5056190800203f4dc003605cb400048876a9000160803d9d006354800203800001140811c03000b1880a80806965002ba880ca08792d300003c806c080033500983480840a1e14041c37dd4400346f4d04004e08011f5036888807416c6900022b111f4001a025b0800220aba8c015e,
  0x80014b03210080080802ec301fe70800c23808800425cdf6400364f796800221504d4014c09408400525673a800aa08353350004b481fe866b48033a08029a10670ec807a22781001420ec19c000c24ee440050080e4010014bc80ae0816c61000f98807808013f9005788805e1a4f240012083818b00025880680801bc503e5e880240800f7f00c530819c080043f58831880120c716400500806c3101a194804608016090ec388801891ebe8006011587800080f4fe800060361cc0058060a7400120832a8900016880140800cf71f46e080720804adb003ba4801e29708000ee4bf8f401b6369c78002a08015f7008694804208af6004c4108c2800360800bfb00c95c800605fc60005e099baf300002480120800175080018d069781006c080009709d84881440262e000424694dc002c407d0400b208002930324608002,
  0x72098000c60800b5d08c4c4848a08008ad004860805c0a3a98b000008802408277670000a0801e0800773006acc80a008001af056cac8062020860018c0814b4900152880280817945000b28803c0802a9d02b2c0801e0b4354001a08120370023f080543bf31800640800b93600de0805a08073bd00048c8012080014b2535d880aa09389c001c080010d1b669c802c059f8400400985a4001e080ea4300031880180824f2b0006a88060024648002cb2952000acbe83a800241bfa8000021ad76400700809e8f000a448008080c4cf001954807608000c5012a2080d4081023d000b98803c0809e87004a80806a0d0bb400ec705ff404de2016d800ea17b044001a1d9110005e08005fb19f38c807e0804409001d8880120800095080035f03b125005608011810074c880f617b6dc001c080ea6d0002f4800e08011d70f9328803a257cf40012420d50009045c7500048,
  0x8020fb007fc0833c05ff08002e1d7cb40006080d0a300072080ae01d36400360800dd505ebd8802a0471fc00180871bed000024800c080a97f000a1480200801a05017c8480100802ff9003b9480360801349001110803894d6c001320dd95c00e47559e4008a08017b90e3800801e080d64300035c804004b93c0024080618b000924806c08511e70000fc800c2c90ac001401d68c014e08000d3019c68801808005fb00277880aa0244ac0006550a1801180800c77047c5881587a1e38020813ce1801ec038e50018e4ad3ac00400800e9b1706948062028910000a0800a3dbf967c805008084a9000244803408002090408248032033610001e08016151182ec80240800d2b0ee51480dc080153700153c8006745908005a075a2c00300800aed04e0548026080007f08000c5027039004608039410012fc806e08001fd0ece00801e03334c0058080271700105c804a,
  0x63fbc0234080189d018b848040c34764004239b8c80048080103d0332e8808008004c701053880400800b9b0358f880300d6a88009608001cd08002e30470f500d4167adc01380c68ec002e08000b50305e880120802d8903ab6c803c43b81c003602304000480448500044737a38003c17e1f000465514fc00248780640038051ab4002221394800360803ea100084c803e08018b9037940800a02070c004e27ad7000d808000b308001d315f66100060800f2900a98c801401a15c008808120d3000834800ca834ec03020800a4923440080762a939c014008d8e9f0000148016080464300058880420801807002a0c801a0c52f00018080062b415d808004080064900730880426c1d04005a0abe400042080a0bd00758480a40810b9b0034fc80baa7450002388a4d1002d883fae0004608002930078b48020080028708004a3010d2d002a,
  0x846cf700017880280fa7e8001203db6c004426ea5400525c7d080048080089f00d60880060801c3300087c805a6491b8010403c31001ba0af5b4004e085ab17000060803c080069d03ee988018799728003232f94400b227cdb002fc0809feb0015f880580453180056080e68d000164804002de64000216aa88008a0800233013f8480ac0800043080a5480720805bfd000d68801a3bfad400060809043001a18800408013af0508808072026ea400d22e4628047a086c07900006c800803193c001c628b6c002c080050904d7ac801c080271900575480bc08016750083a4801e08007b5943748800c08000fb069d60800c0810fd90012c8800a080475103200480081288940012282d00003a080030101cfbc8020080c72d0001cc801611c820001a09411400c0080078d001fcc801209752801ce084dbd30001f481203e14b40114,
  0x2f75c000a08268250004c88024080001f08002954c6981001a08001070988dc801e080023b03043080180afba001aa0800761006a04803408016bd00cce480f60baca801ee0804d65022e2c805843cf74006608079d9000ba0801a0824c3d00011c800c0805c6f000fdc80ac081ea970000cc806c080ddc50001a4852208016a905cfa0800e83d32c004808009c7002a1c800a01f0e0000808003b33c6350800601d1040006019f28001e0516bc005a859b98000408018b310044080120807ce500c414809c051d4400321dae800006816ee400040804d59006ffc806608000b5080010d363121042808001071b5db08006038464000477148c000e080875b0002e080040806ebf005c8880aa01b424006408091db00b46c8038081fedf0002fc80188260c40034037ca4005608a719b00002880ae3c1a14029a023ca801ec08006d33513e0801008004ff0033c08002080211300481c802a,
  0x272b80012080229f01a754809201bd700006081adeb000424800a085e30002a080398b0144fc804e0802923017ac08032083215f0003d48082080006108001510589f9005c06a06003b238a63c003c0806f7d0007a4805a0800ceb065730800202911c0072080b0e9000b088024080085166c2e081480810d110025b0803608d2d330000248096080222103e7788012bd7824006e080658d00b7988016080015103a89c800603be800020089bc000341aa9d8003c080119b0019e080420818b9f000eac804a0800e35441d2880b20800283a54e0c80a808075eb015e4c8182adf090001208002510f007c801c040e84000e1c6e0800223dfac4001a081045d0008e080f608008db0a922c809ad20d8001c8080aabf000ff0835a08006b91af97c804205e5780026905b54000c085ef63000134807c2f47a4003c79fb0c00560801f0f0b04e88072080033d861a548028081bbf9001cec8014,
  0x8003d1153b10800c0802309010f68804e04c854008c0801147002984829808018e500caec82960c2e280082033c6c003008360850000e48044083d8ef000064800434cb24002c08005150c7b34801e08ca68d00002080e808201b30000f0805a08001fd00fbf480fe08005810044e08004080185505cf888002080139301ef64804e03b408000aaef3cc001a0800751023bd080181378c00040253bc001aa029cf400aa6bf188000c0803d7b01b80080300801d3501de60807c0801da501ff38803e69a7a4003003aed4016001bf3c001a6de63800489fde280010080032b010f3881620c354c0206080098f249f288162037a9c00060363f800348fa4e0003eb24da401bc0809e8100b654805201de9800b4165c600030671940000c08000c52242c8809636879c008008045f50215cc8144080151704169c800a0800e210c0de080e4,
  0x8000653718b0802008000a3085bd0800605305400a00233c4001e0e5908003c4337700014a478f8001e0816fc70000a4800c0800b5700aab4804e0800a57078da8800a0804b2501043480200801fe71339cc806c080010122a35c80542353e4001020e92c002408246050000cc80e4338a3c001a01b16000100803dc1004440806808047fb000dd0804c0800293566358800608096d1002ae480441626ec00828858400060080081509e40080a80800c7700891080f8080044f003d4081ce0806faf003704844a526930002808050470030c081d404ae0800182606b8004e08012371a6f94803608000b508001a5040e61001e025c1400142a72ac007603a170000835a20000300a28e0001e0800e21003fc4807e08064f701dd8880360802197001544800408009e3001a64800c080160713e03c801e08006116ec2e080380801a930009b080580346800024080024b0276a88054,
  0x5556a4021c08001b10b566c803c5b852400340801c2d13a6ac804e08006470290b8808a080052733b304802a08000e5080021d042f91002a1129a4003e0800b1149ece0800a080051b02966480260801bef001e40802a165ab4057c064cc401560642080004080010f02fac0800808a5300066039c1c001e1690280004090a20006001bd20004e080250100087c80789d2f8400060800b991a01d88024080ef95001c808026bf7c4c001c080015d019d34803c08318d7000294800e08212cf000088802e344f04002a0803d790021d880300800f430047b880545c697000122bab5c003e135890006a08000ef080029305c275002a08018d9013c9880b471b0800014087f6270000b880300803bd700c0f880b8080188501e468806e0e863c007c8603c4002a08000290619e080fe08033350020a4864608c5c8001e080017508001b7090115000e0803a3103f3808030034be00058,
  0x805413002e6882e408000d301f180804e6f36040006049a78010222a00c001018149400420816c4f000150805a08019510178ec800808004bd31c09c800c1e3f64001e031508000a0903d05000024801414770400720a95f800ca0802351005f648002080e801002720808436785801ea080c011001254804208054d1013b0080440b6dd81000008804c0800a630298e0804208016d31641e48068080571f011804809a2e4f880068043fe80070080080f0442f8808061b178031c089f539000030801a3af7bc000a0f4c08007e0806dcf0003fc803e0743f000fc08001750d72d88010084e929000348805a0803c6b005334805a080010108001cf0fc0310002080220304b56c80960800043070600831ea7993c008e475b1800381f5e38007e0801da5000b74800408002b3007af4800c08001610a1b44803c041244001e081171d000ac8800c0800359021c90804e5213f40014,
  0x8002b3009ba080c0080048b3fcc608032080c6b3008be48244080082900df8c802662ad1804ce975874000c0812761000db48076384708000c3a2390009808000adbc6440801c0803cd1001ed8800257f344001203c7a0007608002770f254480120eed7000204aa470002217ed7c003208016f900185880300801c190014a8809408004cd0538e08008138830000401fff8003208031a9000f0480d201f1c0001691068c00540802cdb005a548194022cac000a080006b080050307b211006208140350002bc81300801a05014d6c8090080931f0008dc801a01a94800040411f0002c08002a11df1688070583d580026085fa0b0000c48070b576f400140801f9903c43c803602be38013608008c30fe73c803608001fd080040701212101980805aef0188d080120802b550baf248020070d3c003c0837957000104804e083e71300006880700842f9d000078811a0804f91035184822e,
  0x2e5b00046a89f0c001a4f4230029445e068046607d2bc004e05e08000180802fdd01f410801e87b37c003c0803ff1023f048014080199705ec34807006350400121e7d10000804c5e0005e0800f310849e480060817311000bb880020806c83005b1c80586bb6ec0050472c3c000c08002410250348078665a4c006a085cc170001f880b6080dcb500580c805204d86800140800c9d38ab9080160800f4f0019bc800e06c20800044ccda000aa0bbf64009c080092501267c805208002937d343083000807439000270839e2fc11c00a6080004913a35880d4082411f000b80804c8459580054080032b017040806c0243d8011c08022e10cac70801008048cd009e708012081097f00051c800e098e30007e0809e5100038c80241871a400580802c3505eaf480380800ceb0389bc802a08008bf063998808490f13000460804a3900c0fc8012,
  0x8001f7124ba8801219b1bc00361577e8000e0804c67000394807804904c016c042e7c00800800f0b001cac83fc080008313f4fc80d608022250128a08036842e4400840807c8b01110c802608014210aa920801808253b50000b080060809991002d44802808037ab007dac801e080120d0625f8802a281e14004a080bb1f0085908024306b78000a080b051004c2c80a4296aa4009a1ee598006816094803160810f73001a64801a0800335d9e7888004119a6000388e0190002401e958001008000293ecbc8803608000ad0e835c802c0800eef012be483ea14f0f0021c08003296720288018080031301ba1880a0080018500acc88024a7db4000de04eb9400246f672c003266c7780010080c46f0002b880320800277007cac800a30c540001808002571ae4d08036080013909753c80c608010f3007f088032080094d00d7b480181cd8fc00be08001cd01b318811c,
  0x80040701e750821c0e97a80032098a03100001c80480800617054b3c808e08017e10a1868800c080043f03dbf0804a081737500050c807c0800c8300183c80aa08086d7000b5080a810e320001808001d308002e301901100a80808aa300ea2080349b49d8006e080095907c874800a080243d04da788012080653f002e148014361414001c81d92c0012081ce59000ba0802a08072e30003fc805c080021d07a2dc800c08011a70039f4802e0801615104820802008040f70133a08012172e74008e080026b0074a0807408023ad03f06880cc26a460028c0800e3b001818804e08018370bc7fc861a130b98005403f9b0003608003350069bc80304b2b0c00120800bdd005f60803c088118000a080042700381c8050080018d0cd7cc80040801d890136bc80140801c8b0100dc800c081a6630000ac8064080030568c304803c2bbfb40006080033d02bb6080120800d8b06042c8032949fd8002a705f44026e09c4e850000188078,
  0x8117130007c8811a080041b006dec805008541850000648054080005908000a7029435003a0808fad0002b880ba1ffc74029607ea18001201c574009c54a46c0010080ca93000b7c8014b36adc00160834d6f0000a8805008001190783f8803a080017b068ed4805a0806be10004b080260800397018af4807e0808461005e48801090d5a8007a0255ec0010067ca400d8081054900141c80080b2d5c001e4941c8037208212770000bc833a51a68000480670b0004208005170e0d3c800c60e244005a0800ae5003660800e08035bd00a5948042be0a000030077aa001902698800038068cf000220803c8900132c805019b544001803a504009c1b932c001808050b70005bc8046080529d025b7880060802291000a5c80cc0a2b6400243f5ab4000215678800042945d0003804ace0015408011ef0016f881d41139d002d0,
  0x1b8940060094c61700000c82a8081d4f10007dc8006d2008000120803dc9000cf4802a0808495000598805e080014b080023b0122ad006608000e91f4280803608044f900780c8006080c34f00043880180802c3902c1d8801806a7b800fc080b4e500447080980828e6100038080461246bc002a02b260004a8b1da400226530b8001201bc9c00aa0800593525ad0806c0801eef0024e8835813840801940800b930040a0800608137470030bc801e195db8001c080d9810006608044080001f08000bf076b390016080100f02073c802092666c0046563be000601ba26000e6080071f04009c81ea04efc0002a08016092cd27c806e080095fb6a9d0800c084c105000278811808011f50fbaa8807e0802b4b00297c804e051b100002024b6c0090040edc00720801c3300215882d4080017f32d18080140800ffb01892880060813c6900064480902bdd8c00340805db90005ac8060080028100f30c80c6,
  0x3570bc0004080230b000894802608197c900046080ae2950b402f469e114010e08033a100050081920825ef100022481140801f9d007b2c8040080120d1a058c804ec922c800140276500046080025103e10c805c0807d590035cc812c10cb9400340e34b40024511d640012080063db06a008048032190004e08cbec01861163e8002c08047bf0276708034080189d013c388006080834d000474800e090820005808140930021908030080c17b0002d0804e699594009808000fb080049301f14502bc0bc99400862c6d8001960802ee700279c803c08003fb62a4bc80c808014b130104c81200de76400ca3ae9180018079758000e144d0c00041e636c002408042dd000984800202e4c8001624bb74001e080303b0223b0800208003ad0800409003d250096705ec0004e069c4c01744c3b2c00b402800c026a0815fe90005808172,
  0x801ebb082044815e0808cdd0014e080ee5b8dbc00720412e0007e1f505400621a49e0002228f47c00083f320c005414d8fc001e0b5af8001208021c1042d648028080042508004630128c5018608005cb06b2c8806c48c3300348044ac000260800c91001f34803608002cf04299880480801b4f0060c8807603c54c008c08a874001e0e5208000c055ae000300848a0900004080de0802a9d003ea4805408001c9114c648004080166f001c74802a0800407047a00801a036484001eb6f17001ea04cdc4011c518cec0064080244312798c82e8080010714a5c480f00800c2f00311482e8471f3c007e0800e270048c080020825165000154800a0800cfb0306d8802608022b701c5ec807c080591700053480747d5694000c08001a508003fd03715500300805dd3013abc804208020b10007008010551220008a08000a70729e4801a08011d7000e08804c0801ac9000f008026,
  0x6f4efc01620823035001218801e080e6e3006474825a09855800480803661007da88024080027700e770800608000e5015d6c800a0807939002bb0805001ee30007e0837b0700067c8048080419300f0f48132080009d0cfa0080a215bbac01180f2ae4000808f36ef00001c8088080d2b30014c4800608000ef011ee0807a080108701a1dc8028,
]

theorem S0 : RSFrame.seg 52999966000000 52999966997410 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404414514004510504514410514514400514514114514114114410104510514114514104510504114500414510110404404514510004510514014514500504504114510514514414514410414514514514544140555514145154544155555555555555555545155555505555555545551545555514555555455155555555155555555501155555555155555145555555155155545555555554515155555155155555545555545555555555155545555545155545555555555555555555155515145555555155555145555555555555555554555555555545555555155555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555155155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999965991808 0x0 D0 7565 = true := by decide +kernel

theorem F : RSFrame.finOK 52999966000000 52999967000000 52999966997410 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404414514004510504514410514514400514514114514114114410104510514114514104510504114500414510110404404514510004510514014514500504504114510514514414514410414514514514544140555514145154544155555555555555555545155555505555555545551545555514555555455155555555155555555501155555555155555145555555155155545555555554515155555155155555545555545555555555155545555545155545555555555555555555155515145555555155555145555555555555555554555555555545555555155555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555155155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999966 * 1000000 ≤ n → n < 52999967 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999966000000 52999965991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999966 <= b) (hhi : b < 52999967) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999966 52999967 RSData.cov b hb hlo hhi
