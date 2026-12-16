-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065075
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:20:10.083823+00:00
-- url     : https://prove2.me/submissions/fc3851f8-ef84-4662-bfe6-ae778f26589c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065075. Every even n in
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
  0x8005fb0187f8803212f59c002e08015d700ddb8801e08263cb00047480a8080392500351c808c0805c8700124c80780c2e4f700000480be1f3bd8003208015490142c4805e080fb47002628800608888ef00006c805008305030000ec80900a5ddc004847132c02ee098f30700002086480800449011570801c08003e500eda8805408002cf0cb490801808001d308003a10190810014085abab00005880706d07b800488599c8005a25247400260800b8d02fff8800c08009fd002a70802e080402b01893c805408060df0003e480080c2b3c00be08023950030c0803c080062f4b7c388014143b600034067c080008b234c80070860988002a02892c002608000471dab48802a0927c400100800a637501d4800c1fc4dc001e080122b007c208026080048168133480c6082926f000058803418ff6000020801d0900326c803c17a52c00100334ec00d20800f7f0bb4a0803c0801855000a989638,
  0x2cb1000c009736d1000010818c081c3df000758806c08051a7035ba0807c0800137080020b03b5c900443aeda00040080002b0b3b20803008001b147aa8080560800bf505d9a486220800727240ab080540800577037cc8802494e5a0002c0801cb50051588012080114700e9d480ae08090af00afb880580805dfd028f3880320698e4002e0800d4f0a11188054083959b000150805008476590002b0803007495000040806d9301d8c88092126e8400280802fcf01fb6c803c02e3ec002c08e99e700002c80d008004690d0d4c8006080008956a558800e0804eaf0004dc807608000a721db3080142435d80028080443b024108802c7597600024080024b024ec8803c8468e000280ea33000260be57c0082334f8000c029e5000546084ddbf00012c80fc0805e73000354800808167ad00026c803008007c304219c800c03e954002a298120002808068570026d08002081b0e3000f34800605dac0007c,
  0x5d4c800d80813aed0005b88176080146b020edc816008000bf18882c80248d2bec002aa1ffd000841b18a804340809b45000460819c037c9800500c0d48002808002652a26b8801202d924003015768c005a15f3c0002011440000300820593000160803608000e30198448048032f440006080621d0012e8802809fd08005c01a410001e08028db0006c4801c141e64000e0801c99016f00802802181000a81832a0002a02910c005407578c016e0d7bf800120802b8d0027e48032086f7af000100801c080099b0f16f88020617828002a0801df50007fc808808011630c849c822a0802405000830815a080032900e40c811a0801d8706bda880fc86b4d0003808028130098808066080d5490033dc80660801ebb02f0788072080bed90016f4804623ef6800200365d8007c08003df025140803c080353b000af8802604d5cc0096,
  0x809a75000cb48030cd2b940012080142f016da080120765cc0092080275f048d58809608014d5002a4c873e840dd0000a0801feb112d34802a080005308001c1070ff9005a080658d00dd04806e762988001608008ef18ffcc804802de0400060800233032cd080ae0800175014bec8006081a07b000708800c0340b0000c0800407010098801a01e0dc007008000e9080028101875d00060cc9a8002a08c227300003c8014020ddc001c4c23fc000e081394f002578801608017c9021dec802608006d32cf390800a080384b00107480504eea1400460818a310002108006080044509aaac804a081642f00095080100807af5004b30809808001750712008066080610f00266c800a08069170008a080d408029110090b8802408555c5000190802808003f501a220803e080f6ad00285480120812f71001cc0801c081f861000198803c081b155000db080660800bc30fcf6c80300484ec0042bc7ae0004e0a8f3c00060800287af0d288018,
  0x801c99000f6c80ba08024cd0007b0804237629c03b008217270001ac80060800653ccee0080a0080518f001d40801a08015c1097a5480120829a29000908800a081f6970005c4800e074d6800521314cc0038080566b00060480c00807b7100a63c811e08041e7040908800204d6d4002208000e50672608026086c90500004480e40975aff00001481bc091aeab000034819e088b95d000038800c08016eb0611c0801c0800f170059588054080043f00f7e0804408008211ccc5880046c3ed00006080632f00288c80a2980b80006c08001c90234d88054033600003008001c1029fa0804e08038330209f4854801bc8c0064216d74005001f4fc00420811bfd000f688004083259900018080080e623000640800067080017f074839000e08000a710c8dc81f208002877f9498804e080361105558c8004081631b0003248036073e7800f630a824000808042d3000c2c813e10a0e000362c7584001208006470076308016,
  0x1ffa4000208011d7003fe08058027ab0005008002ef2b1330802808000c7c62dc0800218a354004808035b7000634802e0537f000840804445012eb880120800bf5021084808a081ca47001b90805a4e029400240800277006174822401f06c000a0800c5b56986880fc08033fd08c7c0804a0800097045a0c800c087d69300008c805804d84400a2a85ca000300800455ba624082a01d8080019802df9000200800e35005d70801208000710ce18c800c03596c00cc02243c00360810181000b508072037d6c00e47baafc00ac08007510047348170be66e4009608003a107d3c0802a1786f400ca0800c311998d88014095ae65000010802e0803d430434f4801e024888011a05570402961585e800125fe0f4002a1501c0005a08022bd00ce6c800a308a48001202ee24002a080020b2dfc0080240800083037fc8801e9e8fa4000c,
  0x802f51024710801c080064d193ae8805c08002ab18dde0800a0800dc900c29480960800469090c6080f808064090072b080cc0800fb50156c8815c023060030008001850800397009ce101800800ac188cc60801c06dcf800121cde8c008a2c499000060402fc000e6342e80016080040f00d9448156067d1000f80801f510670c080e408042610008d8802e08015d719d40c8006080019104e1b0801208009f5027b1c802a33e6b8003c080006b801f60803608046c7016c5c801ed3fb48009c0800047080025104c2c100360800295013aac80440801e01001e34809c4e10ac009008839e700002c812c08044a50044bc801c080007f043044804a629fb0006008058bd0016d080580802ba50011a0800c0818a490009d8802c06415000460801855009864802408005cb01b3b48078080002f080009519ba2d017608000b50182c081b6086d7390000748024116af40016080018d02562080500806c5f0017c0803408003a9008718817008008150025a8800a,
  0x80015b00f8408072d0953c02ae080f961004f0080400800d211723808026cc930400480801efd00ad1480280a26d2900000c8080080045d08004bd00691500289697a40008081073f00109c8066080007108005db05a93900900800869012488809c17d8b0000408014e3000e58801804f608003c051f600014341c9801c80b5b5d100000881c808035ef012778800c08003730280c0801608017331403c4809c1dbf8c009008005b300f0e4801e249c00001ec04b240018080788300237c801e15c67800060403ec007270c458006e0be1e6900000481ae080023983349082fa08026cb01a874804a080c5770001d8805e01db5c000c08009a9007a1c808c084b4430000dc8004315bc4004403c01c003a080038f004b7880541fbb10003808005810343a080046bb038029a09db0c00ae474cd8001a2e0fcc000cae030400664f7d50002408007cf049c78800c,
  0x8003cb00b1908006677ba400020804e05020b4080601d57800078026290001804c76000120800209008534801608023bf006510805a0811f590000cc804e0800d85535d40802c084c1bf0000988004080124104482080068fb284001e080281300f4c880140537700036081e5150013e4802a08012b9196a90809a0800c5b0218ac82664a2b700126080091d5534d4828808f2c590000648022080004f894f3081ac01ab8800e408d130004808001b74566208010080015d0492c0802a080121f002f948048080017b022c5c80128916d8006c0ecb2000240c40980014080026908004a301a8f100040acd8800380432e800be080026b00a704805408435e3000054806817f74401002ea2bc00f6a9a2f800f608d116100003c81d010f5dc00760f066001100a2980003c0a611800400802063033fa880203d92080052080033d063c0c8078086db6500006c80ba,
  0x800f071a22c08056080016708800480480866a8100004c8012776d2000360826b99000304802808006f102e6d4804e080003d0869888012115c74005a0197d0009808114f5000d008706080017f29c55c807a0811bc7000400803027b6e00004080010702c23880360800a4900d1ac801818c3e400021339d800041280700024244638004a5a971c001e08046390161188010082012b000858805668e19c00e808000c50206c4801e080062f02f700800808019ed001bd0804008009250a78b0801402274800c60810f3700014c800c3756dc001e0800a99003a58808208016b5076f2c801ebcdbb800500801ff3021898807e05c51c003c3892940022046830005408006fd13bfd8805a58b264001e0ffe280038080157d0084988198080b8750029788406cf9b64006208000fb210c28805a01d1dc02aa081cbd90000c0801e0800fd9021a2c80240cd7f400f6,
  0x80b041000464805a3a3390002a0cb764007208005fb066b78800a1de6440012026b80000c080016f080048b00c10900060800d2d03d55480260801d630129108022083b4b9000234803e08016f7065350811808008ad001b6080c877edb000400823603000b70808408001cd0467588020042c88000a08000bf0d980c804808013df000e7c80aa5375b00120081f4990005b0800c08007eb00a6d880ba5880f4014a01a7700018b5e040006a08010730349a48062043e8800040801387034e60800c080070913ab988036080009708004ff063a5d000c08079010007bc8072020a6000060274d4016a0825c430007c081fe551bb402da064a1000246dd89800c0a971a8019e08000a312c96c802c08009050e0bf48006081d8b50000e8804c08032a7003cf0805407f0980012407124000208006d3003dc08072080314b0018a480160801c4b03a6b08044048bd800e8080008306fa6880cc,
  0x800175baf8dc8042081edbd0001508002080047f04eafc802a01e308001001db38002402ec5000080800b6f0022a08012081d9cb00010480042bc674003c0d01340024080262902493c803c3aa304004a080004908002832e8fc9000421efa0001408000fb019b288124046f5000480800ae50076e0816a3720c4008208008e901be58838008000250953f884260814ebb002b64804808029ab009bfc800a241de8009008019810141d8800e0821d33000554800608001610484f08034dabc68000e08dcc4500004c80120832a830000e8808208006790a8f6c800601af88005009e037d0000088040080326f0009788006080011b017364800c4cf2fc001e08015b502848880540800e2f015330804208000a3087b7c8116019d800064040e78005c080004308004550cd001019008001d30c26a0802603c31c018a080475d00318080780b283001686675c0005c08069bb002ba8840204bb540030,
  0x804c79000fcc804a0800ce50022f0801c0800aed05fa78805cb2268000460806ceb018ec4808a08000fb01a5e0800e03ed04006407ec9c007e080afd5000f0080d4438da804f88f23a8001c0800f6b1f07d080986c880000be080063d07cc148042032a00004440a73800460312b400180c375c00305a6414002aacd29800d201ec3c0020085a97d0000d4805e08257db0002b8803c0803c0d016770801e22db44005a0800cb500300080a20801867002ea4804e0804ac300c2a08024650f58001e08006b9002b44802c9ab854000a081549300015080201076b0011a0c331400060800d4f04bfb080100801c7300ddd0811c046108000a080ad3f000594803818f32c01320801723000eb0810201a07400160800029170ac0864a080615700024480660804f070007a080964e692c002e13c0f8000c0675c000360800de500690c8030,
  0x80030503e91081580807c67001b20800a0802da101b99c80022110a8007603a98c002a0804897000fa880a4080139304e500806669cddc0052155370008a08001252d0f3c802a292d5800a80800047080047f0393790276b25c3c002008063c501d044801e0800fad0a73308030d13cb0001c080009502b3388006b7beec001e15a05000501f4a1001e40805f6500031880ea6f027c000808009c70eafc4801e0803577002b48801e031dbc004e0800cc702749080be0812a370027fc8006080044f2e72f880140804f810069808010080006508000c7099a21000e08012970896bc8036205bb8002a036d940120081dcc500031c83a8083c52f00005c8022080008908001bb2ab5510042080007f08000df0ea30d0012030168006675c6e4001204e25800023ede14005a0714a0006401d32800b0080008b03261881920800d2100c7f480160820bc9000df880080800edb006c38802e019df4003c,
  0x1888880036080075502eb648046080001d0c4d40802c09e7f8000abcb80c01640328e40028386484001808d29bb00002480ba45b80800c20ad89c01600803ae50019ec82ba01a2a001fc0a7b98037a0800b8d003bec809401cb54005408002ab0645cc80080808867004ccc80040801da7000bdc80122088d8001a08009f5015e74801608049b50019c880020198140012080163d0056e080360800a9f8d2fa480360800125018de88022080040905b17c800c0806c5500609c80620cb66800102990e8006802a608006408000590cf4b0802a08002813679a4801208131990000d880509420f8004808007c30305188010216ee8037adaee2c00f0080018d00c79c80220844b0002603643c00285846f4002a0310e001640803b9f013d08812a8a9d2c003207aae0001808004694ee450805202d2c4000852ede40196,
  0x8000c719f038800e4bcb44005208000ef0c217880fc91404000fc1a6ad8013e0458ac00141882540006080ab010001a8805208fb4d300003c81580801639008f6c831608002dd5b42388144080f047001230803808010c9001be080040800ab5005d788020080121f35b178805a081ef1700058c809a9e1bd000240800161a6c9f880440800fa7063c20802804b9f0002c2882d8000608000bf03f4848084080001d08e10c800ada7a500104099d18009608e70dd00001481a8dbdefc00420837f810000788026080de6d00631c80220800b2305ec08801a082a88d000b9c807201e560015c658678047e08001f700ab54801808019cf0d60a480260800da302f2f080764b50dc000c08112270029ac80140acc7c0066080a231002248801e2f3e6c003608016e103fef080160365c40086080064d0ae9c8803a080106900270c80380800df300369480100800737013d7c801208048cd00a2f0805c,
  0x800c9506c3bc802208be7a1000060801414f638000c0528a00018080486d004d9080461abb6c003808016b50038cc80120273b0001808008cb0383e080060803991002b648022085230d000030802a231024000e01e2e000d8026b30004e20944400b4752cd40028080220300636c802a0805ca701144880ae160f1400063785a000440801c99036a28802e01e5f4008c080c30100127c81c60893a8b000018803c0809f37001320800229de24001e08000f101a4e08004044928000e144d84006a0ae3d801e22cda6c00ea083ea5b000070809a083594b0006e4800eccb740000cbf5c58005a0801d2100574c808a08001eb17cf6080167f7b74001e0803325014568809208000f13af00c80d008003fd09093c80241e52d40006874920006615d3d4001a148ae000460ba6cc003204a9b0001e0626e4011e,
  0xe36f8002a442c0c003601cc58008e01d4fc00540801b23001f8c80920800aab683f30801223d59c005e08000c1080016104a7f10002080ded70007ac80c4946254002c3d018c00040800e751ee244802c0bb4ec001205fac800b2080075700bed4805c081b1b7000c948036080052917380080580808baf0001b080022b376c001e782a50005a0c8be40094080d03d000144807808033eb000f6c8006080c92f001c68806e04292c0252bbb6e801ce081fe8b00028c80f608003a9011990803a6b40b400420803b89000fd880389e26180018080006504c11880060d3b9400160802231007e60800808004490320f080160d7e2c002a08008590d5330805408308b70001f8806e245ac40016c1d5e0005a1258a400b4080042700981c839006c72c007808003d70224c483f8098af4f00001c8064061ee40060bd88d4005408002599c89948038,
  0x1ddd70030408043270006a880e008002693e8018800a2a1adc000c0800137030e94805a080074b02aa08815e776b7c0102228a780004081d71f000360800c080009508000ad67f24900060810765000bf4804a0428080004019c20000c02f328000e08014bd00253c802ec46e90004a020b9c002808054190033b48054080046966a4dc80b6080038f04e95880fc080008907fa2080d008003010967808158080673f0009d0822c080d7db000f788050080008b1b3e3880ea099ac4016e0801edd181348801e4f6ce4028e0800a8b003d30809c0648e80004024a500014080184d0016d8800408000430b59e08018023fd000420877f5d000024800c080298f02010c808408037c9001a4c80206a196c00040980f400063d27080018087060d000108804a0806227000a6c813c765654007206cbe800740800f5b05333081d2080157d009e7c81c2033d68038a080ef93000294803e,
  0x84ec4700020c801827802400600801421016cdc8004080011b080043f03fb7d000c0ac6ec001a08014991f9be080121654b4002809e9b6300000c80060827d2d00012080080800a21098d108076080065511b3a4815239c2c0023a080061100aedc830408002654e8ff480503d302400180e0c8c001c20d534007e08032350375c0800e18bccc0010080c3d1003c24800e08031c70044a8803aad76cc0050cd049c005e0814831000c18801808005ab01543880980832e800900355a8030c080340103aa0081bc08016af0086c88004080164f054a80807a0822b6d000e0c8082080031d0800443012d3900601c11780048186048000608021c106a50c802a081e8a5000438801808137c9000108802608cb75300005c803c9b8c4c002a080ecd7000950800a0b74d40036a52d90005a03ec04006608008ad0b13f0819a0474140016206c70004e080006b33299480200ab75401c2,
  0x128d6c00260b8708012c0800e570205c085700800313137a20822208002c5011b8480340803a1504c4c480b4080009d08000c50a917d001e0801c2b005c70804e0800065aca1848036080433900bc28803c385e30004403dc18001008c4411000048804a161b340016c633480042086933b0000b4802602fd88000608008bf00ee4c8022986838005a19cdf400ae1de758001a73c964008e04cf680054036900001a080591702df8c80223c8058001a7cbf14003a080014b02af60800c08250eb000078800808009a900234880160a2b340008080009dc0013c802e35652000500814bf300038081780800bf502c970818020e0b000182d89a000600482a000740800ce3002ff8809a08e53c00c6063c7802e408003e565f830806008141af00341080520801aff000a1481ec0800fad02148c8042174cf0005608012af072034805a08016091b7cf08036,
  0x800dcd06af74802a080e0e30008b8815e0e7e2400120a2e98001c080136d04e3908012080038f005fc480e604a72000729fd834001685f23000301e23d000427495ec0020080287506a6e4802208005290165d88086080631700082c80221bc10800080801f0d075698801e080065300493480840801549001f34803a08006831646d0808408005cb03df088014065660007e081810d000ae48022080078d0a6f2081323369fc044435dc0c03b4051bac00fe08000893a20b0804813dc00001208006b915fb8480060b0e1000040801a23011f88803808009a300870880167ad744000e2038f0009cb81de80012080e95100115c8024081dc6f0003bc801808024d700061c800621e6500054081356100015880040800aab9d33808008089cb0002208025b1012c6c8044027a0c00463c4cf8000c27db000030d1c2e0006ca4f2680072,
  0x8050350018d8800e16f1b4007e01ff90019e080085109226c8046080040700ed18803c0a99b0001a293164020209b2c8008002c2e800e208014e3000ccc807401b854005a080018d0b96f880180801ad7000f6880040f40e0005008006fb27e9c080308a7be0002808009eb7e9a5080180800bb700f720800601d9340068091a5830000448060091bbeb000014806c0a6a9c00460803e410020a080d4080037708003ad007b99016c080010134d1608234048978005008013eb0080d8832e0800709aa591481860aea500050264e50001e01f99c00a608539800504655380034080009d18f9c08072080136900432c8006043530002028ea300048061280002808002e72409908018080032ba77000804805e83000020800a6300182c800c20b3dc004c080089b03852c80da090778000c08018df1f711080180801709076c40823a08022b701f8dc8508,
  0x27cd80024080069d0bcb208030082674f0001808224043aa801da03a92400040800407004b24803601bed0004808003550ece80809e0800e2f01217c800a08075a1002610803c080002f08002f508f47902a808018350f60c8804c080003505847080840801ab100b1a880501fab58001223fc0c000a042ff0008c31e2380004080d15900039080080801f9702d1408052080a60d0004d480084dc7a400a2453a1801f20800209011d64821a0801c3302dd5080786cb1c000d2024684004a08002b30057e8802a05c494003c080aae900028c804608011a50759308006080163d00df5c8036a7b9380008112ce800ca101dfc00d27b8070003802a800029205b56c00d8cf3b1c008008041650057f4803a08d3d80026080d259002534805271c118001808052b1000948800836216800420652dc0052080004f051ae080a209186c008a,
  0x23fb8004208002a101dfdc80fe080c0b500969884f2084f4c00480806a8700058c806408027c10032dc80480802ddf03f6fc80320801d630008a8805a659f74020a081a91b00059080960850d0500002c80be0ae1f8000e08013af0d10548016080401b00ee20805a08035c3000474801e030b1000c604e51c0006080014b00e5f8800808000bf080013d18afe900580805b3d00ba18802c0800c8300d0008022080546b00f75c806021bb7400ce3675e004b002e400003a01c8b4000c080518f00c51c806c0802b4f00405c800e038c80001206cb740300081689d000214800c05887c015608004b1d8d8b880480820ec30009f88024080062b003d4080300800ab52b7f208028080041b0055b08024080e0350005888072080ebab00453c801e019c68001807123800120800727018dbc80900800fd90018cc804e0801b2301de68801208653590000b4803e082976d000068801e0818bf30000ac82380dcb540012,
  0x8005110263e8804218ae9c006808008694a7dfc801ca252ec003c01a0f4002a0805abb0002708050082f809000110801c08351e900007880326d9c64003408041b701824c80085824c40016217a10001408005cf0c1c1880e40800017080006d914381000cc883280010dbf0480006080062fd85dfc8030790f5c004e080095f0963c0803c1261c80324080009506a380844c08019cf002f1880ba08a46b100008c800c08044c9019ebc80586bde4c0026080035908003b90096e100c45afe58006e0410fc003c0803ba700127c803608021590144e8807c08002dd083e208042094865d00000c80540844153000414800c5db7fc000e080015b1f4440801615705c001e0800089080008b021049000e0866f4f0002148010080026521708c80020800a3d002cc880a202b1cc00100801b6b103524803e038a28002a0800241006e6c80120800e7d00b140800a0819f330019a48006081cd230004e0801a08000e90527b480b2,
  0x91440001e080d1bd002e5c80240801a7d03261c800608001af0138308014080020b0800277035049001ed63e04001e8685d000460800287022f74805a15d830004442296800540800053080011997ba610024080d169001048808408010fd000d70807c0264d8003608130910010bc8060080017b73782c80305813ac011408399cb00024c805a080094d3725708264082b1f50007f881c22a48240324098559f0000248050080076101621c805a08023ad00bf0880063983d40040083a295000684801e080017f080037700ad41000e080010100dd0c80063b7cf8003010d7f8000683b8d400183a6ffc0048080032b088dd4801e0800d690018d0806c0800de501f6e8801233bbfc008408031ff000734802e080b5e7000bd08072080136d0638f4800c080085f07a9dc801808005e7013884805008738c700007c805a081fdf300035080220800167082df4837a08018c113ed28843e044cd402582b315400060e4920001c,
  0x80d6c300206080060806cb30015d48024081ee35000b0c801208005fb0db7d88048080024b007c2880ae08d67400a60b8f5000381e794000b257cd14013208002ab04d02884c43be0f000220801b8319caac801e6402f0000699792c0008080a05b005764803a0800871052620803c0d6218004408016f92686608172080072701af9480140801d5d001564800408046f9002a8480c008019510048fc806c34758c002a09aaa00062042f4400be0349200030047b80001e0802f4d000834801403433c00124fdf4800181698e8002402a380000a05b2cc00140836e8f000694801045491400060b3bc8003e3bd71c002a031988002e08015d7000f3c801409f0715000014805a16a17000ca080031d08003df00ff55041007ed04016e08002512fee8081261a311c022298569000b40802e6f03e5b8802227b3940042,
  0x8c870004e08277e1000764800a0bc580000c0800943004d5880b6081f2f500007c803c0800b150e5874801208106390029e080780800133016030805a16d97400280ccaec0096080015b132cc080c208028210006bc800608038e106f95080466234b4000c14baac00ce394330002a093658f0000148066098d2b300001080162edcdc000e080175d0035688016080035f03645c800c0806b1100048c80120457e000300204c004584023b0029209a853700000c800e080156b000d10801610a9c4000e08eec8001e01d66c0004080035b02154c804e044e08002a08094090062dc808c0876b1300002c801608146b9000630806c0858e25000048801a08027b903255480180800bb90341b4804617efc800bc076ed000160518ac01520800f9503ae808054bd708800100804b310165a8800e021d84003c019afc001c081643f0000e482c4080007147d3e48002,
  0x8000fb103e00800e11fdac001c0d00d400300c7df4003e082f7a7000410804609293c500003c80aacbe3f001080bc6e0010045f42002a2021e0c01ccb93a6c006205c5c0003a63a59c00080801085177ed48010080ab01004f1480bc51bbb4000a0800df35fb530804808001cf51618080ec0800dcd0024b8801808fb18003008007cf017ca8803a081b91100065480181156ec0018080dff1003c6c806608000fb08006fd01060900129c6294000e0731080024080128f07ea10811e12033c004a08009fd0138a080161a9604019e1e3b58001405a710002208003b315b73c80020320c8008a02543c00a02e10f400020800c910117b08048080062f24d8a0812408b2379000018840e080285b0016ec807e8ed700023a0d17e400024ef8680054104da000067a9a04009030b2e4000a08035a10006608038,
  0xae0894005c080010d189014807e0802051009418801e35755c000c664144001c08005cf033d2c835c7ed18400527bc7800044080157f001b288034080035b025ad0803edaf4f4001c081d8610003fc800e19acc0008818e4300062080298300755c8144069a4c001c0d37ac000c4f776c00140801ba70633dc8124080051703bc4c800e08037a300a6d8801002cc28006c10000254d1a5080e41e9fd801100aafd39000008808e08254c90000fc802627b840001c188058012e02807c00101957ec002010000176bb8a4805e08020fb00e430810408ee2801c0196ff8003c08017e100129081281699c0020432e74800a008001a31764188032025c54004c08001b10800445009b65001422879c00780805413000dfc81f8083471b000124810c0805215000f8480060af1d00104b9b5c8002a0809031007ea4803608002570268488004,
  0x842c400c2107fa8003a0810c19000a2c8050b6f09c006a08002950ddf7080560800fb30056748018024854001608011a5402798802a1a076c003208215350001d0802a0801549000acc8024080078d1d711c80640800fd95e4dcc800e0bf990001e44593c006456c1e403f608006f10e3e8080020c8564052c08004b1005d3c801a0801025004d30802a02f32c0006097dbb9000010807e0801e131a369c8010080145924ca5c8002080024b080026b00dc11002a08001df013d14807208002ab148148800c51cf20000a08042dd00594c809e08043390049108072031c64001c08015290013748018080671300393c8006080351d007b48800c167ee000200800773002fe080120a1434007008156590002ac8012dc07e800840800e1d003bd0818602747400140803a870071e480121b3d88003008002b3078c5880760801f4b01fefc816a080033d012c28816c0815aed0004208008798130003a,
  0x91aa7f000018809c0800a6f001a40801408000a347f5188076080143302874c804a0808f8d000458806a080060d0898ec800232f3c0003c08007510052a8800ca63cf0002e083f2890000e480de08012cd001248806c080008b028a4080020da944017a0a196801d808011d110948886060a46f4001208004d502965880180e36b800320800e6b04e4dc803c080265900e824802408f1c3300001480340800295cddb2c800c0800a75001854803c4ea86c000e080017b08001b10e03010004080f241003ca880260801a5112f82c8018080021d009d0c80820800907001cf880ea088b29d00002480380810a710017ec802408001d30d36e480660814ef70003a080340219d8010e080636d00027c8006080003b5857508002080a91b006b248046bb7d00001408086a7000418810e0da9b4004608013670c3270826c0821cbb00009883d6191c1c00740800199160864801e08003477bb8a88076245544000c065acc00620802c9f008bc08052,
  0x2d50280026080116900190c802a697b980084080025103cb3082921f8bdc01ce0802e07071cd0804e04ea5c0014c7a27c001810ac5400040801591013854805c08073c1008da48022080013708001c902e6c900ba3fc654003c080015d0c3bf4808a08000ad1960c8801a08b5a8d000094801208014bd001c008046c440340014033014000c1f632400600807db70012348012108c10000c3ac2f8004e0bfe34005a0a275a3000008804269691c008a03b63000480816f9f0016c080ee08002e3044c3484c2080001108000251dfe21004a6cd21c00240809b1d003d7c80040e19e400aa080871f0001a88024051fe0001608009052530bc806e08516470001e8801006958802ea0800ddb0041d4801207b440000608013d50021f48028080020b0146ac802a080329f02da50800808014e701a3008016200000584d10480180807b5f0007a480084b1f6c006608003a94d1c388028,
  0x800a9f315c148046216fa800441f6580003a0802e0300282c80aa08532a900003880900442d80046c0974400b06a300c01c23326980004080269b000c60801e5ce86c002476557c00029fae98003a08017ff0224dc805c0817b39000104809a064e480180470f88006e01e994006008000ef0139948088080028d575db4835c0803b71000e9c800408003d100ca1480383f4e040016080089f0cc2d080663c3144001864910400c0082c68f0000b480c00836d0f0004d4807425f8d400100809917000f548006093c60000ccba708004408005cf5fa280804608001b10156e4801802502c006c08003715cdad4808a0804601002508824c08000590f3e4080f608da867000024800e08255f50001d880240800f07064fd0803c0800a970355d8810008000ef028cf880c6080b903000e94808c08d717100007c80046c7ca4006e021bf000060c267930000048016,
  0xb564800580805c2f01a1a88044041390006008015b5000a908054557528001e08003a9022b7c800a0823d950001f8803c17c700024e08023c50154cc8042a8c0e0003c0a19a8d00000880240271a0001c1e9318003c080c03700129080480802c39008ca0804a0906f4000408dd70d0000548014082097500073c801608038ff006f90808403ff7801102522d800a6081cc4f0010a482e807629c022208006d3016f08800c0802a73018c30800608092990001d48048080417b002544800c6c5f1c001a0800185080025f05a3f90006083692900022c80060800c4119d8908090076f30001c08005cf0927d882ea574c040054078c740084085f1670001c48150043e04003a4321e000480800f67001b3080022287e40034020964001e0804459002b38806e7852840022080ff2f001c088024154ec00068b99f30000608004fd01f8948060082b8710004248048,
  0x809749008dc0801a0800a97d13e94814e080022d006930805c0803517006058803a09a44a300000c8044080bfb90011e480940804e6701371c800e0800b2d0016b8802409542d7000010812628efd40102080663b0195a080160322d4003c081fa470001bc803208002b3031fe8801c08019b10d8ae0801e08001eb02097c8050655cfc00409eafcc0024080189d00111c80304db02c002002e1bc004608000b508004cf03d1d100f20800e350243d481366e5e00052808652e1000030806601e5f4002608038330007488012080011bbd25f480120800445086350805a83f71c00480800cb5001c348030080181d000f94808e080457700357080cc02bc38001202f6c400600810cb70026c4800c0802a8909ed5480300803cbf002b2c800608010c1008fd0803808021130d85e0803608078ad000df480721a6870008477be3800ee0803c4f004b9c80060801343037ce0800608382d500021c80080ec6fc005a0b71d00054,
  0x80073700abd88074080153d0034f080102a7830006e080108500b0a48018681acc0088183d8c006e0820a89000898801c108de00050080348103c7c08034020b98005c512960018402a73800ea35625c0170080055700c80c82d60805395000e98811a0800761003ee4802a0803aa5011db080700801e2b03ad10801408030d10014988040080615b01d7d8803c0801a6b0225908014030f08000401e3000122083d65b0000ac80120267c8000a10001df02e2fc806208400ff000040802263cabc00980890a4003a080016f00ba78802a0800bdd05d77480120800da306bd6080605bf5600068100001326e870802e08001cfb2e9fc8036081fa110013f88296238384053a025c48001008000b52840b8800c4e8e50000e08157a90025648010080a6cd000f3c801e2bcc08000220ee1c002e080359b007638806e045284000a080011b0455b8801e08018f5001ecc8036,
  0x8009d90022e0801a080051500367c802a2630180106080031316f1dc8078080065b13a52c81320803e0f015a38800219fa8c001e080055796f898801208038c50014d4800c0825d7b00097480b20803df3003bb880741089d00078076600005808010931ddc308024923c2800200800ed5081ad8800408027ef000cc080181a9a900050769010006a08b1cd9000024829c080001733bf9c81960814669002fe880d404a0b001b608000c507172c80a21af3600028081090d00087080140f15b8016c0801d69001d708032080877f01319c801c08091c9007e9c801a080a9bb002240801e4f10740004080298f01bd5c806008000d30434948168080007f0412a4802408066b9020fdc8050a0b6640006081381d0002f8800a48a29c001e03a5480032024f7c01fc0a3a90500000c85caad3388006e134d2c00040800f4f00624c803208002a100a01080460812b3b00015c8014b2786c0112,
  0x800107010fdc802e080235301ba20802008003b900a1e0801281cdcc003424f57c000232aa3001860982cc0048060ebc003a080ba7f0037808002063304002e134ca0006629e6bc000c0800df318c7448074095b64002aa868000028080019108006110192f100e607c424058208009c7b8e920803a038ff400723c7cf800420508d4002c0bebdc005e08003377e5fd080840800d2b04666880120805623005364801e19aaa8001e0800a3d0269dc80720321a800200800cbb008678800a08f0923000024808c0801475043ffc81000538a40140082702300026c805a081c03d0000c8801208000490f1384804251562000cc191fa8025c0417900078080067f068d6081e202a8bc0088080e1610014dc827e5f3db0000a0804db300426c80180805e310005ac8024081ebc9000e648024080a65d00360c800826d58c00100802159002a548036,
  0x8017cb0382d4808608004fd004570804208001c13ef594803408047fb01b1bc803c0804c1b009f0c80b6080038f02e6a083643a3638014c08011a100110082daa2c444010a08010f32902e8807c080363707884080240700f80020cca5c8001e0800c5b22cf4c802e3e0e20002c0801e4d04262880a62d5e8c0018080188f047724803edb1df0005e08e62c004a08006230ea280801008000c50b03a0807a08001f7160bac803c08000e30d3b44800c16cafc003a0801a2100caf88018083934d0000d8803c04b9c0000e081154300118c80dccc23ac000ca2fabc04be0b35beb0000088004021630001e08100c10000e4804a162c80000c0818b9f000218805408004b1332540800c0a2a580054080010f81110080960800251080033b00694d03ee429bb80066993a5c00060800595005520807a0804f63014654805208048f70042488098081386b000d88802802c8c8001e08e95f300006c8008,
  0x800805016c20801e06da1c00240aebf40026023db0001c0236b800141056d00052080f0e3003abc80020800b8902cea88040080a535000198803c08027b3030270800c0805d55001f6880200952d800f0076ad803008c7d2800a82208880096024b8400044aa68400200801af300692c80900802ee700135480220c603000200802159075b3080886226e0000e080187122a134803a0a7070000214564c00dc6cf38400625ae57003900ade90007c039078001808001390f9eb8802a08001c10acdac805408014cb000cb4800608001b10e7c0080067bcb04004808021b30390248024047ea40218adf44c013ea381f00016080b4bf0010bc800698f6e8001847d798009036b08800140fcec0005a1c015c00100802965002ebc80540854c4001402171c00400363840030,
  0x8076630034c8804808000e90146b880080800a67068c488048080038b01718880ac08001070800281032e51008408003ad00a00881da08005770316a483de2ea7a800909271f800320682340024081d3ab000454801e08002bd01b6d080542a49b8001c080004f08002690a3a71004408015910298488040080238f0014e88020080095f002e88803c0800529005390801008002f548387080780800043080008b067b61005008002391aaa4080360800bc00240800b8d1b1cb48012d79428001808027e30007188024082084300013080065a893c003c080d88f000584804e51d9f000785fc2a0000a080a5770090b4810a08028810611c88138232288024608067370016b48012048ff80034081ad71000270801e08029230065648060080195b201eac801401c09c000c3d2b9c003408005156f8b2c80620800a7f003a48807814eda80046080046914256c80bc73cd6c03b802b3a400cc080050b01cf8c80240801997001f2c8012,
  0x800641003d2c8020051c64000cb4b47c00220800101080045d04080100a2080022301cd048062d9b8d8006091be08004c3a00200048080283f000b70819a2a149c020a27e308007608070c3000b948006080c31700171080020891a3900008c83cc0801633191e348060080c25d0014cc80960800bb7001618804c03297000380803aeb01a540800a080239503528c804408002e734b3bc802e0b2038001e03012c006008037a9006324802a08025cd00cc4880560805aef00065c80400601ec009c7fc3a40018080011902478c801a0801cb50009d0806603e1ac00644ee1fc0026c924b0031cd7ffe802e201a9c40012080091d246210802c01a188000608005db0037dc81bc4c9e1c0028080a7450009cc80681e031c00fa0801b470eafc0801808009230111308014872228005a165e740024080568900c13c80222293f8003c023850018c,
  0x806e890020ac8038022574001608027370054f08038080753d000680800c0738e8003a0801f9d00408c800e04b638006006f898001e0800d2d0399ac80460b8ef0001a17fbac00060800257290db0801253c47c00b45e174c0010139dc401220874bf70000208024045e4800e8d5e2f80014c83ba00058080010f0ae510808408003050286f880140821899000800802a08335e10005d480a6080003d08001b10cbca1001402627800283827280048676ba8006c080a0fd002580810408fb5f1000028809a08002ef01f56c804a06d1b00024080b647008b78802808004c700484880a43ba2b000d20800a75005e0c802e08005a708325083260264bc003a08001e71fe330801ad3c5dc00ae080815f000980819612bf64001a0800061080006b1a55e100b8add4b0019808002e33979808008198250002808000b3080024b02ca61001408166af0002a880ac2077200102,
  0x800067080009d04e0c100440802ba3012878801665acfc0012080048b005388801e3b5f5c00382c05cc001e08000a7677600800a3615cc00260ec7e000280bdc3001fa03ced400720800dc90302a8811ed2257400b608110c3000410803408401800a203caa401500ff99c001e082272d0001688002054214003a023eb00044080150b0039888006019f04003c0cc778900000480e2080003516e90081c4030f8800a20801aad000964801808003e508005e7008645004634b1f8031808114df000348802006a6d80046442314005c0819e8b000124809001e3bc004001f1ac019a0801efd003410808e080023b0239048038148bec0004cc573c001223ae280038db7cd80004080546b027b40801a0807f6d005cb48084080112740b884804008000c1018ec480925f19a0006c03e9a8034c080621700e0d0835c3e0cc80016,
  0x61ab7400c80ca9dc01663cf07801c40800305013cd0804811d7600166c7e7bc002a08009ef005c40801e01e9e4001e9de3a800122268b400a2080472f001ce080440801669002f38800c080083f049240800a0339cc00740800f4700123480120803085091160804c0818880026080c6a100022c80a808001e760807480cc22f9f4009451690c008a0836c3500061880c61d913c03120837d0300010881ee2be91400ac0800b2d0111fc8018676c5c004e6a04e80026c5b4bc00660801345000f10802a269a74004e2945200030080089b05258081060805deb00063c803805669c009016fc54000c04ceec000a1653d8007e5fb464002007924c0042402458004817bdf8003413d100009c08016f9002cb8801a08002ab870284813c08016c30ac65c83b4062a9c016a080085f00f8208190,
  0x80029313d45481800815b15000a5c80800809aff00022c8052125640037a080d235001f3480100804f0900e0c4803c08007db0477fc80d208009ad03bd30812c08057af000d98813808008bd031ff8800c0803e2f0005d0801401ef6800360839217000434807808051d300b52480780e183c00be040bc000720801bef0497048044080118105272480122ac37000244259380012081207900055c803c08029bf0cac7c803a08014330036d88036048bf40038044f84000c080181d022c6c8094080022d09b6f48026080cd9f0029b0806a08186790000fc83200800c9d00128c801e0801ca30011208102021d640210080623b0037648012080205f054908804c0b46c0001209cb7c0026081a93f000550800a081378d0014dc807208009234dcdd88060119478003c08004cd015ae0828408022090006f880187b6548000c03f25000a20ecc1400a61e1bc0001808aee0b00009080126ba6fc000c,
  0x800d690554d4802a0800abd064e1080540839ee30000688094080002f08001a505ad8100e408000c707456882b20308f4003e0dc798003c08366670003e0803c0801d5d00fb78801c59ac900090080b0690090f0805008034ff01bd90802842c060004e0801f0f0a43ac801a1ca45000102a7d10009203f6ec00a8080076d244754803654e0b00184080f4bd000708801e0800199018b64805001f1bc009008018b900923c83060b81c0032404d7e8002e0800dcd00564c80483202bc000c0800259239a5480066830b8001403ea40002a08001bba437c480580801c8d00606c802c0812faf001dbc80460805c39001b4880b497a850003c045648000c08039cd01cc2080e008005fb08006790043a10046bde394001e0b83c8005a081285d000144805c3bb8d400ca08058c7022a288008ab95c80094080010d032b20803808004c7006970800626da5400460804561001338805a,
  0x20f644000c02231c00a83046dc00a007602c002050349400460800727167c40803e0817e2500253c802a01a9900058080835d000840812e08055850134cc806408005c900dd9480680800d3f09e07480cc04c01c00e808022b700d734800616ae68001408001df0471d0801e0800935012e4482ee080c8e700980880ae0865e6100004480ee01c4a0008a04aa9c007a080076104c8c880b208002b37a970c8030024f84024e0801aab00ad38805e0802a2f001164800642bc70001a085549f00003480460888300008080028d00dea08024080010108001af037739009a163e0c004215dda000660664a40008087cc190001348046080065b8eebe8806604ed2c0050080187d078d34806c2b213c00160801faf0949f880a408000830644c0804c08010af00bce884820800e270010e4807208006a30b45c0800a08038570008f48042040518002604cf1c001608091510029708086,
  0x5c26c016c0801bd703c084847a0f0e40022835d9f0002008007f707eaf0811808000250800049248b8100485afdb00018081b2a7000cc0807e08018490ccfb480080833df300007480161d0fe8000e080021d00ec24807205b918000c08ae59f0000708028d5e0a0006e0c3e5400180800b29030a5480ca032280000202c23c0066895390001041b7700078080031d080033b0113a1000204dfd401c8039b9c007008792d700003c813a0800653032e5880dc0f9900001408001b708002650133e904142bdd7000281fafa000680813e8f001f7080120806f5301a57c80a04e7b540066100014b00d920801a4767bc0090080024101718c8024080040f22a8b480822ee240003c025128004208003d703bcdc809e0800923caf5c8802e08024170414fc803c08027af08619c801a0802a9700068080040aabc800180800d692c155880b4636c600012080f9cd0001a48044,
  0x80008b052428804e04296c00d804c6a40032080023906ed68802e02ea940008084b74002a0806475000ae88006112dbc005e0e93700038080cea5001ea0807c08079d50012788074027b00001608023bf000a44804806099c0036328668005a08008dd00c984800c080322901082480680802d3b00278c80127c388800a80809ff5007af8805e0800f17212574823608010a302152080360d6c0c0012080006d08001a50227b1007005d6f005e44b62f800160a2e94001403f6dc000407e4ec001a0800c2500abc880300805cc301a9a880e808001cf389d18805635c794003408001f30482dc809208005ab0081d0800a495414000e0800a610025c08006080028d1c04cc8064b922fc003c3e2f5c000e08586730000588048076898006a08027b3005c1c801419dd7c00300800cf10024bc80960800ae7016dc08006082a455000164802804515c002c,
  0x193680003618ff540002080015b033590802808002778ae1c0801e0800fef0d974c803e080009706cc68808e047fac001210bd98000c08253610009308018084becb000180802c0817807000368807e080079f00bdac80040804577023fc480661a5ff800240800f310013b0806e43646c00040b06ac00441d818c004c13b27c0006080079d34320080b04368e000340813aad000378803c01ca400026080010fb1470c804008000c708f394803040da9c00b60803a030012b881a40800125080017b03772102fe08041e705751c80140808f5300b2ac8408080033d6e4284802e808530008602752c003a75a350001e01caac00120800871010e30802008000e309f5b0801c30d5780018230328003e081ba4001e0a6550001c08031c3007ea880500820c530000f88064030810003e0801c3d068b9480102ff27400e4080733d0084fc803201a4580010,
  0x80052900ba608038082d6b500031081680801a8900ef208148088dd000c6081f8c50000b48044064f0c00400813caf0001748014083d5230000a4808e0bec980044028030003c06dc28000c5e4620001c083ea430004f8804e0ede0400302aa9d40032652588007c080031d4e0e10804214798400389dc70c041a1a99c8011e081042900012c80aa0c3fc8007c1858e000d80800f07002850804808035b70742e080080803865036470800a6b09f4009eaa194001c60a2ffc000c9b1e3400080800f29040424803009af240034080038b013764804408011d7152fd481860433f0000a08000b3028f14801408011c500148c800c09194b500004480061c5a3000460950de100000c8036080159704eb588006c3c5dc003c99ac44002c11f804002e081e1f300012082cc0bdec801cc0da8b00176080013902325482c2,
  0x802285005080802808026ef005670806e080015d08001b100e3b50010d828740006080006d289f38800e08005270268248028ae6f0c00180847ca500027c80b40de414007212c540000213a954007c084cb7900009c80480803b5f00920484280201bc01a401dd34007c080438d04467c8158323b04002819164c001a0cd790002808003df031b608056080094d00423480460801505005448802c2ee6d00034080296f0009d8804803bb6800da02031400300800083080012502a4ad00c401f5240012080036d04a77880060618cc00780800ab5005574802402f84401460807e35006d888096080c7fd001784802a1e89780118080023b010db880020801b4102f79483000800d4f009b6c80a60806fcb0012d880900802c2f0218588008080061f094e5880480a150cb000008800c0802d61071a10802e0407f400309c3744002a0800ffb169860802a080b1110004148014d6d2cc00e2,
  0x80b8390003e4802c0806d7f002b04800c02044c004e11c63000e20804ecd00170480d2080010d123648803e080712101052c843c0211a400ae09be98006608000530800151265b25000e08001190137f0803008006a3021cb08006080130721e5c4803603e108004208032d103526c80360802c350038d88016051b4c00060845d0000c174a68001a08031c700047c807208004430077808048020e100042080199900215c803008acb6d00004c800c026944000a080022d0826e08014d0eb9800180800cf70088e8802403494000ae13e98c00fa080da0b000bd0804408074890124d880600803fad000f08809a28b80400740800c117dbba4820411650400a608173a700070881ac0800425126b208016148ee400200805d4f0008ec800c08268330000c4805a03a53800300806409000868807608004a971a62481ec0800ad90c41c48092081a2310011e08054082bd5d0009c8804e05c4f4004e,
  0x8616fd000060806e04cda40012022ba00004454ed8004e080028d25b18c801e08135c50039c0805602791c002a08000e97b55c08018080159702ddd0804e032774006c1d059c001c03bcac0048080015b080021d00cb35000c0a3cfdd00000c800834006c004e1db2b000427ce8fc0064080949700093c802c0815e210001c4809c080022301aee480ba1151c000580801b4f022350812209e7bc003c08076df01b13c80a00800907555024820c080127d01012c801e080127304c3c0804608002a500cdbc8006024528005408006f701a280800c0802ccb0005b883aa6fba6402140824f070001bc804e08276b300021080080802d1f0706c0807c080061f012c18800638807400184b3a8c00362f5aa0005408088030042d8803e7a1e0c001e08083210005c0810c08012b525dec880c0080014b080059901162900561ff41400302898dc00180803a4b0351f48084080e053000f448004,
  0x801bd906378080a208122d10000e480180807beb00303c802c08047a5045544800a0823f0b000120803c08000b312a6f88002384b14007208003591495c080340800abd1d39b880180801d99005808800e083391d0001248022080205f0030d8805c0958d1d0000108010080086917b65080444e030800220804a8103bd54809208041e700218080460292a401440bd0cc014a080038b02deb8806e080da8d004874809408067310012fc815e080021d15a388810e080004f0475cc815443e50400b40800c89003da480140811d31000104801e0800d4f03f688803008042e30006e88168080063d005c1881500800133080029503e1c90004080042d007830806803bde0000a080092f0018e4804e0800065042090808a45056400ba08003fb0044b880188b054800740c545002080800e8f010980832608004cd011e54800492b254001a0808015002878801c186cc0001417339800d20800e5d00164c82c87b3c0c008a17c2500018,
  0x810693001f048084080094d016b7c80d0043e54015e0801c3d037c30800c1000017c52d38807e08010e700c8ec80ba080067f0686d8809a081ca6900096c80ec0829c990008b480cc02053403ae08255a1000118803001da6800460b6ab40036080a349000b10800614b7dc0054080e9510004d480266a7c500034080085d35035880380802bbd0017f8804637ffec00244fe6b4000e29ce8800100800737092c288054080037347f0a0800e47adb4049208018d90122e0800a08892c005c0803455001a84806a080007f136c808068023990003a08894730000248032080472f008168801c080017f04ea20801205282400ea0445680174080118d000fc081b8080a18d0004f0803c261148001e94b7c400760809f2f001170806e04bb9c0028088b2fb0000548002792380000a6e862c007811a4140026168fd001b608000a70a4d1c806c0a2b1402b6,
  0x816d59000d5880420368cc004e0805c4b006cc8800a0805273011c7c803809ae5bf00001c800408229c70001ec80080801a4d00213480280800f4f21de3c80540800d8d004d64801202124000a808016250013b080e008030710008508292083d2830000fc80021136a8008808060d9004c6880320802e0700062c802801a61c00360809e0b0009a8810e04e84c0036021bd0010a080059322106c808808001eb2a95f480360f75c0004a0804f49000d94801008003d7005754803201ff2800ba3eb78c004802140c00a6a9f188002008003711e647880303ac688009a03ffb4006e080082101d738801669cffc007808021350039fc810e037e300276080074b63aa648270080001d0c3e1c80660800ae50037c88084146fd0003e03292c001008056750077c4800208008cb004850800c080019136e758801e02cdf400580801c550007ec801a02a2c8004608005cf007b9c805c,
  0x21ffb0000c0647f8009a0224c400420f6180004a080008908002a504f49d00420817357000c08801c845f70008c080594b006a8880ac08008ad127140817403b8c800c601f464015e080532300cfd0801808006f700812080960800859010634830006b9bc01f6080410b0351a8802c0ee73000880804be5020fa0800e08000c502fe9c80ca08009230548d080080800dab0183a0800a082c773000b1c80240811d5300234c8006213978009008283450000a88056949f94001e0801b7f0014f08028080179500fd20813883b65000081a0720002263759c00080801d63012c74801c08025cf00120c80aa08002dd3d270080643dab08014c080011b27ade0808a0810b8b00152c80700b646c014008da64d00004c820e1924b00006082a65b0000e4806218df40001c29d67800660f8fc400b6064b5000040801231006678807a0800061034e0480d2081a9ab000230824c,
  0xc5d9f800c601e9ec0048085f2404fe818bc0000a0803f91002db48282025818008a0bddbc00667a4648003208034ff00556c802e7b6078008408001bb045d80802c055628009c0800727003f70802808032ad013560800203abdc0010080011508002c501f59d000c0e0a9c0036080006508002cf0a447900541530f000061264bc00540800e9b272064801e0341a0000c080665b000258804411e4c00018080027701c970803a080a5df0049d4806e080038f009ec08040100003d08000b306654100360800d550118ec8098080062b0041b480400802e5700aa7c8008859ebc0076371bf800140809a9d00de80801208a949b0000448250022a4c00aa08b565700002883a00820a4f00058880bad7e2e4007469ff8c000408006b914ba1c800e080ba550001888028db5208001a080406d03ae5c804202b2a00016307fec003e0802ce901a1e880040800b5701fa708050,
  0x8041590013dc80120800c5f04c6d884300800bc3005358801a080059f1358bc801604bc7801ca09d2ec003c080588d020f4480280800b1505e2cc8026020d700004080024b05bdb880440b9e60003a085824001ec0db3000200808d01004b50805e080addb0005348012108210002401cb48005a080037300dca4805608011630064e8802e0537b4002609f70000540800f0b006d7882d6045974069a0800061080017b0e6959003e08fb7df000014807208026ad04aa288010204888002c08000e501ee2080424536340018084012100004c801c08004fd004aac80060871c8001e3a671c002a080224b000bb880ae0800dd54862948086080353b001fd080100800b0301269080060c141c001e080018d080042702032900120803899000c9c80600801a510080c4801a08000472e5b3080a00800d810b595080260ac67c00420800397080051500d1e100300803437000bc080888b07100020022330000c,
  0x8001eb00a57c803c0800eed040a6c80240c28e4000c08098c9001114801ec63d180030080015d61a878804808150b9001e08800c08041cb006a608010155f40002a38d8f4005c081223500311c805e08519130000488032027854002a08002b30fd0c0805a1be11c00302b24640024081da4d00146c80120800151067cc0801e91f04c007812ef3c0012083c493000230800c0801d3f032f3880160305dc00741ff70c0040082cec01b80801c2b003ba48006024c98007002e6c800ec08066eb004bb080840801e4f0023c8805a0801c4f00a3ac851402afe4008c1bc39400120c5e300006bfae9c00220800d3d02e620806ead963c000a196e90001894fc800012a85214003c0793ec004808847db000144804801c5cc002c0a433c0028c3dfbc00aa0800c2524af788036080568f00a96c81500800685003d948240,
  0x80194904ddcc801e08024b508cd308012080503f00cfcc801a6751b8005a08d73c02220800bcf004900817219070400e005334404806cdaa400527d87e800120801f670007bc803ec65ba8004c0805d6500c480800201dca4001801f73c00040577d40036242388004e02277c001211ff8800060800e093c4e3c801407520c00580801f010030cc803c08145d9000a74802a5cb248009e080132d1bda2c804236c2f8000c0800305820550801c09bbf9f000018807e036e1c00540817195000f9c800c08000c507bd2c806e0db4c0008411e20800122a67640022245cd000180800fef02376080b4099978013802dbb8035a08fea40002acdff000c00801ba704eef0807008045530120308012d81944032a9c0c1801740818f25001cb0803c0811fc900046880080800cbb180db880480800257010c78801e,
  0x80013300e0c4811608016b50fbad0836c31c0a8021c080094d0b980081bc01a54800fc2b6790001e0807c1b016c24801639de4800080800059080045d049c29001c1aaba0003608c5a6d00006c800608008c3ba44e8800605a35400120aa418003c08008f512bac08026080c07d001324803c1fe1cc004608031390026708188080169f0015a0804c08076690136f88032080012508001c100db950016087d68f000078801e0dbf2400183794f400180832cb900048c8036049350000c080a9bb001a88803c08284870000608006082d4550000b4800c0805f6300035480aa0802221001a9881420800b1b001d1c800e080030100ee58808408001f30093808040080da23000c008450086822d0001208188113b90001666b1fc004409f76d1000014800c0824acf0004b480761051f8000808002b3221c4880dc080ca73000210802c08004cd00de68801e4085ec002e100006d120ba080c2474cac0052080024b080039701e3a90096,
  0x800c41589890801408000efd0bd1880065b4f2c002e38000038e17c080080804ea1003790801e02329c00160ce8c8001e54dd0400360820e97000120803808001c901f430804e08456e30000bc802a0801b9d1580c0800a0c5784002c0800059080025f0f78bd0066080158f13deb88022779f1c002c08023a7008be480343cc9cc02fc0fcdcc005e0802e1f02289086cc244d58000208006850800a21002225008a080028700af6080400800f4d19a2e08020048ce0006a08034130009248014037424000c080fc410009bc801e08053ab01aa70800c59c1b80028080e8e50002e880540800bcb375600801444a568006408006df2d5490800c08011f502a558800c0802f75001e60803808005f30031f0800a0801795027da4802408670c003c080137b0661ec802c0b1214001608284590000788020119548004801b02800120c04fc0048080060d0bdff48030080244d078d9480ac080d75700039c8150,
  0x2f0d8800280f93480044080a07900b9e0804e26758c0012028a20002a0800025080022345e87d001ca25f3400ba836e2000aa0802383000eb4804e0802113005b708030080035502035081083b7dc0008859bf5000bc0225c80252ac5d8402220800151011570815604be24015c080074b0e109480103ae6cc000e080051b0a8350804008089ef00ee5080480802051002ca0800608000df150fcc80180808735000dec802408019b1000d5c80540803cf100123c806c0806661015e7c802608043a90347b080be080597b02126480e4080006103fccc805001b01400b8992d540002074cc800420800a63006d4c8004080073726760c8006080009508000ad098ee1003008002b3007c80804a79d7440096080321503ba4080d0212fa001ee080082900223c817802441404560427980080080046300b1388018035e18003a46d3f400320800301417ee0803c4cbf0800ac,
  0x8de9400060800c830316508032083d74001e080006d046af08004094dea1000018801a08010f1001004803483b6ec008418a02c001a09104d700005080720802c9303ba34816849ff6c0100081000f000474805a080524500a5788020b7f0c8003008020ed1252288012080185500496c80069a497800b2c8eb24005a070140003e0c52fc02da080011512e9708132080026914b20c811a08023ef011cb880de0800301268cec80780800f4004208003d10d29d880801a156800720496dc0060080159100725c801e7e5e8802440803d3f010aa0804226bb24003805cc24001c080cbd100150c8020105d4c00900800fe907fe14805a0800c77003da08042081351d000104800c0800a1f002dd4808a0800b7b5f9150c03008018a71c68108016080003ba90164803e080a2bb0021888172080002508000710aad550378080c39d0008ac8012080141b1139d080ae88ba8c00247bbf94010a,
  0x63a08023a0a97dc003208026dd00d7e080340800047080006b071d1900026b2c1c003408072ef008b14803871d4dc00360200f0000a1ae59c0012080086905257880920800397080040f0184550036080009702c488803c603d7000dc0830c610000a880ce08025e1036b8481c608000df2b2b7080de08001d363a374831408004091e910c80c40510fc003804dc0c004c08007f7a2b7b4804e080060db5d700800202d3d40018129e6c00c408152ef0000b4804408004bd00ac7c808215fe58000e08020ef076d74804c081084002c32045c0078081f9d300074c8006b144b0008e0801021001f2c801e8aacc8008c17c8c0001e16231c001c0800bf5001d64813a076fa8001208001bb3adf54808208000471f7610803e0c974c0154080433900246c83da081cdad0013288016a952f4005403de9c006008016eb060054800206484000340807be90049f8801e,
  0x62758000684943c00c6080166d002060804c0809d5b0070988012b2877400027d03e00024080b7cb001b088022080094f02211c81280801a2f02489c82a01fb5b4002a08002e30106f080587ca940000c08120790008b88018b92ba8007808006170062288014080058101d120807008070c3004b0080e00801885061b4083ac3e4cd800d20fabfc001a080a8970027108048080050b002d80801008003fb01e720809c0800ae70f95e880860b31c4000c03b86c012a422490003e05f5640036081dcd50000f8803a08005cb06f03c80a8552ef4000c08000fb1fe054808008008dd008e6c8082225768000e2878e4001812f97c002e3a98c000800830c0002452f208007008008ef224a48804e02316c00f031d3f40176081036d0023908394090d6bd00001880501551280072590dec00160802d3b000e28804e0800ce50b6fac8042,
  0x597814001c08002870059dc80060a95c000540804b4300ac6881140800133358530810a0801d23001a5c802e0801d9900c3008030080c0290092a0801e10b054000c08014330075e4802a0c17b8026c0804b49012c20813e08000c708005d1027b3d026e02ee4800601866d8003c162630000e3799cc004e0812c2500386880160d0fbc00440859f0f00006482bc080179f0439a480085bafd400100800049b25d8c801408ddcc000a08000610ba6c0800e0891e3700009480282260a4009001afac001a084e80b00008080180800b6500575080760801279022434821e08002f9394ee8800a624e4c006225229000041e7a28007ed5816c00181dda74002c080496d000b9c807e08015410065c882680225d8028408001cd0112908010039030001808097370061e08006080226301287c803601e79800681f5d4800b442ac100028088be4f0000608074,
  0x80010749ac68801e0d991c003a080071f7fa14880360800c7701eeac80544b4b5400560acf4a3000008805e080038f1054a4801e080db670028e080f2019eec04ce0801079005e60823208140fb00156c804e0562200002080202900d2f4804e08002f902738080122c51cc002a024298003a2dee14006008000e9137a84801208572710000308038080110500b84080960802a73012184801e0801fe7002ac8800a6c729c005a056190005a0800c9103ad3480669ba0f000ea14a78c00c80879d210000c4802e0801051005af082940804109006108804a0809e23006934800408337d500024c80180a8d64d00000c800608002e7c194d0808666cd34006a080078d0050d0803208030d1010d0c809c080e6ef00032c81da0800f250111a080cc103a68027c10d4d00240496fd0003a080b7f500018c805620ce1000480d6060002808004271f8ab0806e0810c3d003994801608002575272988002,
  0x4917000566435d4005e225d38006828f3880046100023909fec481b2281f0805709756e8010e080fc6d000bec800611c2400004087164b000138804a0f4c64000408012bf2d3984800c03a404001808003a908003b30067a5000609131cd0000188026080ae8f00086c801057ecc4009c11df84004e2135280066062e74002408004691c875c8050b0b3b4009a08003e50083a08012b192940002080009501bf688004080280d02f8b080f0063450000c08042d30007f880500800eb100da98801e08004273ef1ac8022082a18b0001c880ce081790500085c8606083998f000130802a08000c108001070127f50022080004f080008b45ef590090b33718004808008ad0052c880c608000711a9cac804e08001070ba54081ac089bb150000b8802a09b99c0028080047f80aa5c80bc104a2c003c081fb0b0000c480220274500012081825d0000b48084316e0c004804dcdc0026,
  0x808fab002aa8818808010731a4f8880fc080011b080038b06cb8100280803f3d002f70800e082782f0000bc804c25a07c007208002f5015258804a08003b313259c8010cf207c0060b1bd2400083bddc4008a08840000364d135c00b4080024b030c7c806a0806cf5000618802a99b064006008006491fea748252061aa000b61c72c4004c080277300a0148012080037150fb08803c08000d3080024b025501004890231000080258e000360847b6100007480960802395072488813208003131386f483ca4d2e90001e367134003e080083f07fbe8800408108a70028b080600800e092708d0801e060b1c000c3eec14000840964c009a06e7780008080503501b3f8801e375d5400b208027c5007008800e1c00cc00100800fd11def5c806818ac0c004e08001b700f26081480800b2300c99080501044b000a2100010103002c8160b4162c000608004bd1521608018,
  0x8016eb00432480cc08039b30014d480060a0476300001080243f28480066085819300004c801c0802803000a1480260c570800b401a03000162e16340002032360002a08017b304a69c80609bcfbc0016080632f0013e080da0b1e2c002a0808f8300236880124388fc004e1a3878007008321d300007882e208002e70068ac817c08009d900991c80ba0814c65000178845a9eba04000c08000a308000bf46fb55003608038990099308054a5865800240800ac16659a080300b370000f809e3900018080c600010080003b2592c0800208024df000d24802e08005f301ae2080020800257689c14800c08007db00358c803c08001cf011f5480760b09a000620800a390fe6a480360800b5705e030800c0805449028e688028585d98006008047b100043880360801273005fc4804257fa08012608076df00089484d62406e000600c66200070080ca4b009600802c0800949478b988010,
  0x8d8e6f000054803c0824c2b00009c80242657040024081f8910000cc807e0739b0003608019cf001ac4801a080078d0563b0801808008231785a0809008002811d44c080cc08042f10006e8837603f4ec000608001e7098970801a08019b50f79cc80160875d510001b08002080010d00e834802e08002d7097950801e08004270066e480540f831c007e080024b0de5d0810e080109d004f7481d0080b2bd0007f4834e139318001808cd63d000038803c080043f027230800608005d500805c8030080b0cb000f2c8010080560f00534c800808031ed001ccc80460800a210027788024080098f00a92080180800cfb002d90808001e910005208038ff00ceac8078082f27300075c80141063fc001e2190c8001087d7b80006100001d3b520c80a80488ac00e6080181d0056f0825632922c00e4080138b01445482049220a40012115b3000fc0800115012f7881d408001df1289d0801e0805d3d02057480063fce28001a,
  0x22e74017e0800e35061a108134080a10b007a68801c031fb0000c0811a5500049882f60301c4003634e200003a22c62c0116080063d00532080280e5a100086040a84003c06be9c000409662400961abe48004a0789440066088ce9900006880100801c4b0084a8800c051fc00014080010700e068813812b2e8001c6ba6900006055a4c006663fb28001408002930334f0846206ae1c004e080152b08be7080460801bd901eec480440a135400460801c8b007290802a084408f00003c80260800503026b908016080032b00d3a480480807e6b000b1c80083a93b402bc080149901737c80ae08023bf00b49080aa03998c0022045918003c7d06a0000e08047710011d480a026883c006e05e228008a0800b5d030d04801c08239c5000aec803c0653dc0068b9e5040510081692b000a7c800650e018003a,
  0x9b2b18004a0804d6b00115c820a081afe3001a0080fa060f9c002c08013d90034cc81c8025664009c18b99c000408022ed0b9f948012082db050000c080c6bee2f4000815c01c00040803059044a248032080096b04437880480800ef900609880420800097019d5c803a1f3710003e76bd1c00460800685d756688084080076100dc2080481d4450001e080c8ed002e8c802602b8c80012080141b001dec87603c38dc0024100003d0ed1ec809c08007c9077754803e0294b8002a080428501207c80240800b230048bc803006a18c003c41e75c002e0405a8001a080017507123c8028d24fec00781a0964000c2059d4000208004cd00a23880240800f2900cf80800408002571ccc38803608157c1001164803c0800d0f27189c8072080009703b2b080f80530c0001e9e780c008e08003df041358812c4ad510012c08004a9145068808008091330015688156,
  0x813d93000924803c0a9bb40078080006b08000f128c74d00c0083c6610000848102081a24500016880020801db306a8f4801e080279d000788800cb64d40001e1063e40042448b80002a1b5d74000a080006b08002a108ad39003e08c92210000348036080755f0111b080b40bacc8008208004d500780c803e13c1f80064080088303d680807808009c712e2b0805c08000ef080028d0485d9000c0803ee700a6c0802e0831cf300056481263dee28004210980c02a2080002b08001251beb71006002deb00076080166d001e9c814c08012bf00977c803c090524000a0bb08000200936c570000408048203b3000280a01a000360803c6b001ecc80500801b910a718c80b40804faf0010fc80041a4d74001e08001e7080044f00e8c90008080fe4d0004d8807808007cd0160a880ea021e2c02d60800a630030e8800408042dd000ea080b408005110387a8803608071c900057c802a2d37c8005a0800cb367866c80320804f090069a0801c,
  0x17e0a40062080ac61000578800c08066cd0003b0801c82aa78004a091e5c002e3c34f800202c02780016158904001408045a3000a0c804225c97000280804787000780800c0802fed000be88186055164017c14065c031208005511c7e408160082c431000780824208021af044efc800608013190d8df08042072c2c001215944800180800fb300945880780811e91000c6880821abb9c002427ea5400420e70a8001e4563e4006c080077304ca648002083a24d0001c0802e0801a4d19d6c4804405ec94000c02696c0022080001d0800025288001004a0acf7c002e0800f4d001110805a0238bc0024080003d03d02c80500242d400168001180098021bc800100ac3c8003e0800d0300288480060a19b00034689d1800e608037d501f5a480b80801b8300399c836008000715c6ea4814a4c738802f016e8d8000a,
  0x82bb1d00016080040215b800120800101080016f048abd00085af9f4000c11d71c000abfcb38004a08715a300019480b208000df080010f076441001406c658004c0c9480005422a5c80014080e35100011080580810993002d0080261d4524000409a29c700000c806c080011b08001df03d825008a061740001832a150001e080017509d1f480d863339c0068094e75700002c801c08024d909f45c8086080025f04acb0804c080014b326bf880780800161907e7880aa080396b00913c822e0803ec300e4f8831602aa7402f00803c1701403c803cd6630c000a080ecf3005dc08032080024b04694c80180806085001c04801208188050002d8800602c50c0016186e10003c08003ad1d93b880028d70e40028125c1c0002080006d038500806a092bbc00b60810523002840806008e0000004026c58000c0800853001ce08096080c2a7000aec809008ece3900005480060800059029d18804e,
  0xb7800c000a0800a13060960803c9c9018001401ab40006c080065548320880520de18c0020080283d00b06c805a081d12f000130802808000b5316800801e10725c009208010bb19e6a0807072bc40005a081110b0000e48182080033703e48883220802bbd072984808008016452aaff480460805083014ce8802a08016e101b06c804e08106bd001278801e08002a5091a048018081c1db0000cc80140bc3d4000a1afca0003208013072b5344801c6f570c007a080095f006f508136048a2c02c4080155f003f0c801e0822f07000d20803e08070ed0135bc803c07f7fc000608001852f3420800a0800ec300d82480685ce73c003008025cd06d984801256f5880004351f3000420801537000c248194080642b001ec480de0801dc500263880401b7608000608013d90348cc80560802ce900c170805a08062a5010694807c05154c00e0080cb9f00196c800c08001c900a49c8096d87ca006c0,
  0x80233300073c806c080d03d0002448126080f863000458824c08004fd022ae0802e08000e908000ef01967500ce06e6f8006a08000df3298448012080b1650003f0800c0882e550000788030080008908001d30514694014080015b037390800419e2280060043068001e0800a2124521480060800427003a808024082b0ab0009d880180ad5c8000e650c6c004007e7140206a470e0024601faec006a0808621000300802a0802c1700102c802a08078d3005bc8802411d8d000500ee81000240808dd3000238800a080034700decc807e08001a38c21e8801408005d50d33108034059928006c52a8500036b9199c000608000c512a188800e08a724001c3703bc001a080049347ba508004055158003e01b3d403600817aa3000634813055b1ec007e0800c2f23c0708048080001d3289808054080fa13000b58802605770402a00f71cc00043137f4004208000c50800469051b410026,
  0x3c0c000a40b3d9eb0000088142080569b02c69480c608324710000488098d11bc80004499b900048080014b0c792080083c44500016086b1b300003c80fe2ba01800ea02d914027a0834a6b0000608012080009d080022302709d000808151b5000be4800a0327d8001408004c7201c708028687d2000480800dcd582a50812064c2900098081d9dd0000a081740801145288ce880960ba30c300000482e22e5d88001eab74bc00900801b55002f7480403366e4000c26c94c0066041568002a3d31ac00260800edb002ba880340224400006080708700030c802c0800e7d01906c801008000c1c0e0f4802c1cf4a402f4176f9c00c6024790002408dd52d000038803c0808a19000f1080100819def000c30800c081714f001038801e0800e7140407c802accf4c8005020a758003c03ffb000466eb494004203174000660808d0b0002c4808c,
  0xdc820002a255b54001e53b030001e082a4d9000d3c801c08000df0e1b04800e081052f000c40805402ba08000408009d9009d50806c08000fb6493f8809808248f50000988046a11ec401520801a110a467883f00811237000188801008032ad00f498809002a678007e0806e29002d5480080806b0f000e8c80341d43b400ce08001cd00a898824c20cd5000286e3940002a0802d8900099c800c86c31c00500828cc9000074801c050a3c00083a03dc000608063c5000da0801c0800125019f98814a06daac003c08005f3bd084c8006080062b040d70805008022250981b08060081058f0008f0805808000717c860080060803d790046ec803e08003730057588004080badd0054f08038080881f000500814e03d2240054060f0c001a0800ceb8825d880460800a63015b4c804e2929e0003c0800ce539ea7880320269fc017a25a99001e4080222b06247880aa085b97500016c809a,
  0x682b00080080026901e7f080d203e02c00a6d4aa2000901284c000380801aff05423080d808b3549000020803008000f17627c08052080cce50001ec800e8bc580001008027e30093608090070ec00024089917f0000d88072080529d00401480480802ce300a5b4804a8468f004c04f8d5000f008011a706aef0804808000c703f600801a0258a400be08010f3030870800e0808fab0068cc800609f2a3300000880220a7b7b900000c807a0c4330009a08045af0277ec83300854dd9000264800e08007ed01a140803c08009f7001688802a08477a90002bc801ed6d008003401a0d0016e08010390f5f348038080122b026464805804827c00143371a40046080946d0008a081a008006550040a081e408043250007388050080035b006b3880a80441880046639ad4002c192064006a08003fd08005ad0087f100147bfd180040153a98003208031210011d4803c0cf7640006,
  0x800d4f3cb76c8024027c5400268fddc0002a0df55c0018048f0400040801ac9003b3480ba080165503bac0807208002c508187c808c0805171000a3481a80999b40012080250100573080680ff3800010080024b08aa20805a0800dfd0013ec84922f62c8004a0800bcb313a74800a302ee0000e06b584005a938bf0006a0d7844001a08531e50001b8801c0806155004e3081100806a37007fd0804813a32000468f7ad4002a080069d0372c08008998dd0005a02f5f4003c0803d91030f148042710380004c080800301564880620802d43000a84803a0496b0011c081abc30002c8804c0afaa0003c08032ed059358804a026bb4002408000ef08001670190b50198d5052c00480a3e9404445712940012080080f0154a080340800b9b207018804e08002d7285fb4807895d24c002adb75d800141e55d0002e0800827017c4c8042,
  0x504f0016a082754500026c822626bfb000f808002ab080078b0056210016080577700cb34800e080019108001eb009cc900220209ac002c09e0a4002a080031d00c9e8803a28fe3c02d608004b1441d38800c080a74d000a5080d40800083283f58801ebdbecc00dc8abbbc003209420130000108096152d4c00521efa200080081cf990002208064080dbc700172880065172e400060801867057d8080aa08524c3000034808a08070c3009c38800c08010b100a10080ba70768c006c95c89401420800529042db0801e08008c300c594802008037f1006ddc802a0800761009b6080421d4854001c06b94c001a0806ebd0014908046064434006008010e70026ac8098084acd500039480c61fe028038245a944015e42f508000c08008bd0333b081809a0a900030080040f004030800a080848300a734806608582df000030809e08f556700001c8064a398cc001e08000e508f37080de,
  0x17b67400084390c402ce080007109f330806e0805c8700060480122bc4f0003404ada80036082236f00009c81865fd0900008080074b68d8e080dc085038004403f3e000e409ce08006608001a501186480de085b06100025080d008000e503ca5081b20804b49016c84805808003b30109ec80d20800fe900b2c8802608002870071d4800a01d0880012274f14004ab19b20002e0801db300e28c80240815c13000b1c80e608061b50004708348080629f0042208040081c50b000120807a0801f67005e9c80220803db5026aa8804a2fc84c002a020f80003a0797c4002a5ae178003e080052710726c804805a6c400540802e9d0018dc8052080009502dd20805a080004f0a6eb48012080048b1a9b38805a05730c007a038ae000b2402bf401a608016a9003250808a083363b00005c801e08005d5210fe0801008006d9a84140801208000a70980dc804e0800029080008b089d0100a8,
  0x76f80002a0808981000e04802402a6fc012c08294a900021c83960804f49000a2082fc08071d10012688012080b7d10064dc80180c18f2b000004801c08001bb0601148044073ce4003408000c113ec9c80b601c1800006080062b4bf35c808208016970022b080020888efd00002c8028a5bafc009c084e0ef0000cc807a0803d1b000af080727bfd4c00180800823122b84800c0800061077f24800a0800fa10011d0800c048c1800aa0800dd5077be480c00f6a8400d050dd1400300f9dbc00623e6500000c083823d0000c8801608023b1099eac804e10cf20011c08084f7008e48827a4c4904043a08005090b158080284b249000c8be4f600034068e6800020800833065df4801084b73c000c0801ec700b0c480480546fc0044602f140030144ca4000a08003ad035f7080260c0f7c003601cdc80010080015d080018d00df0900b063953800be,
  0x2ba9403540800241006654803608038d7000e40800e6b0824001e080acaf002e48800c080038b0852d0806cbd5b580028080243d004ba88030080067f21202880140204e000be08061e10186b48018081adeb0001ec8008b67e540030080008912a5d480940572dc011c08ec0cf00005c80e208011f51ba860801a0803bad02840c802444de3c001e080006735fb88801208831b300014c800c08b3e4014a036f88017408011d700679083d21ee63c001e0409700022317454002608023e3079d00804e0800337008a5c80545907740022080047f037f3880960806065022f148036b11da0001e08000df08001510700d5001a080009701f250802e62d4d40030086334d00009c803eb6682800360805a9d0004b4805e0844701000210801e0b2b0c001e1569a800842c1e70008c0800f0b001ac88022080ddcb000324803608058a30002e880382e0a38015a0801b6500fabc8012,
  0x25afd00054340068001a0824e71001144802a0800175080023302b60100300800ffd0095608046080017b01244480080805c7500073480489c9dfc004003146400120800827005c10800608079390007a4803c0800f070e184c803625e06000080800359d317b08028080010708005d5011581000e08022db005c0c80400800ae50171b480cc29463c0012ab51a80096c6357c0002080526d01a048802808004438e0b1880080417f80172049f5c000e0800a93159218804c078f000032080159701813c82e8080169700f74c83a006df44001e0666300006080fa0d0005ac803e080abd70002f8801601a97c007463e16400162696e8000e08005510030ec804e08027b30006d0811408007db004c58813808001cf010dd8800a02edc400660803373026f88801409593000c6551324002807bffc001e08074a70028c8802008042b5003938802e0802a01001d9482dc08007133d0f2c8138,
  0x800503042f6c812e0a222000d008000a3080045d0483c1011a080160f000fe4800608000b586b500800808037c9027c70805e080137b01cbb4817a08058d5004ec081da3c42e4029a27a3f80008080064d0a2458800a0b832c0068054e2400280806a93005304805601d19800280ddef800e0b0121800340800c910082b080c6180a14001408004cf00eb24801c08043ed00099c808c08dc2d1000014801e08045bb0076708016977394000208001eb1635808024080004308003b304edb90018173668007825f748007c03d3e0006e08001c900f274801808047e10305a480061cef380016081520b00210c80c289d4780564080308500a5b0800608005770b6e0481c20803929018b00800c218758000a080015d7857fc802a0800d7903fa8080ec151648002802cf8800300dc128000c8a462000901b6e400014022c28001c07a820004e080026b8d0b94814a,
  0x801a3508481c808c08c067d00004c817e0805b250021488062080035b316d548060081c2a100086c8036166cb8001008000a3223d88805603ceec003a11a16800e6043324002420569c00f63844d8003a08000c52000f4802033f89c003002b3e4007014a92400080d740400240fecfc00a008002dd1cb80481140808fb90001a48020025bf400e81ac70c019e72370800ba01da3c01dc080229d01b9f480a0145bcc000e080149f23ee1080362854ac009a08000f1274470807a9a157c021604ded0001608045d900e664806c0b262c001a0810c030003b8803c410800004008051f7003180803c08013ed05c4a8805c08215530004108120080001f2ddf3080fc9869a8001e08004eb998cfc80a208012b3020d38803cb59d60006408618c500004880120800d0103f69c8018b96d6c0032080223903aae0805e4dc1840054,
  0x80968f0054dc80de0800115bd811081da082cec300077c8046caf650009c02ee1800a405777000c40800e6b0ade68805003fc8800760277d40038090a5400281f89e40032d6bf8800165728bc001e0800bfb003b10803032ad50006808043390005808016186cfc003008005bf0fd43480a80801b23000c6c805a08006a102dff0803e04529c012c083a15700019c80a608022db13653082a095d5d000361d1594000608018a700142880140802f8100b1d080229e0154004e08004b1222c90834a02104c0094080013908fba4800c093197b00000c801a92538800b855bb8800c204951400dc064fbc001a0738c80030353a880024080035f080062b007b8100162f3eec00aa0b680000ea9db014001c8cd57c0008080064d00a8ac802208000d308001910527a1001e467a3c0120080014b080038f015025004e0801d7b00886882a6,
  0x84a39500004c804002c97c006e0801b2f018fe880ea06f5fc02100b584c01f60a56a8001e5fcbec00420800827375768803c08020e7020700804208001cf0613bc802c01b87400100a1710b00000c80960594180060080167500c64880bc5b9720000a080052f0384fc8002080094dd2fa78800c080801d00887080160806485002934804a0802807019790802e0801a2101f07480441047ec04c6080512500b94080782202f0003c10b8b8004218900c00080c8abd3000004800a0800ce30b5dd0800e0801aad0018d4801c2b857c025a08091c9000f88819c0295b0000e088a5b300011c80245b449400040956ae100000c80924ed46000101773c0012c086f0e90000788030020b68002c2638d00006cee93400060800829037268800a6487bc00120800c0b6b6460819a2d3194000c080083f00650c8090809554002a0801f0d181be0802a,
  0x8029230358c0801608529f700012c801e08204bf000168800808522950000388022081c6bb000aa480140c562400fa0c4218003e080c8e7000184829a0802bf30179f8836a0e5884001a076cf000180800eef0d8d00801008002090c486080480802149033ed0800213fda4004208005d5004bc88036458624001056a0cc00080d2ea40016080022378ff00805a088ee9700003c800e080028702f33080401bb8b00020080036d08d1d0800a23e524001e08000b30952e08090a968000006080123702900480300c36240164083e3390003948100080006708000c5176c7d00360801e6d07692080680c9df00048080002918d300800a08521b30000b4800c09e424000c0800161018a5c800e045ca00010a87380004a08000c703d19c802a08034e1001e2880720823207000a54807623155800ec08052430023b080ea087e2ef00002c80b208023f900142880180802b4f0013c88120080429d000648816a,
  0x2285800182a8d58003c0811f6f0010308010b3a51000124eb784006608003df63c7208012d93074001809c024009e1aa6d0000c082f1f100015880300819c810003988072027bd40018080003d7d807c8130c28cbc04d00800c9100f494803604be1800f03291580016080114709e994805a25d7a8001e08005bf01d6dc80020a7080b000008806c08090e9001900800415fb8800600f0f780068929cd80118080246b004c9880ae99d58400021b4bf8001802b328006408005c901422080e6032cd400d0080826f0003b482f62d4bc801a208062a50058bc802ab3d210006e080f4630002bc80363d31f800100803e0f00dbd8805a7598c4008408001a30ff02480488158140026081413d0000b0806c032b1800540805b4b000f708262a8e7fc0062081b4a500050880289875e800e6080084101748c8006,
  0x80d933004d588032059ac4006408015411b44dc807a080da230036f88034023430000e56846c0006204598002408006a30341c0803408005d1010548810e08db4c013207e1680098044228006c08032350832308024642b08000488f500003c2f2a5802820800059080020b0657fd00f008018550049d482ba080040700c970809a04bd440008afaf3c00161aa3c000480800115263af08018074a0000560820ab50000c48018085411b000074803cdb2adc0028080063d01a2ec801a08000c1019ce880640807663000c6080680e8bd0007e08083410002548196080427d0027d880c2082da430000ac8004080017bc2baf4806e080e0f300040080360a937c006c080644f0018c480660804025000e9080fa08022f710e84c84746fe04c0038080edd7004f34803408043af0137f4805008039cd0009c480b8270a5c0014035e3c008208001cf007b00805601a734001e,
  0x8003d14c48c8809c083ead300024082ba1dcf8c03a8080413b0031dc804208016cf004058803a0550bc00302738640018081c5dd0000e4801a08077f90008c0805e080d5b5000d8c802402072400180801ac900116480140805efd00eb1c809074407400160810127000438808a068ff4001a0a85b000060801093006b4480d0066c0c00980f9b3c025c080258d002a9c8038337a8400360621a0008acdad74004601b3c0003c08001cd03fc188006080676f007d348048c13a04003087d47c002408002ef09687c803008007db00978c800608015bb01c87880cc1396800030080009530462081880800ed1490490801e05f5fc00284fed74000208028810005808006049afc009608003050e11b882b2080badd0006a48516ca99b8000c0800b9b002c208046080052701c6d480541293e4009008127f700027c800626b4400006080006b0a1ebc807e,
  0x845f4d00008c8030d051fc0016688d28002c0b1980006008000ef01e140800a08223270006cc8012027e880068080109100b9f8807808000291fea18805204a1cc000e08573e9000098802e0a92a5f00000c80120801237021018800c0800cf105b11080420800295a65cfc800202e7c8002e080a6cf000b9480a4083c96100013c83d008057e5007d9480020801d710f65e0801c08012b9023b988006030dbc01d60807741011090810008002a137d61081a408314b3000528801855d538000e35eb040006a7f65000360810e8f000ebc807e01f35800283454f8002c081c96d000b00801864bf10004808003df008cc080544a39a8000abe6854003806c5bc0054096f0400102ebf0c001a61a1e800480a0a18001008162c5000a08800c554970002a08d0127000054809605e11000480801e710312c08092368e0401a204171800f0,
  0x22d9c0040080078d006fe4806c0803f59020cc480180801ef700141c8068081cafb000d9c800c05f35c002208000f1265b18805408028d901a0d081280c8120001808078d3002c30804c084815b0000488060080e08f007698805a0800277007224802c0804dcf00dd5c80600802bcd00aab480760815d69002fa0800e081de8d00025c80a6b3d1f800ec080135d03faa0807c03bb0804d0029b5800820804847048b34806c08002bd017fdc8048080336b058d7c800c08011e71a94b48092026da0005208198fd0001a4801e0800a131a298080020803b530033ec800c0801d630092fc80d2080475d0007c08054080078d049a788024085a26f0000d0801808007d30084e080525439cc00c662e89000c208070870003f4802a01e6e800a0c97038006cb36e80006edb75dc00340c447c000e083f6950000e08064081708f0002b882c6739774019005ff9403680853540018100003dc1d4a48024,
  0x800083080026b0801f100360281dc000208a85ad0000a080043b1af8003208011a10fe8f48006080ffd9004d088082080766f00111c80440801d87005c74803608027af0010f0802e01fd04000c080276b0180248018046e54005a0800d4f1a053880120216b4006c080229f07362c814c4f8a34024c020b0c005e08003556db510803c08380d70002b881da10ff440002083749f000140803408159ad000eb88048040848001e0288e400180800503005a0c80920806c5b01976882760801b2f08be8c810c080279501df7c80b60802275000878800408012310768c0802407a02800067444ec0014080025709356c80460d7d48002608118510006dc805408431950004f480102d6a7400381b792400222eef90004a080094d01708c804e080078b008fc08228080002b058db083ac08004cf014658824e035a4400100801835026c4c801e0e50e0004808007eb011490803201976c0030,
  0x2a20c4003208001af09f920802218a9bc0008080fc650013348030080d45f0002e4803008003471b4ae4800ad33ed80024080263f001650804208450df00012c80320800cf704f0d8800c36a450000a09cc9c300000c82cc08002ab067ae482d008000fb014c5c80843ad4dc02d0080800b003b7480cc081a16d00103c802e080082700d278804e0800fd106b874800e080c293006e90802a0845bcb00007c809680d530002808000ad03fe408008080008b08000ef0b3171004c6e671800540808a410024f080308d4d7000180818ed70013e0801208281f50002c480306ae99c001e02e0e0005008002ef036b0080961a462c00f4080327b000c5480120e9ec80030080011b04f308802a125154002a0ea0c0000801a6f0004608000ad01fbcc8104302bb405ee08287470006408046c0fef40018428814003c081e30d00011480bc08001150718e4810e01d6d800240805ced0016108010,
  0x800b8900bbe080360801f4b1181dc800e38ceb8001e080045d00ae7c808a04611800580806ebd006bb880f02e69080018080062b22eb58804408005dbcac9c08048080022d00f890801651ba240344080029557531481da080df670024c881c60812d0d002a8481ee080098905702080ca080546b004c4480606c348c000e0809815000830803608001a3043c7c800a186210003608005e7074c7c80386db1dc003cbcb7b40022080139d001d58806c080002b50a000801808a538b000030803c08011c5049d8880260802a8b009bec801c08596b300003c80020813d93000310801208000e908001a503550d001c0800a570087e48414918f540030080002b080040909d1ad0120080004711409c806eca2b90002e7f413c002c3fbb1c00160809a4f00fe108050080031d4d6e3080ee08000b5023d548276088ce7f0000488104083080000623f764004e01dc38005a080025f141f44808808000a77fe9fc801a3479e0002e,
  0x88c027000120801477426800640802a8900111080060eba94037205cd000018080035f35a5d080c8030ec000823c7644002c08bd3110000ac804608023c5011f2880142d1cd0004283f06c009a08b2c450000a880069a128c01f4d2971c00a608003a13cf8e8814c0800373081160801608013eb1df72480a4080044f08d58c80366ebb40001c08001390b8a8880482323380044535390009a8572ec000e294f20009c0806e7500122881da37affc0252080b087002f508034080023926524880360295ec006608014bd021cf080120800af104395c808c080710501c1e480f615e968010202e1cc025e087006f000068804008b6db5000018800608005172a8bd480480846a7500021c80de2bd3d0000811cba0000a08017b303609c8018081753d000114800613dfd000661cd76c017a0649b00008080092f0af700800c080096b5d3a188004,
  0x5cfe400181a3abc00040800a392dda7c80020803a03007058805a0802ae3003aac8022104ac0006c59a798006e0801de10010248016b2a6a0006c0800bb948b2988012acd9c4004e0802e9d000d68802c32e3700006081a4a700095c802445550c00101d9124000208044c9001da8801c8730c001020800161026bbc806605b770006e080275f03a21480f008120d7003dcc804608003f519e0d88066088bd2700009c80bc08001194059d481301794e40006085194d00007880365cc24400240808ad10013ec8030080cff700018c800e9d5338006ab433b402ccb2dcb4000a0800251013e1880ba0816dc50004748008080193300628c807c021aec011a0835f9b0000a88140ac160801023a87e400c695e688007c1053900086083f57b00022c803c93a3cc000c882c8c000a187860006808001e715c4f08040200b500018,
  0xb7e818002a07916c000a0800071037c808066089a3ed0000cc801e08338ff000048800c0585600024080010d05bba8801e08020630025bc80261ce0b000040810fd9001ae88020080017500fb08804c0801633000c30800208099fb008044806408e5cf3000054800633994800b00800409082b08807210535c007008000df01da9c815c1dad140066080040f082f50849214715c01d0080279d01608480a003189c001807cbe4014c08158ad00206c801207f240001e089a2af00004c800c0803e05036f74800c6c2cfc000a0830abd0002408012080010135eddc8014100002b07f4cc8004080180706dd34804a0800757416f38803608054fd001574817408101bd000614800a08219f1000270803808010fd20bc00807c972d0800420800dd503c4ec806241684000780f85300018080024b0c836086f60b8564001c080d4e70001ec800c081a43d001bb4802405751c00120a8f180002,
  0x812b6b0006e4800e7984a8001e1cda94003c0f004c00420812ef50003508054080058100f5188352080078b16167c8068031694008a18b3c0003c029888014a08001b1080028d00c79d001208001af0800209033f51004c059e68008605dc2c0034080016105a21c800208235450012808046988e3c0012080028100735080120e34b40024380a6c0068bfecf40070080079f0119f481980a54a402a2080d82b001dc0809c4ddbc8000c682310017203078c00d2490ea8000c08001bb0e61f080420800097080032b0a9be5000c080016f3e001c800c70f8fc007a1e500800282b6698000808007090f5cd880060804a89006ed480180804c0d007ccc802808099cb004854803008008c3002ea48008080121d0078c480b42b246c013625ef4801280800dbd0a2fb88256080024b0128c481820802027076ce880cc0827e690003e0810e08001fda5b30c814201f8c0002c,
  0x929ae40018081c98d0006e4800608012af1544d0800e30a8c400120801e71001310805837962000546e5068007a4eb6cc00060801dc5011dc8801612462c005608005b3004ee08052080094f020e2c803e0b060006460c5f04000e042958001c08f520000e08168ad0000bc801008005771cf94480680802a8901c474805824ebbc033c0802b55000dd480082c0e0400240801c450146ec806c0806ee3002d1c80464322100030be9290003c52fc380018080455500058880381d13e8003c08006494f4fc0800a02abac0054080758b002cdc803208d8e290000208030136340004606ea6c003208018f5014a108048080042708cec080409dfa400086092d9b700001c8064082c0090005f4800c416bd4005604c018000c0809b27001f10801e08e8a6f00005c8016080006d04f96881d649189c00d080dd440002032098000a,
  0xd8b10008c0825121000c688186080058f05011480420801ecb01493880340800acf01bf608024305b9800480800a97002c888054080025900d56080305c17800048080022301b510801208005cb0031a4806c08002870249b4802a09b5e0005a02dd740008a727540348080b9150076ac817aae6ef800422f0f5c001c20580c001432f2540064073c14001e08002a101bbd0806c080094d040128800c080017508008c300c78101520a9e34001c52aebc000208005d5508520800c081bfa9000098800c03c590000a398bbc003c08000970589d4801208018430534c0803008016090010e0803c97420800980808a35000fb88016080030100528c80260803e1104d840801c08035990007f8802c081545d000c50805a94a46401fcbb4f3400b40801a030123fc83f808021f1056f8c81f008011630016d480080800b51001a8c8066080268f01d870802e08001f301226480720803ee10585308072,
  0x73db8025a17bf4c01b0082107300020c800cc4c09c001c08071ad005cdc803c1338540006997c20001802c4f00020bd3ef00006080312d00076c800c080050b1db28c80881fbe94014c4cbbd402282d4eec01e00cafdf5000004803a0637e0000c08e8867000018801e8216340002a59508005e20b9a4001e0800593008370800606dc140024081005100099c800c93a1040042080007f08001252162a1000c0801d4b033d3880268d2864002205a4f800480800e35008928800e080095501046c801e08795650000b0802808082f100054081ee6a2d4c01742fa5b4004c11727c001808317dd0008dc804203f57000ae0d0014002c084f7e7000034801e0803541004fc080f6080e53f00243480220800bf5008c10802408043eb005c8880183057a80006082a1370000e4809c0801f9704d5bc802c152284002808023a7000e7c801e,
  0x8004cd009318804a01ab5400b287438000e60934bc10000148216039b6802d40800745095ca082f00e8d00005e01de74000608008bf086088802ccab9200076080c03100033c8008085e92b00008c801c01b804009012e55c0026080148d3442c0806c08003fd00468880160800a8b031d1c801e08009f7005a00804e0258cc002c211b7c00d008127a90001a48068080060708bfb481803114d401ec080092b1023a480661a4358000671bf0c00040800a490206c480420800f1700c36080420800e6b094d9480600820b970008ac806e08000b36a07c08012021e54000659b6f000100801a2d0013b0815e080032b0126c483820824e7b000390803608dda4003e0802beb001d7880280803979033618801ac93efc001e52e3880034032b20001a0962ded00002c807008059b100963c8048569bbc008408008230d21148006060888001e08003df1483a48012,
  0x80cb9f0013ec80ea09b9a370000188054080446f0019e08632082caad0002ec801e12ba40004e09a52c0016528fd8003062f8f8001a26f704002a08016eb0052d080b20803d73032acc800c028884003e07ef080042080041b00edac80340fe1b400200958b3100001c806403de8400660802b970499c880380820cc3000b18812008011c3140048800a97eb6400860830e9f0000988030082bd290001b88040080a2d100022880063774cc0048080016f09acd4805c290d44006a1c4d0000723d0f4400182c8704003208eb6cf0000588250082811100007880f00802e25020aa880860801dd700079c82e2080038b019a4880dc080026900eb8080060801afb00fbc4801a0802b550b8540800408009f500aae8800e080098f014bb4804e080048100e3808052081b51500018c8012080a229000438805c080063db0000080120869afd00008c801e080036d28fd2080461335e40002c5b370004c,
  0xc69540042045a9800660800b1501ab44801e08012c1002c10805c01dbd800c60800971005b54800a0206e800120800a85001e8480660804a8000808065a50073e8800c18c400001e1bc86c004eb7c698003c080046902123080160810585002b5c80ae080164f001128812c4f5f90011c0810efb00267883d80534c802a00948f80072348e2c0022080154901b180800c080464303d5788054b2e240006003db00001412b4c8005e08011470020ac80d43e5d140016080d8110005b88008080cec90010b880221bbb2c00060800239021408801e0805803005ab4802008204cb000074808808008ef08f43c80240804d0f019344801e0800593002a78801808004193b09288048082956f000348800c5c6d00005c398a98006c22fcd0010e0c7184000a0800be154a44080440800f29076e08807622ef9c00360d0e600078080213500d170808a,
  0x2bcac4003608077ef00099080620801df9024874803008006ad189364801e77a7f0013672d41c01740807ded006414820a2fd468032a0801591005964821c086f56500015c80562bff30000c08013571b7bc88018082d3ef0007d8801c08091c100453080300800043080004f2483d1000229ad6c0010080640300027c8054082a0410000e4801a163b70000c0891e8002a081ad5f00064c802e02e81800240255c000322147140010324114000e03cfe000122a356c00420806737003848805a06afc4001e05eec8004207e1c400880369840120080699700039c813a169c40004e080013906f874805a0801039007990805a080085f038aa486342d4a94001803426c001402ab3c004215bd880036081c9f70001dc800a0801f99001cf8809608001bb009a1480389d9fdc009605fdb000160d695c00180808663000aa4806c,
  0x41ad8402100800b657fd5ac823e0800a630d98908006ba6384003e0873615000028807606d20c00500d6a8c004056cd9c010a08419750002d880d608004a906b5ec804808025070b540480080805d79001c1c806c9b9a74002a05315000c008041210029b08012080349700596c804c08000e3080046301ad0d004a22d7e00142792e040012080013901714880080800c0b181618802808009ad0018d88018080004f080007f286e49007808004e1247998807e05402400141428640004084dd4900006c801e0806e9f002bb0804476d73805dc67e3d0019808005fb0226a08004080013d080022300dd8900144386d0001008007f7014730801e0806ae7000f3c805a0803373003660802a02daec004e03b3d00044084df590001d880240201e0001e0c8a4400ee080118d003678801206570c01560954bcb00001880240807af9001f50806e08049df00e474802e0801af30bb6c880600801795001158804e,
  0x30ee8004208d94e300003c8012080010d080024b04e6c10056bbc8ec000a07ba80001a0a66e4000401aed40012089c3a300006080500800853003b808028080240b00d1d0803c1195c800a24c4784009c08000b5ad8824803e10000b346bdc0804208012af01f3f480660a3f70000a0809f730032dc804401d73400ba0801a17000ca0808842bdf001e208b23403360800cb5010060807e16498c009a080002908006f105cc71003685317c004a08080150020b0810c185448002a138bf4004e375348008c08001f701da1080ca1ed8e4006008017b913a88c8020080abd3000244800c3c280c00340800dd34a2c44800607cbf0007890aec00044b4111800e8080062b027a38806611811c0026049ed00012602b04009a080032b026f28803808079f70008d8800408007c92437808042080006b117c6c807a080219700fc08801c18000172a46b080f2,
  0x8059ed005a908056853f7c00b80853ae900018c80c608001a300bcb8801a0829da30006c4807801efec0172080585b000300825208015f700d374802037699c001c08285c10002f4808a8e84b0000e413e2400b41c880c004208038e3005ca8806c01bd3000d608430c30001d4829a045270013203792c00560c0800001208013af01d9248016080002f06789080322a1624002a0f995800dc08010250162c08026080cde50006f48004111144001a080a88f0014c8801e02af9400128ad2380024041290004203a87c0046080305b000f008002d0c06c00060282700034b4a2a8000c0802ce3000b7080660805209003c548158035984003408096fb00837c8044083aeaf00004480540806745000aac8076081f75d000e1084a608008f9002bfc83406f990c000c081fd770002f480140804d810027a4805a0801849044990801008006df04b0f08054,
  0x8267bb0000c08044080427d025808803a08fa61900003c800e08007730043e88040080012508002410391c9008c037fd000700805dd70002d0804e137604000e0803e65002ab8803ac7bdd4001821228c0024080022d0139d480660a11c0002610f4b400a8080129700d69480180fddbc00160847b9f0000a88060933258017c08003d706fb3086240aef247000008803a0816ee30003fc805cd279840084028444000a1a0580004a083791900004c802a0800d010094e8801808004cf60d288801c08005a71c71f0803ccb596800da080392500094c801808038c900129480064d1728000a08187f700056480300805dc700d9d480cc08af13900009c800606bcd0004208009430222fc8038176eac00767a86b00092578ddc018c08398270001f481ea08000e508001cf1bb341003c080025900fac880125fe4f4004a67d1b0001208006d30bf3ec800a10b378002a0800a9f070fa4802a,
  0x801127495a8c802a0801c99007ad080d20805f99004254803e442330004e09108b1000014813e0de0b8002e0802719023fc4801804be64005401bb4c0140031ae4061015ea2400aa0c28900004019ff8005c08014210d6790802a080368f0009ac800a03cdf800140800161087ee0802e070adc00600333fc006c77979c00141542140010d068fc00361860a80012292df4005a08006a3005fa0802c0805245002a3880043005400078080565f001bf080a208030a904c02c80080803b5f00659c80108ac33c000e04c9c000ea5563dc000c082494d000764804208000710540108028080267b0fe88081940822069000098854a0805a9500027c801e0d52880068087f3f10000b8804c080085f003f6081c211ff3400740801271001f1c8006ad23e800300d9fb80052080003d3c66e4805408024fb000ad480120800737025ea8800c,
  0x800ddb00b3b08166540cb400b6082aa3d0002f880300845cfd000178800c2f08a0001208041ef005d4c8064395154000eb6c09801b60800a1312ac6484c6061920000208217c100126480283d679400122bbd98001a186e44002204e5d0009205185c00169f70e0007806f9f0004a03a1fc00be0801a7d0835208024357e880018080bbf700256880182ad0f8005c327940001615072c012801f5ec002e0832e75000108818e080040f0351348066060b000036084d5e700022480040d67c4001208004c7024888800e0c102400a808099cd000cec80e80804b1300039c836294aae802340801ab1002c00811808014710084f0802408008a5138af8803e71c45c00960591e0001665d474000808db3c0076080102b04c9c8800c7b65a00002080f6ad0004cc80360974f1f0000108016080075500738c8030,
  0x5cfb98005a08002f500a53c80a21c0bc0009240b994002e08003fb4bd440803c0835f030000d8807e0800463050fdc802a08018670093488020167dc800120801b5502110c80d008bf75b00003c842c0283ec00240802e33002c04802c4168f400240800821001d1480360a2c1c90000088108045848008a08000ad07aabc800a0833a730000f0804a19aa7c00040807d1b00036c80d201c5900002a1e12c00040801613004b9c808c08002831841a4816808056ff0009448120080b7350023fc806c08005ab05648c801208018eb0069e080522bf2b400de2511c0001e08001df0cf2ac810208044db000780804808013811a48d083840ac21800c008024430006788036aab8b4005408001e7016b54801a0fcaa0002822b990001a080766f0004ac80300c07f4001c0809e3b0080ac806808002c508003f100d1bd000650e718005208019fd065a84808a5a339000f20824319000c14813e,
  0x5d4d003700868e690000f0822a0297c400604c0504014a080e1d100066881380802c2f0351688028093ac47000018804e02ecd40018080fc790020f480b00800107035a34808e01cf8000120ecbbc002a4a794800322314f4007008049ab0006b480181a6fac00ae1cb7c8001e01b9fc00020b3ccc5000008803a081594d000354806c080010f0742d4800e080009d4cba7080a0105750005a080040703bd8480c20800cb5005ab882b2080e3270028248282367f90025208021dd00192480400804c73000354800e0800a9f001870802808000ef065ca080060800851136914801e01e6a8003808db8c900006881181cc8780008080089f00b1b8801608103630008c48014083891d0001c48010030b4c003c081f69d0000b4804e080b9510016e0801e069a2c0038080060d113fcc8004041844000246d04800660807dd5003754800a08001a514569880120801e4f00b70c8096,
  0x8002692e9350801a0800ceb005dc4802e080079d03dce0800808004b156a23080100d5e10004808005ab196fe0801e01f6bc00300805ebb003b9480060807321009af880304b37f80008080046300354880780800df3003b38800c0802ce9043b80801e22385c004c0800040002080122b09576880224152cc0012070d40002413948800420800ce54274ac80540824ea10003b48014035774002e01b2b800ec080015103bbf0802808028670058208102080003d080004742aaad01dc99ad7402f2080245f058f8082ea0800b3f00fe5480280802dc503b3648006081041b001d10802a08045310098ac80060802033001dd080183d62c0000215cfec00ae028ee0002a08001c1029eb4800470a31c005608093ef000c58805227ac5c005a02520000560800f6b02875c800c0800b1100788c800a045588001e0802b97006aa48026100002f8128a0c0105ea280000e08008c3001ccc802a,
  0x478c20000823a55000165e614c005608007c937bd488022080359b03bcdc8084c14e740054089d8110000e48230145acc000608219650008c8806008001e73285e8800a08111eb00012c802a0804f6700b7f08020083228d000610800a7af49c000807322c001608014bd0123608074081bb59000b1881ea08a174000e0864bcb000098805a207a6c004e244768001e0800f0d01d00c841a0205e800d0080387d0007f8800e0808fe100064c807c0aea5c000c71181c006208001b706eba8800608016c303eeb4801c282a5c0050080022300aa9c802e080051502eea88066080002f84aecc800e0833cf10004308046026de40074080089f834dac8018080135d0016cc80120bd578002e1448f40006095b20001408005d15210a88498080042d003a4884da08027170bc32480520800d854210b080d20801c8b02ab64800e080009d173e108016080139100d32c800c084d1170002c4801e,
  0x47f6580002080037309490c8028080061700705c803c0804e5301b1bc8038082dad300005c802422a73400181a87bc000660936800720809ac300326c805e01a2f8003e0804639039464803a080926b00019880500802681001f4880301ff478002a0a423c003052457c0022080149f000ae08272080007f048f94800c083041300007485c408002230089a480060800bdd003010803a039dd4005a038d180002140e6c005a0253d00082080025100ba2480420800287080032b030049003c08552fb0000f080020803215001d14802416bddc0028080356500084c807e080098f42ac38801e0219fc003208003fb1dad1880186e8498002e0a22040036080a91b0001808096080122b002ba4802c0800a8b0127c4802a100017b058898801008016e50145c8801e08000c514c9f482e40800265010bbc81a2066540019ab5f51c00220800071080077902f7a900300800a13004998806e08008ad069cbc8016,
  0xe90e800200a8825100000880160803d1901572c804a1318d8001855161800661e880c001e072e5005f40ba08801622a6eb4011e0802add002b3880e01a44a8002e0800ef91d3f7c800208007ed200af880280800bcb0016f8800c8fc4c0003e082dc7300007c8006087f43300002880221f1f64004e07036800120800869004344805a080009d199b008008050db00066038a04000c081059d0018dc803402ed6400081b0e7400b2080033b01dd308044023ab800e201bd2c06d22f3640012005d000003808012c1003370808a0800aab4dfffc801c0802f2901755c80480815a0f001fec803c0800a3d0b4a5c80260800295007c10801808160a90002c080180803d2d010430802401aa88001c0800083029a3080260800d3d0036ec801c08064010005ac802a0800329008fe88008026ee800d808221b10001a8803a099223900000c80140f51c4003a,
  0x800269721554870a08001af4a899080040800e3b006f788036092d9db00000c802002b264002a7529380006062824001602823000363e732400382cbc6c009408016b500fd2c801e3405f000c02b13d0000878b6c000060804c57000734804008f4b4000e081cf8d0001e880303bc158008478937001320f2aec0124080056502a1d48032160ee0001613d5140014081b9fd0006d48034080f4c300225c80500653d4014802d14403200369c4002a13c8200036080016100c2d480420809f77000770800a0802aeb014304803c0800287111ccc80ec16900400821dd64801700803805007b6880161a4b7c00e60802dc501fa908034080895100067880123800003d2a58cc00808608f90001348066047888000c08005810800623005651005208049df01f854803c08061b50126cc80240806193005dfc800296f8f80052080254b01af34807e,
  0x2185c005a023f4800046940e00020a1f9200040080045502a2a08074179128001c0780c00080080014b00b540801c0802a5f000af8805406f5a0007a25f2a4002e080025f080057700cd51005c04ba58008e066a5c003c080267b06c95480d804e78c002a0802b7b002c40800249fccc00729212c8000c083cc0019c08021f1000eb881f2080385700d05c803c0935c0b00003c81bc47a33c022404436c0012080071f18fc6880180800f0d007588806408031730075f080aa0866329000044806a0803c8503e2388002100023b05e48c803c08166af0002548016140400000e08084f100febc8052080017f0102c08194030298005e6c3ccc0014080d1e3000cd4806001a804006c0800dc707a3ec801c08002a509351c80140809e1700026c801208011e700231880160392c40048080357d010e6c803805ff0c017e08006f70022b080c008061130214b08006,
  0x800565003ccc82768cffd0006e08018b90f66a4800408002950151ec80020800649010e6880224e99e400d408a3a1d00008c806408002ef00cbac80480946d7d00000c807806639c01700621c400a8084e3110000d4808801e8dc01320803e110011d080aa0800a491eef748112087f5bb000048800808017a5006b68800604d02c0018abf10c0028028a04012202e5f80012080131901ecbc813808004ff04363c82407c9f5400ae15cfb8003a08004d5011bd4808424c30c002004f82c00dc0801d7500096c8054080c72d000b34800608440a10003608108858b700020085c8d900023080120801609000ac480342b12a400680802d43005b3480221308f0004a3a8cec006a04e978004a082b92500036481b40801709040e54821608008210c89a0844c030a580006080341b00682c8088084cacf0002f4800e05e250002a02a134002808d3a0300003c8008,
  0x800287005a0c80060b46f000180aa160000801a1d0006401bdc8017a0a296c002a08001b786fc40802c022888002208003fb31c3bc800208038d5007120801e080020b6d2d2480700801087006c9c8002803b000096080c5fb0008548030080edd900020c800c0800f6b002e3c8018080143b06f014800608208e7000860800608e2b01000014801e0808f65000898800408025730046b0801a080b5a30078dc805a08000891ad9e8804e080383500086c802a622258004810379801fc178950033808263ad00020080220807e9b0001ec800e08051df001e2081d2248694025e08065a5001740805403244800600a9cf8000e27ab34002a7af3c8000c1741f0001e3e9dbc002a0840e4f00004080cc0600980040044aa80042080079f007efc8042080009504a160800e30d6b40046056598000608003cb010c44807801e0fc0074052ae4010c,
  0xaa1f4002ad66b08001008017e106b3588048080022308006d3006c49001e1f433400020866059000088804e0804d950181dc809406f8dc002a05c580003008008db064f2083023563cc0016055d70003008004630069308006080561501425c80620383c0003422db08001e0806d93000bc480740dfda4010e01c4080076cf396c000c080709100189c8020080024b0f583cc01e76745800340808a79000330800803c7a0003a0805fe300210c8032082b67b000b188022d1fcac007e0800ae7013b78804e084c7d100006c801ab0e358006a081828900012c809803e09c00460800fa305800880840804be3000360805468fce8004814377800ea08011150b84dc803c080051b023b14806808017d503e78c800617d440007e0801843000d0c801e08006a1009448804608038d700fa1481e208075bb00de98832208323590000fc83785d5c04006e3d88780046,
  0x2514c0006080127d00d680803034dca0002608cb2d300006480f444dbac0006180f6000361e456c0024023e740032080298f01f7488018080038b00db6880060800e59008f848030080158307003480700fbcac0488080008908003d7048225005a03b588008a0817b0f00016c8064c5490c00cc4cc4ac00140801f9100140c8048081fa40166080007102d8d0803008080d70002d0808008f27b300001080d24252240004082ac9d00057c801445e59c00fa0813f0d0011b8807e080043f0206c480500811cff002914801ebdbe70001eb6d724000a08006a30537c080200800d0f002300804608000a707abd4800c09d974011a3a039801f408031b1000ac0830a080bfa10004d482062000005922a208040262560003247ba9c0058021dec0014035974002e1144f80006080010f8c673c800870994c00d286b918006a080021d0bff94814c,
  0x801f9d00de9c80424efe40006e08024cb02dbfc800a0997b0008c33fcf800104a3748001a080183703212c801e05a118000c062e700136080025f07b834803c08044c9000f84801a0da108007c080040907ef0080080808bf70057d0805e081981f00009c806c080144d001f7480800804f4900a85c805418afe400186daa44005e06229800d808015f700586881826b403401301c2fe401c401cd2c019c0802867037b248060080010f6900fc801408012b503e8c480360800e1d5f8a608024080c2d50001788040077328004404e89000280800aa9286e00803c080021d00a848805a0198fc002a10000834057808008c4711000a245cf1c00480bead4036015c7ac0010090c3c0006024270004a01978400100800133014514819a115a08017e094049b00000c80380cd3fd1000004807e3126a0022601ac7c0144,
  0x36ef40060086604003c0465cc0036021330002acc878400361098f0001808005ab04b84080060806c910007d4803c030924000c080002508000590a599d00204772a4003008620b30000dc807608023d5002bc8801e080006708c70c8042152aa8004a0800dc7091aec804208001fd00b4408054080002509fc8880040800eb706b25080800246d0001c395bc801e60802a6509219c806c080039708003fb009f0d0014a97bfc0010080462700077481680d5e640086086323300011080d84e6fa0006a13959c000608003df0bce808026033b5c00060a237890000088010071a48012e0800083044bfc80764a48400014056888001e455d940018098f8400821be20800140800985003d0081f0063ba002001ac0e002a61d76440040375edc00240804bdd000ec4813e080042701971080a208000c70241bc8080080b8cd00115c8004,
  0x8004ff183ec480b4089145f000024807e0e5ec0003e080bf710053bc80120198200016086538f000054802a08278db0007e080181801b0003c0802441005dd88018030be8000808b2247000028802a31915400ee3033d800480800e6b574cf8803208fb64001e025dd8000c04d54001780800a97143430801e2b5444000202bd30004808000c508003470ad68100404ef000002a022ca4060608cee0016808020ed0c45f0803c08007cd0b2de8802a0801cf90d1db48026080194500a238801c06b58000a208003ad006ec480080802b3d01933480480803c4300ced48012022da8000c0875e000160800c31248b5c805606a1a8001e1c08a4001e31b730009a02f12400080800185032524801e0af5d000160802e7f002f648026081e595000bd880e4aa0870039c045ba8014a0806607006ecc839c080075100595c802a5ce1080052,
  0x54efe80072071c1c009e080088301847880fc0800425080055700931100a605265c00c82213d400300d9aec002e0e5e18001e0800071080009706a56d0056080033ba2f8f0801608000130ed8ac801a081799b0000d0800402d0180060080094dc17bc885de3efc740016046200003e080035f0192a480400800ad9001e0c800e5b908800705bae68004e0851f4900018c8012111f48003e1f78c4001ed294f000340800745017bf8805a0868d770000248008080b639000b0c806432c7cc00262e7c50003c55935800dc370e6000300540c0001408000e52e51288082ccae9c0128422204006008006d908006df00411500540b90740012079f48004e083d4b700026c8064081183d0004ec807a068da005c40802285022918804235f56c001008046d3000b7c803608012b90014e880300a7d18006c08016d90fc3f0800e1e49b40028,
  0x802f510434ac805a0804d2f0235f8801e081aec900069c80240807dbd00a8e4803e08acebb000028801c0800b8901aaf0805c2577b8017208004c70113dc808a080a39f001740803c08000951666c8804a2afe3c001c080594b00279c802068bd9c0198059eac02745e2bac001a0c3710004c08001337d5fc8801e11b23c000e0802db5004e80802208792a300009c80387bdb1400220910761000018800c080013901a6d0802c0890a03000058800a08007bb0f03548030081096300258c80e65dd418004852b57800a00634f800503cadd8045608002410ca63c800604afb0001eb59c94005808183b3000eac80060802f09006b2880f683fd9c001808024670008dc80060808eaf000c30802a660e64000608003359ab090818204ed4c00ae09255e500001080a206fd9c00700801f01001fbc801a082619b000248800c08005090074e0807c080006708001cd06bbf9403089cf280030,
  0x8002091956008042098b8c1000024803e832700001e0807057000604802a1ccb70015c0833ebd00048882fa05d004000aad0a300020140cf0004c0803d03043878804811ee18034a05865401c008000ad021dbc800c10194c004e0f4080001a02f5c4004013476c000c029754000e080100f03e7f88018080030101067880160800b5100429c8054ba4fec0060080018506177c8128080be0700071c8022080490d005f40804a0839cef0006c480420800287007078805409ae80000a0fe3ac0048081005d002cc48098080044f039964801208000a74820d8827002aa48037e0802dc509958c818644e4200034025b48003008034910015d8805401f1100002080668b009c148006d2ece0000a08435d100003c80020812619000358801022ca88012c02e290005a0885915000024808608d17000520815af100033c80720483d80036,
  0x50c05000641c79e800de0dc50c008a9fb14800020ca9c4010208003b32cbbd080827d94e401c80800c8900365480060802fb30288908008052220001e08016e103bce480420800cb3001660800c01d30800280800277080071f00a57900f00be1b80014080178d01d6f080700804207001bf0801408292b50000588246080243d04630480c4080153d0041dc81ce2512f80014067b5000821c614c005608010fd1521208172080a4d500222c80320784e8004608874bb0000cc8002081263b0006b8800c01be30008a094a52f0000148256080057752857080745b3738007c179970000c080327b001608802a07dbd4001e27e928000c5e9830001a0949dc7000014816608008331bca50821204796c0162037198000661cbbc0010080144500b1848018499494005408000a308000c502c16d002a0a97d0003008004b10041708044080022d00fa788034,
  0x8005bf1829f4800e021640010c0800511005988804a08011e70589dc81300800abd00bd3c802008489df00006481d80fe1fc01220813e1f000d008016660234000808004b10b93b4800cb9fb9c001261bc58055c080b5fd00123080e0139190003608038050005fc801c080f01d00012c80300800067080036d033b4d001462c58400242ecd6c000408000ef0261fc800608d3add000018801808e231900004880900db0a8000c08000e5080011b0c1561011408009711c56d880120800f67484e9c812c2ed91c002008001190a927c8012091b58001e08011f5001c9c807008007db00369c8032024298012608000a708004cd01fabd01088305dc010007d5a401ca082148d0001e8822808017cb00a0d880f428f8f0005008084110002f0802402b3780046080004308004c7074815002613ac3000460ac7b8100000c800608001df080022300e95900540bccd0001e080021d01d8ec8002087ef000b209ba9c006e,
  0x803afd0110dc805c08df817000064800c05abd4009c080047f31b904802a08089390082a080528f52e4006e080144d10ab60801e3a58b40042081507f0001a080b804c35000980801ba700ac0082a403e058001801a508005607b0340022099be8000e566fd400042b00a4003008005fb004614800c080006d06bba481e608006d3029f1080ae19c584004e080047f004a88800e0446b4002408a3f5d0000dc80185441bc00420bc2a0006c080003d083d98840cc374d0006c0800e3b075e288002115c7c001008033fd0052bc8036080834d0001c8802608075890016dc82dc3f4cf400ea0648b00054080013913fbe8803a05411400263e28e8006a080064100699c80260801777005e288034080544901290080721d5a64000238f1f800dc08000435375a0800c03205800300800011506ce880202c55e800460305c40060,
  0x80044f0e68148002080e275000190802a7a1ecc006c0512d4001c08035a100044480d2080031d436c0881e248f3dc01240800dd30019bc805cbc2d6c008a2a78b0001c019fc8003c1667a000200e5c6000244d3588002e0800233080024b030985004e1454a000200820a4f000ee0800468a0a800180effb80012087dd2900012c80982b1d040024080745d011aa480720f3608003c0800de700a6d0807e080110b1ec6bc818a2b4be0013482ce6802aa080160705bd0480140800185080019108c2250318082c76b0000c4805e08d150008616220c00b40cc4b97000004807e075ce0000a7d22cc002408000830293f4801a080e22b00041080a008008f90cd5f0802618c6ec00040abf2400920807c73001288801886e388001c0802b4b002c1080d2080a81d0005dc80b40800b8d003534829c847dec00a00851f4d00008482300856cb300004c8028,
  0x8005150062d482502115840210080008b49d1e4809008009230055ec8006080059f01266080020802e3f003c1c800a08000ad0800167025489005610ff2400460aa9700002081c4b3000244808404f3ac01660b173800fe1da19c02c417da4c00760800653038298803008001cd00e3e8801a019cf400b20280b0000808001073eaf8080125b96c4015608134d7002cb080ee080296901ed8c82b40bc87c00188065f4003608039b302e9d08004080018d03c018803c0847939000090800c0808ca70006a88008086540b00006880640800853003360801a0801867096c34807801aa94011e045f0000e008005d5163f4080100800425009ea0804e132f3c0008180000d147e2c801e0dd9c80126333e74000a080178d00adb8803663b16c0096bf4cc000ce0bb88a900000480b80811ccf00050483b60800287012ab8807c080019101665080c608001fd0150cc803c02ebe4006c,
  0x80630d000770802e0801d2106a02c80500805e070002bc8012082afd70000d080340a2a0800720802da900f68480360801f49107718800c0801343016440806602ee5400b408002331272b4801a9fabb8004008003a901735880920803d91015e0c8010130854001e549888003608042910008dc805a2469780020075e68001201dcfc0034080078d56195480bc0801cb5003d4c80163d0f68006c0800fd303369080900fd53001dc080150b006a4880640800bb763cb708020070d5000040808c9f00064880063c387c000c69ad1c006c342f24004e0800a8b09c99080aa082c4fd0008b48010080747b008b5c81980812785003954842e0d48700024080033d2e78d880420861f0900002c801c080430f00216c8038085bbc002408bdda900005c806408283d50004a4800618eca0002608001f308003b9007985000a29df0000140d07a8001e081bb510000ec80100a1d1f500000c8038,
  0x801849000c34819608000c708001190178e1002a548e5c003851f224001807f69c004c0affbc003e080431f000d4880646bb890006c43c3c8004291575c00364f46e8005c08050ef001310812c1bbf98011804b25801ec088d0d7000030802a809604001ab5db28000a0e62bc0008080368f00086c805210c7a00086265de4005408008a50c6d0c800419638c0038069b3c003c0800acf001a2483761e8670016e080187d0026ac80360801867005658801a04469c000a0804e7900168080320800a8b12dacc806c0805a1100410c800c084ef0d00008c80300baaac006a0808b0d0001f88012735d1400480800607003b7c80ba080326b05361080cc09b142f000018800808000b308006880a813e2c80036152bcc0024080132d1a5004800c951a6c0016080529301512080800845a43000260820a02eda400ba081dc4b0005c88414,
  0x234144002605dfe800b808046e5005b98802408000a70187e0802a080267b00876c80081599c4003acfa2a800ae080036dd1ab1c80e6080235900e4a0802431ee4800ac08002f9018d80802c0cbeb800640800025080002fd2ac21006208ec75900004481fc092c340072080031304cd408012080348b0008f4801a08000471385c880fc08008bf00b9f08036080033b010604833a0800a81c6e2b080e602ef540064080a5fb0096b4803001dbbc003e5dbba0001cd805e80002080049d04e64c800c14686400780809e3b00137c8006080191b001f7080400f0ab000240614e800780801bf7065c28800608148a90011ac803808040b7029be4801c6541d4005c088294300008c803a080151f1d7bb88284042f500064029e680030034878014a080033704a9ac82101d3a3c00140b1a3c001803096402380800f0b001b6c804a967318008a0fb354000c,
  0x80026503bca480040800d690c50f4807e0800065080006d27d6210054080058f00a2188056084404001e0800f31389870803a0801b730044648006083b5b1000570805a080c6f100188480140811a1300025480100822e40030085044d00015c800c0804459000654801808002dd00f45c806008101bd00012c80969996c000e00823b9300008080b20800d213528cc8020080702700232c870e080033757fbc0800414056800240a929000620c91c4000a08001610c0bb880d20898dc5000054801431bc5c00040809ded00017480560800a6364d1b88040080021d009318801a49270c0096c39578002a026b9c000a0800be100dc50800e08f3bed000044806a0803f670050a080080800d79009af08046081e2bd00015c8006080bf39001ea8801a51133c008a037cf000109a86f00054a103e800c007807800c208015c500c26c816e0773f801540813df90001e082420800e714ac1ec805208019b50066a8802a,
  0x5ba7c000c080b0e90008dc8050085eb7f0000348010493c2c00b001cea400220860f6100004882cc0811cc5002c3080100801675007170801e771a1400140805ed902752481de08023b100129083da12e414001c08004a3040644800c074fdc008608032cb005840801608027d1074f7c8068155a14000a08031ff0015f080a4ca0e2800244660a0001008001a30e3d00803208057b5003ebc801c4c7784003e0dc078000c080009d08000d3103871002e080050903282c8002080082705eb50803408000e508007e10187390032080026b00f28c8028a2720c00e608044bd0192c8803c08ca6e70000708348066280049808d081f000070804808004bd147bc080582ec830001803a0e0000c052908006808071330025b8800a0801d99001ac48096083814f00010880aa12d0c400220eeda0000808003fd0800419008e310012080a349000694800a080909b0005e8802a08002e393d7948036851aa8001a,
  0x800d55001af8800408057770003f08012080010108001b10157d5000811953c002e303d2000440809319000818803006033800900800b93002d5880300805507017f18801c080003d058200801e0800ab508091c805038a69404a4080181d01c324823e08005170290a0821c083268d0001088030dbe4a8004408022db00e5c0813c03da2800060a4664001405b8740054080360704625c801c626994002008020a1002324803608bd48002408f861b0000408004019f38005c080011b0109008004022bd8000e0805deb000bb480340802267000ce480808c34ac00c4124d9400c60801bd7001260832c703288012c02b6d002a6080262700564480104ae35c0014080ad3f001bc480040800f3100cedc8030080af0900b7fc805c08005ad04118c8034082296d000114801208079b7004cb080267e75d40084080602301747c81200800821002bac804e08000610800097453a4100220adc1c006c,
  0x8002f90122588026bda73c008e08026830064e08060080085f129c60809e0cc26c005e080106900b7188066081574f000e0482489165bc027a080ac1b0006d882040253b0006e080134500827c801e14f068007e0390d4001802a3440006080254301dfc080100800d1300456080e008e4431000020807e08000c105a49c802808004c104b8ac803e053ed8008808064f701930880360c7b6c00020e2078002e0e3cc4002a08009fd883d88802a09eba5300000c803c080ae1300039c80500802b31061ad4809008086b30009bc81e622b89004c808003b3077c0081f608008413a8144800c935664005c0803ffd002b6480460a021800620800fa10022cc801c180000da0404c8036bd1bf00006051144001e08016cf0081d8802c10f0f0008208005fb0034ec803608044230011408038428590000a1e4d04001e080014b080062f00b2810036080187f016e3c802408019330039fc804a,
  0x36b5c80002204ee4009408027a700e13c803c13d814003e01e8a8004813cfe800ee46e50401520800151043aa88180080061f05f188801e0813adb003bd480303020cc000a1a1df80012080058f5121248036080782b0004f8804e227f640098086148700016482fe19d16002960452740070025d1c002c0802d07006f5c80242ca094006a0800acf005be0809e54cd940024d36f04000608bbaef000050803406e4a8001e16ea7400080800071080009d36b5dd002a0802327001958800a02ad5c002a0828687000060803608000b3142ee4809608000595e2768803c08d45bb00003081da080041b09c2f481ec5dccb4037a079430000615278c0034080186700174c80140270bc007001d15400240800293008ebc801208000290952f88050088a9f100003880180bac88001e08006fd0140bc807e0801837080fe0803c08025010009b88010,
  0x84ee4d00036c80268e927001440806b93001b88803a3d1f7c000208007d3030470805e2f0cdc00504663cc00040c68dc003c0800a610170f480c008096350001d4807809f2c400120239a0006203a9e4014245aae804b208000df0e5c0c81020b86900046c397ec003e081f5010004a880103b67a80012716ae400d40800a75cce14c8040525c84007e08001cf01770080080800515060cb080240817ea90003b8802e080083310629c80180807d6300285c8038080008b03dc34802230af0801ac082094b00007080120800de7001c84803058661c003c080a7570035ec802e080032b03ca388068080c3cb000d7880be0803a6d0020ac81140800bcf030aa486da08017770048708040c45510001ecddbd4003e0548d800240800755016d508034bb0b180012080015b080023301e7450002021f80001c0800773049818801808069e5000e588014080acf10014b0804c,
  0x5f37b4004e08032c9053b80802a280000545735c805a1038a8006e069a3c002a0801b2500cf88801cb75430004a27b9cc0082080037370ab3880ae08002515df8dc802a0800e9b071e0880f2157e8c03520801e6d022bc0802a05c76c001201cc08004208000e3cf7644800e0802c39003b0880c012dbe8005e0803c3501b05480420b527800f00a8498003601b5dc00722f6568003c1aa240003e0b996e500000480248ab024005a08e198005a080071f01fd9c81200f4b440006abaad8003a04029c002a0800745d54980807813ea5000060e9fac00a8080ffa9000264801a080011902d400824c047a980462042c94004c08002dd009c54803e08006850056b0806c084262f0004d8805a08022bd0023b4801c4c6614007208505f700004880840814dc7000660805a080166d00162c80060800dc70079e0802004d0e00082,
  0x80e08f0006e481bc225f6c002604bc0800181bea2800466fcbdc008608055e701d0c080480be19000460820eb500012c8032025e400046ceeb54003007c98c007e02779800ae0579b400c01f2a5c000c1fcf44001a8415b000240683c8001e39ac54007e0e1050059a082be430004cc80c64ca8f0003c068f98001c68d6c00030081557d0019e080d408001856ad128816216caa4001e080279d0014a8801c080015108001c900de01005c05c8a800c608b7240070d436ac005a03c2280006,
]

theorem S0 : RSFrame.seg 52065075000000 52065075998506 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000410410500114500114144154155154555450455555514505514145555145055554515154515145545545515155455554155555515545145155555515155555555155555555155555555555555515555555515555155455554555155555555555514555554155555555554555555555555555554555555555155555555515515555555555554514555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065074991808 0x0 D0 7677 = true := by decide +kernel

theorem F : RSFrame.finOK 52065075000000 52065076000000 52065075998506 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000410410500114500114144154155154555450455555514505514145555145055554515154515145545545515155455554155555515545145155555515155555555155555555155555555555555515555555515555155455554555155555555555514555554155555555554555555555555555554555555555155555555515515555555555554514555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065075 * 1000000 ≤ n → n < 52065076 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065075000000 52065074991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065075 <= b) (hhi : b < 52065076) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065075 52065076 RSData.cov b hb hlo hhi
