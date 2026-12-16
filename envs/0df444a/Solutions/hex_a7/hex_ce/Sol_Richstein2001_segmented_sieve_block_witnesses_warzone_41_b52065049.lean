-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065049
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:46.672405+00:00
-- url     : https://prove2.me/submissions/c9b82c8a-f99b-435f-82a7-a4e717ec56cf

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065049. Every even n in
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
  0x80609d00188880645627a0007808005c9002670806808380ed0005e080f408bf08001838f8f8007e08003fb02df84802008000b5043ae48048080181d1f8044806401ad84007e0800b5100829880560808cab00655c802409912400541374f401720800b8d0022f88018080118d00cf48841a0801db7001fbc824008001b738b1f48056583e28000a0801aff03708c80020801c3d0604708012080a65100053c8036153ac0003c0804bbf0009b8801208021fb002a1480ba080003b26a290c05a2b78f4002e242e20004a982c3400181070240088083922d000534801a0de7780078382ce80004c54de0004a026e24007e702670000c080ae9d0006b88084061090004608029ab001674801408015c50311fc803c08038a702798c805a08061cd000290800c0800377039098804cc45ae00048632190001e0d5504004e0800017119fb880507d363815f0,
  0x802a25078924801e080096b90ef7080120974c4000e0a510810000108028408720003c082263f0011e8801a08018491a9e9480e80ed6fc0192022440010208002930a5a8c8012513a68006e2bae64000a0806fb500b1488330683bc8001809179ef000048830845e308007e3ece84006c034654002e054048005606dccc001808001eb01e8cc801c080602f004b24801408000a7060dcc8084081c9f700091c8004082e931000414801abbbd5800ba6b94dc00705c6dfc00060843add000138808408002b3a877d0800e0802e370167e48060080103f08616480040801c2d01a72480ae08000e908004eb0120f10038080a5fb005740803080a4a000168b60bc001e0801b2f000a3880080c4418004241920c02a4c85464022a0800b9b00b398804808070390094e8801e0803a27008764804e340360004006102001b89db3b000c6080f93700094c801e,
  0x800851001dac804465e3ac00cc08818ab00005c81da0800ce504490080cc955838000608002a57375f48016ca75b00018030900001237e8dc00302738dc000e081ccd9000160803a0a61dc0062080552b00039880640c40e00066080013914c9ac807e080f23b000318801ea3b48c00200805aef021d04801e8d87e0003c080125300ef38804608007f709432c8066025b9000846abf7801fa08000a7022b1481383b165c01cea3760804200d02280078269d280040080a9fd0004088044918cb0002e080142f27cbf480429df95000061b0c9c0062082a5ab0002e08028a01c10002a08004810601448014039274001c0a4eec003806ec24002e080353b0078f080141c9f58001c05e4d00018080008303f6c08012080025100918c80360800ce371d570801e7dfc4c000e080416b0067a8800a150864000c,
  0x2a7790003408000fb033258800205f8cc006c080013300cc6480ba15c42804f60801dd71a62bc803e0800d2b0037f0807c08012291a68f8825408003a911a17080f008002e79f99d08016c8d23400b4bb629c004e08000a30f23a0801e1386fc002609c792f0000088004092eb0000c0813c15000468801408004691e0d90801e08006a3036d04802e090c18000e01c5040082080059300af388018081495d0001c8800e3d29dc001208023350514788046080105103672c80c2080f0a9003668805401bfb0005a08057c500083c81da0820039000e7881ec20fef0007e0808fd50002e4800a08127bd0041a0800c080166d215b6880b6080b8eb0002fc850a08014b125e0f880284914d80006084dce300003c801e514d700018080013900d8c08042100001756f3c480120800445030d38807823a768003e08012bf0037dc803ccc829c00460be0c8000c020790000618db3c0018,
  0x80d783000978803008001c1037038805c080038b03bd5080be08bb840030080220f009834802608010871822e880184ba888001208000e3041c8c8060085ed150000c48162080f60d002a508034063ca801b808006d9757418812a0494ac00502e3c9400120827f310000a080221181c4000e08002f5007040801e08034810004848016080013d0bea288020641fc8000a0801efd07cd34806206d4c0002208007450072cc80560820cff0012708052081103b0031a48014054944021c147d240244085adc0314080052901ce1c800c08005ad140054803a8232f0001e0800b03004074800e080015100c8f8805808b9b2b0000188026a56af4006429fcac004e467358001a2fa4fc00b2a482c000200800067036a0080300237200034080ebb7000af88006643c14001e08102290002d080180e3040003c084a38005408004cf004e6080960800d0f06aa1c8002,
  0x80f60b000684809008036d10236ac802a0800067080006d19d701007a2a90dc008819593c01b0be3e6c021e0800cfb003fe081720800a8b0274bc81a00c356c006008137e7000134800608025010840d08036087a3ef00014c804e02f3a800125311dc001815d66c001c08014a100d35c801408047bf00d544806a047a60004810fef0002a062754005a0819d87001db8803008005f306e7a88144296fa003f601e60c02de14730800240a1890005208002f90062ac800e0800737007190801e0803ba503f11c804eb10da8001001a178002a1308e400aa08003df025850805a085a5a1000064803c08228a90003d481382fdf1c00060807d590065c88040d172b8006c0800fe9047c708048864a8000480800a610032d080262ff26400e424d40c026e0809dc3001b008006c813840038081db0900061c802e280000349a868803c080029369ab908504,
  0x805a0d002c9c81a2666378002ab51c4c005a080025963b730807a0aee9c02c20800c890087a88060049cf800240800dab2098b08026592a740054d89fa4001008076690018cc8050080260f04007c81260ac9d001ec08000d33d3d98801808001cf00f9f8806a0806779003c5481f20882d81000030803c0800aa9034818802a08003fb0dcf5c801a0fa0f000460802735036dbc801e0827ed7000528801e0265d4006e080368f007c108036080043f0421c4800ab01570004208005d1097af482060897b6b00008082d4398bc8001e6c1224003208059b1001e8880100835b070000a880020800bcb0063ec802a0847b61000040801208000fb43f86480960806e7b0023f081cc080130700e2688050040628000a7b2ba4002008001e7064e6480127a314000460800d03001be4806808ffe400181116bc01b408024af009264800603f8400030a2d4a0001a0800c2f24981480dc,
  0x807b3b002ef880781e3528009c08153350002a080420807baf001224800e080ac93007b80805e0816ac300273c80f801fa2c007008039290105b4800c08000bf1a80a4803801d7f4000a08008157833188012c0002400360529c800605b58580020080015119872881bc309c5001f06d0830006608211e100108c804406280400d2080050973dcc880342970f00048080bee700018080080801999001e10801c1055b8003c08004cd080055d004ec10084266418005c3800002a7080cc03c1065e800420f620c004833dbec01245d4e8402e208439510001c8808c080285b007c90801232bf040028080f763003534800ed2574000760835b2700033c800c5c2ee400125b3c3800140717b000d80800a9908a4c0808e07038c01e8ced46c0010042fe4001a08011e703ef80800a097734008c0800b5100385480d20812f9b002530805a,
  0x15ab28000c08003a11d47f082a0082a96b0009d08006033c2c00100816c490000e48008021cf4002a0800ef901f880802208009850130148018084663d000054801e0344d001140980fbb000018801e04d2bc002a0dad18000e080179b16c444800a08008cbaa8a288024082db030005a080c657a9ec000c08005cb078dd48068068fbc019628000038c7800810204d694032c0ea9ac00340809ce3000f84803808041b70005548004a3323c0002080037703844080180804ffd004670804243474400786e03a4004c08005150039e480da8ada5001ea1b93cc002a08005570e9d18806e01c82c0018080139d0096ec800408000fb0b622c804a4fe10002b84d831000f66cd3fc002e08047b1007ff8800c2ba9100056143f9c000a08868c300009080849e3fb80248080183b000da8803c08293630001a0805e080008308006ad0246850090099789f00000c801e,
  0x800aa9029c98802a16d614000a0802ee7066ba08050052d80003c08008ad0160188094080510d002760800c03c648005a52e80400327d183000480603200018054ef0000a866274000e8eaa4000240804807001d188010088d7eb000048801208008bd01ce84802a0806641007920809e080041900881c8256080044f0d702883240643b000060804e9b005d0c83b00800fa70185a48004080468d0112a4803e080622101aa40801808027770040708028aee94000540801139001ae8807e0b46840072d263a8000e02437c000c47ff8c0012080145900d720806418520800140808995001ed0806008001e700c7d0800a7ee04c000c3490a400a4098b9e100001c8082080975d00b208804e4df13c0038080094303ba1c83e41afe3400a88d181c000c0802abb0026a480100828c7f0001a48068083a46f0001c48012080056501ae5880164a66dc022a,
  0x8000613d77ac80300808fb300661c8082081c6d5000258812e0804faf0026ec811a0800955011b78844804f308002a0756b400a808101ab003b4c80260801b310011d88088044298003c047df000682bf000002a0486ac004e08f3229000010802865f9400078084d5eb000090800ea201b400be08019ed01fcf88020021988000a08004fd7bab84805408001a3015534800c0805ced02c2a4806e037348011a0b896400e210b330007e08011830018fc80360afae8002a0800ed10022ec80083fbb3400540807c0700065c8024039f7c00a209ae7000480801fd3006d40801639e574003c033a8c003c081b4fd00017480f8080064100254c802a083140f0000e080b208120df0005ac8066080b58d00111080180800125080069d011401002408002590184388038891c2801f605e20c02cc080a0db0004cc802a0801f5100389083e2422a6c002c0805ba3001a148066,
  0x8018c701b0d8801e080009d02dabc801e09e6d0008a3ab86400020a694800642eecf0003803976000223ac254017a26a288010408021c1002aa080a2080bea90069a4812008a91402aa204f48017c29c150004203b704002a08001bb010808808a08ff81d000014808408053ab00680c80a2911f480024081b0e3001db0805208035650035c4800608003a901b5a08048135e70003001cd7000480800d21001fe0800c08042610004f880260800fd90010f481680810d1b00010480580892393000054801823091c0012080348b002aa88138080013d0220c880840d83900068080058114a92080be3ab38401aa080125f1be4308026080090500201481fc06516c00807c80d400060807e9b017080800403e778006611e374009608003c71e8e808080057c8001540802a1300c3a880185600280050858278001629b4c40008,
  0x80009d04f65880ba0770d4024a0800751417630801408005f3013238804e0ba747d00000481e6080030508006cd0086c103580e84d00054113148001a09674a100001c800a08000670649e080740800f4d0fb158804608004a378ab548030080091d0133d480360800607386be0806e02834c006c08c30c0208032c1c0018a22214000e0ff070000608d8cc001047d984000c28c704009c080011507a25c803e2f9e280096150644003008003d1270e2c80068608c000420aef7400223450d80032053e2400640805675004914810a08006b907e928838e08002cf0202ec800c199b9c00560aca18b00000880de082c5d900008c806608fd1d5000010804625fc5c0272080021d03f46080ca08001616cc5dc8012483be8002a08000b3052fbc8002c75d9000840802c930041f88088080089f088c988068020768002e08009a9047874802610000653fcf40804c,
  0x8032e900468c804408014590090348082080100f005ef8814a0812c9500015c841c08039bf01d86c8190035b7400360805e2b001c508062080011b547ba4808e08011a7116df0804a08146e900022c8006033730008208637bb0001bc803215de08009002934800641511a000060801f1b02bb54805457998400f0438e7c000e0801d8909b110804608005db0027b4802044f194008a080038f008990800a080052f01941c80a808026c90cca7480207445bc01b0ba9cec00a6080044901248080c608000b502109c81220292300156080040f0800455011865008e0810a2d002dd8804e06e49c0014080183708c4c480400800ae5030a1480e40804b6d01be1c80240800295009504807e94a26800780390480024082f0b90001e0800c0ec8c8000608020e70143f4802487710400145ffe940078066e140004046bb4000208f2f0007008001cf00d4708060080017b01b510802c,
  0x800d2b007d0480ba4028400056031894009608046b1007f58805e08098b100924c8044080ae61000e8480b208001cf01dc4081b226aa6c00305a21640058cd9b3c00200d259c000c11db14007608004c10042a88012575814000e080621d0175d880042b3bc00006701e2c00920811b550028f080160800f0b005d9c8020080580f00047c817a294df002c8080023bb228a0804e0802b6f065ebc813e0800067080009d0700f9005cad0270000627bda4004608002bd013e7880663f5afc00180fa9d4002c07306c00223997e00288080079d006f9080d41973a8006601b5cc008a04910800fa0800859d1f9648044080077957c5748022080121d057ac88030099c1800080877a80036263ecc0006080b8bd00172080a0080052904236080360800607003f54801e08000530e05c88026197444000c028874009c080014b080015b0bb6ad0064,
  0x3a134c00141fe274004e0815aeb0003e882a60868c510001e480700820fbd000474801e0800191023dc0800c155688001424eb00007e8dcac40042267380001c08080e70068e8805a39c29400240b6f6400cc08013430164ac801e0fe4d800600800293196d5880025c885c02700884f010000ec818408010a300168c80a20906a800901d06880024281ca0001a08006f754a2f4802a0805f65001d48803c084734d0000e08012080124103cadc80fc3fe294005299aaa000a8080c641000ed080da48bb2400220802353001f088128080141b00f6b88064080163300c30080fc0801b7304d628810a0f2bc400343a113c000208e7d75000068801c08008330035708048080f7cf00024080140810efb0009e8806008160970005d8855013c758005c080099b001b808030312320001604da6c0026082742d00009880460800685014e8c809608015410023d0801e,
  0xc767000100804ded000690804a047524001c09333c900002480240803b1100347480240800059080015d05cc95004e080009502071880140800d8703cb308042083782b00004c8096084c2dd000100806a8d393c015e0910da9000010805e080193300ed84800208032350010908016132444008c12219400303e7d1c014a0801a2f0075f880b408005fb004e70803a08061b5007f74803818000111fac24803a0829a290000a8800203b35400a60209b8023ab00ff401e2080306700eef0802e0803d7900840c805402d20401100816a1b0001e4801e0470300058080074500d8608002080685900757480ba08019a3021e088058080035b00d3f8801a080a057001fdc80640824ed500024c80060800517025cb080540806d990042788068080033552b5a880d60805d05001cbc806208008e10034588052080675100270c804408027c5020c9c814e50cdc0008c100498007808009ef0045088102080096b9eaf7c8058a58afc000c,
  0x6a5df8001e08097d900ee14800e0801d5309c410810c46750800140800cfb007b708022080b0ed0004d4800825a8ac00d08efddc017c08004070f3214806c0805c77003394808208007c307ad1880140800833d2ae80806a08005bf1ec63c8012080015d1f2d9880080802849007058802250a71400620800d2d003490800a080c4bb000174858e0803581000540828a705a54000a08002ab080038f02adf9000e0800c2f0312348060097d5400100801d390007bc80028b2368008a080402b0051f4801608005a7008d7880240500d0003608132e900072c80480817437001974802608003fd0072688010054ac800960aa82c00327c3c7800a2081810d000fdc803a0386a00056084064f00045480540908ec000a040c38003e092e8e5000014807c080080f00f06c8054080663b00051c80502368ac01f6080015d02535082061a1ca400b8083a3c009e3da01803ac080034700ce408068,
  0xbca5d400700993afb00000c8024024ce4003c08007c900c114802c080214900235c8078080065300c1dc803c235484004e08012cd008020805ec407dc004e100002f619c08800c082b17100009080303c35d0009809953e900002082e80556f000100809113004e9085300803c850007f0800a04bf0c000c08016e50035648024394f2c000e0842cdd0002c0800a733464006c0800a5702946c80060800cb541b668800202de240016034758003004d148003c08005950639c080500a4ce0000c080fb930005f8803008000e908001071716c9008e08000f1056d3c80d20823075000d68804408759350000a080580800161018870809608006b9159f84807e0801b050306188026082b93100092c80780805cd7002bdc81b4162cb400660802c8100598880080800283053858801009106800ba01d0c400141d5e5c00660805d170041808070139aa00074080146f031d08801c0800133028380803c,
  0x2213e400460c4260000c080010d08003c7029bf901020afd64061ec94d5800ce05718400be08003f50039308030363c3000ba080022d0afefc80144b3a040006080097100c9b8807003c3d80014080d4930002208006dbe56c0070080a98b00a71c807a08178190005808046085452300027c8038080061100caf4807004cb6c004a0800e59028cf080124c37140046080d23b0002a0801a01c03c007e08122ad002a508060023a5000580ee8c0002008010e700c580800c022e58001e080e0f900016480480805c2f001c6c81bc1af014006408434870000cc80c21a0468002808000d30800151162559003c08032170145b080560ff38c014203822000a2080083f04aea4805a08006fd01732881e63225fc022a02d818012a56ebcc013473d09c0006080062f01930080244c23b800640801f4901fd1080320819cdb00026c803c0800259009434803c,
  0x8001fd0136a4808609eeea900000880280800b7b06c4688020937dc800300ebcd800528bbf9c00300807381000e04801208005270a6ef0808c3f3ec8005214dc2400de01e9180012080006d0c23ac8020249484001c08064f90012cc8044d443c400787e0964007001b6e4000211d1c00010080300101ffe0802a76a58c009617586000b608082310004348198024dcc054605f30801d42e4a50003a0a99bc000e08008dd0af0c08010080051b0604e0804808526870000f080361196dc002c0848f19000254806a08000b308005090447a9000608172990000b480120800097383b38801a04a9cc002201ce90006608005d170a54480442c9d6400a2080092f10218880040800b99016d10805a08020c500f954808a1844b80020080d9a90003f880300800191050b7880820800ab5009dd48006080e681000198805c08000b5042b8080280800d4f0705308062,
  0x8087bb001c3c807e41c7400054080082919e748808803ad28007208005ad655b24803e08174230008d8800601aeb4004007611c0012103e7800da042e1400481cddbc01180a890c0092077f2000103d764007440801ec1005178802c0800859031ee080060cd229d0000048018058e1400820800469026b20801a0803a150015bc801c080058f00405c80021b65b001a8080236303aaa08024112758004430af30000c080137b003ec8802e1b17dc002a056a78006213cf7c003608008277d3d58803cab81200024080094f005cf8801c0800137021f60805a087b91300018c80141b514c002208001eb08003d10112810008061fd0000c0801f0100173880c605db24007c062e740062081019f000110806a08009a9003f9c80563bfa7000300805815006370810e05a6dc0520179b74007e33d3080014bb11b000ee,
  0x80a243004d4c83f8084745300012480480789c400a05614a4000c088e7e900008480125590b0004a204514001c08001fd080022d0487d5002aaa98b00006080653f003bc4801e080010101cae8811604b6ac004801fa540022044ec8017a072b940096080416b006648802408025bd05e2c0800205846c000c48e45c003a08095cf001770800802626000720804799000cc48094082e3ff00030c8036024858001e08046df033b04804a5c76080090084f19300003880ee01edd4000e0808ec70032c0804213d33c002a080e94b001eb8800a08027c100206480502463c400a8637cfc03d208000c70a0ac083e233a71c0048080062303c36c80cc0ba384001e08012fd0078a8802c08001670509c08052080e6c50035dc80080887bf500009480281c842c003e08006b9006c408010a12020003c08001c9019848803c08000e9a33b30804a0800281012e8c8030,
  0x21a1f8000c062bd0007608001cf008cf480120565e0002a3631440006080001715060080f005e7a00050ca078000040801e01003fd8800c0aa8e000361f4694006e080e8190002988180453de8001c067f200030080afd5001980805408001c90c2418801e080008b025ee480d4080052702dd94816c08040b10019ec800ea3df00002e080049d00ad64805607932801a20800ffb0113c480300cb304008013477c000449b33c029c08001fd06f89c806408004a902bc8c80680800a9f64bc6480a65f73f0000c0800647039bb8800c08005db01b90080620e64f4002e08007130b8fe0800e08009fd003434802408005cb002714802802a32401e20802e9d001478839a086e8a50000fc80380aff6c0004080397905a9cc802a0808329012888801e0800a996c79d480320808563002db8801208344350002b48006ce5ee80004120ff000146a5a8801ae,
  0x8028db01e5b480e4080535d01de5480240815e47000734802801a93400080800dfd03bdd4800a08002d7079560801a1d4004000a37c9f8000616d2d4006808013bb000d248046093dbbd0000308006080016f080050b015fb5002608000c7014af8815c31f06002ac0839f43000058805408120790001a082f808017950257d080485537a0001209bf87700000c808c3bf774002e044ce800aa2947540046035ce80024019aa0003c080d1770018d8808008029e307d72880100801d3901f8a8801808019db00c7988020202448000408c40a3000030804e0850d4900018c801e02f4a8002602015c0004080040900ef348018270b4c006801e89c017a080244d03fc50801808010af0017008022080ff0d0001ec804808044fb044e44803c64ff8c003008029a10d440c807416e31400fa080602f0004688116477a94002a241a1800600840f1300011885fa0ca9cc00de,
  0x8cf808003c8e1790005062915001263ac3cc00c40800bfb010fd4800897cae4002e08004fd0a9230802ab5d754009e080494501ca80823e080033b3a85348012080045d00ae60805002d640008e0805a2f010b3c80fc037d04006e087680d000070803a0801df9099a74801e0801e1700d1a08008ad381000fa0800a8b0d6ca480f21782080192080115900259c8012086e219000070802808005990319e080b0919fc0003607e67c01743d6d44003a05cfb800120233ac005a022560001802d2100074027ad8005e7681a400c208002f50137088214a370a000320803299000c1c80520800097080014b0654d900381c2c38002e03075c008007186c004e55c0d0005e09e9f400420800e9569da7083e02fc57000060906340070080329f01ebf480de036318004e0205bc008c085e4ff0001f48078,
  0x62208400a608380830000f080680800b2300bba0809608c641900002c80544908dc00ca082e7c300052881f2081058300011481ee080013701a9a884d4473530000a0800469d8d0d4801a0800551626938801c36201000068e66d4004a081408300025080580800047080017f11a3010090020820000806edd00052040b9c003c22b894005008000e523cdd4801c08016d30088bc80380800b990017ec801e01be3000d608054e900975c80260800e4b01092880cc194ea0004e01e19400f002813c00120800029055f00800a08000e5080039701101d004808021d7006204803008006fb075abc80680349fc00b23ef1d800060809d610005ac80de2f1c000002116e0400fc7b61cc038e09be98001808000c50b8b18800294f69c003ccafc240016081d3ab000150801e184b3c006c23d8f4020c1627b4001e08042f10036f880120805beb00172c808e,
  0x31e3a4000a0803bc3033d388030053b98003608001cfcb508c806008003f508008e1004b250092073aa8004e088b2dd00013482bc080a65d00024c806c080368f01181480fc798cb4035c0bcd94001218701800040800dbd0e9b208030080055d00378080f60801393001df481380800a210025bc80360800ab505b278800e73874c0028080156b0527dc805621eae0001e081c60f0001348036080632f000bc8804808202bb00011880360bc93c000406384c0054085164001202eba80026795844015005752c014e654c6000b618534404088119b4027c080049d218d3480040422c40012080023b08f700800808021c7003050801e0802b3d026ca48006081def1000788805813d988000c080013d028da0808c8c2958003cd7bc30001c086388002a388fbc00181b0294002a08007cf077c40800c08449800480802267000c78806e,
  0x297000032022514015a3040f80090055d2802426a44bc00640273cc00b4080a1c5000a2c806014660400060800e5d0c4a58805a65ba34001e06e2c800301c5618019207d5d400c20d69d0005208016af1ce6fc802c031bd400601a39d401ae05cd7800261d22c4009c0803d43002dc4800a1931a00012080302900096c808c71f3ec00a608006d3004e7880a20800449065a548068d17a4c00100801db700d1c4803e08012970109b880840800b47031120803a970f8c001a8b8c6801240812acd002df082a6080f38f0005c4801a019a3000420303a40324084af2f0003c48204082aeed0004c4805e0800a6f03ae608014080085d003fc8802408034af0715708058089b09f0000c080320ae71c00a00801273204204801408d99fd00007c8010095e34700000c800e08452e90000b8800402d270001e080d17100069c8044,
  0x80047fa0df7c801870956c0006080020900847880080874c2d0000888024080bc1d00020080780800ad911bdb080ba0809faf00339480f0b3a0ac014e0804c7f0013e0800c08004931e4b78800202354c003a7ca01000302ad2900072080010700f1d4801e1cf1d001c8029880015e4683dc00f43c8f1c004e08025f908304080e029c780006c08004c10901a8800c08000530d073080308306f000c68e957c0156080040f00c3988088080924100742880380802c2f0120f8803a28542c000c01c3d4005a08025cf002208803c26d3c000080fc55000b408009a9a65238806608005cf200aec819e08001fd02974083a82caa3000222d14c40018080098999d88480440801f9704081c804006fb3400420800c070356108012816c0c001863ce4c0044c84b8c005e04843800802e1528003c34a860001e37bc040052,
  0x8003550335e880b45a3ff000300800107010e9080320802be700139480e40800347013b64809608002c5080035b027b79008a886784001e01e2c800fc0c7790004802d94004068f40cc002608008cb009bc8802acc79cc004e093b98007c080610900048080069c750c006e02d1b800be0881c410000b4806c80955c00c80814b7b0025548010080438d00ba9c809e09cbb5300000880463bfa0c001a080120d0037588010567bb80042081f7db00030c80d20800067080039704eb1100300801a230488708014080018d00beb880421d01440006048c880046080b639000384810431b58c02567fc548009c3458400026081b037000524802803ba540030080664700030c8032634a20001208063eb001fac80fc08e5fdb000014830408139f10001d480564625b001f0080cf6d006690804a08002e7005f9c8018221e0c000c0800e3b006b9c807e08016db0c5b488022,
  0x82ae6b0000c0803c080076d087e58800ea8f59c0034082552f0003e48024080013d0aff8c8044080067900b5dc80363b6548002408021e9008740800402eb7800e6118a44000c0e59f400fa376260001e083a90100020480ec0813f3f000f648078081d3cf0001cc845a08005cf055c988270080159705893880d40801999123c20800a083ab7d000474803c08007eb002904802a12e34000140808dc50003c8802808067810002b8801a0542fc00420801da70fe810807e0448f4003c82049c0034080827b01209c803e083594b00071880220801afb000b1c80140803d1b020b64800c036fec00340880959000084801e4cadf00056023c5c014409487ab00002c8124a718ac046e080149900670880380800f6b002338803a08011ef000ffc800808001e7021dcc8076022a28003c181ce000a4bf45f8000a0931b3f00000c80025b3b80003a091217700002480240821f1900057c8006,
  0x80013d2c4ef4823c0812ea70000bc80220801a4d005b50800608002bdcc542480146464fc003cd631ec0042190a000046b41a04000c01e7ec003808000710e5924803c090d87300004c8010024e3400b0cd44ac003008357ef00005c80041e048c0030681a14000e09115003a60d8924028a02eeb0038a083e35300032c80068475b000220c3624001e155fd0002607211c000a0800ab50493b0803208001a300ac7c804c0800cb335c2d480189ce07c00240801a8700299480c0021f84000cd8b7e40044080026b074b6c806609e45fd000010804e9a3abc002208dc369000030803c08018850009788056080e6ef00053c801e08003714021308004b9f2c800440801a6b05018080be080092b004134803036c5f4008c0941240264089e91b00002c85e60800f4f03895880081e4cb800760901d40018319f440006,
  0x802f050a39548030080fe4100081480126c94b800b208003a100a04480b6080f04f000a28805808041b7028d888018082646d0002e8800c08004630408f0804a0806a7b00ab94805e094f8000aa7ba394012408005b30250ec80ae081292f00079882d608000e30388d480600b56bc002a081edeb0000d880200848f800060800c0700139c803c0f4bdc005e2163d8002c080c6b90005b080600800115080024b0250f1001e0800e1d001a2480104379ac0078080048122aed480088b72c4003608d5780222055c7c0018259eac003008182530017fc81f208007cd0038f080ae08016d90465a4800a080277f0063c0802a0887d37000054801804a9c400660800449015bd08002907934001001f9ec00aa565328001608006a316694480f208004bd044df8831e043db400b4092c0c00401d499c009e6dd348000a080c1330002648084898a940096081ccb10000c0826a,
  0x8c23800e0080027700a768801e619bdc00240800841018bd480187ef5b4001e066308001c3239d0011cb2a198003c0948a0023a4c3a54018a13e3780018388ed8005a0262440008080213501a37480f0080060706d754800a058a7000900888f0009008000c101a73080b40804e530002e88024a6bd80001a35beac00540a7b2400b20802afb0159c0808c081ffcf000c8880e80801d21020088800e080387d003f8c80360333d0003c082f03b00008880700800115163ea881f405a830003a0dca4c01020801f5103ed7882dc0806e77000de08170748d8000121368a40054080d38700092c807e217178001e5beaf400364fb470000a06438c001e08001fd008c4080c60d5804000e5f1bc8004c4dd780001e0857af100003c804e09c2b800d85839080014096650005a,
  0x80069d005f18803c22729000180807ba9007a00802808578290001b08008077ce0000a08181c00c008597af0001ec82dc41d81c00a402ed0c002208008e9015678801a0264d4005a739a20000a161a6c002a08000c108000c725096900cc09fae0002c3af56803f408104ad0001e0807a080657100115480120590d8003403a560001e0e6094003c1eb2bc001e0818b1500213080201c6250009404a0e80032a62b14006a158e5000b00434b0005808006fd3cdc80801e6fd83c00260bf6a80028cff648000e0809e330028cc80b4080032b02b87480be448908001415a580005820f6d000200803f3b0515f0800a080a931005afc809008036e30009b48084080166f060dec803e080b0cf000d88800608a94950000448040080015d01041c80b6096d863000020807e086c9dd0001f4813608020b100340882d0093be80030,
  0x80429700036c803008018fd00ff3c806c0813b2b003e04802008030d7001a5480f4087485d000174831208045e3013dd080c8095ba000360b97ac00306038cc001c08044c9000744800e087750700004080365eaf8400e835c24400020800089036080817808000950ae690838406a5d8001e0805bf1000aec80020801e89000848801208dc8ef0000348022096de000260802b8d00116c8012059590002a05945c00180865ac001e083a9ed0000708018080d567002980804837e650000408024850117188018089f33700004880201b5378007c10098000ba0807dbd000a8c8252307e18000608003a98a366c810808207e90008dc8074080010108002830123f5001e02c3f800403f1ae80128110a5801cc080002f08001bb20b5c1019a154334000c08011a10152e4802408353e70000ac80160c12000014081ab2d0002a880220804f810086ac802c65503c001808014e70039a48132,
  0x21f4800121bd4ac000c080aac5000bf4808a031938001ac57ba4000408011fb006c3c80022f7308004e08cddf500001c80ca082c67100016880a807dad8020408060bb000750813a080499702f804800408173ed00063c80443efc2400de03b2f000ca08008bf00bb2c822e065640002608043a501499c816808006d308006f1002b85004e08033eb01e878800470ed80004408001bb0386a8800a287b5c000208024af00a7208042d4f05c0004080085f873984817a08000b308000f1069d21000c0800fa70119e8801405392000482e0e70002e080fdeb005f6480320800557314a70803a02e3bc005a0800b9b0524e8808608042610203e48094080006d08001330a358501160801e71000a88814e08009c73a0a9480ce08008e90024708060923950013004b63000960803191001a4c802028b28400a00809cfd000c6c8030080461300132c80560846aad0000388060066008010249e25c0040,
  0x36ae54004a08013df1c8da88070a49808020c08e5b95000010819e06a87c000a07890000f05b01a0000611bb6c001e09577800200800b1b055e888012080b13100198480f60522e800100800133024c48811c08b61001b6080c29f0001e4806c080061f9464d480160803611000540800c0a3f680056080080f00a1548022091d6850000488006080483d0003fc8032027128007634f3740110080028708003550159dd008408026d500095c80102db2bc00060822e170006a880188dfbb8004a1ea1440046542628005a01a154002a0802db300867081d4026f88012208001eb3ac8ec8190080164f00cf54800801b83c0004080dd570029c4800e24c0d000840800e170af258831008012af005328816808053f5009eb8804405e1b000880807e410007e08098080079d094bb0804e0808335000bbc804208001615721b08010080026500a230806845cb20004c,
  0x800935b33d48800208001f305367480280e06dc00020802fed00acf0802a0819fab000c64802e01de20005c084f57f0001d881f0551118017c3e9c30003608083b900e7ac82380800eb901854c836e4854f80036053044004c0800f5300615c801a08030fd01dfe08036685a14002a05852000186c4f1000ae080077300c8e48052080004304be10801e01db8c000c080004fb12f04806608d750000816c3400016080043f37086c80a8028c7400ce047d2800040814999000f608020080d12d0018a0812a080b68300453c80f8080103f1142d4838e0800f0b002d0080bc08016ed0333f88036080521b0023fc805a08001191501d881e608006c531eb14800a0800853012ee8814605ed8c003a21dde8001a08040bd00449c802a0802ee70037008004092538003c080063d009a80802608042290060bc800a261ea0006008000c7080016f17e1a100480800a85225e70802c080035952e238814e,
  0x8000e30800107082e750082080c1730002d080020ae11c00c428d3ac00cc1875fc01ce08003e524e3d080142d2c180024081b9eb0000a082085370f00306080013700e5a48008080673f0038248066050788001e55798c004218e9a80046080006b081b6480c8025d14001c08001f300825c800208008a5008890801c01dbf8001408067cd01aed0805214b3ec0008742aa400420800e71063fb8809cc727c00016083ea4d00009c8008074054005265466000ba0800b51072e948020d38c04033604594000282ad650001408007f700a1c8800a514dc400b60830eab000568805a86e3ac00a0ae299400a4080052700edac8096089420016e080c57700928480ee03cd6800a294308c00b00801d39002e7c80a00802fab084774811c6ea3bc003a080055d003198800c02f100003c0800a5719b828808a0814b490001ec8006,
  0x8002950f2ea480c0083b77f00015c814602946803e405180003a808006a1283cf0800408001257e94c880420809dc30001a4800c066d5c0030080586f001a04802a01a8c8005608002570163f480166e8980000e08133d300032c8006095fd8000a080337302d7bc8090499ac400360801d35063438800e2dae8c001e081b8a700112080121178bc001c08053ef0005c4803207c9600016085c6510000b4809e080004711c2588036030e24004c2bc49400a407387c00b427f23c022c08058df00084c86920800e7500417880660825feb0000ac80780c578c005a01ae88001cb758e0000c080015b026838802a0888dff000054801408008f9001c04801c08000e9080051701d8ed001a0801d8912b2a0808e024054000c3faadc0098080b0c000a025bd8005a080314b009fe48014080055702d1e48006081304b000a00801e01de0c003497329c0044,
  0x800a9f08224c802e01e540000e03a41400b2080007108003050210c10012080503f00053480c208000e903cbd8813e08002dd0800593008945009007933c004008016c3001d1c8006080632f00f090801a08001af00bcfc804601d970000c080138b1ecb88801e082296f0001d4800292582800300801db3001718804c0806899000360802a093912d00003c80e0080048105fd4c81320da228005e111aec007e0805723025170803c0237a800c82d32780016832914000608003590e6df081aa0801bc5049ddc80262a883006906fb5700028063720003e08010730c36bc801e087d7800720885f3f00001c805a5c4d300016080004706d344800c0800199016b548044352fb4003ab47e30000e0c0340f000004802490a24c002e081f819000090802c4070780010081357d0022c8801a0ca634004e08004bd009de880f669016c00540800cc7034c7c802201adf0004e,
  0x8065ff001290804208051f7004fec800e5c1010014a04252400900941d4014408006f104594c8028080125302e53c809e06993800184f3f18005e0913bc002406d71c00600927fc006c08002a51270d4801a080064107c5688064080015d00cc008072080229f001a94811a0806113000258832008001f70156f8819e0808fe100022c803a080001f0b6e3880561d695c002e035cd001f47c42580004021600000c1226b8000299d40c000a080006b0562b0803201dc9c00120a467800360800a1f001c4c801e0b9fe000a8083a213000310800a080c01100051c803c053094010e1cf4b80042080015b0e931c800c083329b0000b4808c0d873400ac5e70c4000c0fc6e4001a0800083029590800c08028130dc228800a1c383c00f22ec9c00256080e54b0034a4835cad27ec019808000d3063a248004080368b0039848044,
  0x80819d000580803a080008909b58c80481c9d9400080801acf07f4a480120809c801564f8a94001608002e3229cb08006084cf3f000144805a0800fb3008e508086057eb4006c080425500157c843825358c01920801ab10225b8803a3b3f1c002a0800445004ef0813208069f700063c80e008002a5169c3c802e080271902ef5080241ad5e8000e84d93400060800bcf048c80801c08000532eb8b8800c080006708000df14697100b0080317f0129d0801208004432d863c808205ca18004808000d342bb98802a21d3d4006608003c7045ac8802c080017509152080722b95740052088d175000048810a080ecd70062d483fcd7cbfc039c08082b1000b74808201bcf000500800da307223080040800ce3006af8800c08001bb00b3108020080032900f8508052038604004208018df182dd8802a0802f8303b7fc80e60804bcb00e3d8803a0b6a6c002a08004a383a240800633eb4400324f22f00010,
  0x1103e8019a04b2240042d24540019e6ec08c01ce08008ef0056a8823a25e76c0010b39b74001e36e868003008069bb004ea880540800af30025b080300800223212eb080960800551024144800c0800e170120cc802608004fd0afbe080a05a906000440800c890031e8805a0800ec300261480165e34b8001208433bd000054801e2318e8000c0e26800020470fc00096080835100235482ec0801e13099a5c80362b85100018025e6000200803a4b0019a0803608006170bbb7c803608262c1000d58800c150d1001ec09090df00003883de73024c01f2080018500c1e8801c080ac45000240800c1f6c38002a0846cc001e819858009201c51c003408000df08002e70466a50032072e98004608084230056f4800c080002b25e78c809e38c3680012423994006a0800fd3045cf0813e06d764005040f9b4003c52028c001e,
  0x8006f100200c80100800ce300cd2c803c0800047080015b055375002608020ff00e1b8800a4939bc0014081fa47000374805a0536a800660a465c009c080035f004754845a03b5e000502b6fc0006a083bfff0001a480480810d930005048002274ee8003608af20b00005c805208000b50ab3d880d4d12f600012080079d02c4d48046022470002a081395d000dbc809608211000620800b4700b5f48382a2fa98006811b3a8003c0800257047ce0801008028d90096c0802a03e634002612e860002a200fe4001eaeaf10032e08006c5002ab4806008090af000ec4806c02793c0020085185700008c801c01a994003e05241800040ed2a0002414d8b8000801d2e800d20cd28c010e01e62800241960c000040800aa912a3988018137718001208016bd03c30c805a080283d007170808408108c700031881160800fb302b5ac8142,
  0x800a1f6086fc81d891b2dc0014080817f0126d4801e0804d5100049080180d0780000408003350ddc88806e08008ef029744802a0fff9801660212c400060800de507bab0801e08030a90102248036085d1cd0002288042080006d2d2e8c801a21cc50005e05826c00b6080df69002788808208008db7947e48026084fe8003c0801b2f002de080544739d801560a600c025c01beac002a080013d0297c0819202fa3c00480801ac90039b4801a080060d01263880220802ccf0021b4804408a65eb00004c801c027984049e080015b0af278806c086c40002602749c003c086996b00019480240810f3f0012ec800a080022d01d8e080140803275002b5880040c0f900006b3925c0014080811d00dec4805408114b900034480420800709148c108036080924700736c806a13eb70004a6fc9140048088399f0000648346080122325d1608144080118300c8e88014081890d0004708042,
  0x806d610013b0811c081d773000c68820e0816255002544809e080043f216ee08024083350b0000f880902fead8003c0802225041ec080160802db3025314802a098340002408018370d096880363a17b4000608138c7001b008020059240001c0801181000f188084081c91f000780800c09c94800022a75ac000a0800233007b30801805d1e0003608006fb0379d4805a020400022208646c026601975001c0100001771a390808a080d0a3000114803e0227e0010802509000040ca638001a0a471400cc08036d100584c800c3578840072080247900a700803a080016708001af01baa50002079238006408001390800259074341003008001190125a0802008001eb014ba08058b14a10008005a5500084080a5df0018088024081e8bd0002208022080549d02105480480800b2332118c800608002810279c080c83982d000400805f09004e3080861205a4024a88bbd003e6,
  0x1bd4c001858edac004e080103933eb408046083c6710001a480260a28eff000008807004a80800c00800511010128801a0802ee7002ce480244ab24c004c080206501901480140d7dac003c03e1ac007008004cf36d58480026a67500054a5da68000c0801183036470801e0a4bb400dc08007eb39acec800809652400660802429085a2082be0803455008c2480469c8c28024e080037771e69c802a01e178002e061a94002c084d9c004e08008e9070498801c12eb2000300800d0f0b730080604fbe4000e00810c4f000680805e12e8d4001e0d687800b40800713005160801208712c015e080d013000dc08360759e80000a0f02c40032080d2b3003808807223ba9c002a0838100016097c7400300dbeac004430016c000a081669f0005e880180800c11001c0880085a3098001e45a8bc00be,
  0x268c8000c0199b0003c0800eb727184880c002cc8801860800edb0066b48098080010731244c809007404400160807af5006db0803e08090170057dc807e08298ff000458801601e384005c07bcbc003408000c101ad8480060800107090d80805c08006230038a880281ee5680014083785b000170811408007d30896a8813808052730259b880465f4c540080024c14040c080085d03e3ac803202e3d00184080152b00f198803c0801c1315a6b0807e080051701452c80ba08001190800137010ec101161f06ac00c043841c00581d1504004433f5a4003c0fba2c002a080060d090a908076080fc4100369c8012080006db15a0080060d87bc004a0800821003e60809a081c0e1001b0c802008002570d3ef4801208068c5003b78806036401800e25f673c04920801a21000f6081800804255000660816e0765cc00860800851174d18805208289db000654803608021730237d8800e,
  0x8be5e500006481da06044800d6053a6c0212080003d09c208805408005db002e0080ee0800751003da480209e2904003a080161b01fb3080300fe85000020821c6d0000dc8016081a94d0004208044087c26100002880480266a800a618d4dc000c0803ee10014dc80aa0ed850001608024cb0024b4815c11d0b401b2080017b080028705757901d4080b9630001608066b0e4fc00040807bb30027fc80180d09140038022cac007c080069d0081fc838c0801421001f548198080045511255c804808003d1093404800408013430014f480780aa472300000c805003c92c002808002ab08003a900696d00080d9f640052110dc000789bc550000e08043cf0041448040080c4eb00015c8024081f69100039c805a6dc0c8004a0802e930015dc80340801633074d6c80122166a8009c0800ec331eae0802c08007551c57b880e4080b105000140829208004bd00eba4816a02dc58017e08003b9b0397c8132,
  0x806a93000248803608002dd8f5acc848a080040f553f6880f6080033500b874800c09f0e4000208005e7019c4080940815bab000108812e08005936ac3e482580807c73000554800a067ba8008c08025f90010a080281074900008359500004208004b1003e0c804608001f700aa70809003c150002608065f3003f5c80040a3d30100000c801209a2031000018802008000c1018b4880040801085005670801e080b269000c3c805042dc9c00a608001bb0695e8c03c195750003681cef4019a08135d700071081a8080087107728081ec0800b7b00cbb8800e080f4af00462480820c2c2800660805f9900099c8050080179b0073b480120e03d8002a04d40400340800329026f64810e023ca0004e0803fbf001f2c81bc08017ff11181c802c109cb400060818587000098814e08022e1001a64808c08004253474948004083efa100008480200823029000e6c805858acac00260f1e50012a4cac1c0098,
  0x8017bf073910801c08021410018a8802a0806a750007bc808a840750001a6fc524001e08003d1207140800a01fd94001401e3f4005a0a420a5000010803a08001b14ab41c802a02d678017608123df00228482280802795001874806c09d3ac001e0911c97000038807c08192830006c0802a08009493d632c8036036180000612606c00cc08012df00494480680a5fd4001e08024d9000a708034080336b002bf88030080dc9f002448802a080691700d29c805403fa44006608003370477c080a4a74b980078038348010001ab0800a41c2bc000ae080018d280d14854c6ea2ec00d008027af006e0480020800ddb0253d8801e13b4dc00460818e710020a08006084594001e2242c800120800821001dac800e080a057000638801c080ff2f001fe0808a0a410c004a61ecc800065e634c001e0800335554a5080462ab184000c080154929f9648062,
  0x6a658c001802143c002e10000173c841880262ab4a40010ac17fc0002080042500408880d00370f8000202cf24008458815400a60803f0b00aa10801404e088002209b630d00000c809e0859fc300002880ac08d30eb00003082362f3da4009608081530046588298027e58000808000970913e8805203d9d4009e080004708000c73c0a79007c081859500288083ba0a8a2c000e080ba530005b0802a022c9c005808013930055ec8024080014b080024b01964500327dccc0001604fac4001e08225550008e8803208019810146cc801208002bd01a9b0802201a73c0062080078b003ef8800c08000bf96ab1080340222a8005a6ae6fc010a124d00017208066cd013f7480080670e400242ab6540030080158301e78480b2080170f1d6a0080540aea98015008004c1003f4883f23ca03c00a2081b4af000a908070080003b0f0b10809e1ec2cc0012,
  0x1bc2c00c60810fb50005e0803a024a2c0048025f2c021e2a46a00028371c1000ae09dccf500000c80241cb3b4001883616c000e0996e0003011a5800052041a54000208029470030088082a37cc400140a207c00040a1db400f09da1540006a1b5d800381dca6800b2080017bb0595c81460a0ebe300000880a008014bd0e6ce8801a086e8401a2082e92b00012082d208005576d405c80122dcf88001e5c7e14002a080e279000fc8802808069b3004e48801e103ac4000e846320001e080050b00705480b23fe40000420629640032080f11b000658802e06a584006c101c3401ec29e89c00620858cf10000b880ba27005c01d84c449c018808020c500103480ac08013c30b514c81b2082ad8000424ae30006c08180cb0008e881da0800a3d0f60fc804208b740000e,
  0x126d6800265e886c000c100004f44dd3480060800c6d007e68808406d1e0000a08085a5008e748008080ecf50003d4800c0800d8113024c801e08003138d2788806609615a300002c803a097fb9f000018807a087035b0001ac80720ab070008408006bb1b2b78803c08006cdc8b63080a8080003d11f00080a605a8dc001a08305ef00028080942d7b18002c08209ff000100804e03beac000c01f21c00a6080fe0900450080d408735dd00002880a01135c800da30746c02c81847dc01bc08005f32206a4806e080ba5f00158080240203c8003a592f44000e080127d2c78688010083b98000253ecc400e8224ab4002005611400a6081894100034883e60801a931ec6a4801e131ce0000608844670000448024059eac007008000df095874805ac68d7800980804cfd00060880103b1bb8004e0a7167300000c805c0abe3c00340802d43017c048020,
  0x8012df00a110802a08001152f9514802c046f0c01420c7920004481ad9800b8080112d002268801208009770069b48066080ecad0001f88038409c58002a080aabf000a64801804b31c001808017e100ea7c800c19e68c000c80795c001e0801b9102aa18805253bc8c015e0738f8002408000130df700830a094013500000c817403413400c60852a930001f880ea3e865c00e608021350013b8800a0806b8900042c80022161400042081bbb700058c8012080f1ed000188812608002b30051ec80100804261004adc80024139080034213e40004403a048016613d73c003833a3cc00544ad87400b427406c0048080260b006824800a08001eb3b9c28806e0262dc0004aa28540008499e1c0046080032b00cc78827610ef0c05760812cdf0011d0800207fa9c002e04e3f00042106adc003c3ab96c001e,
  0x119fc40030086aa030000b4822803ed24028a043f40010001b24000384c6430002e08008f90cf59480845c301c0026082ed270000a0802208002a10067a48018b7f03c003c810b040002080062f002f30803008001f7073f1080ae08003fd787a7480340800a1f24d554800e08052930004d0807202caa4000a08b7d2100001880200bfb2800720d463c0036080c37f001a38804e50416401c00455f402304163cc006a24f8e800060801db3194a9c803e08007f700db50806008018c10c45b0800608095b70008e480be64a8f800680852b490000588004038a300032080113904f15480a20800b29001988801e08015b5000b0c800a1129f800083042b8006c08005e700857080180802531007a60802e09f72c006e080253d000f2880280307c801026d6ee400fc0d1a9c0270080187d056304805608001d305677080b808000c50128a08288,
  0x51f40002802fa30000819c220000462f71800b608092f3000a4c801206bca8004c084958b0001b0802c0802ccb000ea8809c0800f59005c60801e2076c400880800d4f0029ac8030250be401b09c4efc00c604f8180008080008b0f2e18801e0808d0b009484803a0f2898006e0803599000b8480240800d8502ded480240808891000794808407307c01ce443398025c02ef800074081b8930007e8806a080f80b00012c800e08022a3133ec8801e146ef4002408112cf00376481b00800a490027dc803003dc84002a064f90003a082800d00021c801e08000110ed12080960800fef00648c80540bf1fc00120b46d8001204f8e4000c080163d02139c80200e187400ea081c67f000238802808491cf0000a8803c2ac45000600311d00008082bad100008080a8546b90001208117050046c4806607544001ea03906c0174,
  0x2ac6000e68cc59400d005c9ac01ce08000670226c880140f0730000408013ed25e3a88008080064163ef08803401cb900018cfdd400024080169f0100988042080115f0d4d3c800244f9b0003c0806c5f007988800c1283e00036085702300027480ca01cf200050080bdef0094c08108080077906235082700373f004440800d870053988004080134f05c6408024598b48000807af980016080181d022e8480300801cf307154480740812cf1000874801e55866800be15108c00060888d4b0000f0802c03ff38003c1c9820000640bdac00700800b7b02f004806008044530086dc8054d35ad401a608000a708000e521c04100ee080201b097dac800860859c003004ebd4000a0811e910015608038080b8270003508010080a2130013b080bc0817a530008c880a00fdff801ec080001f09bdc083ec0802ab900117880460818a7b000abc809001dc1c003e,
  0x803d2d004e2c803c0807bd300028480040800f67002064801e0800cf7026f88800608241cf000d44803c08003713b3b14802408006d909c6e4802a080161b00283880b0084c66d000058805a080563300c98c808808190250000e48062036f70003007463001ce11d50c001c0801b650922d4805408008270343d4807e08003295c86688002ab68ec001208069bb0009108022023c0400a402b49c055c7574ac00b40801835005604803605cb68000808000c505d0c880420800679136ff4800a08008cb1175d0809646c77c001a08009a30ce23080881f0fe000360a575c031a08007db3e794080660460640034be60bc0002096a480018080280300162880220806a9301fb54805c081495f00176c80100800f47302fdc8012080715f001278802c080944b00184080fa297834034e080022d00bb50810e251c340048080909d00837c80080804aef00589480540803001001a1480d80802329017f74817e,
  0x800be9001710804a080076100391480122946b800520801945068f648002080094d4cdf3080060800db700e81c80660801cc90026d88012c1942c0072114290001e0804a1d00057480360da3d8002a0803497002fbc800c204df4003c08007eb03afc4815014b73c04f87376fc0028064cbc0012080213500198080a20aebdc000e0942d57000020800408007d302b008802c0bd040000c27d5880064086520008008005030459a0804c0802345011cb8806008009ad03361880920837fa3000154800c08011271fc2d4805a08ab0800b20854469000294803c752664000c08024a10101ac809c08f4b4000e04da50001602a2f400e008006d390636480a60818b290005588030080263b002ec880600803af3015fd8805c0801a9320fe4081d80800eef3cc0f0825e08005cf00b46c82d220017000404aead0000608370f30000b4800e080051102bf588010c36798004a,
  0x80463901818c80020800aa9af6c3080160c6ce4001e03742800e6080887b0001fc819608877000080800a2165a2e08036080aac5000df4824408007095261dc81409738f400ac7ab91403aa248cc0001c08009230f610880440806485000e80804008008bf09f0008002080669b0008e4801e080c2530001c080900e51e000a60800ae500894c80180800b230fbe2c800e02cc080046d25e44000c08059d10228fc8062063220003a3b86d4000e4121300004056a48002c45a8b000d00915f0002608020470ea60480060806ae700f838805e029724005608003f102e87081a2080041936b40c849e5b20f001d4080009d018888815610fb9c00060800a7f01fef0800e351a84007808007c969e3a4802208eaa000240807973001098800e0800c9d0012bc803408001e72c4da4806208004c7019f30802a0800493024acc800a0800a85839c58802c08069e50176308040,
  0x87e44500003c80f201d440000601e11c0010095f17500000c80540800265043d7c802a7ded58000c08000254824008002080512300034c806c17b324003008007e100c92c82640227d4001c080066500666c802a080352d009810801a0311a4001808000970800293026405001608001bb012420801808008ad005a9080de080088300f03c801e08001390be1b88018080229d003198800e37d42c002e24a47000d208020650b84dc83f2d6119800788dd7a801e40803bcb034590803808008a5005fe0803608005ab05a99480341d58e400780801e2b003174803606de9000300801c270233d080b00fa210003408000ad0800175111c79003c05bd10005407ef78002408001a50556e08044081578700125880640877b0002c08014710db1e8805814ce6800020676940006c5f42800166cc56400500c880c006c08762830000ac800c0806b75003c14814a0802027017458800a,
  0x42b9400320801ca50081b080a001bb7001100800dab02ddd08210080015b080016111b2510052094f95d00000c8206080068500280080467c329c001e08000c50dd47880200302d8004609645cf00000c80080800fd300b6e4801c0e4fcc005c0825741000cbc80040800c5b04e30c804e08133910003a880a8980c88036e080090507189c8004084a3db0001148008c5227c00040364a40050080025901847c80122d1c880070080368f0018a88056315574007c0859ccb00009c804408d4e6100001c82da13825800441aa6d0006617305c00340801cc9103914803891607c000a0291a8005c5800002896350c03408028d900d3f8803c080a985004b60801e4ea86c0036c1e7980038080014b08001a312821900640857dd90000c0800e0807a1100022c805e080001f1fa5088542080188f01bc1c800a080442902e2f0800c9c98e8004a3f5b64002e0800a67002b98805c23bc900076,
  0x83843100009080240801639006078801a0cd6040012049fd0002ebe56fc0008211ab401860800d1f00207880523bc67c04466083c800f408000e30882008024080007109e148801a0817849000184800443a9640042a6a5c8000608022390033cc802046018c007608006c5250bc0803c039558004422bbc00048080134f2561b08064263298002a0804ccd022be4800c03d0740012082d2ed00010880620804e2b0005b480580800b51008604806849720c006c080215f0034e481740a0e2c02b8082966f0003c480f60800ac1a4624883a2039f8c001cbeb18c001e083dc0004808005110499b08012802a04002408334df000114801e887d48003808001bb08008ad0080090018051ae800f006878800400803c0d02ec3880660f15e400420206e800141d4070000a3ee02c0080082ada3000544802808003972a0444800c,
  0x8000df080013d0236d90028080089f0147788092080038b09581c808208010b117dcc0801e0c8514006208018b922c6c080280800259022ef080320217e4001e05e81000dc080281300e388805c0375a0005a08c42dd000014803c080c15b00152c80acdb0d74010e08001b1265440818e04dbfc00760808be10003788182080048b02456c8022080021d01b63080aa08036110667dc801804b70c004eae7db0009a1348d4007808405a7000234805a04366801a408004e10337b08024028938003c029a9000440802273012da8800602e28c00ba080157d0015b88084094e0610000208010080051b0129c08068040610004e08171bb002a94803a080183506576080c0081640300096083060217bc0050030d9400a808015651080bc801008874c30000848014085f4310001b48010080296f003dd48036087a011000030800e0edb740070521eec00b0337cb402e208100a300031080a0,
  0x8014cb001b24802408015430946bc8006080269f002da8804e07424400240802527014c7c803c08008f517b92c800c086d22b0001a4802a0632d0008c080042d0833c880420802eb107b9ac82520801279049c1084d40800d13039a1880341d010000183340b000241720c8000e08090af000b14801c08097330017dc8006071898001e080298f00063c8036080060700c48080600800fb50033c0802a08014b12ca4d48050b6c3bc001c203a6c002a0800b7b00474080180a2e10003c219d980008307dd8001c0800c3100a41080c80803ca7017d4080be08157c70007bc803c08001f322e0848044a3f924002a08003f5112ab0801e1ba4cc00160801d5d000fa8801e8347d400d408001af07fb74801c080011b1cf7f4802a032298007e0277a4006e08000170bdec0c0703e24a000c60800265067aac814c0800eef03a6cc819008003d70a487480b608048cd004730831c08080770025f880e0,
  0x8023530130b8800a09b3f6d00000c805008502e50000448004080cb9f0007148020340fe400300808fd50013f4800c08004a9197594802a0523400030080fa7b0012208180081626b0002e0833a1af7840002080003b1f1998800a08003d165385c801208a1b0002608321c5000134800a0bbb30002408013d90aab3880240eb8c000aa08072a3001cfc813e0808e730087d083e2080c5a700015c801408864c004601dce8000caad1e0002609bf84001014220c0024080254f02c4e480060800a7509cea080080884300022080653f0005ac817a0801a4d00a6688014080006b080010d02cbf100480930a890000208028083f10000c1048080060a54e48002c0800097080019927c3a1001c32464800080802267003098832401a51001ae02589c009e08004cd085c88809c026cc00022a95fb4001208001990b29f880800800a1f004108813253c3bc012c5647cc0058,
  0xd08440001c08074e7008e688002082acdf00010c800a080a079002430800608002cf0472d4800808180c0048080b1650031c4805802898c007808010c1020de4816e08000c513108884fe08009850021e480141d45e400060806367010e68801e55b49400360829209000130801008f6700018080d5ef0022208030030840002016fa00004208033250039048006c9ba70001e08002dd0d8094808a0800455080078d0058a1006002c620002e080ca250016a4802608025f90011c8804c564ae000b6a3b7540018082f26d000194806a080c181004470822e09d2c6700000c825808020c300366c80020801bc5026660801e13decc000415a7940114080062300639c803e0480c80024080e87900269082703c8c3000dc0441a8010208006bb124044808a30fe4000a409fc1e1000008802a0806ac100056c801808038e3016754802a08185ef0000a080a00d8720000c0800161013ed88020,
  0x76cd0004202011c003a08042430004f8800c080001f080005312144100c6284c1c034a080228500086080fa08000e908000ef4f7a6d01b206f36800240ace80009a08005ad0057248036218ca000620801bf700e0ec80040801bef11255480260368d800ac054930006208092d50040dc809603f2800010080069d002820806e3b731c004608014750556c8807809004801820816a81000484802408001f3054fec802a288938000635ab14001008015cd06087c8006081f2770000f0805431dad800260800e57002374801659205000300560700024072a9800c0145668005c080112d4bee90802a0805e75008f9c801c415044042ed7880801d86aa62800f808009f7a4361880a20800e9503f38c801c084894001a12efd8000c1b81e00004128088003c0806caf001aa0800e0890edd00007c82aa067890014a264abc000e,
  0x800c910189fc80200809e8f004f6c801cd5b13c000e092ab0003c080025f00bb8880060802513000ba480120801e6d00bf9881500808e2500680881785e1208000c080666101d160802404d68801b805a36802340800ddb0045408094a296a80002c78194000a08003d7045a80808c09ff58001008000835fd888803c02bd10000e0808acb01204c826e09d77a900001880a80806f0d000c188002db43640010d6d9f4000e17ba0800100800649a2721880660800653d5c48c8006082cc57000390803e08004b10114f48078080b40b00067c81ce40623804200803c5b000c88802220498400240801e2f012d5c801808002cf08005c900a11d003e0805a1300737080b40805d790019d88010080006d17f868805008010c1002828800a05355c004e08002f900fcd8803c080189b01398081c20b4edc00360dae50001e094b12d000024811a02d72000421cbbdc000e0648800018,
  0x8031f7002b748002029b30005808000c50800115024001003608006472b383c800c034ee4001402db24003c08009f5001724800612acf0000a080003b0a887c804e080002b5d546080240af03800c657618c002408037ab00e4e480aa053ef0003c30edb800180806983001648800cbca410036a08998b10000e4830201f7d80190115e780048031e48003201cda40058080783d002a3c80660c6b8802240801a4d0076408048027d30003421fe8800025cb4d4006c0c03ac001608ad7290000c08030080003508001b70a12e10020082f1d1000220801e01a3bc001007704c00200801a7d02561c80480800c610136fc809404803c02220802add002ef884c80800fad008088800808089950078c880303801b8008e0800f59055d34803008abdc000c081313b0002948014080018d0860ec80160800b03002a60807808006fb040e90803802f140017e,
  0x2731f80068080060704bd78805a0295e40016028488007808000491a2db8802606b7d40010486894001e08008050cf1b0806c06f1380032084ea7b00005c807e0800a5767a798804608a5f4017608226430003a080a808090c500113082d06e36b0057608001c9daa7348004abefac0020bac56c001008002c50066e480309cb7e40014c28a740034080044f0ddcac80020805413013dc8800c0347900030232a90004208005bf01ad94800a2db538000c08003f568088080120802ce3000e1c806604191000a408007570094188088039af8003e367ed4001c0800059054e348072080165504ed208132ba4dac0032080085d00a5c8876c3d0e00001265e554003c08002510073d4808c1cc64c004623a9c00014082ab35000ad88046d8bacc0068045fdc000c01eca4002489ffbc007801ec1c001c,
  0x2890e8006a2a5304003608004a323d9788084080493d0027908072853f140014081d02f0001e4805408035c3000d4c803a08003cb0c3708810e08002a10623f481a6020b60056a0730840022135e2800320801d9500608c80ca080618700075080060c72cc000e080003b8df8688060080074f07f32880b4080006708002c50cda01005e080030535d0248008081c8710001e4803474e5fc00183a7b8c002a038fb8004a0806191027a7c805a3c3100001208000e505bbac800a08051f5019f38801229e44c00860800da35c13f88300712268002e3f73bc00920800c950092a880042c6df005de0847f5f00026c80280801bd701fdc4800808007bb17f6e48010081ef0d00194480187bf3b4000e0803127002318803a0597cc004404499c001e117d10007c15fe58002604bf8c00160e0460001a0802b7b00a714805a08005810061d88006081970f0000ac800a,
  0x801c4b14b3808012094524002608000c508485080a0052ad00408080008b080033d04dc410038200b90002808001e7b7d2008048787530004a2d47fc00544e557c013c080832100105c8074085bfd900006480820801ff3007170802a3dd55c005c0801fd3001ef4807c08007db082914809c0800a7593e754811408019ed000fb480fe0810bb30024d0801c080c0b5003f18804828fe18001a082d0f7000064803c080808d00599c804eb090e000180800407016bb08012191f2c0018041abc00120801b050447388010449088006808048070026c8813e08905b700008c86ae08207e900073080341e4518000208011050015c48012080275f040d6080348037a80072bfda5c0018c8a5f40008020a94000a0800025895440800e08009a9c5827480460803b89000918804201a70c00540682d40036080008306e880800e08945c100004c800a53d5d0006208c44c002a,
  0x31b0e4004e080003d08001d3048c61001e08000a308001bb10d5ed002c0804eb303d9ac80400802627000bdc8006083a6f300024080560801f9d03113c8036d59ce8009408016ed001b0080c008001eb007c8080420803eef001af4802a0800de7003ee881f408008c350b0c08076080009708002230508d501d608070a5000758808a15fdac001008000df0873e4802c080496d0007c480284ff5b400de0a41f0006608003976f90fc809e569ca800160800c830131f480f22019280054082c8730000b0814e0800fb30d725c8026138008001646ca64006003867c010413b97c00ac08027c10332ac8072084bb050003a880260238cc00060426200040044d600044a5039802340801693000cb0837e0646ac005a05c2c000640800cb5086a48806e036794000608021f5002f90804608433330001148012b705a00002074294002808002c5a4a00c8006080403f000780802a2df96c0156,
  0x81c06d00057482027004e8001867cd58002a0987cc000e1a30a80040080028d00ed788038c3da6800640d5e10000e094bbc008e08000dfbeb3188018080080500aa58804203777c00385408bc005a2a18e000281880d0003c080202d02fc8880020ecf240010081e7630001748024082ba7d00015c80140455cc00240426bc02160d9150022001a19000b0190ed002a608004e1014a1c80e4082605d0000648028080016f078474802607dcc0007e0b62dc002281f9000090080370300912080960743dc00c008017d50a3bfc800608020510605b880360801c4f123564801e37d88000380805a11013b50800c04cd18004e845bac0004080d81100044480120803509002d308006d4e524000e97fc28036c0629f0000c0801edd0010b8800a08006d900c60c8012080254f068ee080360f6b04003c,
  0x801d3503ab4c801c2d4a7c005408859e500006c802a080083303d2a8804405efd0001040d6d0004a080228501afd480100f4584001e035400001808023590aac10800201aeac00362d916000420cdd5630000048040d031f400540c64ec00320800a3dd95c508012311794006c080035b0041bc8018091601d000044807008601e10000e480a401f46c037045daac05720ae598000c080642b0015a0800a097ddc001208055e7001cf880740804f6303170080040806bbf0002e8803202a0f4003019dda4005e08001f72e3398c01e08004a9c6b1e4803c1f3e3c00080800cf703286480c60800e590f1fb8803408029e900114080300800f47001fe0800801d9b00040d369b0000c22f48800d2081ded30006b4806c3c1d6400b6084c715000070802808036f70031808036080741b00219c802408000291772dc801408000df01972c828e0800eed1132b8825e,
  0x72780002a0800133080016f04abd500ae08000899dbe70829a1f077c002608009f50fac9081062c0e14007e3d1e680008b176d80064080013d03cab0800c0800125094548803208001990800269034d3d00480c485c000c080213500091c800610dec00096ac10d40046080069d7ea338806808003970800971004469000408acbad00003080c2080002f3cd40c81aa566a8801cc08029690ccfc0821e04cbbc00d208039a101a8608004080c59f0001c880320420c4001c0800ac1037cec81e80809ff50023b480ae0807db70010f080a608003290232bc80120352e0005c080018508002650537c9003a08136b10010bc80360802e3f003b58806eb35834003c05a644003a08000a308002870b9dc1000c302b9800560889eed0000ac800408027530177848014158f8c001208c038300002880286a312800aa123d9c005e080074f0c544882ea08015bb18739c84b402f87400f002a3fc002c19253c0084,
  0x9d9140006080156b008e08801ead343c001291f00800320800e21001064808408007c30edea480400800c070038dc80500922b5700001c80222b06f8000e0800a39041f7480340819a3f00066c802615ae8800060800805012a64801608001cf05c1c080360b86bc0038034d1400c00800dab501a3c802808051b9003504816a0ec0c000a843955000642220780014117e80042aa19ebc00240e703c03da0800745008a70807208015f700476c80105490fc0012179e3800140800269118c60801003f540000e194d4c000a040c500018019ce0003201d9b4007e080064120b400803403b088002a0800557007374801e01b2b8005c2ce03000180801d1b0007a08010080585d001200801a08001671d644c80de0800c95043c9080dc08000fb080010d04e8e9043a03c96400281048bc000608000e507f4b8802c01bcd00058,
  0x80016700ded080124474fc00b404e04c002a0803d7b007850801c080105103ea1880140801aa70fa9f080240eb1d8000a0eae9400185738dc007808133690004448002080f94f001310800a08017f5005c94804402971c000608085cd000238800a080061f002c948482117e3002460800233050b7c8030080028d0917a480520203a000780636f00048564f60002078d3a000120800e4b017c5c80a206da98003a0a2c6c00480952ec00440815e210000f4803a0a9d580008c2f5e800282a50e8002008000fbc0be58801c028860003e14d9bc007c0815d63000cb4800604e660005008003d197aa40805422ba5800580a1e98003c052470008408597490002e8815891d48802f22b6cec00da08218930000a08142080307d00a8b4818e080023b00a00080ac69f5e801160967e40064080217d0013748018,
  0x1ad840074153e14000a8ff46000360801b6b0082bc801206009000b4080004f062a48819a57d7e4001c080038b0993fc800c080215b0206ac802c35c9a4004c080098505e2cc801208006f700237080980801e01001720800c08060f5000dd8803c08015670a4170801008017d5001470815008000d3080042d014b5100560805dfd00e204817408110150005ec83120d28f800ba0803001003e1480d8439aa4001610d3b8006e083ac81000074806431fd7c00060ada18001e08038210018cc802a080015d03676880302f20f8005c0802273001a90801c118b48005424e79000600802467042d5080060801db70007d4800e0830d690001d8809c0f28d000960dc57c00b2082801f00012081ec0801a6901666882d80801bc50c9188801c01ad60002a0801855068964806208046a9004bc88136154bcc0122081116d002198812a06e304010a02d170002e990d2c0032,
  0x6b04c0006080510d024ed0808601acec006632b1a80004494b500068080095f2911a08126080060700649487080801bf70563a480e408023f9002314801e081131d0049c0805a04a2f4000a1cccf8001208002a1054864800602ad9800060801115009114800c0724a4000203b8600010080005906720080aa0cdb2c001612d380000608b71a90000848018096a72300000c80440801709005e9c80040808f8d007d1c806015417c000c082702f00063c808c0802ddf00572c802802049c0048080068531a0ac800608008dd506ce8801208006d901899c801e08001c101b588820c080b7f500016080284f041000080800be122880080481525d0014808582df0001e0807808028d909c27082a802a3a0023a025ea401080801ea1001da480300cdea40028080181300150c8060293c64001a0f4468009003a358003408028750a8930800c698508001e,
  0x801d53004ef8812c0800a99009a408070080143b048d2080d208004a311c514807e0808717000b40800c080085f01bf18831e080cd670042cc81bc08062a5020ff480140801777017734804208002d70276c8803a08427ab0003b4801e080999500307880360801ddb002cac800c08006a300582c801808089d100c804800e08013eb057e98800c0836e9900065080ae08008cb07f4bc800a663540005c080d7110051b8803408001c9545ca0803816b7700066080fc0100503c812608033eb001678800ad273ec070e0800c41551568804a0a40fc00044684ec00180800185009f3c80b015e78c0004080078d00363c80500fa7d4002e796c680002080024b06f91480540df3e4005a0670d8002808005ab3b5fc880540800df302dba0803c0812e0b001458802c1e33d0001c1e16f800320800e9b14dcdc800a080611b00e6a08098501110001e56ba740012080dd15002030801208010f3012b5c8010080580d00a3448018,
  0x84ae0d0001a4800208054f7000e2080280801999028710809c5fcbf800f00800827005b08800608000d30dd094801208009ef10ed38802a08001af37c3bc800ec7b1a80046385df4000c0817d2f000294804408006a3004bc48006093527d000020800a13212c000e0984d990000108006024ea4007e0664b80046318f6c00ea036d680356080612d00548c8442050538001e0801db3000ad480361cf770003ec934dc00240256ac003608000e90d8080805408030ef065ca880541a65700006081f63300025480ac78e4fc006608007c3068d0080200801a051cde4080180690100004080010d037a88803e083677b000044800a580758007e08013f328d304805c239804005a162850000a06a53c001208000c77efe288026220a84004808031ed02176480a80800d7900c17c800a0801fbb000858805008430f70000888022dbf8c400b008015c1001c7c819e,
  0x803e63012acc8048080115f02d26c8066255c28001008069df0002e8803208006df11daac80184bc37c0042080374f012460802203054c005a106bd800140802fab026c80808406323800280800043037e78806c08247f300027080a8154500000e633e44035a1ef2b0032204122c004e089962500003081ec08004bd061e788006080092b001b6c802a080380b002898804e080092f807654804439c4940028080127900225c807a084807d000050802a081412f0004cc8060217ccc00fcd0744c001808005e700388c80b807c38c0038170e4c01fc0800da33546cc805034771400e476eb5c0070098372d00000c80b024d1d4003c0808f69005e84804c1c773c01c8080014b1237d4841c02c5fc000a08037ab0004c880ec05d8b000100800935018ed0c01a08012c11feadc80b839264c004a080c70d00087880a002eae80086142cac0094,
  0x9b750003a08133d300333c843e080263f04db8080e00805fe70113c080340265f8002c0800443032600802a08002d78dabbc807608021e5000840802008000591c3b80802a0819c1f00016c803405f7b4006c0924540012b85fd8005408018f50022e0805008005b30239808178080017f01a6d08014080075100390880e40800241006f2080040804919034728865408006d30d72b0802a08018e5016c8c80360814f470007b0804a080cdbb003604802a0802f050014a8800a0803ee70032ac80140804bbf00b03c809a093c180084080121f067110803e08043b50195bc807005613c0050080207d0ecd2c80120dd7d0001008001a3080038f00ec71021ec3a8d4003abde220005c022178003408001d3080056501a4c1000808175910002308052080826f001614803e01ba700088093a80007a0802f7d001534802e08003b97e8730825e09857b500002483ba01b000001a277c4c004608001cd00bdc0801e08002871484348068,
  0x858f0f000058804605ca0c001aa48e58002808018df1721588102080d0bd000144813806960c029c0807f63010c94802408000b518438480900821b0f0001948016092b79b000018800e080413b00aae4804008006b90091d480240800871001a94800e01e568002abb8494000608000df14ee98800a01d0c4000242fd3001200800ce3001450803a08017c900174c8014080026902a844802e0800577041f88802cacaf0000520804289051f54802c02198c040008016930d730483381acfec006402efbc0038084c6070000c480b8032d3c003804760c003409a344000808009890b754480660499580004080015b0210f0806c0802e6f0006d8807a1309f4004e0800e09003de8801c08000472fc1f0804a1f85540042080474d04b208801e2295ac0028080004908005cb04950d003c080010d02f97c802a6306600062080766f0022c480520800bcb2d65e8802a0c94ec037a,
  0x8025f9000c548038b6098c00060800f471808f8804627b49c000808046130004dc80100881e0f00006c800608df90003010000bf0a8db0805c052aa800be02088c0086080100f0d8050804008000890c8e50807a0937d1700001480040800cbb029fac804a082141f000100802209afd400c8080b1a900036483120801da5009cf8828c082e59b0000f080120802a7300dcd4801e0804ac504431081041d6968006a6c5a5400aa083a8a7000520806a85e8dc011606136001cc0800883833838801e0800c9100f624800e020db0003a049b9c005a0800e7d00a57880141126a0004808037f7010370801e7190d40124080281b000a2c80262257c0002a0802077002a5c800aa0c6c8006218367c00ac08003012b9584805408010790026948408240234003202c92000220e74740026a42fd0004e0a0d42b00001480220a4df000180800061539e808014,
  0x3d2780002371dc40004038a240012080071f0044b8805c0805f33018eb0801c0800869191a488014317990000a08021e901161c803c05b344003e291988001210fe4c0078118ccc00109cac14001e0810c8d001188802406cc9000860802b33067f9c8042088deb7000040831e1b613c015019342c00be09319890000188018080445900e5f8836805901800720e780c00fcd3552c006408000df374664803e08001c106f2f88012080dc6100026c801c0865143000024804a08021d7016ca880340551d00030a1f7f000080800047080007f046781001c8953980024080753b009f008042038b44000c9ab804001ab1d9d00064080271701a6b8801a08002955b9e348022080060d2ba1f0805405f0b8001a08027350015c480d60ce41802d60800e2f00d7f481c82342dc018e0801d5d10e310813204ed6c000a09a852300001880d2,
  0x80078b0033208246552db40016d55478000c25f23000540547f800240385200030052380000808243b30007308016082c93300063c808a2163300278080051110744083a208017bf00149c803008002391d527c80226870a8004208077210004ec8018080a74d00015c8072080160f001740800c080546b0057a8800ea32f44001008016e50012fc800c2f62a4001e13e1f8006e08001af01ce64803408021dd0079d48068080443b006d3480164e9dc8002a53e8cc00788e241400264954a8010c080169f001c50800e080007f08000b501f78d004608003350e0748803203154400160800a850a834880180297a8002a16fb84001e081c1ef0008e88008081bb3b000088801613527c00fe35690000f00800a6f2e13208594364fb801ea0801c8d01241481020e2fe00018093f9fd0000308042470004000819cb1c0064084f8230000cc801e,
  0xb54028006e08032f300049c8028080e7f10028148008080045d00e6d4800608496c30000d0803a08001990800283051da5001e08002770070e0812c02b7b8014042e918009408094e7000960803c0823371000078801208036e9013e54805c08380fb00008c80300de5b400424844d800b8081141f003108816808038b7001308839c0cf4b000b64d58ec006c08007b503aa44807e042f50002a081434500026c801608001750194d0800854f1a0001e082b31f000c948054080f5b100331480282ccd0c001208000e3080024b022ab90012afdd54000c027624003e04e290019e3ffd4c024a0802051037440806e080039702abb48108080074500329c801005a6b4003614eb1800200fdc78001c080089b9a25108048031ec0003e080146b00a39c802a203990003c080e159004c58800608001b70a4f74801c08e7bb3000024804a08000a7080010f2928a10010080009501e600806e0801343000f7481c2,
  0x1a9548001806c088008207c2fc007e080155f03517881140397b001d631c234000a0802527001770800e0b73ed70000048046bae0b80236085b2fd000064838e01ba800012095154002c081d81f0000a48016131bc800300800f5b2ae9b8800c029520007808006b9002eb0803009381bd00003080560800f4f11c4dc8006080c51b001c2880c60486dc0028021eac0042039bb8000e081e5210000d4805a0803a310005d8802a09565400d0373ca4005a45d3800048037c5000180803191000540805009b460f000020806a0800aeda4b4dc8026080138116dc00805a0b8724002a28742800ba1063b401920801fa5000fe08402080c97d00676c80be0800c89023d60802a2bf6ec00025538c8006a08000ad06f8ac801e080033709ecb88018083e6990003a8806e0b46dc00b2080b9dd000ca880500800287016738801c080004705f070800c,
  0x800d81033e88802c0809c01001a6080280ee5f000200347b0007c08008e101264880b008092c5008b888004092d30001a5f5d0c00482b91ec001c309abc001e1340e8004e6eb85400024b91280004080a3db0018908044086f6eb00005880240801723013dc0809008007f7039ce080de486844001ebff19800040800dab046da080b008008bd0163c0801236afdc009408efd4100003c80ea2046600050080082102ed8080d203e89400940809e8100222c81340802e97027d6c82e60800b99001c80804e08000c554f20481220800ab5258be0803a0823ff900018c802c080443f0183ec80c008021fb0007fc808a042dc00010080064d02f16080b60800cb32cffec8004080018d18233480d2031db8001e18eea4018e038d70002e0800a57013854803608036d10587888050080de29000788801e06bb1c004c0800c25005e4480067efbe8000e080912700353c8042,
  0x809b17003290804278f0640078082d0e90002bc808e08019fd000ae0802408136ab003438808c08f57ef000040800a083f9eb00009c80200819eeb001b44805408718ab00005c80060839ef50000c8805208007e105829c802a080009d0ce640804408002a51e8b78804808002772014188010630ee8005479afa0004e02c01c001e690d08008a080159b00288c82a8536ccc001c0275340018047ebc00120711d803de080127305498481b007c1340102080017b05b9c8801408b875f0000508066080202d008b3c800c180f8c002201dd7800501203e8002203dddc00380800fad0275d480240c9a3c005a02b748001208015491cc27c803408004c70044c480780800191540ad4800e15e540004208107990005d4801e0835f77000680803008050450071e080100ef400014a655494001e080319f0132f085a6080038f009a5c8008159d6400664201880028,
  0x6b0818006004e2d800640808d230006c080140801db3000f68800c0800259051e008036086f9130000c4801c48c7ec01e008002a501e9cc806208018770025a8801e08000670800269205815006cd2338c0036026678002a080161501ae9c801048042c004aa28ed000d052fd10034405ae0802be08145e70021ac8018080073701801c80460800c0b004c5080143996b80030176c48006416a9a0000caa974800140f99e0004208001cd3910fc8004080320900104480560800a6731d788800a0800fd900ac448036080075700a6c88014080f4a3000580807c02c868006008001a5022bd880120e28b400de032b0800120800167080023900d71d003013e87c003c97073400900801a171920fc800e02fd70005408016bd0355d88502223d340018084e82100008480a2cd4b500002081e671000784807e080079f0047f080280800853051fc0800e090a64d00004c82fa,
  0x7f647c00ba080013d018e288038139688003c08002ab101710800c0812faf002368803c083ffdf000040803419e138005408005a707ffb08036041484006c3f40bc000c0800e5d00354c8096080a9c1000b2880380849ebb00018884200800347026ff88102221ca400e40a049c003a0813649000be8801e08000e50800241139ddd0084080386f00201c802c0814b0100112c809a080419300049880380868d4d000038801c0805d0b008dc0809c37ab9800184d2518007808092830001c880263086bc000c0ca804003008006110039bc800a083b2670000f0800c2aa218006208002c5010d9c80040808a230001d4808a039b88003c04a9a0006c08052ab000708802c0808e79001cf080dc08001b70cafc8800608003cb10a5a48020080a3510022cc800a080064d002ce8806c080092f44c28082c60801afb000bcc838201e6f000c008002577cab508066080169f190f2c8038301bbc003408192bb0000b48002,
  0x80094d00ddbc803c08001b108007db00e67501680569d401d208006bb02736080ea0804dfb00113480560800373006520801608011a703c38480180801aab0075fc8024080003b5d6e34800e09ab471000020803c0844527000038804c08004fd0042908044020528001e47c60c00040801f5100ca5c80140803703050b34802e080e6d5001ec082f008005c906a72081f6080013308002650417b502dc9f27b40222080c911000528800e0802ecd055eac8054a0defc000c08068990056cc801e08001fd03fca0804008002b300cd20801e8ec62c001e08583d90003188018cae678000c0e20e00026080546b0021f480ae7a7478004e080f0ad00382c800a0800373079f68805c148bd0004803220000580800095084b1080500f6df0000610e70400700800b9b0038048062bd7d0003e4320ae801aa6b14e40072021b0001b4080023303be98809001bdf8003808129830000c88082080129704509c806c,
  0x8e5c4b00001880307af148007802e9c8003208065a5000604803a080555b027c00800c08421a9000348801805fcb8002608005950118ac805808025810331448104031394007608004bd0511c880140818f9d0003a0805e04323c00623503e0001e08003f545ad6c80043af104000e0ff940002a09f7cc018a08018d7016ea880a408002e708002f501e5b104b00457f00004231d68003c0805bf100801080200800edb08aa10800a08092bf0035048008081b1c300086c801008000b5080026b0707f50036080076100444080c00800f4d124ec0801208003b305868c802a08001eb010c68802c0213d0007008371e90002d0801e0800e3b067854805c01b8cc015402d8f4005c08d713500003480301fde6c016e0801357004480837c080082902c1788012084b1c0014045d04002e842ee00042803e14002a08057a900031880020801c730cbedc80a605e038004e022bfc0068,
  0x805c29001cc8804a8ae284007816bb5c00881c2eac00ec08004076e5f3c820816542c00140800443013bdc8354205bec0006080a5530001a0801025ec00007e080472900e4fc800c08008710093848024080018d00c1a4801e098f42d000018807408010030017808040c4bf000002098b11f000014802a0803a0301b48880eebe48bc019808201bf0000fc805604cf70006c1844980016160c8c0042082c5d50005288086177fc40022087577b0000d880f60801ec70131f4801eabd35002ee0b7f6c0122369230001c0a57c8002408040eb0071d080680800251012880801208007f7002bac801831ab24002415fe8c00ca080011508001eb09ba310098740ce00022080010f01d454801412a12c0072086570003c08000610384b88052d4ea4c002404f164000e0557f0006408010f10b7fd88380282238035462816000dc,
  0x8001cd4655d0807a0800b1b0197bc800c0478b4009c08d0b8900002c823a08657470000b8806a031f2c02300395b4004e921cf800462632bc00a20818ba70021a88014080007108001f30ba891003a0aa6a7b00000c80447c8134002a0ef4a0001c08535f3000258805a083dc4b00003c80120e27d0001e096ca4500002480fe080020b0099f880482d14f8005a2ac214004e047fd800820d143c001e09722c7000018805c707a400018061e1000a6080052f0b3d54803009945f900000c804e08000170af578803608001eb1b0a8c85540801b73143ccc80ca0800137085f208162152d9c00ea080003508000891479d90024401c4000060808c9900d674801409e5e4f0000148058127254000e0809ded000f4080123756f4002203c5b800240a8b10007a0801f9100ac6480e40803a15012854809008044ad0004b4800415f9540048080089f29843481ee080a76f0007c08064,
  0x80082701e21c80142ed3bc00168163a8002a2379e4001823dd14005408009596de024804e080204d01f3b08012128eec0014137d0400600800d8b00319480940800a8b4e1104801a08033f10026c88064427620000607a19c0018b230ec002a08020c500cb70802a0802737001944803008399cb0005dc8012053fb8005c08001cd0a820080464a81340008080a0b50005d4801e6644a8003c95165000880800061049fe081aa0800043119ff4812010c4dc007a0801b41022e98800a02b7dc00080800cf115cbfc80b80801b3b019254818c082c0a70001d4800c08009f500201c800808418f100013c800608017f5042728800a202e3c0080241f2400fa0800035080010d76f0b1003ea53c7c00420aefb0004005c31000561089ac001e0800fd107d93881ea08003c70387fc8152099ba37000010808e067c14006c080010702283c803608006230123f08060,
  0x80098f0096e4814c618ea40028080020b01b75c8054473c34000230b308001c080143b016d1080240819ff700187880bc141cd0003c08005110c4d78819614d24c033e0808ba90009d08022082b98b00027c80c60b694001020b8b2400020809287011698801e08093950002bc800cdbf8d40006080a3ff000c2880840800161143ed0812095cf50008e1fe03c00c8311adc00b80800b93006834808a081c0d50013e080380d6550000608057d100061c80940c8214000802b2dc002201e3d8006208c3b4b00007c802a08043b5000470800608002f90606948058100007109ec7c80660421f800a4080008908001d3071901066c080023b080042d0084b900280805da30003a88006080c3b5000d8c804408014b1083aac801008001bb093ce480420802b3d0070208008044a100034086028f0000488008080025f328948803a368274003258da400126081570300010c805e080025104dfe88066,
  0x802d0700b3bc80d20800097080027701b72900fa081058f000a2c805a0804ad5002c4080180800c89344d308038062960045a16a8a4000608004cd1841a0802008001bb0f5aa08018080e2af001af0803a01aafc00060802e2d001dd080240851e8003225a89c0010080b3cb009bdc803e08018df00111880de0805d0b0003ec80f00befcc02381afab400380231dc000a0802755007db88068029cf80012b2e184007c0815bb90002048068049edc001608016cf140eb0801e0801931002364804e379578000c0b5a40003204494400a208000df0800119027399049c0a512001822a0334009c08011d111b1fc80060811e2b0012e8800a11bf5c0048c7b11400024accb0002208333c50003b480680834dfb0000ac810c165774011c11653c00be052d7000060807705002814805a080004707f7108012080096b02e1dc80320801d5d016df8807c05a570014a,
  0x803701001260800603260400a2080e72f00015080600800a49049cb0800208005e7005e9c80760803bff03a620801816b450001209656400960800161080045d033361000802add000220665c4006e324c10000c08023090046e8802807522800121b3bac009608002690fda2880060352440054080197904788c800c0415bc0006080001f08000890ad521005401c6680012061c44007e409c38007e080058f003684817c0800b9b00c5d481a205d9600048d82a3001d008029d50027d0803408022ed037398800803233800180802c77025e988028083ae9700010880320857c110000ac80600841dc100005c800a08043e1000a808054080cedd00199881320807f1900222c802c0800f6b01e12480460809cc100651080d8080139f1f37a080b00800de701d18080a82af3b000280800517009660815e04804c000c0804a5d00050c803c0805a010008a48064080026900eba48026085b8a900008080ba,
  0x807669005e58805a0804327000614801208000fb03b6f0801616f98c003ed5a2e80078080071f012298800a10346400449f8b1c00e8081267d00239481b82b70d4003a067038006208002bd0800593005795000402d5040068023a1c005204a088055e125eec00120802e0302e368806616bdd400260801537001eb0807808003131031c08048081c8bf0004308012025e1c0058106f44001206c91800aa084f75700003480040835ea900060c8008080011908001a5011abd000a082138300016880e6c30adc003c57e7340004081badb000624805410878c0068086fcb900007c80dc077b2c003e080b795008240801857fa1000d208183250008a480ea0807d77000238838a0ead7c00d8080975100029c812608022b7001ee8802a546bcc004608005d512bbc8800c2e69b000780809017000de0803e08003b301eae4801e08006f10355b8805a06e20c000a,
  0xe1bb4004c1100ac013a123668003c080531500206080a00fba6000780801ec50b3bb08018d8c600002a08007370300e48032080058f336cb8809c08001fd0800293026e3100d07a0d900032165af402043ef9ec02da590bb00356080337900a3048010080a82900473480140800241618cac813e20402000242169280016661fd4003e08002d7024610800a55d25c004e50e74000200801c2708cb00801c080007f08002dd05e1290008218cd8000408058d30006308012080010f0be80c802005d08c0100081d8390000fc801a0f0c38001e1c4884000a0808b5d0126188006080028338cebc800c0801ad501e9e4812c08009f523d27c8114080afbb003dd4855a0804859000a108022080e70d000eac800633de6000560268c4005e100728003cb95440010a1837b4003608104cb000a4080100800083079920803c9d67e8001e0802185002ed48062,
  0x4fc718000ad73514002608142270035a881360867840236024bc000180801af300161080160d9e6c004a08387bf0005b080100806e8100cff080a40552c805e20805c4b018a3c8040080098f08682c80840801393003d2c8020043c6c001608000df08002230227d1000623849400020807993000f20803a08000a308000e501953d002008006cdb8db3c8016078fc0000802f150000c95da28006a062034000c11778c00064d6be0005451dc98000c08000430a7d60806008003fb1d0a60804408034010328a880240827427000f70805e080006d08002950b10b50014140fa40106c431a0005c0330f80520081b487000318801408cf6f100004080580806e95001830817c20e50800420801b6519cbbc8010080195b00108c80cc1f7844003e029ae0002a08000c101a65480821b25f8002408006ad5651408014164818001674e6a4003e08053ab0006d08006,
  0xee614001e0805cc9001200810498559801a808b13e90000488584088d82d0000e08072643184003408006a301089c803ca7ca9c001208003ad00eec8800608009d9565f8c800801b194001c08001bb007fbc800e0801e8f00135880040800cfb0123c0802c01d9c8001c08039af06fdb080840802a1d000978808c08004bd084d708010080161901c0b0802a0800313004bb4803c08057e5001cd4801e08816a7000078803202d9c40066077d9800480c7238000408b76df00006080ba023a24000e022df002620c2ae402ea08009a92b376882ec08021a1027a2080a208279e500009c802408115b1001dc480d208001af0800425025cb1005406cbe8002410ba80002a9d6be400200800851053cbc80123b8ce8003c080a82b003ad0800a34ef3c000210c928007842fc380064080006bcf6780800e080083f0ba8448010724164002c082149700092c8036080144d006c808084,
  0x820fdb0000ac804e08000e5039e68800a0808d5f0003fc803c0800233904aac8012c0d6f8008c0333a000060804ad50003bc800a080011901920080cc0807a570001f88068715ac802d60db19c016804e74c008e080003d06ae00803c09a218005a080064d5ad05c801e0630d8011c0800f5b613ba0822c0804b5900034880d20228e4000e57a3a80004112440002c080013720cc38802e0c2a0c00500935ec00601b4cc4004e0808d0d001330805202ad440018080067f0acf8c806033b6c40180b2c95c037408036e900340c800c302204000401ae2c003608580bd000048807808002f9019ab8802608006a18cbbbc80120801b2f015e08800c0802861001090804808004554bf8808006087c66700004480a002429400d408023e300080c81b6d3a5a00016086c68b0000b48084083070900048c8032043e08000c081387d003910801c08003f1436128807e,
  0x248e6c00100800377064c2c806e1e6dd0001e02a49400400800527224d9c8002080041b00725080120804729000a4c806c080e9b900010480be080dd5f00403886de03603c02d60805db900837080ba080013d6b94b4804408002690800287011085001e0a86f800040821fb3000390803008009ad50d1b0800204003c002a08034a500b4b8801808004490053c8800608b955b00002c801c08014992196cc801a20aeb000429d64fc001c0801a03004f148044080c455006a7c807008004090842348044080010f00ec5480340800259b887a4806e0800a130d91008048082db0004e0feeb4006c3744ac0016095bb001b008539c500009080083188e000a80802383007210841e080d2e300063c816808025ab0046a4806217f540010008012970246c0809c023d18002c09f8ea5000010807e080e4af000fd4804217ef30005208018e504401c8020080044500a3248042078d480028080062f004a88807a,
  0x25538800460800a6101788c8218083063500017c807808c628300008c800a0800a6700304880120458ac00382098540036389558000c0e3440000a1f89fc000c16638c000c770a84001e08004ff004140803008053450082208020080076d032ce080d208097490016348006117bf00094086928002a01bfe40072080043f0800511004171006e0803ed7018a84801e0b19980064665cd0009601a064006e0801d531b57988046073c2c008a0810015001788803e0806caf005584804608007e11a2c80861e23e52401560805a01001b48801408153350001108010080083f01bcf0802008006a3002e90808e6c312c001408125f5000194804c08008cb00f8c4807e08004c73ab2e8806808016d30111b8802a08005cf7c85bc801c08005ab03a6a4803c0800089a35b3480ae0801583001398800807884800120801e0700442c80240af9b4000406e3f4001a08006836d51908012,
  0x879bf7000168800e2482e400580809809000b948006080015d00b880803808011270d5050802e86a90c000208577250002b0801008086a5000570804a080020b015fd48012080013708001f30d74390022080275505aedc80da1afde0002a0800fd900a234800a09a93800060801b470134ac80440800a13002c84800a080210d000db0810e353184008c144f5c002a080006d08000fb17bbc908f408003fb0800469003fa1004c88bca8004a0800599050e64800a0802fed0004e080200b64a00004031ed8003c0800b0300e460801a081196b0017e4800618a420003a4909ec007a0fba68003408052190256b080020196fc002e0802209000a50802c3a0468006006d538005e080658d0062c4804201fba8008404323000a8267b40007808535150000f0807a0801159002b0480e808026ad0c726c81e608051f50021c08398b6a49000fc08009490027c880880800d2d006c78800c8f6010002c,
  0x3ebf5c006c080032b5107448020451564003408004cdd2de848014080021d24eb94808202ea10002a088ebd300006c8006080014b16ac10808c109168001c02bb00002cb0c348000c0809725008830805a080019103c284805412c95c00240859dbb000034801c058f8c006e0811bd500294881e008001150739188384080667d001cd08256080006b0404ac802c08003b300eb4c806c08005030bd04480489c669400123ae380003408003a9017178800e06b4dc000608149530002b080282cb1a000260212cc003008009ef0708648052080016701e7b080c00950d00036080468b0061d4801e08020ef03436880368e8f9c003c0801c8b00566480081b48ec0034139ac4003c0801a8900b1b4802a0802e0d038a008008d53a30019208029e9009ba4810008030710005dc8584023bc40304081d023000d14807808040a3003e348074080028700ddcc8018029ddc002e,
  0xd973dc0006b6be600030080025f006600804e08014b100137480024567a000164000003db8f0c80ce382f480046080130702c8bc80c0086c25300018c801208024d908c028812008020ab000c18800216a2c4002801f20c008653a6c80012080457f00b7ec80d208002dd01300081c086ad80026408349390006a88066080035fa0395c8038080b6590005b4801e0802cef000dc0802a080289f00b0ec81020695c80136080010d079e3c8078080854f0019148020265c94006625028000a608004c7035214802a4cb360000c4999c80018684b280018033048008008001df3e5af88018080046901cf188006080014b03500c808a03b8e8005e080206901563c800208022870049888018059228002e7234bc00620801a69000dd881cc22fb300416802a5400a2080049d067c0081d81da630002a080665b0006e4801a0804e35004768805808198e500091880de,
  0x8057d101fe3c802a0874b570000a8806c08011633924c080140f27380028080011500f618802a0801c4f01803c808408d9fc0176325d0000363d2fec0066127b88001c03beb0003e080123100110c808808001cf01fd4c81583dba9c00b22ee99000302b4df00414243e5800a4037ea000f6080033d080057700a625001e080068501c9b88004103d7000200c80f000e8080246700066080380801c8b0ba430803612afdc00343e1e64001e08000e9015d2081702b8080001c0801b73080a488036080c0f100015c800e080085d922cc080fa51d08c0020081ca03000c4480403e7e940074ca3f3c0138498ea4006a080b5bb0017a080c202143c001008107ab00039c806e080403f0132a08004a88268003c0844e2d000060803807cf3003ea0800251358d9c805808029470659c481645191e401eacfba300062080052701bc1c8010,
  0x80260f000bf4801e0801d89000bb880320665e400120824e0000c083f28f0003988058087c7a7000048803208142c9001bac80280352ec00841217f405a20806989003cb880c63cad8400280800463058ee480020801da50e4ed88084080159b0bfbf080220800d8b00f09c800e18ca70004c080264b0070c8803e080094f005744801c080160f00ecac800222a24000f00800209066b2080580798f000203e62f0001208004b10032fc806403891c0092075520001001f2c000480e5b30000c08005db0571388050118c480046096942f00000c806c0800067031b5480621f5770001208000890327a4808208b7f370000a883d42266000054080179f00bbe8805208003ad07d01c81641ba10c002a14a18800160901ec0014080011b080014b011a65004c3753fc003c08006f70cd2e4805a08000c10ead80805c08043e7000b9880340800a63069420802426c3e80096,
  0x8002c502f6ac806e080093500b608805a095362900001480781df1140016d878a8000c08043cf0105c0802c1c8958000c0802eeb008b108012080b6570001dc8052065ce8000802dc68002e171ffc00621b098801420802653005f04825e08006554d32f883541fe3f0006670d2740008272654010c083efe700003c800e08023c50011e0800608005a7051004806c0856ac0028080021d01812c801424a22c000c032294000402c64c00502395b4010c25d7b40006093ae0001404b8d8003cbb9600002408488bf000268809c04498000a808023e3009670816c03904800660a7e140242bae3a803b8a038a80038d5a0e8003a0804e7900363c8002080028d009290808a080035b00929c8054ae7f4c00ac09db76b00000c8038363a1c001c080f2ff000f0c800c05015400301c371c000c,
  0x82a8b1000a94806a06af680030080008b0440588002b9f47400360800b650038c8801e08004eb01f4548076080035b18927082dc2620f8006208002a100a3c480121efd7000340800043060738801a68a19c007c080568d00912c80d4030644003a0800133080030100d8c10026080cc4d0003348072086aaed00007080180500e0009a0800c8901080c8056c93a00014a080069d0553dc8016084e4000440c8048002a0801a03006a04817e08065c50006a8802408011833b00a0805408000ef0646c880023e6dbc0022021db0001a07f964004e106a6000c0080153d000fe080304a6480002e0803a150059648024024e04008008002cf007d5c864c08052eb0036cc80c608032f9073188802008057d3005cd880240801c73000af0800a9b54c4003c080b1050004ec806c0cb2d40024080004f03c9e48026080010101271880460802173040c8c81280800425130d14805402c6fc0058,
  0xd46e8003608586b100026480141912cc000a0805135000390807e08006c53a20b482a208085db000cb08088ac206001fe0800511a70f9481ce08053150014b881a47758c00254080538302f4988006084694003c97ef7c002e08482090000788030080383502a2b8800243ad14001c02142c00324c8b48001e0802f05003074800408049d302ea34802a6dbae0002408001910111488068160bc8002408000fb05a64080403bb4400026a81f0c004219c75000ae0809e9500a904812021ebfc0052080119b00321080260800755057e2c8040080576d00116480142b5adc006a0800199018678825a04c91c01f60800dfd005778824053dd38006e7d300c00161475400006a3746c002a08000533c5be0800e6ef44400122a21e0002e0800d1f005214805a0801db30051f0814a0800b150f55a48168547e6c00c808519350002248060,
  0x81dba3000388801001dd48001a032dbc016c080149f001bcc8270b8f7dc001e9e6a0000023fb99c002e7ce2a0003008001a501314081800813e97001740800c08006790eeab88402473934000201c6a00024080107902c098803c08047bf00602080060ba2bad000004801238237000640833a250003d880020b0624004e9586b800a2081fe470008b48100080d60300198c8002075280001c08012d1001518808c0800fb5001270801c04282800068fc64c00500770fc04b6084a1670000a0802a08000fb08001b701abcd002e0800c1100d410803c08009a900667880320945f40072119a50004e08002a500701c80480f367c001c08001cf04f2cc800c080136d0075248006081624f000768803c08002b30ca950804a0800fa15e87fc802e1df2800018b316f000745ae0c8000c080658d009470801208065fb02304480402c1684002a50d2e80060,
  0x81a4970004a88070080016f00eda880120804b1f0009b48002080491f00ca30802a0822e310000d4801608005650d25d08050540950002826fee0003831e07000c0408dd0004209133d500004480068b05a00004724608001e0df68c00a4080ace10035ec8006052b2800660806221005bcc801e08758dd0001408004b44f9800f60800071080060703ddc500c8080022d0073648106080543b00033084e8aec6a002ac08282b3000688808a2c4e6c004001c0a4005a04e240007e080085f60a11c8018095b78b00000c800608099f100043880082fb4d8002e5639c4002408605ed0000b4804a081c5e90001c0801e02a53c00040800eb7048f9c805a080637d00580880209b83b8004e98725c0046080045d0b47e0803822ea10000a0800d2d0057b4807e0808c81006360800c0800f07003168805ab3dedc0006ba7b480096086825700006c80480800ae70d0df48002,
  0x27cb34001a0801e8f024b90800c081497b0000c880522e1e74001e037f98000608005ad00e79c800e036230000c089a9c7000098801e08e714001e080065b14ab00803608010f301a96c8180061604002e1165f8006826f5b8004e080010d0fbaa480d00802e970005f48320066d540160080088357312c80e4104e2c002011e1440054083ea8b0001ac81d208295f10003488036080049d0d284c8032086c5f50000e8803009c78a500000880a608002f900ad64802a080075506c4088096080177b030da480127670e8000203fc140040080120d0046d48008082500900119c80de7e74c800240830e0007c06379800503210c80012081361300022c8006049ee8004c4065c0002408018fd002058809e20bdbc002e0ac3e0021c0810a8f004bd8870e080013308001af02cfc500121c5e88002a08155c3000384800839a7cc001e08048a1003e988078,
  0x5aa4a8012a023154008c080098f004eac8094080010d080013d00e9f5007a78ebf0001603fb040032080147504046080de115a9c04b6131488011a0869fbf000214806c0800e6b01b6ac80f410c92c0042080020b080043f008e81004a0810cd300239c80040a830c0018077814004e08001851c0bd8800e08015411f247c80224165f8007a6f2f0c001c080d1710003b4800e89cad0002811112000240800949109038806009aa73700001880a863f97800326cc0d4001e31560800a007ff680048080f209000a98800803a3a8001208086a5012124801c081abcf0000cc801e080017f08002870396910042550be405120802a6d04d548801eac8e0c012acbec38005c080166d000ac0804c027ca8011a0ad19c02ac07035c000e0801f7500238080cc080b43d0002188006088d1bd000074801808038b70004b4803a0800cb50017e880084067380022,
  0x174c3000ce9901ac000a08001a3111ba0805c080250700188881b6080348103878c825208001750708e8802e08002930162cc802a080031d34f3c88008080052f4fc14880060aa05c001208062db001378803a0676ec001e3f32e8003678af2c001e08b1df100003080260800af317363c8010080204d00243c801e080ce4d000a98801e0813ccd00026480420804337000a08802604d49400ca08033a3005148802c0803f790025908100d406d0009e08243f500016c80c6080041b12464883fab7d764003c0822ffd000d8c83c07dd42c002001a6bc00341060d400020801387179110800408001070141a880540802443001da0804e080008908000b30bc73d001808037ab000f0c8038080e17f0068ec81025700a000100801a2d000a80800e02c23c004c08034630076ec8036080026b384ae0804813c59000200e68d0003c08101bf002b88804808111290002c8804208018d70010048048081df81000524801e,
  0x800281143d60800e080363101a5e4801e9a52a8003632243c002408148df000614807881ed740016080002ba83a68805408098b9000e70802c0800f1707bba8808e080a02100102c80302fc3f4003e2ba480001c080051725cf68806e082561300016c802e04521000f6020634005a0294f00512080094f1be9cc809008006070034cc80060c26e00034936408000c082c7d900012080480800e9b00321080440811999000218801c080069d0fe79082b472ff58002e08008bf003d5c800ebbda7000460e19b400f20805a4d001f00801c0800355d2bd18803208001f300e564806003b4f4002e6df9c8002c080056525c930800a348b64000e09100f9000040804e080038f505eec8016080f15500217880063be9a4003208009f73cbf98802a0a09c40004080085f48f45c8008346b3400580800c0701ded4804e080a745000210812e415fb402e271fdb00130,
  0x800eef42b904866808243bb000064803402e10400081000011d4056c805408267490001b480400803e29033c548038081fccd0014fc813c07e2340032080006108001a52c29f1001c08309c5000858802488cd7000140cd19800540801aff018b20809a610b3c0050024b5c0010024f6c002a28228800260804bf100a0e4807e0800c5b050b10803a40d46c001201d9e8003008003594635a88024081d64700039080bc02ff78012c052c4000fc080770300db2880b80357d80036080c019007be4805a0800d8b002cb88114071670029605053c03ba080013708004cf00ee11001c298878001408007eb005290802408000670309e8802e080048b00426c8012b03b68000c2c06d00030050490001e0899295000084801e08006d9009f78803808010870206a88018a37c98000a6b255401c45b0f94001008045ad0163148030bf604c000288ede8007c,
  0x8019a3005e6c81c808161fb00016483420800329bb4840801623c1fc001408078fb01a66c80940804a6b00267c806008061cd00522c806c02102400120801f9108f6888072080110500bc4c802c36e11c0004080bb91000dbc802a95f7300008080044f033be0801e7a34dc00281fbe640024d39b3c01aa0818be30004c8847c08007452be7408012abb6d4000a080050b0a318880080a3e44700000880160806a4b00189c803008005150034ec800c04c7ac00024b2db00012afc97c000a081d30b000168806c080002f08001f37710c1000204e3f4005a0802f41003d1880ac9d0b3002280816b83001920803603a83c002a0f2b2000505000002be7530c0181c0450009a083b84b00006c800e082f3a700008080422142a400342828dc002c020bdc00362777b0003602d88c015a03aad00020082b001000230800a080082930e9048014080ce6500017c8064,
  0x81908b00215c8004958eb4000e0800199b726f08016080028722d72480fec0a95800102399e80018080008b6e4a98800e50cc54002408019db0df8648090080094d006c04802436c1dc006a076638001e08109e70001a4800e08007270203608328d2ac500042080002b0ecf648024081c2170000fc801a0801f0d006e5080f48e624800e604c08401b40801eef06912c8138d860b4004e08034bb0084a88026132044001608083ed0013b08012080024104683c806e0800e2f01cff080660800e7d004dbc8094063bac00c8080406d0319cc8036281480002e080075702a2ac8200080c96b0003d4806c080041900551c802e080028307c710816e082a64001805601c0008126d4c00120817185000d7080be080015103b84480080c653c004c08007610116dc805607c2e0039607b4cc000a08011c526ce208042082118700006c807e080009708004bd02436100120887ec50000248014,
  0x8023b101338080205581c00052080018d0a1f34801817e2cc0006080074f032e20806c080035f07dda88048080667d000f188060057648018808374f500053880de01c274004c0803e81061c74830c0800dff032c94814022b58c00be085011f0003c080300523e0000208024d900107c80660278b0001e0e8384006a0810003005b8080ba08000e508004ff02ce75003808008a528a884801802165c0024080aa470015a4801808164e70003048060c9494c003c0824fe30008d4800c0247240070020c34004a312c100040081eb750003f080420800049267cfc80021abe6800040800e095063a08054084daef0002e880fe08046c900095c81a20802b6d069078862c0800107044a20803a5ebaa40032080050302b6788010bf65380014069ac0000a080835300b76c805a03c9a800540804a2300711080060342fc001e7b9bb8006208020e70ff1c4808403310c0024,
  0x8021dd13e720802c08000c10b1578806a080762101b3fc801401beb400240ffab401020800ae70026008016080018d00daac800208087850004f08006082835d00009480cc0800dd500412480120981e8006408013af02d3c080a4022d98000401cbf000061a495400080803c0100084480640719dc01e60801fff0122408086a22b4c004e0387e800300844cbf000088803c0814db5003640813606743401a0080612d00909481a40837fe700046480060837469000140801811a8b000a82611c0001e080f5fb0013b4806c1719d400040370d4001208002a54b1b008020087ff3700004080760808ebd00249c804208021c7032250804808006fb1818c0805403d6680038c1aa98000a0806803001644808037d6cc002a1ab6c000cc08017bf0060f88042080130701e154800c06eb1c004c040fa4001a08059e90012408168080e8190005b081540890b80024,
  0x1a9480022b2551c004a080050300af70803416ae380006080010f01656c80180801003014664801e08001330800257058ad1000e03637400f402460c001a170c08002a0800ab50044fc800a04065000c0080010d149bb0804220f7fc0038081470700027480460800a81002d308008037ac0006408010730017b881f20b5824003c08010bb00c33c800202df58001608005cb04b984800802af040034130e3c00740802e850036ec81c61e1380029a6b637c002652a90000600800c6d03a7c08012c72ab40042080eac5000698801e080013da4bb6480840803fcd010054805888eaec00aa080e1e5003b5080840807075001888809a08000fb059ff4808a08009e3076b0080b00a1da00018080032901769080240800b932524d8800c0800d0369d610801e08314400120343d0001e08000f101a084800a08002e76919e0801e080f99d0004d4802a080187101c2f08018,
  0xa9afdc0170080c0470001f482c8081093d000e1c84100817beb0002fc811e08009f50b3160805a4e453c001e1db650001408688bd0000b880343020a00014080003b18567880120818ba100220c806408000ad08001df205585000208002231ffec880300d349800040800b8904752080b05aefc00006080011b1c06f480405d6c3c00140803bb900317c800c0800d0f0f3df4800a11a8a0001e080042d02376c8054cac3d40006080003508001eb056a910086081596b0003bc80ae034ca8009a3aaa6c00aa08007cf001e80805808001a507161080540897183000018804a856d0c007c05714406a2080048101858880de0800469022adc818e037780002a05eba4002a43ad8800c40808be1001ef0803c08115ff001608802c07d08000300688a0001c055de8003e082e5470002ec801e0801cb5097550802a0c54d1b000004801202e4d8000c0bcba0000a15438c0032,
  0x32b68005a0812347002f1c806608000a308000c51efbe90030025698001e0df05c002008307400460800269448cb080020801a69000e8480460802e330015c0809608001a31fac948090080015108004e1019b0d000e7afd3800125b8b8c0070080259d000d14801e08049970188b8808a0802ce9040ca480181cfb54006e084262f000058800604595c00160800095030240802407252800060863b2900017480140a6c1c001c2b9dac0024080078d062634805c080010f63061481a8241194037a02adb8026a081afa50005548094094aac000c0802b3d000aec81340f7d8c00b4d7e484005808000670800083761c95008c01ea7c00240800dc714a04c80100801c450008ac802c03373c001005510400087c9064005208002ab080064700d369008a01dea400183a100400062ecab8000e083f1a500020c80104e7d64000e02f320007608000a70244148084,
  0x8093ef000fd080880800049080009562a2a10014096d0bf00002881ce29d98c0066080020909d1f0807e072614000a0807159004380800ca412e8003c0825d650003f0801208005cf25eaa480360801b23005d60804a08034d30601dc8034080004f080089b031b3d008a08025f90153f08048093e40001e0800c5f00549c801ec28a58003e1808ec000c0819def001d84825232a4f000cc080049d07445880ee1dba6400680804b1f000e5c800a0821d5b00055880900800371010ae8800c702d8000fe17eebc01080252ac0066080518f0343288022098e93b00002480ba08000c708caf08020080213501e850801c06781800480802965000858803c0842d3f000090802a0ec5140018026cc40006c45120001e05fc040050111ae40022080144d0543c08060080010706ba008014080089f24dc78802848a8a8023008021fb00ee78837e02bfdc01860800b5d1078a0802e489d2c0006,
  0x81f42100136480220626a0006e08179290001c4801008010790d1e2c80920800025080030534f581008e08012c11e428480480802897001d3480364b2ce8000e07a30c001e080096b002c30800a081f03700027c8006080207d05fd90805c08019db00d6888004080064d011f70801e0c6d740038102e6c00581e5fac007a0325a00004101c2800f832f46801b4080015b121c8082ee081e0c50013a482d00817a7d0003b48032cf84e000240d5f5800240807a59009290801c081196b00280880200800ffb003d18801c0530a00006080027700dfec80080802b7b00929c803a1e6bd000681000011080002f51dc0100ee08001e7007eb48182080015d0c1e20803408001cd018c1880720c1cd40026082705f0002688076082e3cf00056480080801afb04712c803608002e7013d20800c080110500f2c8801008036ad002508803604823400804e3d0400160831d450005d0820611f9fc01ce0b062ed000008803c,
  0x1e108005408073c1001e3081a6081302b00038c80124fa7800060090ef0100004080160800b29071034804a080eabb000b00802802457000120819727000e048008034cc400300d7a340088080038f07ddb483601b7c14034e0807ef7000390802c0a4558500000880de08017bf00251c80460807fcd01653080180802bfd0209a0803c47b9c8006c0d4e500044087c3f700002880120867ff9000134800a080010f080017b012ab1002c0810159000d18802a08040b702cec4805402464c00de030d40002a1c943c00240801f99034d848048080010f080016722f8bd0052080067f17fe50801e08009f7002e748026019bb8000c08033c1006dd0800a35277c00020affa8005a08004810076b480300801c2d019bbc80c008079a3000a7c802e172c080356354c1c038808001eb2cfa6c808c0804a4101369c800c661cb4001663d1d0005a08020ff002cdc80080808f1d00035c80ae08018b306dd508096,
  0x97be40140080c9410024f480283f37d4001208006177368c08018080305b0021f08038080052f070ea080720803840028b8e90c006c08003c701dc0480800ee98400460800757058f6880381a96d8033c0808a5b000a6082f405b538003c1171400022161d0c00080803f3b000d848034082a1e50009548024082d9d90000e48066080005908000650b8fb101160802e930091c48036080755f000218801008ef249000018802408ac7cb00003080300835d8f00027080b48dbbf800320803b9b001604806a0803463000510803c0800fd902ee4880fe0cdcdc00300802a65000bcc800a1691580044d5b200000c0805e570103d8800a0800aa90236f4800c080158307d8ec816807d6ac0012067638005c08008690af97084f23896fc023e080e2fd0002708006472554001a08017a501b890802e0800133012da4808046b944003608001510349588052080235908a9b4801e0800083276eb88018,
  0xfda1000080564e0001c0802831006b58806c1d2ad000a42ed098001c08003737bc87080f2082a42b000bb4811a087e9bb000068800410000531388d0809808006230534808096082df9d00008c80280800329a1bddc802a0827283000390802408003c708005bf00b149006806d5e8004c080868700600080060800dbd29dfb480420801d3f07f350806c2ebfd800fe03e6e4004c08028030605648074114f8c001008000ad0397ec8206080694f00035081680b26a00354974fc8002218fd5c01860803ff100b718807e3e4fcc0068ae127c004e082b0490001c0801c1984f8000e35defc001c0806ca101d58c802a179d6000060811d4f001a7c800ecdf8c8005e27ed3c001e080d343001bc08018073bf0002624b65c03240801697061934806c01bd1c00ca080aca9002bb08014a21c88003a086a88500002480560f95c800640490800066,
  0x8011c50038c08012080070903137c8048080275f00638c8040520d7c001e08001c939c93080ba8ecd7c00e64f8bb000b2086a3c006eaed730000a08002330175bc80660800bc3128a30802608010f300254c801c08114dd00189c801208071fb015258807a153a4c003615332800240d7960004603690c00f209877000b2a53b4c039848f65c01a29bf1a8006008009a900c22881400a52d8007e0802263000e748040121dac001808000b501491c801408103210000f48034084e04007a7692e800ac080d01f001c5080560831a750000dc80a208000df08002a501f161003a080155f00120c802ad21848000208000d308001eb08bfb5006c0805b0f01876c80ee290d60002a0803c1700ef04803e080043f026e70821008000e30328f0810289899c01f6080042700bdc0806c08008cb12c708801e2580b401400800fd30b0324801208013f91fe538801e080d2890003f4802e,
  0x80024102c904803c8a34d40026a3fd300030080b3770034d0807c080114504408880f07836a8013a0801c81001e7c80100800359380fdc800e0805215012c58802a01f57c00660801ff3002588803ac0ba0c002001fccc0042080024100d370800a0805d470018cc801e1cb900003608003e502553c83b60801d35003d7881680a7194f000008804e080109307402c800a08003a14939c8803004390800782181d8002a2d43bc000c08013f901515c800c080a7b100596480aa08003290abc8080060501040034026c7c006209747801fc02b590001808002cf01386080020829e330006d4802408109db0009c480645b566c003c08001250aff8c807a080107b0021a0809c080727f0028e8809c090bd39000010809a0b3a3c017408000ad18f72c812e089aad70000e880dc424800026c08046790017a880880800d0f072798801a3945dc00100f7044005402a39c006e,
  0x8b4305000024802404c98c00aaa04ce000ac080049d2e2ca880660805abb000504801208005990033d88014080f4ed000490801c080007108002c5040039000e089b2af000034805a0800fef05003880540800af111174080662b52b4005e08013bb150bb880742a70100058143a6000141e93680250080025f0c6318811a080654d0049ec80f0555ef400d2beff2002820801a11002574800e08000610ac40080180842271000070804802f74000049608b800209b48a800300f4fb800424a4c5c00720802a970034108052c0f6fc00325ed4680040080156b28522880540800ab505d30080840290b8009e08003711df284801e08689b9000080800c0800581016be88054080045d008740806c7067a800d00817995000e8880fc1047f000f8067160039008566d7000040809c01b718003408dea0006c08003292f6ce88002080428900184c807601c8780042,
  0x8188b9000168801e6ae6cc003ccd2d8c004a0801c2d00afc080220c525c001e080014bd8564080180800a3d003450800611abf40018083487900009c80b608007510029d8810822403801c608023330a9ecc80981d85ec0010080b23f0007bc8062572a98003608012530fd47485eccac29c000208001611bfcb0800a0434f4001e080032992ee6080180802287006cf0803805e100001208088210059bc80480802ecd06c46c802238ff280056080011901f8c4800a0d70280026038654004008008332271b4802a0801a4d007ea8807e08001a5080020900bcad001e0803455086b50803208003b301714c801608005db03a620801a36bf5c000c08006c500f6a4803c0802a9d0bed84800c53778400b260612000120205d400543093540396073668004a253f6c00a6080db23000258808008000678acbc8808805c208024e08016e5000f1c8154080da3f000354803c,
  0x803191024b8c8022104d30005c0c6b38008208018c7008b74800c08019c7027d2c801234bd680032080020900d44480780834a0b000064802208164f5000420816e0800be113ef84864a01a3b0001e0aec2c005215b1f0000603bdfc001a0803feb000b30801e1eff34000a080036d308580803c72619800b009b57800a25b37b4004c32a6b40108024f2400321f3e0800c00801a3f000ab880104ec528000c037f200012080082384de24802a17d85800081722f80012350a0400180a77040048080269f0009bc801e0801ab10066b88054096468d000010802808003055a9000801a0803ba5000694807259e448016e05eda400a8080728f01220c83182f1a64000408004cf047634804a0fd67000be08002e70289bc8422080df33003bb08058082277d000480802008000c708000d31e9741001208350b700028c80c008002c50cbad4800a,
  0x8001c1007fa480c608000b553ed28808a08000710206c482b402a31400ac378c6c00307726bc000204f75000340800bcf366798813406e86000760812f5b000294805c0803c4300a544800c122f9c00220800b5705742080360d818c0050080e615000194801601e1f800a401f0a0000c080016707ab48800a08036e90038f4802a1bb5e000a87370d0003c01f6080332166aec004c21d29c00381fd894005a0800a85449d28819c08077ef0027c081fa02ec7c002e08009051fe090801a080457d015284801808052b10071b480401d81dc000202fb48005e080359b003fb4801a080808f0007a8800404059000b007d7d0005808008f9002e80802408005bf0b7738801e08038cf032004801e025140000601ad9c00da080028101570080480e155000b4080044503d0b880726084040028a6c6a4003c8c5ee40014,
  0x7d492000464dd8ac006c0271ec0020692b340046a3ad90002c0803f410122a88040080a4d1000228801405cc3000240ba988012a08061f100584481140818e710000cc80a408011d7008b1c8012116d400022081070f00306c80260d3550001c03c258009e081b8650008bc810641d57001ec094c3800020804cfd004f34803c08030a9054404804006867c00fe08031090471e0803a081e38f0003fc808c0801d7d003cdc844a08045f50142408006053a1c000a08881ab0001208072080443b04c4f480200800b11009394801808010c900484c80300803ea1000b8480060e6c20000408000d3079368804e080008b2adf148066080b04b007f5080de0803b890161f4804403e1ec008408006df161a74816e081de210005c8805e3dbec4008a08008e10225a880140802aeb007bb0800c0808e1f001d9880586d5c7800600b4b580084d05fc0005408069e50002b88012,
  0x91359d00001480280801591135aec8014080d21700157c80160800ed50e24b880060802bfd005b7480240cd1dc001e080625f0003d88054516270008c0e2718000a08004ff01f2e4807e09476a1000018800808003d7011098817208182830001ec80742604ec00be2e0e300218080048b008d2081660fe424003c14a98403b64b14b0000c0801a051e1f48800408009490a395080660800d1306bdb4806808031c700b1c4804c08009a909da94801e0800f95002b2080440216e80022238adc00240800e3b0414b480920b6aa390000088012080040908008210050d5000c080099b01c154801c0802485000a5c8030080422f00416480360268c8006e05bc9400181bab640022116808005616ea940006c1186000a8534f10003008000490800251054011000abb54a4015237b95800de0a0f987000014805236022804a6080568300389c8136080005302af608048386eb00038,
  0x800b9316918080540811e9300095880783c2ac80006080149f04775c803a080001f0d9ea8803e48c2a4041e10d31004101d14f00036081804900140c8052080011b027d80805a6f9654009e139bd0000c18d238000a114c0c003e170b28002a01b46c00042178e4001e080125f39dc50804808000351e74408002080ba6100034c801c080021d08002ef011ae50036080018500b08880180800dcd008478803c08021c100ae9080200802b3f00c490805408008dd001ac880060812a6300053c807809587dd000014800a08000c103c7f8809e0795c4000c080410b001b94807c1d1b64003608071630036c080740800aab60ca1882e808011ab12317885c4100004911248080d8427f7000460808a410143ac800ebdd6b801120801f850069cc80420804db100d380800e0805035034fb4801649f188006c2a0ae0001e080c3710001ec800c9be95c000e08014b1015a70804001bb100002,
  0x8007610ab6ac800a080605f000300800c080024b0cc6a8809c2782b000360802f1104d03480e608046a9000358805e1cc5e400060319b0002c08012df004e58805204b8ac00260f07280034080327506810080180801105004230801a04081c005a0a6ec8009a08035d50020ac8038875474004e64cca800460874c230000cc801e1e8820060849a5d0000a0886aad00011480ce095bd9500002080340827f9d000ca8803208012290045c4801c03353401763fc8b0003449c128006808027c108238880220801efd0009e4804e17d2e8000838d578002a08006fd0038cc8082080041b1b6ed080183e028000084e8390002808003010139e0800846de30001e08025730ea3bc808203e2b000e6080f067000244800a080057700591080301364700066080001f0d328480080800511004b7480548e88bc004e08003b9010310801e066134005a,
  0x6a084000408001af2a408c800c08170e90020c480085bd24c00784b642400a807817c0214177bdc008408060bb0005f4802408005a702961c80140800cb91a05048004ae4e0c00680817d0d00019480160800e3b0d33b0803c08000a3180df8805014aa78000408024d70af59080140801b6b015058802208045a30020f480ce08004c7011b2880720894f4b00001c800c08164050000dc82ee75611000ded798340280080014b219b1c83200809319003724800a080003d1b27c0802a08003292080a4805608000975210c080640802dd3001f68806e08016a90ba2d4803c0840f430001f4801c080b0470003e48006080030500732080240298380008026558003c080531d000590801606714c00a2087ff8b000060800c08009598a4cc880500800bc30052d8801c08043bd033cf0815e051b2c01a2080591b00195080200826a8f000070804c16d65800b63ad0a40426a281200156080006d08000a302b2050030,
  0x4e47f400540800617c790a4802408000d3080017f01c6a5007a0800971027e9880fc0802669029440833608038b703f0bc800a0806e4500b64080360808fb900114c80200803f3d01e5148066252688007e46748c004808009250372948186025d50008e08075f5001ecc8102080157d004a10803e08002bd080042700cb7500162014c8003c089d96900003080500a7390012a080144504a0ac80423cffd8001e08000e37a7aa48006584790003c0392b80074036470008259dabc01740803ba7000c0c8006ca76b8000e080274d00275c801e0800371010d00807008002bd0800737007c21009002f700003e08011270015f4800c0dc81c0042033cf800220807489000864800c1c812c00bc09f67400ba08aa6000167c3134018802ae9c042a04647000ea080a43b002d6c8008080315d001d7480300814fab0012a4800c0800b3f14152c801e0deff80040080174104a3b8804a,
  0x80074f099030810e080546b00b82c801a080002b32a0808036081c1cf0003ec8006020758000c39f350000a58fe6c00a80835cf30000cc80740800f4f01a77480b20800ed10096c08080080043f04e34080300819dd70006a08024084b697000038804208016af25d99c8034082f14100011480502e3a2c00a8081948f00017c802a08108c1000388801c326a9000d2d8a6bc008608118db001280802e08002dd006aa4800208071cb0003e0814a363a0401540802f4b01db748264c1007400ced30180000c08056ff003568801c0800853002c1080620884fc002470b0040004,
]

theorem S0 : RSFrame.seg 52065049000000 52065049997932 0x410400000110500114000114100000414410014410104104000000110004010004114410504104414005515105544515555555545555545555555545144555555545555555555155515554555551555555145554555545555555555554155555545555504115545555555545155155545155555555505555555555155555515515155555555145555545555555555155155555555545555555555555555545555555555555554555555545545555555155555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555545555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065048991808 0x0 D0 7529 = true := by decide +kernel

theorem F : RSFrame.finOK 52065049000000 52065050000000 52065049997932 0x410400000110500114000114100000414410014410104104000000110004010004114410504104414005515105544515555555545555545555555545144555555545555555555155515554555551555555145554555545555555555554155555545555504115545555555545155155545155555555505555555555155555515515155555555145555545555555555155155555555545555555555555555545555555555555554555555545545555555155555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555545555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065049 * 1000000 ≤ n → n < 52065050 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065049000000 52065048991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065049 <= b) (hhi : b < 52065050) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065049 52065050 RSData.cov b hb hlo hhi
