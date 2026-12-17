-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065358
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:53.878839+00:00
-- url     : https://prove2.me/submissions/eeae904b-5fab-4510-b4f5-87a91dc7d116

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065358. Every even n in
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
  0x8008e13765408004080c7f90004c880060802ba5078654801802400c007e16e1800044080007f14eaa880700800d6901bcd8801201f5b4003c0804a8f00057c809807b73c0016040860003e0a400c00a608009853720a880f8083e875000548800408008ad049aa0804208022ed00177c800e083b52d00004081b4118d88009c0800061856f20850a02f00401da0566b8000c5d2dc0000c05a0d8000203dbec001c081dd610007a48008080cdbb0058848030149c9c00ac2b0854005008c4303000014801617e578003801c418000603fc4c001e0853c150000e08012028b640006083afe70003b080820800955003abc803e090a10004e08002e7013e648042069110000a443cc4000e08058bd0005608024243b38003c087678f00002080f610778c004e110528000a04263c0018080329f057654805608495cb0004289638,
  0x8027ef002838803608017b306f8ac803e0800337396d408004912138002608046df00d7448030080215f0009ec81b602f2a000f008001fd0800503008bc1001008267d1000120804a06a3dc0018080483d00ee248142083753d00010880600833391000078814008002811e49e8801c08012fd003ba0803891c550005808024a1013d40810a08e4fc008808002593632f482ac3eebfc011408235f3000f2480381e303400183d4c74002408000530634ac801e10a6a80046080139106282c801e0802965001590801408002a5491df8803c08435000ac08026b3000648820408009eb09b5b08098080149f07dc80801c080526d000dc880380cd10800060804459007e7c80180b5d5c003a080503502adf880381843e800c0221fc802e60800c1104b3e481a00801bd1000c7480cc034c9400f680f998002e0207b4003c57cad40074be3f84003084395c004608004070156008020,
  0x3e2180022c0e5740038019e1c001608003fd022d588002080076d005684803a0800089659640c00814803000180ca880001c6122b800900828e1300079880122f7ffc0096bae5080012080183506390c80120dcc5000ec05834800100809c2f000618805a08016e5000ce482b202aa80018008003c703018080420800ce3005ba482940800f0d0021fc80140f2f6c002a134d0800060800f430da54c80280814d4100140480560a3b39d0000108060080521302b9d0803a0803d37005b1482a21c8da80078691f88001e01fcb4002a0801db7070a48801808c6d800dc080075500957080380804cfd00760081120808c5d000594802a1ee088000e08007f712743c800a08000d308001510ab4f9001e080033726565c8060060f54012608055e7003510802c080432700e6d8800c185060001c09fc78039008048a100df98802c0e9c3000420800a3106ea148022,
  0x29c8b40064361d640024080044f047acc80306065ac00060efcd000680330a0000c9750b8001cd8a710004a084614001606ab90001e1ae914002c52371400360804b25000470805808043930023a080128a9bf4003c08003355dc54c80360285d80062075314005201c0b0001414c4980082080016101314c812e0800337046dc8805a01ecec000692367802ca080f56b000b24836c08003b364e2cc8004080096b0037a4800601ace800320201ac0004085b39d0000fc806c080072700ddc48012022740000c171b58001a0255a40040b9fcdc00b0063cdc005a30d5a002be01f52c0028080f209003f84802a080000b08002ef467ac1006008001015ab10080420810c670001448056cc0b500028080038f115080801205a5340090080013700d8b4802a0a0f380024080018d0090608044,
  0x807fc300e2a08006b09134000a5862c0002c0802ea50013b880960b911c002a080067f080071f0042b900ee08005cb09eea4801e6e3910010497d4f80138080022d080035b00e49901086e05d80118c46d5800bc11aaa0005a059954005a0f84c800c40800a670064b0833e080363700294480160c9978000e2ddd84009c08476c500035c800a080a1050001e0802a02eac4001262f4a80054344a000038080fe9b0012708082022ca4000c09766bd00000c80502cd074002813e9cc0044080ffef00283c805e080015d397d4080120808231000414807a08005cf0222e8851c09ca76100001080100e3790001883196000305db4c0005402e2d8003c080008921252080063a9cec006202f4b0008e080025102d384800202e9300016b26b84000e11df58003c080658d003a3080d6388974013e080065354049881ee,
  0x807dbf000384803e08030cb09c0b0801e2ea14c0012086c4c7000050804608001b108002dd010d4d00303287c4003817c57c001208005ad0123d0806608025070044bc80f652bf98003c0640a000040b773800080803e57005128807e18e4f4002a08006b9004fd88058549af8003e080af7f00c29c801805a5e4009620593000360801d2303f0c4804811501c00120800bdd18fc708022085ceaf0001ec80320801edd003338800602a7ac007e0800281006ca0807c0806ebd003948803ea8389c004e291fb00066b72ce40018080341b081104800a01f8c000420266c4039608062e901be7083fe08038b7008d7c80e80ada540008080127d43ea7c800407176c00420802c69071958804803325800140dc8d0000601c2040138084741d00006480040807a5f0007148030080a1ad0002ac800c08011c51d238c802408002b3556a048008235e34001e,
  0x29124003c09574dd00000c8012035460000808006df00415080760800527003d8c80fc084abf900003c80f2080cc230002d8820408000a32c950081fec1966c00fc09060f700001481800800955174754805a06f878001005c8c80078080028d0354a88008c7ca3800340823147000e10800e084c8c0040034a6400180845c3d0000848024020574008408979150000b480180800a13005d9c806c0215c40002080016f033b18808a0801993018184804c098a5e900000c802408010030018b4803caf78ec004e48bbe0002408051a7015d988054469050008a080e521001644803208002f5c3f6688142c19b6c01fe080076d0530888002052174007608010210726a8805a526704000208004eb4bc430800a080226707baec80ec08003370339dc80ca0802acd0280b08174220d88030617c184005c083249d00024480540803e1d001d4480240801471072de480180801181006b14804c,
  0x859c5f00004880fc080260b0873f0800603a32c005005542400d00801537006b7c804aa89a7000a8080005910e6e08028080035b246b7080480800f95001f80803e0426dc0006772838008208012d10028148012409a100020133990001601c77c00085cd60400d607e1c800ce080020b080051b0191cd00de08001f707615082c40800071032a288028995958000208025d900ca848046080c203001218800608036d10005c4805c09b8b93000014804e24540801ec023f50040e06f0ac000a0b1780000c08000ad7122a8802c2302f0000602d3ac0018080eb63001b04802e0803ec3002508804e080916100c054806608001bb014550801206e00400960802149001140800c07b408001e06237c0012082aa9d000318802ac0f2c400366ebb4800540802c930029a080aa0800fef03cf94802e080011503f090801e2cddbc00320817639000250800a,
  0x5070c00022bc2b000100888e9d0000f0803c9f652801344684f006ba0802ba9028e4c81bc0813d330025cc80580316ec006c0800dd508a17480080f9ab40010023a54001ac9f8d8001e2c81d4001c087b42700009c80749521540024080198123e63c800a0806a3d0003c080140800cf72785a8803a0319ec002415852c0062057538001c51ebe00030085925100018080601167c0007e0801669002cc4803654ac98003034d778028207131c02a8080100f023114801202f18000601f03c0005a01b73c004202d1e800ba0a7b34001205c4d0004808000fb080030501a36100462d102c000c471b9400a801f98c001e2cee30003c2d9948000c08001af0800283013da100480662d000560a38040046081411100133880a40800c5b0011f080420802a73000b5480a20840c2100006880a0,
  0xc5d3f000b00812ca3004430830a0809ac300a7f48056080023b01b5f0802a08060ad00166c8022681a3804500802afb002a7880021f507c00181a770c002408ddc400400804445009dec8024050ba4005a0800151376fe080680355d00022080d5310027fc80f2080728f009b788054a5df40003008005bf0800665003921003a151404004402e87c00049a896c001e1154a0011008010a3283280804c0224e801c4080041b0aeb6080d80839c410000d0804c01a11800180800b51003678825a08000fb2d4b6482d009a3a53000014815c640bdc0010080052913e5dc800e08028310105208066080e0f90012d4806402d21c00543b697c000608011592231e88018080902500073880140800db70209008040080c325005e80802c08054e9000418808e0802063008e8c80ce080b46b0036b080129a0d140022070db8002008001cd2162c880040446400006088ad5100006c8030,
  0x800a7b001c5c808c441ca4018a0800d790022c8855e08000d33bf274c162080396b02188880e4422070002a09e386900000c801208450950003488012c98c64001a080004314be80804008000593f9f00801454c818007808006110416d880400802d3b00907880560801feb0190fc802a02384800120839e0f000074802408019a9006034805e4281c00020082f00000c081834d0000e88042080afb70001c4801056d23400380806e330190dc80540801ab900abd480f008025010787548036305560042608018b900e614808e01de68005608030b9000c2c82d608003290105a0800608003f50094ac80dc08031430088a4801804664400240800425011b5c8018087c91300015c8012128fd000602f7a5000320801f010130fc81363c9f00000c08003a1008a48803008002cf04534880140883fa100016080460dc5e400061408c8000813c738008808436db0001088014d133800028,
  0x12d84801a42ff820008c01d0f800940804f810007208066080402b030c9c8050080016f00c9c4801808036e300e00c800c08004ff02dd0c80480f4694004c0e2e6c000e044c38000c08480430002f0804e080025f08002ef008c750010090b7c005a1831e000140800b1b001cd8801807b4e8001266a97c00280801183175674809609b118005a53f21400a20807019001a10800c080de9d005f5880240800ac1002fd0800e05d254008a01e02005be129eb4010c0803bc305795480bc0800c0701c5dc800a8b2f00002008030fd001040805e080062b3d2b04801a0803383031d30800a08001a301bfe4803c080029502790c8080080f08f003d9c80c40800da30036548012080d259000198806206340c001e08a9f750000c880160384e400060802f05000c60806805b0300006025964002e0efa7800a808000c10bae888048080006113f9f8800e1f0bdc0034,
  0x8002570f638480420800eb72252b8801e08147e3000654807a08000b308001255b86f90034081556b0002108018080068505a6c0803e08001cd0095ec80c60801c450008f882260920a4500002480482a867c0044502654000c35e18400548fc17400101b46bc006c08319af0000fc8038080c3d3000d04803002824c05da080480b001518803208280070002bc8070709974004808018df003dbc8060080064d0d45bc804a082a187000170800a081ce7f0006e4805a0803fad00220880120800067a60df48006080025701603880660231cc002608002cf0a71a0802a022f9c002a080d709004cd880a60805d5b00732c806008017b900248480120760380026081354d0011bc801c08045e3002ff480560840abd00003880dc080227307a2208018080223106add0803c09a6dcb000018801408047a5001b50800c0813feb000118803c0804bbb00244080344f97e800200457d8004e21a5c4009c06a82c00480800dff0079548586,
  0x8161230001ec80680805a29015cf4800638ca8000640fee680032030a64001e085e54f000038800a03468c00244d511c0008080503f002cd48024886f4c00b40d48ac004208001bb09cb18801c04b2400002080020b051f5c806a081cabd0008e880c8204ba8002a02dfc4007008000df08d0848014080335b000fc480226a0ed8003632c96400022158e800120850c2900007480be08010933e8c688014080006b08001af0e6c01002a954fc4003c0742040166081ab090000a882c60800265c7a5b4801e0219200010080004908000bf03288100020802e3703a28c800c08012b300151c8034341064001e0800e9b003cc080328d139c00360801ee3014fb0801801ebc0006610505c0298081c4a100008482a804a2dc00064a41e80090080279d01e1e8800c087a4470000508028030a2000080804ded0168b0807c08015370642d8801e080008304533c8048,
  0x683874003c09a7940032ae8c48000c08030d70004a080a801c6f0002aa7539400c40825dc9000c6c805a69654000ae4dfe4400960812ee700169883c6080012508001850133bd00143c84bc000c080014b080087100bfed0024080574d009aac801e08057a9000628801802b1a8000c0803d2d00e0e0807e1f85240052080c3110001808006046554000201a3b0005a080667300de1c800c0326b4000a08009c700321080c808012fd01a500811a86e6e402ca07116800280829165000b588068080637d000e6880640801733000f308044080079d010ec88034080098f0028e0808c0802b3306aa38801c0800335578730805a714e04004e08002691b6cc08002097964000408293a50002dc801a0800bf59297808046080413f000384806e0803d7900750880f408011e7018bd08026080032b006bb4803c080038b023344800a0802e190182e88044077150017e2f2c5c03540832e8700006c82e8,
  0x951908006001aa9800720da7f4000a080006719950080501308a0009608096d3006d1c8012087cde7000050807008003710171308078080577701a9408026046474005408009d93243c4801e080682d000ef08060300890001c08069c5017238803c08011a109daa0800e08052270011d480d20828bd3000620803008000470be780807c02b7b800060800a4904806c85de0828a470001c08010080006b0523e0802408034a5007bd8801835c2c8000c0819b7d0004b08002080981500034c80342c0acc001a273ad0001808059890002c080300800bfb016d60801208051790009748030261b54007c0519e40014724dbc007e08000671df0c081ea452cf402f00800c6d0f7684800c15806c010c9729e4000806457c0046080098500c540800c080001f08004cd1a9d49002c080288107a470803c1f7a08003c72fbe0009a122bd4043a08220c30000c8801608005fb2522ac803c,
  0x930a4000f0080007f080041902cae100342ba778002a12c44400080dc294002808013071c8e6480d20f1c20002c0b3938006c0800649ad37b081d8081352f0000c081e6040e0c00da05a740038ea68a4400c8080ebb7001214801608000c5869a48800e0487dc008a0800e270060c8802401c0300006080051700b9cc801c1374240012080109d004b78801e08000e500f74480320801f9d0619b8802218cbac00421ef1e000e066c620001e02626c005a080032b024c10800406fc780014021dc00042085abb700002c80060331d0003a56a4d400ce098ba0001086b500015885e9100154ce5368001e08032cb0006fc80f0080383502939485e20807fcd00034880141284a0005808003372475f0801e08000a308005b3042c55005414478c0014080008305992c805a08e9f00006080b269002a5c800a0820cc50007b0802c,
  0x62460c008458143c00660806c8300027080684f75c000ac037758004e0804f910044048048085839300003c804e080a3fd00d32080203831a0082c1195c8005c75755000100755d00068079b20000a080013962b5e480380800293011e048052037b7800240b1510000e0805c1d002d74801615b088000e080006104601c80100802bf901d76c800e8f9f90002408003a90073d8800408002bd033d8080840803e63057378802a0d2bc4000c0805e3900c6e48008080038f006854803008026ad000ba4806c0fe93c00820800059080035904284102fc08163810014a88412080002b080028d2993dd02940a0ddc0032080195b004558801c6484e0001e08007cf00be44805c0802e03014f44801208039a10010d8802acbbf84007208051c1030bf080882248800014080017b080017f03c5490006b0ff2c001c0803d0d002f04805c04d38c00160807f79001e908014c91f880024,
  0x5cf2e003f208008290499dc80de08037a9043a80801c080531502ff88800c0800cf73be4d0803c08011c332df48801219dd9c001e153ac80032080359902d6948034080549100030c80c008000e30e95748140080947b010c9c8184080986b0001a480fc0803fd30075cc809808023590366ec8022418a28007ac55c2400ae0b26e670000088006080072707abac806640be30002408001bb02beb88016316c440018456c3c00ae09495001c4407b5800480800b8917c46880460825817001134802a08185ef000a38803cad7a800042081268f0003fc801e080003b9324c081700801307000f20814408001a503f06882f40802a73008c9082dc3ad798001c08c58000540800c075c770880120807243010194800c02814c00060802b3d0513908050580c70002e9675240018080058f003a14800208024790afbe0801cc3ce88000e08007f701249c80640800b470f27fc80088a09bc0028,
  0x807105000218804814fe7800420c15d4001608003d1877278800c08015c128a61080260802f5101882c802806ddf4009e1487780030080146b005fa880161f1364003e08003470054d0806005b9100010080024b013b308044026398002802257801a6080431f00a13c802209286801b20800fad002084803408048b900036c805008014a10015ec804e93c680003404f3680062080716900bd7c81240cdd9402c60800f5904a98080300801777025420804c080002b100003b064159003e05af8c00169503a001520802a550d72948202080d10300019880320800fbb003b5c803636c3f8000c020ad000280808cc5002d00801444f188002208015bb00161480300801a0506297c8060336c0c003608002f900fd6880b404ef60000208003013f470c803c03e58400d2c8968000180801cb700187080521f154400309a50b40060606f240036,
  0x4afac004e08ddb15000018807808005d12595488026080010702cf9c807001f404002608063c500d39080160800883ce64fc80260da818000a08004e1008124803008046c702c91c800e02a298003a080a11100675c802c37de7c003ab89968011408002d70ca4a080500cc5800016080ed7900111c85c60819be90000b883060589ac00240802149000fbc801836692c005808000b504cf2c807a0801faf0026e08058080009506c5708018080060d02034080063e3ba40048080050902837480629777a00046020b5c002a08008e980d480803e084284000608053ef005e88803626cbe4001e1a69b0001c3ffcd8000608361ed00051c80060801525006600812c0800e7d00e328822201dc7c02a8a61594048a18000174a7f00803e08008f900f56c802815675c00140803941001a84808a08016a900c7788046080015b00c9e480026428f80022081b0370003e4800e,
  0x5bc70001c36565800360202d4002a4b7c980060080085d396d68801e142e5400720803f3d03a30880a4080089f001c108160080062f41a690824c03547804803fc7f8011a0816f390002dc806c0801b830f155480480960840008080154131d33c80401f22ac000e4e5210001602f79c001408000ad080017f03f0350036080149f00d990800a0801a89158634803c08053810264cc80080822b830000ac80122b76900072c3329c00ea080b2fd0003b8800c0816c45000140800c08069e50009f8800a02ac84000817a55c0012080065300ca6080528f0124004a08066f50004a8807808001a508006f701160900d20804d8d001634837e0802051055bf883d808004cd00722880600bff08005e080039709150c80a801a0f4001219c93800540504f0001e17dbf4000c080100f0043ec8026080de0b000890803a0800acf0b57ac8012019a88000c1ec3000036,
  0x80a175000be080166bc5a4002608000a30339c8805a0803af300053c80660d96b8001c08015b502c5b080121f42a4003e0801eef0007d0805e2f32a40254266ccc0096082a743000a008174196268000a04f0bc003c080002506cf5480c6080001f080003bb3d301016a080668b003d24822608000c509cf608042081e07f00024c8006333ff0008c080006108003df02a449003c0825bd300074080823b403c0038a0ad34003a08011e70e33888056062d9400360e9540000a080020903189c802408003351ca2448086795488005e099b9400a20803e81000a388032026e2400be08017f3061c6882601202480010080023b080050300ac9900aa0896aa900007c80e23c2e8002040798d800c8063c68019e08017e101296480300300c4001c0802897000f3c8044027dac001603af20000e7d083c001008034e1000ec4803e0800257234418803408002090800233018fc10038,
  0x8056ad000894802c0ca12c00b210b378000208007cd002734801c0562d4003c05a294002004963c0042271fc0003c0327280004b0cc40006c025c38002008002d728de2880b214067c019a2d2d5000f408002a50889388018091ca5f00001881080800f4d002e98804408025e10dd720801c08001338a4cc8812e0809043000bcc819208015251f6ca881ae081dcf3000084800608000d30e7e40800e031994007e240f38006a07809c00060800bf5010c98800e080c221004874801c080e08f00081c804e0805551003d68803c08000a30178e0802a08010bb0a3554803846a264010003f954013a0803db5008588805408002a501208082fab506b403a2080015d16430880ae0c78a4001608025810abcc0803c08003130609788012080056500b274805c0970040046029220002a11f2d40060080375d022bcc807a08039e506c0988016162f840026,
  0x802f5700070883020808ac7000424802808035510053ac804a06d5d0000a26e98c004208007130342d8802c142d6000280839e0b0001b080127965b400740806689002f9c8072272ba001f008003f5005700819404a33800640805713000db0803210c18c0070249e94008a059a18005c080022d0df400803c2b04c8012a0497c400a20800c77002370802c0800b99111478803c2684e0005a0804ea10005bc828608012b500bfa0805408004a9005748802a08002b308006b900c6850096080e983000168800e081d3e7000db4816c080240506c60c802c019a9c0082578cb800321b92a400d26a4da0005a080095f81b05c806aabd45801ee08019ed00349c80a009d16d900000c80500805cc30003f480600807b17000b0c8006080486b02e870809ad66fec006808219e30000ac803a02f5f8007203ddac003808002dd0082dc80be0800c0b0055c881b208098810004dc8298,
  0x5637000662a2de403200800e5900a65481200800b290018d481cc94bce4001e080060d026cd0807209783c00480aa01c00a811c0f4001a0b3f0801f611a7ec001801a9ac00260a4396500001080280800a8100978080140281380096080ad53000314806008004c7047b84801608002ef01dc40805408624a900004880aa04f00c001e0a942ed000008801808105670002c8808408007cd0037f0801c7715b8007208017e1008514806c080045d00a62c8162037278010a01d9d401a80cecf4007408003fb1c6b14804809c84400a816925c017a08001070800373054ed90204080136d0d5a3080222fc724002a081374700025880180800aed00559880080808465000d78806a1ef9fc0002080002b08000713436410004019b48004216f56c006c080150b005634801e26b9e00014bea09800220807c3700186c80aa03d06000300b06800244,
  0x24c0c006c23ea1c004a1ff4a8006608002e713ddf4804276ae58003c324fb000221388c4000e0800935041170801608199f90023dc806808f776900005c804e08092a1010ad8803a08066610237e48036080074b1beef8800e5bc16c001e03c5e000460805125014f7c800c02ca240026080025f08008bf006e91000a083344300045c805c080201b0f49348012080067f0576408018a07e30008e55ad54001a08002c5023140800a08001d350e43480860428e004c801b77000ea080002b1b79dc81c811c04400240811237000844821c0802861001b8c80120ad018500000880460396b40026702d3000160803f0b00ec34803e4432880010793038001408010f1143840800408001a3111fd8801208006c5231a5c802a080009501fd40801a080006b080044908c5dd00040800115109aac80240a422c003cc9fb940054080175d07c17c80800b9f277000004808240da180024,
  0x110e38005602482400460801cb71011c08050080131901a860806c17dda800420800f17005cec801c0806bbf01628480300821b4b000474805c02ed6c00060a1b7800220b619c000c3c22bc004a08136f900014880220804d9b0143648032037790002e0801a3f000b1c80ce09f5a8001c0800a2101692080980821dbb0001f0806008003ad00df7080cc19ffb80682101f940072083f461000090802c08058a90013e8802e080ac3700273c803808028bb012a8480160868d2300006080120af97400a808039e500075c806e03f85000ae0b3314000a0800095032220808c073c7800580803161004308804a0800b99296cbc800a2e76d000380800427008fc08036421a3c000a0823545000fc080180816e8300279080060566ac00260803bff001328808218f6fc000809df7df000014800404b33c005a0809bb70020b880b408000fb057600800808007f709175087f6,
  0x800e9b0015c8809c080629b001030829815bdc00386080005302e67c802e0800035080033d0f6889006608027530018b4806e03de700006086a831000184806408012cd006ad4803e0e042001c00801d09001560801a3caf540028080b65f005ae4801a01ea78005a08023dd005dd480461986d8001839e8080072080014b0c7e5480b602f378004625bcb40012080a0d90021a8800e01d0d400520802f810059b880da08006bb09838480300802051001964805e298d280144080a229000360811abffb44029c3dcf9c0004083f1550002ac8006083b47d0004e0801e08013bb12feac80320802683010c0080180bec90008806864001ec04a718009808018d9001b38808e0800191271f5c81aa0800ae5008868800c0800259074f10800208003b30800517008c7500420800445007cd88048030508000c0800fb32d400080182910100024080062b004a088076080121f00474c85420800641010d488010,
  0x8188b9000624805003e27c00400800d4f02c07c81aa080151f1d7738816a0c308c0142080d9a500027080381cb860016c9452580092081a0230002b480220802afb004e608056069a4c009c080187f1f0c04806a08003e5474078803e08018e50d60ac805a0be8c8000cb306e000243e7f88007801be180022211d7c001808003fb008cc480562ee088000a32250c0006080232f007f08808a17ccac002008044fb000dfc80543834f400a0092d5cb00000c8032083646d00009880a00800125070158831222653c00e40bdcb4045c4a790c001a023e100030080015b08005cf01e65100220800c9d025aac806c0805eaf0236f48084080120d110a9c80323268a8003cd64810003c08023bf04e298801007f428000208008ad0043948018b82a6c007e080079f85b4e88004b41b0000a4080c811000188807c08000357565408020100003d51b180806c,
  0x8008f5006d38803c0801c55003de0800808217ed0002f0803c01b1580018c6066800a83b819800463a8aa4003e72a270003a08a38250000b480500802b2700166c802801acac00361b5f40008c0800d2b7b5b58802e0e84040014027074000c081e44b00019c80a2372b680036080134300403c803408002f906ed0c80cc08000a70206c4804408b043b00004480842c254404140800e5d003724828c338574006c08004450140f480561e2b58013248f9a400ea0216d00012914abc003a0800185262578807a114bd400101e066c000e3c2f78001e196f24000a080a3db00c6d8800603cf9c000c08023ef041154807a08004a3a71820804c080017f017b68801808046df00da28804ec8399400120808a35001ae88042202d7c002458b984001e08016e501ae5080f20805fe7000afc81f008000f112408c801809a391d00000c8060,
  0x6332dc002a548f70007223b08c000210f74800280273a8006e9b5bf4016801a75c009008004d545af1c8076020220020608010e7001dec842608045610017d8802e08004690214a4814a04dcb800062a61a4003025023c0006080006d0997e0803808020fb001330809624b3ec0010080085d1acb74800e022af800a60800c250088a4800e10000490bb660801072bdc0002608039b3000b8c801001bb1c009c05391c0036081eb5d0005d0803c17f658002c056c600046046a940042cfc7b00042080042d00693c8014082279900010480660f7fb80034080010d03ecd0808a0c785400e43748bc002c312fd4004e59ec6000c008035ef02be208190080007f2a600081dc08032ed00a118801c031a7001a42a8238023a02de0400680800d793dfa84804608045c7001ea880123e1d2c001e,
  0x6bf78001e02a964003a3094680002080d15d001514813c08004c707871481889f0fc405f2631698000609393c005c08023290192948096881a08003c080023301ff4080181104d0005a0800175012e24804c4ae7dc003006e81400180c8d9c001208044a5004fb080aa080406d0068ec805826f6dc000c05328c002c26c894001c08030df00aac480d408007cf002834807208012710137f88034080188f269a3080200f00b0008aa5a744011808266890008ac8018080a33100621c8054033a8c00140800e9b5b86ac803c08001bb008f3c80ac0809c5f001be4823c080a12f0004648118025b9c028201edb002e808009894622a08014081ab010008c880840804c0f0037f0805804fbc0001408001b10800445018db90088081798300127880180a4b98000e08038b700dd8480485766bc008a06dc78002a080644f024bd4801005150400c0,
  0x892a010000388012080087100b854800a0800869020910801401e508006c081d2790001908186079fcc035408394ed0005bc801211a6e800ac0800d2d0166e080603e2860000c0800c917ad528804e0800e6b03bf04803808474ef00023c80060803a670333b080580800e593c24008024080e879006ee881ca156fa4013e08b76d9000028807002e00800663c960c0018080003546761c801a08001dfac53e88010d4fe6800300800e7d0058088024080038f08006470065d1002604d75c00580800cc7897dbc802a08002dd014e8080263133b4008209a0b0006803046004d41b23f800e40977d13000010801645630c000c08002c509255c805c08079d5000a7c80400801e89001b3c8048b4ffb4006608356570000488030080006508003710b1919003608000a3077eec80726d0c08003c7b64b00018082bc00128080002b08000e33cceb1002e080d933000bdc801a084a7050000a080040802f050145088008,
  0x3276c002c7a51140010783e1c000c08001370800251018c0d003e0290480030723cb800060800f174cddec80520801f85098148807a08057a900b7648082091fb0002007c370002202ba04001a08260ef0004a880240803b53015950800c4a7b680042080c595001eac806608554e10002f8808a08007e1032c5480c408000d30b6754829008002811b29fc812408002ef12764482c40914f3500003c80260805873001d50804204e5ec009012a814001e080191b000bb0806a080b15b0014c4802406f5f4004e08006fd036b88802a0822fe5001284802c08333c0004080440b00b19c802a080048b0be230800248f254004208002830c06888034081196f0043808008492310002208005b300432c8014ce0a4c0042082c017000380839a098814012c083512b00021c80320aa87000280800751454d4080200800b0301f100803a08006d91ef7bc80660513c0003c08023950733088020,
  0x8000251e26c0800c323518001e1b59d4007008071fb000774807e0801d99031bf0808a0802ba903d2cc802a08001190a0938803c020c10005008295f1000af08216024904000a167af0024210e10c001c06c08400c00809053004bfc802408001cf08002330417fd00540805fc5000774804232f5e0001e08017e9003ec482e4080222b000fc481f60802e190a2030800c08012370e94788002080023b060cdc8010081210f00021c801808014a1002d8480440b9982d0000048024080009d1b7ab4805208009a901f3b0800c024f480026a1ffa4004008013af06c06c809208010030915c8804e08005ab0095b4801e04ed100162218c2400240800b5703143c8022120060002008005290033a0806c0801f9702fb7880be950f9403d208022e50b47f880720e9634000e0809a91000fe880285a9bb8008c0817267000100804008044fb00318082be4a14d4006864ad44004808018d1265a8480a0,
  0x800bcf11fef48040285e340068080081512b914809a161130001e080268f04887c80260800083c9b968800408000df057540805a02a5ac002408012730199ec800e0a3faad00000880220803e81003fcc81b208244f700040080960820b9100014c801c08002e702a60c81b6082fba5000750802c7ac738006a15926400de02a558021c080101f20319080480801c4b1009808140084ad61000100801207448c00b408000e503e83c8018080153d0082fc80ee080098f22e0d880020b006c002e080001f080032b0f34090008d74778004c0478e0004a03ddfc0066080771d01a900806c0800ec302315880042ea2e0006208064490004c48012082e7830001888022023cdc01ca0800c2505c9e083b40809bcb0036f8805a91129400960803eff000ce88034022a10002003ac300052bc7204003c08019ab063954804e082667b0002888078082157d0006d8800608212e90004148020080277f006cd4801e,
  0x1b2bf00040a878f00032081e71b00007c806a6e43a8026c040a600078019870004e04e9dc00720800167080033b016571000625039c00660a872800125f40d4002a01ee600018cf1870002211511c0042089d8e9000048803c080577d0007b0804a08009351062bc800a084ba13000048807e081379900018c80e00bc857900000481140275d4004e08266d1000098805208f8140078080019901242c800eb09e2801fea7760400f61173100010b991f0000c06d3c8000208001b10d91a48004081c2c70004a480140800a7b01979c80160800bb9073488800c0bb500000cbbd41800542accc0001801d4f000320a04fc053408ea84003c080122b00e9a4806a085908004e08042c500192c8020080023903706480400801d35057ce48018080094340a124802408098e30034d480f0070c1400120284a00026,
  0x80017519a21c805a0800cf70056e08342081560700294480b21f58b8003c080012504e00080740a0508000a06393c000e02e508000a08011c5005e14802a0238800062205fc400a25e7e180010080015d07e108801408029a7025fd08094080038f00b058802008003590066088094081d17700012080146083d80130031e78009c034560005657b6d401b408004811dd0e48504080189d02a0548038081cd2300008c802208046c90214b08024080b56f001d88800e08000fb013e64805e08024190189308032080184903c464804002c3dc0080082bc7f00008c805a08085fd000b1880e40aa2100024933ab80006469dbc001e08019c715590080a236cbfc012a349f68001208000c508001b707d095003c08006470185ac803808006bb00b0b4807e080012511c9208040080346901f1a080440b3fa8011e01a63403ae05f6400054080082190ccd88030175c380044,
  0x5e347c00f8080fc59001f3c82640800dc700ac6c80fc104fbc004203cf98001669fa8c00180801475004f2c80aa1d8f28001e080033504a0cc800a3aa2f8002408000b308001b122920100c80809ba100785080589aa7c000e0083200008e23a98400182300f4001824d2e40006080004f14efc8805a083fef9000144800208041bd001f40804e62c164030c07623400340800fef0dadcc820c0800d13003e14816e080064d0039d080120b992c01ba1ecbe800a20800ac125b99c80aa029c8000100800151017460800c103d5800500801c45000898803a1ad1d4003c0d8624003214be58006608011690030ac81da0a7b58011e01d754000c1901ac0024080813b00be44805a0800d2b015be880420801567001fbc8030080af5d00a25482d80230b4003a0800a7f003180805a08008e9045b04801a04eb680018089cf8002a,
  0x8003b9344b1c803ab209e0003e93d38401720800185113dc081880800fd1171190814808000b5101760816808001b7080059f0183310002080064d003014802e4493100014086174d000178816c0873297000030804808000831d36a08050080040974ad40805808002413e4c30801a0245440066080030106d1f0800c083504b000268801e0805585001e34808e5587e001bc080cb3b004f6881e008fde1300001880140821b9b00034080661836d40036102808002e080388f0272f480020996b800c609732400be080363b0547e0833e6071ec00ee0800779733f388144080151100f240805c03a8e8003a080771b001b248044080003b0dd504801808001fd00c934801e0853515000220801e080d6d9003464801e0a4558006c0800107016b108076092f7c002a036cf0000602115c0006080058100415880260801387002c54800c30e99c001c08223af00084c80260801ec711bcf081743dafc80256,
  0x8019ab0d0e4880140db7700036d55c240052080394100a9e081d008002a102ac80819e080144d0021dc80100809023001164801e0663a8000202e66c002208004a3121aa0804e066ad4009808029050024d4821c0800f4f00859481c8d6507400e85d999c005633c7d001aa5501bc00186c581c000c1a2f0c0004088bf69000024806c080024b01bbf4801e0821d3f0002b880382e035800040804e1900036080300800bcf933000801e080159b001f2c8072081f9fd0007208024080019900bce880122b0d640002080074b00343080120214f4000a08014e3000c4880b408006df00c6308302611644007008000e58cce2c807202b2d8002c6c8570008808000590577208152080160f01675480eea63ce00020088f92900002080d878d4f000480800107021160801e3504bc001c0801d5d09e07c800c02745c009003d9d4000699dc9800aa,
  0x8004a90031a48008080d53100170c80300653fc00100800a810145448014ab354400120801d1b00ec78832a102634009c02f02c00660800053048ad08084197168003a9a7874001208024c5096270802c117148004e0801f9704c324801c0e99dc0006080063d003cd880a836f7c800300800b651c5a9881380800133075c1880120803cb50112ec8036080170f019d2880125b05b400c80812fd70007b480160800a9f00487880ccb4cbd000ec0803cf1047bb8802e08002515f5104803cd244ac00c0080044551b8448074259dfc00700ca0440014081df4d0000dc802a080051b00dc4080881a8950002a13680c000808007c3206dac80482d29a400042dd04400541dd30c00a42f9d1c024c08004a31183fc809a0800d87008ce880ba01dfc401fe082f90300025880bc08108d9004570809c0b75c8002408007f700c2b0800a0801ef701c1c48012,
  0xc376800ec0800e3504ccc0808403e43801aa03b0140036094792900003880e408002bd25eef0801608024cd006384801208009250230a080440800251007c788022080050908005ad007be5002408000bf08003d103cd8d0002080892d000fc8800c080c0bb0011f080c40800209020c5880540801ab1001500840208000e904f2fc829a08074b90114d880140801d5d0129a0801e66026c001208bc63b000040801c0801931105888805a08005e7011814813e141b8801da08022e50018b480480801b2507419c80387fa0bc000c0804e910004e4801c08003a907e14480260805827001f78802e0800bb701f92c803801c64c0030081ab2d00023c801e4afaa0002a02051c005408022b700fb4480603b2e64001208515b1000040801808059ed0003d080340803fe900be088014028880005418e378000c0286400012083101b00011c8006080477100035080a6083178d00012c81ec08003597ff62c829008009771099ac80060802e9701a84080ee,
  0x8051a70003008006151704004a7578a000460a137c004e406fc8001e080de830042cc8002041798002a0800371051ea4807c92c36400d408000c50457cc800c0801fb50052c4801e080800b001d50805a089adc00b2083838009008010f1019d8880260c8f54027408012df01b2c480c208aec0036601cc24000a08004b117f460806c0800751951dc88044080aa8d000c80814409f4d65000008801c0814477003240800c025638003601bc3c006e08001a31634e08048080ba29001450800a1a598c0062080014b0767d880520800a3d028c4480260801945076828800a0ad334000c100001d2782748156046470002696f6f4034608013271341188014080373f00d5d0800407d59800140816e2b000100803a16e39c000c5d5d0c003c0aec3c004208000e54a36b880ea045c2400ba13d79000e008008bd00775080820801ab9012ec4802a,
  0x4a1ec001e04d180004608002ab009ad4803807651c000608006c503513880fc0827d9700068081200af3c000168a543c00480a803c00a4080112701e3a482ee08008ef60cda0800a080d43b00072c80242f51dc004208021f1007f80804e0dd0dc001e080036d006828802c5892700016080118d07c2b480360800445011208801e08072c701794c801e080467b0024c08018080019100e1908020082eaff000070800a02255400380815fe900035c809a333d38001e0800b2d19f674803c0800529992a548050080048b00915480101a13b4005a080015b97f59080a80800d01018a2080c04079a0015208012b90efc148016080019908002e3017d91403008003cbb94c3080b6080060d0690dc80a8080ab5b00be2480720806bdb000a70802808000c701e6008044084f00700020884b008bc5af000028814408003051addf0806401ae08004437fac0002808020e301a670805a0800fb518d10480060801de1075db08018,
  0x17000400c20800dc904c24080240aced2d000008800608004cd10390c8004080044f058c748080042c94005808000653b7fcc800c08024190011c4800c087f6c9000084802649152800d215880c001208010b1009a108040080003d080087103cf910012666b7c003e080155f018bb0804c0800883003a98804e08672e30001ec800e0bcd800030080521f000e60821601b79401d20fa050002a0806719023b148078044f9400ba08005bf00a128845ca21c200036080b3030002ac805a08006f75403c0805c256d18003c08000251699f08012c207340036149c000078080766f0014b081660800acf00f99c80020800175043340802e086b2c0038048884001e103c48003a08000ef08003970248650096080042701a988802608005ab08008bd0028dd005a5b736800780736b8003c019af0004006975000d808022b7022b008002ac7b94002a547f58029a080017f0f3584815c,
  0x801b050269a0807220e9ec0006224970003821b74000461d4e1c00200f343c006c08001fd009934800a08203cf00016880083d55d8004208103db003efc803001ca8c001e2ca968000608015f708569480060d3e40000604126c001604a92800f208006a311507c8010080011b080020b05060500360801997063dc880780801bc500616883e4c431a000200513e0006a08284d70000e4803e0800191080035f0176b101427df2a403ae08030bf000f90801a3a807c0030080402500101c80040800fa700b0dc800208001850800259053331001e0363a4006cb3812400840802eeb04d98c8024082d6a300060480180801181004f6c803a08001cf1cf8788038601ad8000c08016130017c08004080135d005dd880260d1d4c003408071ef00887480320804c61002060805a23f84c0040020c040036896b800330080067f0d686081462d112c016208015110cf6b08286,
  0x8016d9027930805a06d98c000608005991e07b0801808058d500afe0804a0808ab300181c80c60800125012340800a0808acb00021c800e176450000408007cd01b678800c08007451527f0801e0800463008dcc802a080035b008d60806c020aa800542a58e000120e324400060800c5f0074108060080958f000750805a08003b92f86bc80240800d550012fc807808002e300558c802a07d9d004f422134801ba080c197000a44800c08044f90215c4806c080116301a1b480480803fd300125480320dabf001020801e4f000df481d204a6b8002a080a2f7000bf4800c083192b00011480082bf4e4001c0292ec002053933c005408071f5006bfc80642b83b4000e0805083017bb880240813b6d00058080281ee730004e0802b5500069c800c04904400080800053708b0c80120801607033bf8801c080141b165bd080de11d99c010e0805a0102c6288186080009d44f37c84be0800ad900e8108208,
  0x800d1f103cf080420809e510008748028080605f008bbc80242854ec00440808fb9003b6c801619e060002a080103f0014f480c008058df0020ac803808002510910dc81180800abd09e91c80a462c63c02588d72040162080063d00373082d40802ba30081488012080147500272480480802683013a6480060457c80024c2b2000026160f64001677c9b8000807dcd8001c082a1130003c0802a08009f700d65c803205c108001008008e901048881400806f1f0004b8802a15da9c00283f9ef4002c08e661500003480a625eea000800802e1f028e2080288d34b0000e0803b21000634804801f3fc012006530c002a080089b007b108726179e1c0040860c94008c08018c100138480340a0dac005c080811900086c805208170db0004f880300803ba70004c88002080079f11d634801c08044a50006248020080f01f0024c4800403c26400022da7800058,
  0xc9928000408018c1000b10800e0b28bc005e0de1f8002a08009eb017bd4802c02188c004c080072745e8bc8024080677900047481100d57c404480800409469974800c082345f000294806608000b507f3f881040803dc90330b08042080c7d5000224803c0801ba70211cc804cbc9d8400080518b4003a383da800c80b853801a8080230b061428808c0802753089e608018080732b01a8f08054731a380060080021d0800233033f09005a02b36400060801b9d03500880046cef40002409978c100001880861fc6cc0036083b0db000200807e05b5bc004601dd48001e080429d001fbc80b420bf2c008c06fc7c00402fd33c0330080006d02e4948212081ee350007d8801e08067c1000b0c8004080094f2c34e48104907f24011eaf09500054080049d0067f8802a42d8840032159970000604decc002208006ad68ec80804208004fd0127148026,
  0x803a13003a1480180800829249e6480660285c0001e080031d344ed4800e0829fab0001e8803c09ee700040080011508006d900f57100ba084c7f5000114851006a47c00061ced50005c0804e53023518801c080510b0023a080440b2e133000008809a0803f8b00084c802a2c3f700024080184901e438804e46dcac005609974000540800a9300e968801e28aa2c000a0917f9b0000188056080150b045f0480d208004c70225b8806c080220900a16081360877753000024810a08008512249608066203924004608000bf051e2880321d5f2400040895dfb0000548006c46e900014080082750acf882500b0b9802c608018a7006e2c802a1de168001203eccc0010045b340038081825f0002ec80400e8cbc01504743cc00d843e84c0002033b2000520a4d0c003051756c00920863c73000158803c5dc700000c0dfb38009a299cf401be,
  0x80006708000ad08998102b80805d050010f083300801079004c9080fc0800f4f5f54688052080227300e25c80360812b5700013880500800397156c988046080080f00788480380482bc00ee080246b0067508012080321700b5a4801e815790000c08d8131000018803c080018509c8408012080b49d000bf4800c0e8f5c0042080102b003d80800c0800a614f37888020099d28001e03740c001605d9c000620fa80400f0082b2010000d48028080158f1bcc248110354bbc00be16f8300006019a64004a68f95001fc080028dc314b881520800557002bac83a208012df055690805208260cb0001448042080c59b008b68804a08002571a159c80a6080007f080020b070579003e35e24c000408001df37b6b4800e36f688006642d3e4000a085c51900007880180801fa5014568800608012d1003e1c800e02d310001c3e9898005ccbf6e000784acdd0000a01bda4001260f7f8007e,
  0xb3cc80070080006502f5f880de08736c005a080295d036918803e02278c001247f678002a0b99a4001813f7fc002a0805aa3001220804e08035d50037cc80c0080033b074edc800408036bb004af4802c0a5d9c002408011d7007444804c0c0e7c00181d3c7c004a08024d707d0c081262fcecc001cb6d65400200800f4d00192480b2083495d00025886a8085e180038080044f4096d8801c08005e7037c20801a080274d01d6a480a8b075bc000ac8fd780006341b2c009c02ab6400600198fc00321fa720001c0c9d980072a70514009c08013490da97c8036b5596000248b5a980014b7307000720801ddb0322b4808e08000a7033e7080440b9e58000602c554000a0802be700ef5880560808321000dc480d20847203000128805a08321d30003448010084bf9500012c80620800be90aca20805a9af3040096,
  0x1a99000123d7b4c004008008f901544482de080286108b31081bc188fc8011a0800a570070dc804097589400540370a4007405304400e22dfb100008b9f9c0001608049df0182648038093c751000014805208003f5418c808032080033d0e2c9c820e0803e0f001200805008010210034a0801608020ff001a7c805012875c0076080298700b7d880720802755000ad4801408795c01a2088f49100007881680804c0d002aa88002084fa1b0002fc80160f49c8005008083dd000478807c0612c00036080027706c2ac805c2f4ca4006410ca64001e080cbd500367880ea03d38c002a0801a11043cb080260808c530018bc803c5290b40046080ffd9000120804ab54fcc001e08016b50035b080246e3ab800ba2ea92c001808001a35dba6480ca052ad002be08004d50afe8482b8084d87500039c80682a028c00062187c800480800ce5008f4880a8,
  0x21702c00260d3d600028080008319ee7080080800d8d001ac080f60a546c011408006d3052f6c8016021d80003c168138003c818250003206acdc00062331a0001608a1dfd00003c803c0922d40432045eb800060800649005c94800813ebbc001e01d6c000a6085267900018c802c1d4644002a809af8001886a84800dcb639a0059402ca7800080800923207538801808009a9aad538800a08dc24001201d1c00002080068503a6f4800608b010002a08026cb0332cc804808007551ccb448054080138b08b3ac802e03d9380026080397d00d964806c031fc4007208002ef0074c080220a5cac300000c8096084bca10000308110080da8d0019f080ac082579b0003d8815cc25ce000d40a1928100000880460801ba700465c805c08a50cb0000448018080283d01cf3c8034480c9c0008049964007008b75ef00003c803e,
  0x3a19ac001803021c005a32b8180008a53328000c080020900eb30806a66240c005029fb940520080ef95002d6c803e080ebd500170080a6080110b026afc801e03be98003608379570004bc8008081fc1f001214808e21e5e0002c0804bdf001e688018081036d0003c8801c0ed4e0000e03af64001c080061f2f571c802a2e75f8007208002a502a8c4803808012df001fb480720d75c0008408000e50beac8801608000d3027edc825a0832780234080007f08000a70ad4b1004c08053630003a880260852de9000124802807ac040006056f70004208034bb007df4800e08064db003fb0802e08027c101d9dc809c089c4e700003c810808027c5093114803022de8c0044080016f08001f302a9f500288efddc0032080143300a730805e0811435001a1c837e147c18007408005570045d080300810f0d0008908030080023b02e310801608002d700b6048050baabec0376067a880126,
  0x80f04300013881ac08cc40f0000508018bab7a0001208307c10004348012d124c8001220c21c005a0800a31025ac0801843bcd00016080020904659c80ae04a8c8006e080020b9f51d4800608c3c11000020801c08001250fc43880380e99980006068b340024141b440012085828500008080340801fbb0007f8800c080016101200080a8080004708000670cdf51000c08902c90000d8813e080007108001c9084bad01b2080215f00299885ec0800fa11048208044080775d0002688010036f4800360844bc000e08009550290b0802a0807219000524802e08000e50800373037501008669eb34001254e95000d211ed6c0016180000d5448008026084c2ef0001e4801201abd00046aedbfc004a030970007c080028d208f98801a080125300826c800a08fb6d1000030800608002a100d7dc80300999cc00020800aa902fbc08066042fac006a0800cfb11f520809c08010e70062b881dc81d99000fa,
  0x3bfd0003e080016108002dd00cb15039c082fc9f000304816008000d3080017f04833d005c083a32100046c802406d3b4002a0804f85001b5880b2080cf89000cfc80025bdb0000480800f29005c5081c205d0bc001008222830010ec8048080b567000fb4813a21e278001c301cb0007e0802c9f00831c803c15ed6c00180800ceb05c9c48012081fda5000f78806c42543000ae0803d7b0003b480380803c4f02b21c802402f3bc0270080361102ebec83220800b2900a4888054080035b08006410056d1002c0802eeb000d28802410000bf04ced08004080075102b2a880140ee9c0009c082eb8007c0802e390606f0800c08008bf6c4b48800c08065210053a0805609d18c00542984bc000c0800425004fdc803001cbd4005a5d19600082082c225000054817a08000ad0800449078ca9000e080c34f0005cc800a0803e41000be880d20847a1700015c803008016af024024800c08113e300318c818608001150167d08362080ca3900026c8232,
  0x351c48002c08176f300053080062785b400040801ead0158dc800c08023f300abcc80aa096410016c080042500f228801825a0b800c0093eb800080800eb9043a98806008607fd000128803608005570a120480dc08003134dd594805408000974cf26c80fc080163d006ec480ec0206d401421097880008087c0800589f6c78003808013d9003c38806c08003b92d58d080a0030c30002608005bf0f23b483360803b5f061f2881965fb25400200800d4f24700c80de0800053080013d36c011001c08000e504fe48800c029940004e13b0b400da031ed000240d0fd8005408001e7641f0080520294b400780800edb08f64c80120800a9914c118802a04f1640078080008b0f59c481d60752d8001e098a8f70000148070080095901218c805c086f75100016c801008008f918ff24802004f2dc002e08020ed023b08804801ccc8004e080025707bf6c800c59df6c002a,
  0x27558002c088160003c024cb800700800a2103eb98809604c37400180800bcf011de480562b3cc000de081048d0000ec814a5ebc10012a08006fb001fa4824214fbd8002a025274001e064bb800700cf498004204416c001a1111300058080eb9d004440810208016f905a99c842608d7e0300003080980a4e40000a64806c001a2c1398008e08001bb0dbfb480b40800c91015bc48020713df4001208005d5002a508048027a00000a299d6c00260db8e000ba08001af03049c80360801ae3025840804c080e521001c6880500825cb700074881180810e07000e5880900802cb30419e883780801aab01e9d88054085873f00012080bc0a37847000008819c3ef1300012080040f00e4b480140b095c0012ced88000540801db300221880780abb959000008801e08002390403b4802e2d951000906129300026244b74026e,
  0x80467b0097a4803e08acb8001c0800e8700fe10802608268610000d480700801e8900288c800c097b66300000c805606256000d60aaf4c003e08006df005b88807c08005db0b1840808c0800bcf006548809008355b700041881ba0803b9f05514c803085c2b4008409c982f00000c812208002c508002f9019139049c9c6c90004a05050c002203448800140e4ef0004e080016100dffc80b2215a9000320c1277d0000048022434718000c080f40d0052b0801a0a0d840082025ff8006c0801ee3000de08032101074014a15d0e80042049984003a08024430201f080e6080036d159af4801607a3e80024080012500d6b08110080063d046610805286f634004a0803a6703df28809a0800fd901c5cc8006080553d000f488096377ff4004208009590a3d288162083cebd00006c804a08073e70003d0813c082b3cd0000a880de0801229002f1c800e0801f010073c080040800f292add888060,
  0x3b0a80010080238f005d4880020800e0941ae14803008021fb0246948004080066500cd5c803607fe3000d4084a4590002a880c68afae400b40810f790000d4818c08037df00078481e601b170035a01e6ac00b4081520b00056c80de72fcb8006c080016700bba080287069b00072080e5cf000edc804ea776f00032061a6c001803bfbc000a0c7818003099613800809153e80004083d65b0000c0807808023b100d8f0803615450c007208000ef080020b03ff010024080010f040c08801806dcf80002080570b006eec8006080eb63001e28803a041f4c009c7a958c003608006fbcf4f20802408001cf08006f100c2b9008c08511db00010080fa61827c04dc081be650000bc806432a114000c08006a3006504808608012c1001fe8800a307a7c006ca33254002608001910094708048110f200052080b08d0081cc80e603fad0017a0273d4001c,
  0x8006413a6740801808efc2f000030801208edc4005608009ad02794080180800be900e230800a080206912038480080843ced00049c800c08190cf000d7c803404db8c006808007cd60a42c867c080142f08c4cc814610397800fa085b0c00440801183009004801608016ed029bb08030080061f0036308032087600900004c8030a51b1c002a3017a8002a08007c900226480121d2480002808004bd020bb0800c0802ee7000c48803008024bb017a788006b64834007e081ca210002108026080854f015bd4800c0803c9701083480300bd8da900000480460806785002e20803e082e6190003ec801e813578003089a83801cebf7a3c03d02c21940062078d2800040836077000840835a02538c003e2753f000700800f0d0014708018080000d4a40008018130f500066182b5c00500242a400280f3e0400148d7ec4006005279c00660a0a60000c,
  0x80a44d0024488032080113900739480a008018d90209ac800e0801e01002c18816e11e084008208004fd003258806c05d0f0005a0800fa34213ec80620800823a93f5880640801ad704ffb0802a06e994001e5a0480007a01ee5c026811ccf4017c080009d08001df03382500ea0801ad5001f30801020f85000627018fc0064220aac007e080127d00a36881be0800f6b1ceae4805a0b759800a80809e95000598802808f568004808061b5001158804808008f513eee880260b00a400585b91640086080a8b50005b08118080004708002a50586e1002601d1dc001c080005303c9e4800e08007f7012f80803c08008bd019fd8802e0a6151700000c864408020c5001a0c80105f6604001808001df080022d019b0d00320852c7f00017080fc03d348001c083640008a2d3084011a05e878003e07901c00c6044810002a0bffec001c08006f100354c8008080099b001d74800a,
  0x4cd28c001a0800dc9080b78800438bd4000069fc21c0056080010f01614880484326580016086d0c00bc080ceb7000724804808606d3000194800a080118d0403b08006081204001409fe0c00403a1154062a08001b72c27888044080d97900046080581c965000d40800f29010478807c0b8410003211af3400280802753000da480ea1c9c980132080082302a3fc8006af6ab800020800eef001e0480609fbf240016034ff80086080028304b0c48006080050b52387080182418e000ae5a7264003c080332b00dc7c8082086928003642afec001a080357d00567880ae02011c006a080aa7100af6881f408129d30002f082d6084845b0001b480300813c7b000a7c80160803df305080881aa08007cd0273e4803c08000b313806c801e0800151042f908048080079dd1a0c0805c428b18000608000c701aa7c804e081a16d000860804808000611858308004,
  0x808d7100023480500800ab50358dc806605393000281cdd60001208054eb00144c80680364cc005804815c003e0b078000120ca1d400ee0800593075480809c093175900001880301b9be8000c08001c9080030101eb11001a0807d5900e63c808a081a8c3000dd880228dd464012801f1a4003408034d300128480ea0221b8016e0fd5fc004810000656f563480500808d41008e9c819023604c014608233b7000100819608008f5097cbc801e081952b0001388008080152b001858805a3a94fc00a2081a1470000d080369b1e0c002a080254b0147d08022080016f2e08b48026080116f07aa40802a095fd400760805c4b00030080d264397401520c3b68018408a99000e623408c0028037b84006809336a3000034801c2060ac006208070ed002f4880880800b3f04bcd880324307cc001c115e2401f20701e802b4080028d008630806a,
  0x82462900007c8018c5048c0036a325a800160d2d2c00320800907a65aa8809a0c32f4000e080017b036848801064a508000208021f502542c803c0803be30014b48016080bce1001260807e2f5f2c01803be16401f2080001f08003d70df201009e08038cf01765c800a080005319845080746b6dc8001808006fb00272880184cf948006c0306b0005208ac23100009c8026080016f2c61e080480e2b10006c1000061256b3880d008000d3080022d03e92903ba080392300042c8002080006102bb2080460800f0b00318c800e0801a17004d388018bd50a80012080019102236c801208018ad0086008024a3920800040800e7d009810800202ab5c000a2c62f80014080eee1002710805808000fb0800209056ac10042072abc0068082947700054480b43013cc0106a979280032d5091c005a208be00046080014b21d734806e084c9f900039882b0319d2803d40860391000290800a,
  0x899690000a0428f400360801e8904e4b0805046ed900070046f50004a2346bc0022080050353305880840801dc508d270800211d274001008004493ff7a48014088b21f00007480640801ab90054fc800208006b9002fa8801c47d720001a05dcf400760f18c00014080293f002bb880060800a6f9cab64805e20313004ac0801d870066c881920b4514000c2d86e4008a9821780040081819d0001088008d0c298008427c050004208030fd000a3c801c0f057c007a03f3e00064081d5750009d8810203a404000c0815b330007bc8084080374f00417c80425d7710001808010f1001140800208352930000ec8018089d5f100001c806675f94000a008001eb2ea400821c080003b08000650a66f901100a6bb49000008817e0800a1f00414c839208013eb006098802836f43800960801b730031a48002876c980004080370300060080300800dd30022e0803e,
  0x4d5a68006a08000ad0386ac806208000b30147b080c408000a32f5ae881c275618c000266bc0000480823959000bb08052081ad5f0009b4804e022d10001a1455c4002a080268f029d88803407c2c0027c8616a803a225296c001a0800da301e3b0806003bbf0003c08003f10d2fc880b40801669003e308048080c07f006b608088080280d0178b08018040e6000080804735013970800c0800ab589fc98801e0800d3f01067c8024080033700a53480be01b52800140819759000a308022093033d00000c812008002931d0394810e17ee9000260ce2cc001e178048000c12df900016083ba4f00014480329179c000100800101080015b0541e1000244bf24001c020acc00c2098585b00002080120463fc000c081c1b7000d1c80e208007f7003ea08024080291100bda880260800fb508241480486d6a84035a0413780406080069dd571dc80480efa84006e,
  0xc2fb5c00140800305007e348180607904004608210730001b0800808009fd008f2080042bcc6800140ec3500010c5823000180803ae10152a081fa0da534025803d8ec005e2aaa4000f8080da3f00061080467211dc00240aeb4c0042104508000e083660b0000ac80100375e4000e0808d85013360800c080247f013448800a183ef4017a08001990d1a008018080524b00129081c8080259d000cc0801808004ff03ecd0810e45273c0056081070b000ec8801008015c10acf68803808017270061588036bf16440036081c8a70001a0805402f8b800100270a800360800065080045d04f0a5059408003b3007b84800e080074593bd9880180801093000e78800a0842dc00020519a0001808008c300dc10804209089df000014801e08054110163f0802a0b47040066191c90008208d301500002480c2041368007279190c0058140eec0026,
  0x8006c502292080ae080169f00f9cc8024080312d0502bc80a40803f0d000524835a0203c000520803bf505abdc80960801af3029730801a08000bf0849f4801c08022e103afbc8050080205f0024448006080214f004fb880940800f592e61d0829608030d700133c8040080003d08002512257ed41a009210ed00001c80a61342c8001e3dfdc400360801a030072f080382a0da000400801fe70662a08014080bb5b006a2880060803c2900274c80300c106d500000480180388fc00ba0505e80022085b61b0001bc802a0800e8f308fd080e408011d72999e8802a0800b2d004aac800e21e07800660305fc00341a6d84012208005990d3ba0822634ea4401e6037098001acf1dd400763dc78800446221e0001e67e184002a13ad10002408068ef001a08802e0801cf90b72ac809c08001f308002a5013d1d0026022988028e8748dc00ac809c1c006e1a18d8005a08045f500c08c8040,
  0x800fd1000ee8802c0800e570020c0806408002b3957a98804808135e9000708803c252e70060808e842f000020800a3b8bcc00082a60940034080aee900af5c8008080280d01a9fc804608158c3001e488008081885f0006b8805a0829d77000c1c80341dde4c001e080006b080010d1de351403c08abb800240878ca900015080200800115093df0800a439e3c0026034a5000880804e790004e08008080a6c1001030804639ef940062032500000c0800ef901e83880a8153e4800b805e758013a3fd3e4003c084757f00004c80dc8a227401e214d5c0001608174eb00009c802617eaf800be0809ce30006cc809008023c50062c482120804ed1001fa8811808001b10800347011fe900240800593133e90802a08002c50e7084806eb81ae0000617c7040040080172304890c8032080045d00a3f0801e0ea694003a080011b67e6c0806c080076100292880020715fc006608017e1008078801c,
  0x80848300539480a8022a4c002a7f803000c004695000129bd15c00b602662000404b9c60000c08040b100043880362a2f94001e080058f056e20801e03de540036cfaae80056281e7c0094090c9c0174080018d1ac5ec805a7aad380072080162529d06c80b4080061f00ba84801a973348004208000c587319c8030080264b00505c804607cf6800060804ea10026dc800e0801ca5196010802802e620013808003fb6d2f9083986d5880000c080c989000968801008000e5126048802c01bd10004c08001df00e148802008004c10067e880220800d1f004ecc803006ce4c0032080dcdf0015d0807893d2e0001e080085d013d3c826a08144e90039d080d2124b5c02440802af100201c8014cae3c40016080336b000630802a080051b0216fc80260802aeb014590800a0b9a24001a08007cd006698807c02ae1000060806485007adc8006,
  0x30478003408005d500e1f080b683964403820800295031ce080080806f83010d90807c0884e80006081545100018c80180968dc001e034aa000d208001cf82f04480120801279000d9880b61c1b9400880be554009072e31c02b808012b9020ab4801a0820195001268801e08012b328e464803c030514007c1d96f4001e0802077020cd0804208002ef03239480364767c00014081a543000328800c080177b027100801205ab0c0036080469d015e9081a408faddb00005882b80800115080020b0cb5790036c9219400160821e0b000660808a3d57ec007813a96401340804d3301677480f0080125302bda480de08019990112b880f608000bf06360480360801445029240800c080c101000ec88058080f7bb003498803e0b2bbc00d008032d10025d4802404fa34005a9ff4e000480800a99009510802a08009d906abb4802a0804c4b0003d8802403d4a00014084bdfd0000c88052,
  0x80c9110029b881e0080052722cd88803208039eb00071c8046080e08f0009d88054080072703fa808050080109d00256080540a8ed800ba74fe7c0030080d4630013dc80e840ca6400440800dc90018ac8150051fdc000404565400f008464b10001bc816a0804b13025390819008004cd7bae90802643208c00e80806971003e04801a080534b010cc0808e08013270029ac802a08002e7182f108038080a7450038e080e4080b8c100171880700800277080042d00caf900720c027c016408de6010000648292363588004a03112c008210e4500038019ea00004060df8003e0800419009c348040143fdc025a0802197004a388030343bc80004022440003c0f7e4800b0094d3800540cafc00084080024b027f0881200810217000bd88114188a1000040800b5d2a60a880020819c370012a4804c080be7f00012c804ea5db90001a08016f9021b6c801c08001330345cc8056,
  0x8000710353d080c803f2c001b00448a000100802033075e4080b4a99bd8057655d04c014c0808e63000244803c13db34000416ad2400260800283006e0880420bab3c00220802273113ac0802a08020b100e70c80080ef924004808005810a6bac806a0800223047bf880441d93f00018022e4000849ecfa8004c08004a3164220802008006f70942e0806a02c79c002a0585480144080044364cef081709da77000669b44e401f208003c707eb6082860800397025254825a08be20002a0811c0f00023c800a1d21e80030080062300d638800e026e840022080637d002118800601e1d4001a26937800ac0863869000060808a0801357024a2c80fc437e8c001e09ceb8001a23309c009c7fc334002408013070045c4804008020b9031b9c80060800c8962932880200ad78e300000880820802e0100089480b415d9a4008a,
  0x80058102f19880700d249800560802753033ca480360800c83001b2080d2062b0c003a082626d0006188078080a5f7000258800e080152500236c801c01989c002a08002ef0134d0807437020800b40217a0001e8ea24c00ae08001e7056d68807c05e3b000a4080064d0b7a7880820e2bb400c608007570023288008085529b0000388324024aa000160808ac10005948030b65c44000c080026b080035900750d00eaa18ae8004a108134003408000b5245fdc807e08a39000180804b0d001200800e0802b13000a6c8066332318021a1adaa401b8a283cc002e080031d117258810e2697cc0014080023b080037700b85500243a532c00762696a0004808012cd0013b0808c080049d010bf8800a22e5ac003e080085fa82a5880e225749c00020800ffd000fa0800a05454c002008c9f0b00003480240800f07021c348006080745d000f5880360a45fc005e,
  0x142af4005404b86400360d3a88006c2e5cc0064401e86801c808008a500f3e88028329538000c0735c0004e08027d1000a14802a08005179ac4d0800601f2240018080013906d9a4805008013c3062abc801e08000830444c8804256f09c000a0803ae501b36080782e17f000060805fd5000f548012080003d15a800815e2eb17c001001e33c000c08000c70aa1cc80620808eeb000ab8801e08031270023ec806a01db08000602bf5c0002080782b0015f8800c0da1d0003a685b54007e080026508003a9006a21008c238be8003403d860072037d3a000080815d8500275080300801df50dead0805a080b1a900a834801608010c1000db08042080101f0021cc80360536a00012057bac0012065c88001408002cf010d5080d60801d3500159c801a08001af00bad080040800529018d68802a08203a10003248096437d18003009c3180008,
  0x8763390000288094919f8000140342e800ca0b68140036746e080012238fa40044b058c40094403074008608002c508005e70079a9002e0900fc005a1558f801040b84e002140835017000168821e030de401b6080080f313df0824409d2d8002c0d97f00018032f800028080016103e07080720800f4300246c801e4655d0006008002c5a1ea1080b60800ddb01384480520540c000060800335103cbc802408b014d00002480120895d010000d8803809f5c8002a0e64ec00c0081cdc5000094819079fc14006e08018c7000b78806c08005ab07cd30807c08029f30703088036080587b002754803c080206900b184801467c414000c08002b303c85c80f01aaff401cc0802b6f010c5c80c207bf08001c35bf200002080268f00988c80361b1fd0000408073ab000288808c107ab0000a0800841004d64804472a40c0004,
  0x19efc00120800e753f54a8802608004434a4b2c801e08469a50003b080480801aab00230080180830f790000d0805e080009708000f101cf8d000e0458980016080074f004884801e08004070037b08108080061f0073808060080010f055ec082a60807ba90059f4806e08001c90841a880120802b3f000b2c80040803167038394812c080ed410005f4805008071c9001a3c803608006bb0020d8804808047ed012d1880840800a9900581080e80a836000860800e3500214480ae0800b57904d088076080094f032d848008bd3b4400662f07b00118602ac0011c199dd800222b272c00680ad3d4000608a65800c4080017b08001c100c7e10018080038f21a530805a0804d5102d20480925d05f80420080062b013718801c3a9c20001808006df0099f0800828ee2000720dc16c000408046df012b7c805a1cce000056080138100186480fa521ee00032099cf4014e6058e0002a08003e517d0548032,
  0x39e0a0002608003ad0053a4801209d2b000700800d3d33111080de494334004208003a90089d0800c0800137066bb880140800c6d0ff110806a916d0400ec77f29400c408009ef0051cc81b6117cf00020080181302afd0800c10c948000c0806a6700070080a8080c0b30012d083e8098ca000bc1dbca800220802c8701680c8122080008901b2e0800608b04fd000014802a0803509000b80803008016f7187720803a0800e273be794801e496b9000180803cc7012240805608000a77de684809aa5eb20006c181758002c0e86d00060022f1000220355bc004a02c8b8007c0802e3f00156080b63d6c04001e084ea80040080010111c47881800ba648051c080a6bb0003c0805c08001df08002bd032ea9002a094b9400a808012fd14e334801208016af00cbc0807805ab9000180800d55017e60800608100b500260c80842dda44000c06a994001c,
  0x2d31400360805d1702a410804051d5f0006e05e474001c363d8c0032cc73d80058028968001e087b23b0000e4805a080052901465880d80b4f48005408413db000420802a080038f04f2cc802007366400060805b87009e00805a0824c1f0000d480a201efc800f434e4e00216080025108007bb00ad65019e0a405800507c63b8001e04333400ba044a0801a4081222f0008e0808ed1e49402300800bc30022c4804e09d252b000008802208002650126e48014080431f0011ec806608005030cb150801c0800925034758805008bab11000088806a5074440060081583500080480080946c95000034804c080276b011874801808033470018e4800255eb18004c0800b573dc4d0800c08034ff013d88807a0800dc900ac0c8252080035f01afc080d603abe400420801223001530804a081883b0001fc804810fef4006a08477e500007881e80316a801aa10ebbc000a,
  0x806227015b74800c860e3c002e07bde000660800df30042e4806212a610000c3576c8003c0eadc00046081909f001884804204c230002a080c4bb000e4c800c256c4400804cc4e4001e15e848013604070402c4031d04001e0802b97024fa8803208052e50200cc80480347ec004e08003cb01f828807c74931003ea0362ac025806a65c00260802ba3007d80800c0801d210c97a8801c06a890004208010fd12cdec804a08067e5001b9880060adf6c006665e3c000040e4c1800060800bfb7fb264809001d19c000e15aa30003c080bcb7000308800c080002b0e0060802808003df11265080021d1874008aa8bfd802980801b5902e0c88314a5fb20016e3ee9fc00b40806779003e14800404107c00660800685019ab8806c0800a670018f080200800293006050806429194801820800ac101b4f48054,
  0x356080004c0a7328003e14afc4001002b884003e0cafd000340805e7501e79880d214fbbc018e08006d9003cc88016201fcc00a809aefc026061e2740252116f38004c436530006808179e30018208010080092b0216c080368a3474005c37e184002899b52c002c0fde0400102e0f44004e911da800c008ac69100004880b00804ccd00c2d8806412b79000260af06c017e866e38000e0802417002e1c800698c560007c098448005a07ed8c0056083fdc90000c880a80800199013468800a05073c00060800bb70da5c8801808028810186a8800c080303b035bb0800cc984a8000c080065302e7a0809c040038001209660c0056464c98007c01b2a0021e08e1c4f000014838269bfa0004a348224003405834400440817a3700050c8046808410015e,
  0xdd280001e080089bd352dc80789a1874009208b329700005080f00805e5700113082d408010c108b938803c9110100044080019946eb38802e0800ffd01f8b4801a49d468006c0804ded039a40802a08007cd002744802e08003d701c2f080c201e574003a041a4800060800dab011b8c801e028170012808001c1008500822e544d14001226f480003c11c038007c0800ceb81f63080360800d1f008f4c801a1df5d0000a043f2c00320806fcb007a68805e04c59c00846c71f4011604d04801da1322ec04de08001330181f8802a0809f8f001a7c800c080017f00e7fc805a8d0f4800440800cfb0019f080400800d8d107df08006ae3d8c003e08003c7030e98804e06a5f400b8080e17f002ff480300803ed70006fc80ec0f4d9c00ac0800233079eb48020080105112f3d4807008a771900009c802c9bcb1c00a208004d50043d0808e85284c007a,
  0x23cd4c001812d5c4007006363c000890e33c00708530a400081e1ec4004608b154100006080360803457068b748138080009708007db01d8d5002603b4f800ba37a5c4001808040df000b5c826a08000bf0c9040808408000e31a65b882f40814d550002908064080049300aa88802a080365302c57480361e4d28006801eba800ac08003a100aaa08012080160900d1dc803208002ef00ec988004028950004204065c006008075a7001a3480300801f85000dec80200801c3d0011ec8060082b6e50006a480460807825003de0822a06b3ec02e0319a34005408931c003808005bf007c9c803c561fbc004e4cb7a0008e08016d907f4f480e4080a7650007ec80020802bcd0288e88046080016142156c803e08003770093b0803a0800d3f00477c80140802903000d84801c043944000208003b31ac4588004082475d0005708122080b91d001634800a0834cc30003a8802608018df00af848016,
  0x800a7f1cc1d08018554460001e049434000c0379a40062080195b0a9dd8802e080025900c29481a6c1732000be0da55c00da080118d0014308084080dae70003e8822819ff580088080090700c528803e08000df0afe74800a08005030058988066080281f012b34803e01a4b0015408001d3038b9881b8080abbb007ef88102138ebc002808bfa1700006c8048080e91700278480360836a690000488032080878500272c80600801d41013e74801e1a24c800460801ae313fd04801a08002d702c948820808016f91bf7388188080e915000d288064acd4c0001a1929ac000a0800959002bf88060084a5d500010882a60806bdb000234816a778d98001e0b77240028025e24000802509c002a10000a3156d588018081331f002638802802f988001e08005d512bacc801408109f700019c807e08005ab0f1cb880e408009350bb00082225ce2940040080615500222c801e3405000002,
  0x39e7c0032080075708fd6880b408004a908005cf00424103600801f85001000830004ca0000c608028df0006a481021d3050001608008bf0d6074801808008ad00b8a4801814dfb4000c08012df000bf4805c44354c0160022d64008608000b508001190168b9002e28aa84001a089c2050000288028080a59d00c82880501b7a38001220b33c0004083d52900006c8006b272b0001e09235170000248024080b70d00b664802406bf940084062cf40182b998b801f06bfa78005410e0900020080031d080052900b8110018081df1d0005c0804008017230024c08014083db2900005880600809fe500029884740800373012d30816e06034c0064080015b010194800e08006791512d0801c978108006c12e760002008001fd00a7208030080006108001a502c601008a07dc7400e261dfe8001813c93800200804d4100aac880043874b000181030800042088520b0001148036,
  0x95a09300000c80aa08002a15326e882d0025948003a0240fc0032080b8a5005ef08046513b9400bc08000490504c48004021bf400260802a6b0089388052080013d018b04801808936c700005480200b4dfc0094080b8850031bc800c08009491264d48050080e5850009ec8052ab1d40006c0800be10131288170077c9800227f88dc03120801c4b0058e080360800d0300b39480140dd4440034081ad4900057c8006080033d13ce788014080097700659080480376a002c408008297a57d88082080348b00648c813a14f7a00024080224f033248805806d8d800060803a2b00978c80781f4a840006a3b060003008158ad001980802403355800ae4d322c000e08d90db000040803c2b3378002409a400001608004e1002e2c80180800593bdfa5c80720800649052d40802c35f158006c0804045002990802808091670012c080301083600006092a84900000c8024,
  0x8048e501659c8122080017f0c9a58800a080027708002bd01143d00680805a7f01a6a480460801093001578801a080040f003934803c477a7c002405f7f400ba4f23b0007008068710008d0800208002815e6234805a08007c901bc58809628871c012c343b4c0028beeaa400420817249000960802a0b1a2c004e0800cb917ddb080a88843a000e60800dff00211481da0801669004220806a08413dd00015c8104680f5c023a080d6d90001f082b808005f30032e0800401f48800180800dc70137e88024d37a60003602994c00aa0803b530125e0801234a954006408003d7025bfc808a0805563000ba080180803a31007c50803008002cf0357f08098a0e4a0002a0ad05400042614ec00201fed34001c48de0c00c0084de9d0001a48012080102b00d6c880e00a2b01700000880f008006490f807883a8081dd230001d880220801dd700bebc80480802ab90035c4803c0800c5b38a72c8078,
  0x80006b08004c10274214012402c24003e027c40001208060370007dc8052921af8008c3f5a200048080c8e7001a3080280800293185280803e1685d400b42dd2040006087d971000050802a08942df000094801e08032b30080008012587884001e08009eb0ce0e0803a0804c4b0026dc8014080028d0065b48010b53be4001212dd400008086e70003c080045505264880ea01d9e4003a0807e61005d30809608043a501b00c80300c2f4c008c0de0940124080a5290019ec801402621c000a080c811000b8880da0800abd009344801c0800e3509e6f4805c8bef3401e408011a70174fc802c0800dc70817e4800a8c7b100090019ad000ceaabf6c00720804bad0109d0803a160a1c019208005f33ce0e880f8774f98001207e3140006bbb7880040080037108004cd007459000608023510467f480e0083f38f00014c81420807b8b00061880f027d878031e,
  0x52e2c001808005cb0145fc80103f555c000e3d77f80058ad70d8001a7f066400ea08007cf020cf0803001b0d001620807e470008ec80ba08ccf80192adf224004608042730020e8803c08019fd0023108042080153d05b8e4801a0805003001d08806402e5f003b001b110003c080e219000838805e082127700006c803c08003c7043b6c804208002dd5d0ba080c29acdfc001209a26800180a526e300000880c4ae81c000300890f2b000060807e3c0234003208002bd08bc0081e60803a03000f8c80340800d4f02550c800c080109104b9cc80921d2c70001801f4e0000a08008e124285c807808009d90f653480240556a400e408634bd0001ec80b008020ed001f948060080540d024a7c8040080010107f074801a080047f0076e8800a60e85c002c13af3c000601b800004604511402101bf1bc04cea9a5f80090620a18015c,
  0xca7361000004801e162e800010169aa00018080380b02271080622878b4007008013690598a48050080d98100167c803a0d306800300805ffb0006a88060034ae8001408018770d4110800608009d90a46b4812a112f50003e08419e300053c807c092ac0700000c80264179b0003c080616f015e08804c08141410009008050080bdbb009b60800408064a30009a8807e08030ef0098ac82820800fa13bff8881f808003350a8498845008006230107b88006080b0410001d4802408013270080ac805a080051b0102c080020802e0d01533480300800151080049d010965005208f422b0000188032039e9c001e0c54f8000613fda4007e0e0d70001e080010702a52480060802ab901088880120803f91006044805a080401b0007f08054080071300b588801c0800065091f5080626db20c005208181f700034880ea08051710013a484200800095080024b01b4a5000e0800c5f4fa618801e0424e4004008001dfbfd1d480ba080152b003dc8801a,
  0xa0cba4003001aef400160800059049230804a4f5afc0034170304003e080161b005e78800a08001f301d21480020800edb01688080641384c8006c08f1af3000060800208014bd07b344806008044450114a4823208025cd00af38829c080035f00758080649b98f804aa27861c0044140144002a080d6e10002688018040d38004803bb28001c0810079003e70805cc25718000a08004d50e39f4802c080e98f00020c803008117df00028c80464aec8000080832f9f000370801c1b7ab8001808026830501a8806c08005fb108330802c0a9a6800789631180036ae94c40042080025f0800305005d690046080010f0144848012080357b011b08814c0842023000070801e08003fb140abc8024080796700058c80182692ac004e10000970c8360800a02f85c002a01c06800fe0800359042614804c6d42ec039e0800905067f4882f8080109d0025088014088e6e5000050802a,
  0x80413b01525880741a52200082080771b00882c80680801acf0a28fc8046080041900a5c0801407cca8001035833800123d5abc0038083749500022c81fe0384e8053208042b50012e480ae0801ead01ee58802a080046907a6ac80620801697004a50805e400e3c00022a04d00010108c90003c08001af02140880083465f8000a0803cc701bce4804a081b00500070080120845e400285cd924005c03353c002e17605800540800d2d00111080661323840008080037303d85c800602180800cc080b2f90020f0807e080202d004dec81440822f210000c482100813e31003304803a080b4e3000978802a082cc170000b4801e080232701dbc8806c087af3900003080181705e0006c0801fd3056ec881340801bc509226084a82faf30000808000ef26c8008010077460001808006fb010a1080423c0f6c0054a8651c006008002ef0285cc800e0351580006,
  0x39d08003007dc88002408044f90144c0800c080036d00fac88068121f48001203fc9400c452566c00845f094c009e85ec9800d8d9fc78001c080025703ae00804247c8ec0006316170001e74d2ac006803f70c004008043e1003c84802401ca6400605e6a340006080266f0a695080d209315c0096100000d120c008062081ab55000bec80100872217000174802608001cf0e0a5080de020f24006aa09ec00192082c3cf000054800608000e593291080500800b113716b0800a0802ea5007a04803c0804e19004794847078232c00760800853008b0880480803079003b28801a09cd4c00160805e730002b8800808002810800397019e3900040810769000cf08090335eb0005c08012df2c580880ac0800371004aa0801a080028302561c807e11d6d0002408099d70015b88030313cb8006a0a20f8700000c80243818dc001808002938da764805a,
  0x1c6a3400bc0800935001ea480340800c314af79c80aa0800ae500197080603f98f0041e1f8144000ec9e7e800220806745004b0c8020080b57900419c8040080008908000a7029b8d00420c681001ee02062c02b602377800d809fe2800486c53b8004a100002b2623dc801020754c001469661c001e08002570904708012080127109c2548040199d34002a0800565848958801409a2ebb000010803aa82ae400a807d8d40032080b2c30002f880fa38d54c001e0801c550712c8800204ab94004808034bb001a8480580800b1102415c8096410178004209c0f9900000c8020086f3b3000154805e080142101c8d880b008018b902546880c044fc98000c99bed0008230ac74011608000a704946081fc0802db50011588018273b58007e086664900003c802c080bcab000a6c83b45d63f40030646c34001c080098f06a32c805008008a50a316c802e,
  0x8001c90292e0808c080071f2890488160080052f09d4e8809c080e25b000ff0805008007cd0036b0807c080004f41896880441241f000100800eb1538230806020a6300024080325d0052f8803604f7ac0062082993b00092880460800a6100ef94801e6b133000141500580078db1f18007e080af6d002764800c96afb402822ffde00420080395b0257e0802e019a9400300308640020080265304765c8054080413300106480cc080020900f5fc810e0800607008ee88094c33a200030080011906ce4080240801f75102d38800e48f854001003d80c001e0806e81002880800e77fc9c000408b857100002480241000043091fec801e85a7a8007e2d0aec00620e2438014208654c1000024801e080bd1d0014b88024080023301743080080f4a000004d3135800e4412350001e0ea54c000e0a6b28002e080055704752c80080800fb319e0f480c4,
  0x13079400300801ddb00df2c80321fd5a8001c080060d0965a0805008000d3058840809477f058003208000716ba014803610acd8001e7d7784004c08004252ed69480d211ba10000208007eb2cd22480121a1998000c532af0001208015c100757c8022081058f0000d88008080010105a578800a1a16fc002c42619c001e07e7f0001808031f70553408042080006b08001392fdfad0018080636700325c800a5a607800500824b65000cc882ac08002c5080048100a881016e08008bd0168ac8028024a8c003e07640800941b17700018376c80001210e0b400480a704c012e09f5629000010827608010bb0515b481da0801d9f074c50800c0805b2b01a8d880820837ad10000b48078080011905c63480480800ab501509c806008002cf0c279c806608057b50054d8806e2ecd54005e08003ad089250804a1c5c4400c011af440076080273504ce90800e08384d300005c800a,
  0xf6a08001e098424003c080166d152fdc800e08001b7278e7880600451d8000a5a924c00aa0376f0009a0802ba3068a0c80440800a85007364803a08028bb000cc0801a11cdc400600804b490039bc80282a2ed402d208001070138e880160807087001ca48120084ca7d000174805c05225c024a080011910d6a082ba08070ab001fe4807004a04c0002291368004e06250c0034080319100324c8050089152f00005c8024080010f033cc480420b5a9800580240a800060803aa500057c8024ccb37c00322f8670000a08002bd0287ac80320826a79000ec8801ebb6c240028080007115bf7c800e141a1000063c20cc005413df7400460800ce5005a30809202455c019008089b90001d4821c08006470024fc801a038860001201d8c400ac08a250f0000b4801807c0bc00624815d0006a0815bb100078c805a080d97900316883c6,
  0x5f7800001e0802fed02db2c801804561c0006080125f002af880720bf81c004c08009d902ad148020080177702c044803a7bc7f80018665ec800609eab88012c08000fb0800167011df101d60553340072020780008a084c139000034821401e054004208021970092408036094cec02ae08000ad287a08807c0800e7509f3008026081a5af001d5c80060cbb7800962c1764004615a6b000aa074d6400423a16a800040800175023f70803c08de0d100001880a208018a7001be4800e084816700003880060800a7b004c7c8052080191b0e1048801408059b302fce0802e38595c001eacd6e800d20828c4b00026481dc05a544002808038dd0011648206182030025e08040a300118c82be117e9800a84d02a8002e0808209000c3c80061168e0002a0800cf70f5ebc801203c9d800128046cc00546a3a64001e08001fdb08860809c,
  0x37ad6801180199f8054cadd1b0013207cddc003608016db009fc08002080a90700015480160891900008080068506a180800c081a1b9000788800c08250eb00017080308c3230000c0fc268005a080018508002570311fd00180b7d0c002a080012508001331cd0e1003c0802531009358803609326c007c0800b47281c7c802c04d41c00b20237a800440800a1f003c80808e08005ad080089b00396d002008000e908001b1238d0d00600802b3d05e5f480641f605c001401e29c000a02976000384036f001143923f800ea86b624004c04f074015605f31000260800e2101066c80d21c37c000ea0aa24c04aa0a60a80022080089f01308c80120609f0004a0801bc508b93c8024080062b267334803a08151510011a0801e10341c001e02b8a8001a0801e49000e44800a0801c2d00a56080bc08013c300c02880a0080032b04b67880d8024eb8005c,
  0xd61338001008001af0bbe1880200800cfb020a888034a53f600056687a7c00400801c4f009f6c802408013f900245480187d0004001e0dcbc0001808074e70018f0800e05b2f40042080760f001bb0802208000292972048020406f0c004e11b090003a080055d083bbc8032ac4b580012080003d0eadcc80d208838c700007080a608004250c9ffc80c81c337c007e080443b0019788288796c5800ae2d004404d43281e40010083f035000504800608023a70c0cd8803008006ad0ca0388098080024b01b8c880ca080139104aa548038063b2c003c081b57d000b9c800a08001cd1efaf880203734a800160802f4d00096c800c030abc005608079c9000fc8802a108d3c001c1146e4005008001af021cdc80040800ad9001ecc808a0800035080004f06750100ba03eacc0204080fd19002b8c800e080067f0063c88052080125326909480025c1bc0008e08013d508e7648026,
  0x8004c10596d88042080143b015e148022081b089001b6080420802ddf003c3c8044130c24002a080f787001040816c08007b52023c880860b0ffc00100a49c4004a04392800040800815005160800c081ad89000678803203476c00220801df9003d20800e0800bc351d3ac80a60800185080019900adb900180801e0b0380e8801a08001012649ec80cc080924100859480ee08009770ddd608170080181300094081860327f403600801c27006664818c2852b4002208068570043388012080035f849e648030c873fc011a080c0bb0001e080140803df30003e8800a02457c0026083222d0006f8807c080001d1ecae080020800e870bcaf480040812c250000e480f608002ab008fb880260802bf30bf79480a808006834f621c8040080064d00f8c4805002607400283867e400742256dc002a637f60003a080f341002184801875d044006808002ef00bddc802e130d1004e6080064127fbf4807ecf3d080050,
  0x80e23d001350804229d5c400cc0384cc001ad8aae0002a27d744002a0846cf1000058803607f804003c38c6e4000c08004b1003034802257340800da081fd2d00124c8156080f3050008d8809c07b16000be0804e5f00c42c8030026604000208009d9571700801c080044511cb08804a13bddc00dc2039640060050f0401f83f8b1403780800047036f248054080061f00c6b4808c061b2c004e0800335016e80801e08062d500a42c802a0800c6d003e908058ae50400030356e2000ae0801a230b17d4809e828f680034300000397fb608050080179f000f40819e08016cf0ef584807e0559e80018080247f0014d8801608036af018d448014080509f008d7c804e08105490023f8800a080812f000774805c0800119139f0c805a265048005880599800181db9f800440817c5d00050084420801edd00bd9c839c12945c005408009fd2b3104801a,
  0x834721000048800c0800d3d0447f0808408001af23cda8808408a209d000060807408003f172c06880d00801b310026b88066080062b8e263c806c0810aff0000fc8002313d500012083664f0003c480460d5780003210ed5400366fbff0001e40b64400120802d890081b08028080079f001e00801e09df4400b60daa680028080264b0ff468803208003770219c4802a080671f00e03080965956c4050e0801d390028388032080e46d002b6482e60804aed000f7880189038e800320807c19006494803c1d7044002e08006ad5ce3b0802608000b506e87c805274ec8000082a685000ae0ed6a400100841e7300005480fe50e4f8006417865000320d063400100800a2186c3648002080943f008db88004294420003c047da8003c9c50d000601fae5000b408074a70061f880b62d0ed4019608006df02aff08066032f64017c0806fe3000e24823e,
  0x809b930012c880a87980c8001c08032b3005cd080028f88ac006a11d588006e08743b900004480d80ecf3c0040860e14000c0803079001dc480667206a800507413b80012080022302dc44805a08003f50054108016c3e994000208010c90016408058080cf0b002790803c08021d712541880b00314780316c1c58400020b1148005a03a534001e07e248005a08245c3000424803c1810b4001e0800e8703af7081b001e0100088081cf9f00144080d2080319f00f534810a0639b8001226a16400240801ca50b0ccc80340800f291c893c808c097a2c001608137b9000150803c06dc080006080009708002390baead002008009a9027c0480220e62c800da080226302a3d4803a08000530648c0805018aa600036acf5d40046080125300e988802408359d70001e0805a0800f7f041e7480c8188f6c03ae1e52400304080008308a6188018,
  0x8000c501317c801208072110033008006080285b0030248024227f34001408610cf000074800608004bd064708805e081b8cb00009c8008081758100061c80301350ec004e0987bf100001080160800377013fec81b808001df0097cc8036080085f013a0883ba08090c10005bc81a8080f6dd00057c81a0047c440054492cec0028080101f1159148060080023b00fffc80c2066b08001c145410003008003e5121b308038080130d1777a0802e080071f0060548002080d7db000800802a0e2154004008031610027cc802408000f105202c801211f0400084080283d00a7288032d7c46400060a1108005e49f7f400060800449004380801e03a584003e0f8a8800e4080023b47ae008172080534b016f4480c6080c5a1000db080140800517422d08801831a0780052d09dac01320e97f00008248de000160800013080010d312aa501d408003df0a1e748174080038f73ddcc83388ef744001e,
  0x8042e300950080100800dc70097e080f222119401540808b570025148044031c5400360802a6b000d60801806dcd000180801eef000b008034090a9db0000188128430a0800d0080109d00a6f880ba1550ac04f4044884004e08005c964ba90801808002392ff980802e03627c001e080151103fa98804a148154001e08382490000b88010033108000201eed4003a08001df129a808008567a3000601a2c900090184a3001d80800c8300942080181c81b000260823d9100031c812488d10c00c601c83000740ded8800a208046c700e86c80700685d403a80436ec000e0817e15000128800c0c740000107cdee0002c0800a9f005f98803c0803bb700527081687ed3c000b203c93c00e60800aed035ff080c0082eb790000b0800402c298001a3d558c003c0326b4007c561f54001a047d500046,
  0x32e38004a18a3dc001c01f0ec00080807669000dac802a1410e8001c080006148c06080480800d8d00117080020ceaac000a080391d024228801a0f5d5c003c36642400de16d3b0013608286c00967378f80056ac72b40048076c3c002a19a048001c08001cd00ef1080549ac57800900804d5900736883a405a8200064aca508001e080836f0047f4805c0816c0f000b3c805a08030010469908030245090003c0800dbd00b6a880c6080115f2a9764801eb8c510011e1001dc01aa080116f0021c08012035694000e693280005243284c0014052c5400721293d000520610bc001ed2663001b008003f50054f08372080a76f00315c8050083350f00005c8078089da4700001c8022069cd800180802d4d0096d880080802f6f00075880120bb5a4000a034320007a01d4340036,
  0x4901fc000a4dbe480048bbc1b8008009b0a800ac080028316c4a0808c0801fb5014f388018080f8810005f88040081e9670002b8807e8399dc001808004ff04bc0c80240810ad70006e480029cdf600046080d1ff00021c81b00d649400bc080461300c814804e0826645000b60828208003d738930c81f225d4580084169db000469e13e400141b4784004608091c10004b0806c01dfb800ea5f331c005c106b14001c08591cb00006c80380801f9100db94801608019ed03955880364ac97c0012080003b08000ad04f099008c08076550005b0800c080357b007dd8803a09bd6c010208006bb005280801408acff10000c8801c9c1020001a0558ec010008000b3078b04809808012cd033fd481c00800665009ccc806808003c71c4b54803a211db8000606f00c002a08003ad0440e881340803cbf0028308036096254004e08010a30023c88352082746d0001a4801e,
  0xa6754030608039bf0078f880ca02220c001ad59a30001608005fb0c297c803c08007131d079c80320800cb90118b8804e0800095928e348070081270700090c80420855ce10001f880e0080169300afa881fc0800eb9003cf0804e080ffa90017c480600806a750005ac8014080e1cb000704803c03281c00180808c5d0003a4800403bcdc002008178df00050c8022080735b01a988809808001c9ba37188516080f521000134808a04b93800780805a7f005ed880ea084843900005c8096080014b080035f01a1390064629b5000180874e1500018080180800ffd0359708060089b2d3000090802a080b81300030c80360268500018080032b56d120800c080075701b378802604dbdc004608007c30072f0801408005c903228880400800053080008b0c2b69026c08002e305f3f082460801597004724804c080017b022d9483608cd9840042618e880012080015135cae4800e0978e80012080395b0128548034080ae4d001524803e08479bf0000808012,
  0x3059c00ea09f32530000108264080908b000248812608062ad0017ec822c0803c6b02442c801e0cade800920803b3900247c804008af09700008480240850b9d00003c8036080c95300039080120fadf4001a03ea38007008020ef0007f88002080a1ed000de480120823a650009b08018069380005401e878004c08010a3076bc0806e211fb4014808002590293f480f01c1b2c004e084e26b000078801408000df01fbd080f4374a1800326aa01401e430eebc01dc02de0c01f02fff1c001ec75948000e0f1fc400181d42cc00485be80c000c082955b00045480060802fa502a5d880342ad6e000321a0414014a0801c73000e388004080006d038520803603399c00321f20d000162f862c002a0c82b00030ba72f001440800ed1060738800e2b6b2c006408003fd1a202c80180808909000354802625f6480012,
  0x800e1d40bd50800601ed5c00020800823005d8080160818fdf00141c806e084e79300005880103b1438008414a09000625159b4001808021950009bc80961ebe10001ccff978006c020b2000300c84c0000c080201b01b64880182e8eb80018080017f0e263880240800883570c0080ba080f977005064801e07a2b0000808000c1674ec0801608002f902d474802c03e45c000408d8dc00b0190e5c0072080107922e410805a0308ec00ca2c788800c203952c006a813f30033c080440b0177d8815e04c6dc00700800683b3103c8008352cfc00160dbd80001825dc70000e08015bb04ce1c800a080421f034b60800676089c0032086a9450000b08004046f38002c083010f0000d0805802ca60002a0819b400ec08039af0081d4800a0805fcf002e2082d00da1c000020871b4f0001cc802a089cc1d0000588042,
  0x485174003a0952125000018800608055670042fc80060800137080066501d6d1003c1680180012b5c4dc003c0565bc00801281bc003602393000360803703000844802e1624c8002408001af02292080260803ebd0005d48066080042500f5c8806c08001b101661080280801d21000ba0801808186d900015080140800b9b2e0958802e084c399000114802008313b500008c8076b78dc0012674279402e4080391d001f34801c08000c1080047f04491d06660801de102c4a8807a01e97400220810b2f000570800e26583400dc080144d12f1a4800c0803be305c97c8012080040700396080060803e05020c7c801e08005a70d9638800e4eebc4008e08004b105cb20800204b04c001208cc0cd000028802808065e300232880440447e000280802345007a10800209d225f000014800484b2d4001408003554c3504801c0805d4100126c80bc080769f000e7481ce08066610003d081ec08005bf04ee7880f6230b7c005e,
  0xe5e8804c2055d0c001808011c500257c8024080024b00f85c804008236470002c48018080009d0190a4801a0e2918001027355800123fb3f400a20800283011580802c080e1ad000ff880120981bc004c08e5b7100006c802a082bec500025880122d816c001a0662c0004e080059511d194800c0800b5100f0c480a0019a4c018007ef9c007e204330000e31d3d400640800d2b00183c80860800d2d223a20823812039001f81000167364f80816208ae8c50000248246080027700e79080502943700018080160901f2e080060359e4001646fd2800200809deb000818805e0f37ec0002080011509ac18801c1618b0008c0802a1d001078804808010690abc98801811781800100804e9b038fb880da50d38c0046ceddc8002408002c5bbe5d080260ae49c001208011c30118008066084c5650000ac801e5dbba80396081ba250003d482e8,
  0x81ebc90000c4801808017bf027f34802a080094d003098801c0801aa70008a0803c08281cb0000a8802a080298302d3848002082523b0006508052082682b000444805068089c00b2ba085800320855bfd0000c4803c0800c73043a8c8052080035f02083880120801c3d07c94480140cc8f37000004802a229d08003c116870007854b9e00010080006502a300808c08003d19953188094080de5b001d4082a0080134501338080bc4a0e88034e08131990006bc8186080e629006460803c0a50999000008805a08046a903b7bc804e0801ab900c6b88028099e041000018807e080d169004f44802a030b88000c0826eaf000060804208003ad05edc480321721f8006a07e24c005403021c00380b1d9c001c082957b0000fc800c047c0400240800851001dc4807a08018770b8480802809c6f000420801b371bb52c8072082351b000378801e169c74005008004fd04fa0c80ba08001f3027f68817e087c7a700003c834a,
  0x1e93c0072080051500d1708020d068d000160858613000054800c08007452ea3348108081938b0002048066080015d05d1b0803608046390074348068080575f005e6c801608005b3117fd88008502d08002408002ab28a27080300511700066080c0130002fc80ae0ec4b8004808301d50000c8803008051e30004b880720800ffd0096a48024080642701baac80f608003a12c6c608022095fdc00a4082f11f000584800a0bf1c00074080048117949884d2080041906036c817a6aeb40011a65e6d40006679680000e0802e2d050e0c803c17c29c00480a8784001003eb5c006c08074b100b73c80ec0819f27000c5c80d888516c0040080152b0175bc807e0800269012de0802008113bd001de08034add4f8000604e69c003e0811a4f000f10802a022744003608007e146981080824fac94001402182400360836481000088816808003f1021e4884de4433dc0038,
  0x8296ed00056880061e433c003408000b51b957c803608028bb007ae8802408008150232808080229b80004608009072b0ca481944e9d94000c08013eb007da48414916eac0004574b9c00620815f7f0008c082821343b4004e08425e10000a080a0060360000e080215900083c802e250d280066b9b47c005017261c013808011a7000cc480221d01a8000c083c6e90002d080125b14e40036080a0e500c2a080120801ab900aadc80d21acef8004808008bd08c62880240851fe3000300807208009ef0db15c80020858e80010082283b0001688044146170001e080018d08006fd00babd000639e7f8000a0800ab5b7450c8006027b280014b93f20002208002c500711c804208003f1016a58800808093e50024f880dc0813447003e708018080a1e300e820852808068630187b0826408000a708000c58399290008027a280064080279b05be9080500801c8b0080b0803c09e963b0000088052,
  0x109438001644ef1400780811135000e3480780808dc500338480500326e4003a080047f02050880320988a91000014805203cd50002608003d700ad5c8142080179b10d8e080f80800283d65fb0803a0842e95000354803204df6800340800655015db0801e0800a210632f480967b43c800c6080486b00129c8020080055d01fb4480220809151008f288036080229f05ab1c80180806485000ffc8014080052f114b148064088c440110ce3e9400300811d770001e480241bca9400ca0a9fb0011008065c5003fd080f007dab003282a2880006c172db8002c06b6f0000608016d30060c4800408001e7010e5480120800751927d68800208033830064fc802a08016190070c0800a0dc0ec0032080eb8100221880420800a492a6f3480340820ad30000e480d8080102500168c80483010ec00e0080089b00bf5c807e08008832fc1a0807c080048100715881b80801c3d00518880a008008410350b88008,
  0x80055d27b7b8801207ba84003a08004090ab0c0801a08002690099f4808a1000043080006d110069003a0c1d7c004402ee5c002a080052f00ad9880b40801b550008c0801809fa0d5000010802249620c005011ba9c0016180000d1993808012089e8d300002480f60912f7300003080300800035080018d076ad1003c08001a300c978804208010c14a8df48588c7e39c03960800b7b80b0c8803e08002b32e0bf48040080ca39007c2c803c080a3e700054c80201505cc000c027094000c0804aef006c04802406ae64001e4ac81000300800da3002810801e5a0aac002836bf04005608012791228a880420801ab1001d248004080023b0361ec800609a740004406c068006a2bccec000e08034190131f880900844280064081cac3001020804401ae28003408bc0090000308014a00678001c08005111153508072080006110373481b8080240b018d6480a81370840156080072701a6c082f4,
  0x801d710025e0801e080013708002ef01c135000608136c7000bb880309fee98007284549c00141fd30c0012078758074e57b99400140801297000c4480400e95ec005a085425f000030812804060000280800c91011670801408243af0000c8803c028af000a2080383303791c80a0081c30300015c80080816e5b0019b4801c08b90b7000054801e0801d5301a628801e35214c001a080013702873880041101f0008c0801999107128801803d3a8003408001a30541e08014224558000a01d78400682558ec016c4235ac001208024d9004a888054080092f001fb0802c04d168016c0800985066c0082540869dc70000b8800a08013c30017c4863c02bc5c000e08029ab0328908024080058f0056f88004080eac50002a0802a08000651bdbcc802a01b858002a046e5400c62af978001e0804bdd00282c80080803373000e748054084a323000194803c2982ac008a,
  0x800d872140248114080de4d00109c834e0800d2b00496080e208001016c8f0481d608003fb0b86f0801c0801517007d5880a40800d3d0b0230800a0805a1100759c804408007ed005834803a084a38d0000608018020eb000080b086000700800305005b808012ca4d9c00fece2120010008002959c5d60808c080038f467918801208006790433ac8046079ed800240800493223410802608cd64900001c82f49fae94044e4a6280004e080a855007644803e054a88002208631070000848026b494d800a0080006d15904880080802e01000758800c28d8700042035fcc0006080135d00aee0809c01d0d80004087f3cf000060801a264bfc001c0801c4b039d5c809634642801100f0988001e021494000a0818101000168802c0bc440006033ec800036080187710a78c801001a9dc002a0f1f20000c08005ab277c388042265d7c001820f844005a,
  0x9afa5c001208bf32d000028803008024af001be8808208009771828d4800e08007cd00f2988048113f6800040800557b7a6e0802a79ac34000c0418ec00080800a3d1cbac48016422d78003c59dc000066080080f0075cc80aa080268f004b20804008006f101422080a4b6ff68000c3fb800004208001bb01093c84600407f40048363f0c00600834c07000054801a0813129000178809a4c40c402fa08000952d1ef080080dd200002a080866300062c8070088720900006c8006080048b0090c0800e08001d305fcec800604f9a8001680abc40048080795d000324800806681400121e82d8000c08007c906bb70806603011c00e80804aed00584480420801b0500465080120800097454194801a030ff8006ab25bc4008c0ffd340036080551b0302c0803a6df0a4007e08044db0009f080de17181c000807a354002208004b1018e40806e,
  0x80453103f09080600326d00012080002b1396bc801a08033c1011d38804c08002f501b7e082241e36280118080625f02599883a808024fb02e3688042705b1c001a080020b057da08004050bf8001808000fb01b4f880060805e49005364803803118c00180802cff002f24804c0808065001d4c800e089db800049a35c000a2080036d0069b4800e08078d90026e0806434f488006e080d45f001804800608003590dd3b0801609a11c000c40ca1c000808013c3013e74801c7d0334007a4d285001e607582c0010024d5c00da08004cf083890802a115fc4004608170e9000210838c0b2b079000008826408174e5000a3080240800b7b018ad88106080205101f14c8006094050001e08047050003e4800208198eb00073080b256982c00a2080079f1c7f28800e04fbf400dc080088306ef048036082a9c5000138801e0f7554007a0a54d8003408889000aa,
  0x80e6ab0002d0801e708474004a082b1a700010080540800b9b005b888016080031d32f1cc803008018c100a3a4800c34abd4003c25a10c000c088801f00006c805a0806073000ab08042976f8c0038080067900823481021ac34801a2080006d027ccc801802267400060800b51038b08803208007f7010f7c801c08003df0a569c810a8da268016608586430002f480c608009070197d0805408002cf01fea8810a08a994500006480280800859b8e8f48168080008908000b33dc41d00b608005ad0d025880a80805e73001ce881ce88b35c002e0800293041220802a121ac400620811d3b0002d8804c416bb000960800bb70d1604802c11f62c007820670400e22c44c800440810a71000250808a080cb650015f4803a080ba0d005928802408007cd1457a0800e084a6e30003f4805e0800b6f028a888024228f00005c0806d2b007148806c6ef83000820c48e400140c49e402be0988fdb000028801c,
  0x90f770005a20f524007810a62c006c01eac400d26b3bd000100801381008d30807801ab2000a4801c0800c40824fdd00045080500800529024ad0800c501658006c08006fd623c80806a2008ec001e080081507ca7080961ebba4006e08024cd0064d8860408010a5001260808025a1a000640806dcd0008b880440800dff009bf0800c0803f6700065880700ab9180056059ac4008205e998004a084de7500034c80460800557003df8801877c50800a208000f10349a4803030e31c003e3bb5c8001c10674000360800119080021d0a41cd00146a744c000a8a3c780038080009d109b98800c0801ef7119590801613cb5400840ac374002c0800d1f004a2c862437783c001e08000970c0f80803608c18c032a080035b0086c0807c08000958b3578801e08017e100530480142ab81c003c02176c000408001fd0800223022add008a,
  0x7737fc00e6080040f1d915081b0391c700058067320004208054df0060b48002081241b0002a8807012db48001a080015d01199c801604d8c80018a51db8007e6f2bec00020eafc8003a08007b50288fc804e096be8000201d1640022536550003c01afe800380800c5f0c97e88018102d4800dc42a200009002cd60000608000c102c2448024081babd00012c808408005b30f249c800615a2d800361f5ec400240804b85002574809659110801e2080018d5c67648040080118d00126c8522af083000068c8704003894889c0022265530001e0800f4d03b3ac801449bb5c003021ade4004e08100070005f0801237c96c002208009eb0146888026080264b03ac3c808e02802000061f581c002c3755e4004e080a421000e60807808098870002308028080109119bae0801e081e6a1000b7c804a,
  0xa40a6c003c0802db500861c802408016db025494801e1b1fc8000e2a595c003c09c3dc024c08036530018c48028082b17b0000b4804a01a5480022019d94002408c34b100002480144f3a8c002408012bf0151948076100003d35ec2080a2080137b026afc805c0801fe7149dac8064082cc5d00009c804ed66c8000660826c8100039c80628dc07000c00804a0f011f90800a11ae4c00740802821040a54804c055d64005038e114011e080052958f20081a408003df6ca27881ce058eb401680208bc01320800ec35544a880860bafcf70000048034081d2030000e48038080277f009a9c801e08023ef000a78801808448690001888022081c84009203c490007808136e5000740800601c37c001c08043e102ad44806e08002bd00f6208040080d3430062a0800c04db3800cea036c40070080854b0079ec84ee03a99001da05767c001e080009d0760408022,
  0xbfdfc00900800161048c84803c01d9dc0002080067f048950805e08026650087e4801e246438002a08002f52d02948050547b44003c08465c00464ac9a000a4070ce8004c08009a3097a4080180800119013a708044796ec8000c14e1b000280832d0d0000608008a315d0008e0800e4b0077ac80301e2e740032410170031e080136d003afc86fc115694002a021fe8000a0801a2304b1a4802a0faa40006e04052c000a08004cd00dbf080140804aed006958801008028ed00ab48800e0800fad07174c802a0803ad5050d08800a0a7fdc002402e284004e0808da7000c608002080224f05765c8034088c233000024806c080085d014424802a0870349000138800cca5a50002c085c651000088802e33c02400c8080017b0143a48058080144503b12480a80933e4d00003c802640a32000900658c004cc6f4488000e4209c4001c,
  0x8009ad456a4480020800c3105ee10805e0803a87005a0c80140802065019364800a0362e8003693fa2c00380ccf82500000480640800061080033b027edd002a080004308000e9130561002012b6200060082aacf000a60820a263f2c00220801ebb0732d8883408000530ff060c02486dfa8002a54a73400262ec8b8006c0375e00004080016f670698801a4a0da4001802995c002e1776a80006b28b4c001a07b2c8000c795740003a08153e50029f48036107460006008000a30475e0804402322800040808cad0005108026080e6c000c0801471003104806a08002810167e8805415f5d00030080009d146c70802a20b20c00480e4144003008003730800493004d7d005a18c678003e0800a7b06bc8c8046794fd0000808097d30014c080e208001b1080051b00912d00aa0253a802b808002b31bf608804e01e16c012008010a300184c816608016eb0102f082b2,
  0x38b54000a2057b800d404e400001808072b30012d08144080690d0015e880524b6f240074080204d017fd4801687849000080800b2326ea80806602dfec002e081c8c50015a88144c32790022455f8e800fa081ed81000294816a9880c001062a5c9400e4080005903b49c800608000290c9de081f408009fd0028b880100841ba5000378800608002b3a07f1c80ae080eb8500057080260df99c00780809a0f00028c8028080bacb001b9c8008080015d0256fc8036cceac8004e080ec2900065c800a0800a1300391880bc10b440006c19a82801126d935c00120320a000b619adc400fa217740003e080e7d70024ec858808000d308001c1029f2d003008055b1008644805208001eb2ca8d0802a09cb99700000c807a059f6800602f21c801481187880006080008301e81c80c60808c81002400802a080109103fe64804450bd14001604f2a80012,
  0xce0918002ebca9cc004a9e8418000608010852f017c80167ca2e0002a080c7a5001e84805a080cbb3006618800802d2f8002208000d301ffec806e0a2e380040080d4dd0076f8807208229c0026277f18003a080023921fef4802a18dcb0006e08000bf030bec80ae071858002e08000ef086ed4806638ea70002a095a55300000c800e0800d871c14e0804c080160901a8c8805632729c03340800cbb0b9d0c802a08001c104e1e080480800043116550802608090250003f48042080007f074300810872b53002fa08011e70aa84c80420808ddf0002088058080253d111d3880540e30a00050115b8000420803b1b03616c802e08021b312b820808a080159b00fedc8084080cc610002348014080280700142480100801fd303e904805c080205f00271c82cec5adc8017459a000003e02044c00120820f890003e080a602b37400060801297001f9880120806f2f00024c8014,
  0x800be11b2fb880bc0801e710038b08148cccea0002a3d1f04002a2087e80018100006708000e9028f99001409352ed000020802408018371ab2688046bfe734026638390001f608006cd01bd14807a5a1fa0000a080019900d374801a080c365005828803c0809d2d0005208072ab2284002e31cb60002c0819b67000698801268773400160806f650002b880200852b67000188805a0beea4047a080048b808f90802808000fb4cbe408002a26004009c17d344005208000c106a0e080180800239080026904f7d100620811c5d0007fc800608f4d2300002080161800005c01a64805a080087140c680805409c5e800440831dc90002b08016084c78300036c80543186cc000c081b1210000b4801e08025b100b0b8802c0afd90001c6dde38006c080a7e30003c0805a99ad7c0002080c27b001868803a080296f00102c80080801d5302df1c8054080079d023b0c817209d007b000018835008256c10001188228,
  0x27d8b40018b6bd4c002408001372806a48030080883d00075c803c03015c00601a5d3400ec080106901322c801208005db002cc0800a0801a2f0a296c809c080991f00044480b40802f2701a75480e4d2a0ec00d40801393038cb4808a0b4706b000008803c78de50004c41d6a80024157ad0004423c4080016080985100035480360a0e300072082a353000324804e080026b216e708086080154300a0e4803a081c93d0012f080240800223406098800e085eefb000034801c0800251026034815808051110003bc80d2080789500076082ee0b99f3d000004816608005b30051a88092080287500e50c8028359d9c007e028248006c08011050019b080080731e00064711b28004801ad18002a0996c9900002480080801c1302ec1c80d208002390c7840801e080040905a87480105bef0c000c31ead40012080016100bf5880020800b9b41882c80be0493680090bf2c0800f0,
  0x8e451500006c8326080025101eb3080e8080023b1a5680801411af5800589a78f80014080015d06cc808034081d7f7000528800e3a8434001c08229c10011dc804410000291d4d7c801c0d518c004a04f81000240803d0d0015288040089b73b000048800c0889a77000030800ed06ad400060800c9100cb788010088f6e9000078808639b6a40076022a70006608006ad0ebd94847c0cc3d7d00000480423b01b800460800c9d120d4480540800ddb0019d480d80800c8300a524816a0801843000b9080e8911880001e082bad10001d4801a10837000b8082e2c700066080600800e7d0a722080680802e9d0009508046109614001a08002f504391080420806dcd0069d480040807d77000ad480140bff8690000048040c381e4004461a5940072585dd0007e16196c003a266640000c0800bf508518880e608003ad61a47c802a0804e9101bc28824c0807c1900bef083240828cc3000dd8802e,
  0xc42c280004081b57d001980800e07f00c003614d0f800520800dcd006ccc80360831679000198805094814800340848a0006cdaef3800140804c1501f460801674ccdc00020800851004bb0808408027b30963f88076083bc7b0001bc80080855f070001cc80400803a6300b0dc81620b0c8801b008134bf00016882a808028df025e6880ac040260006261f2c4001c028a04045208009ad0c37408088080006d02a7b080080817b39002aa08028080051b0168908018080079d0c2820800c0950b800142acca0000a08002690461648014081755d001a9c80100813997001af48008080143306986c80220872b09000090802408001b701c6c88068080ed59005368801c11f76000625e704400400800a8100429c802604e4300034080139322bdc8846a13d53c00160547080062cef7f40042030a60004c1576f80006080305900ff3c806201af38014e,
  0x49b5880002080974002e0801319000fa8800e0802881024424806001accc0024080035500596c8072083259d000100800c066058007808008bd111cc8811808004930170e880a8080829300931885ba59a64400c408000b504950c802a080027700d3f880300800c2f004998801415752000281d88f00156056a9c0032050ec000060df27c0018080042d013694802a7fc5d00004b2a5f8002c08014e7004310802476a008001e0800fd312aaec809c0809b630061b480360804229015ea880b808018d1000b58801e0836dc0008192bfc00948365ec00b62571c800660e893c004c028dc4001a4433c000ea0800b5100140c80e2536e68004e0413f400423b5e78000e08005bf03821c806408017e110e08481fe05ca18054809de0310000088036027eec012401e744002607e3f800420704bc0006,
  0x800025120bac800684aad0002a89f87402183413fc018008021410e3e94808e0800a930781b0802c05484800cc08001cf0800269009ca1012c0804165008948804c081bbd500135080380802bfd0379c0800408032750025c8801e04f6ec005c950b640052080003d060420806c080010f08001990e116900180800aab80cda880269d16840016089ca0005402263800c80959f801b40f9f00011c0800161024118800429184000240800191073368802a08000e9183e7c80440806661017954801608048b900f4b0805a048fe40030cfa644001a0800e9b005068801c084b6c10000308008d46660001602b26c00081ac174002a088fd0009438e66802fc08017090049f081c6080092b06b6dc82ac0801ebb164b8c807820652c005a01bc7800020800e5d02c3248042081f6eb000be080480801a7d002c50802a515bdc001093d9740020185e7c003a,
  0x9dc950006008009ef0310b0801802cf400092046dd4002a0808351001678807008014b7033bb880140403c0001c0807f15003738800c976b30001e080467f03bd8480062c2428001ec67f8c000c0346bc008a08003d7004740805405f6e8004a08adc33000044805e08c3a3d000018807a081e0b3000d7c80c6d71da8008ed8b7cc006217b4680058059f88003c5553c00008707530004609109030000248018069ad4001408016bd001f6c82e6ae1e0002de418ce4002a080138100b270801633dc8c003c08031c703ad4c801208020270151f8802c08004d500605080781a58200010080098f0030c080fc7851d80048d0a8c8004a0b9992b000004834204bce0005a080343700172c800a0800d4f13ff68800c35e74000360801ca300126c808c0d0fe4001007eaec00360807d63000810806808004e1006e208052,
  0x80023903922880e008000830365f8801e05f7d4002808000c102aa2c80140c4283b000004802eb1c6180032080152901681c805a36467000220800955001c2c839ea2cb90023e1aa51c00483eb68c00a805b2b400260801d9f000de8803c08015d724a090801c080122b008628800c0e7cc0005c08025d90080a8800c03fb90011854e94000a808129c700045080c00805e7300d650800e08116f300421c80780416d40018080bea9006cec802e048e28000e2817dc003c044b9400d20f0ce000160bb734001a1796c0006c0f90e800541000035080006d14314100dc9afc08001208054f7000ce480121deec000320826ebd0007848010039bf4001a08010910031d881bc08db15d000070808203cbc4006806959c00220804a230347b884b202512400ea79e5c0003405dc78001408000530520308022085fc69000264801e,
  0x363d74002a5fdca8000808000c57517f880481fbcc8002409f380001e0800e0900d6c480663e769800941a103000140800185021368800ab0895c00d20476d0051c048b5801b208048970018f4806c080f5c001c0800071059a3c80de08003f50045d8800208001af019264802a11d01000100800a67002c10805408059ed0019f880440800481012a608012d82f84001e19f0000016082e0010002f4800c1230fc007e5544c00008a80530002409330f1000038804204a204005e08276ad000d3880bc2e7bd002ec026958025208013df0020c48026085c58d000058803008011ef000ed8805843c788002a080074b02808c808c01b63400120217180034311820005c124e28001e087ae4008a481f48009602acc40018080da59005c9c8028080972500579c803c0782dc008aaa2fe00204,
  0x7464400034084e5470001c8807a32b5bc05a003aed4002208000a708000c70c29a1001a14b74400f425eabc002a1ce99000120803611027804801e2b96b0000c0802e9d0017e8800e0d2bbc00420ccc6800a00803497003a98802a06bff4004e0a6e7800b40800061080033d042cc1007a0806ceb00755c80b40bb33ed000004806a0876ea7000030800c08001e75b0e78802abd5c94000656a558002c080668b000f40804c080157f003f188068080042527155880240586f0001008009c70a1fd080ea08054110057b481040801d2300416c822201afb0052c0803cb5026c888050083941f00018880520800c5b08730c8014092c5c0016a2be2000020800c410a8a9c810c04664400128624a0002a080ba530012548042080063d0067c8802c283db0000c4b5db8001e0801127010b64803008000fb080050903400d009c080e9150005bc808225d5800132080098508dc548030,
  0x802cb3004bd8800c8a78c000320800d2d00472c8030837e24009a080078d001f3881220801e3d005f24804c1976c400ae91437000d80802a65000a20801a8ab0fc003a08958910000188026080179f08f5ac80820c5d78000c02cdf00110092fefb00001081f207b29c019c0d05b4003c0800eb90085a4802c7215bc000605216800060fe5c40012056878000a01fac4000e086bb51000178806a29ec5c00b020e51402ac7d375c006a0803229002118810208029bf0060e480480899f3d00002480060800101116688c1740802b4b00987081b60261240050aa8034024601a918000c08001250efbc0804c02a468006242952400240f6cbc001e08043ed0363e0800a08062db006d2c80180809f61005484801e080a0f1007b60807255d3ac005c090da6b00002c8004100009706998480020455d800281bac380014,
  0x7bd260000808009238fe430808407f47800540cd1200018c0ae10007852fac000120f134c00ac0a881c008c080021d00d84c801c0554c400f00800059d98654800c1813bc005c08207df0000748234080050b004124809c0800649b6e81c805e0d6248007a080006d037e748216080243d002168815013d698001c08093a7000ab080686349a0001001da00001a05fa5c000a1511b8001208035dd0335c480ce0ae4d8000a080092500384c80320800e954cf48080220817bc0042024948003c080006b0228c0801808098e3000b70806608584690002048006080023301cae8816a08004a300c02c80300800aa9cccb6c800a1a4a5000f208565e700025480a803758c062a02cf4800164a7b94000e09b4e000220606fc001e0802a5f000c6080060802c5707aacc80860802e57014ae880104915c800b408016c306f3008054,
  0x80050b020ba083540800b2d06708882ec080cf5f00036081e808001d3063f10800a098634001808000610a137c80063c92400062b8b9bc001e24ddc00048057350001c0cb9b8004808036ad007788805a080013d14321480a80811641001f7480725d6180003c51e388008c1f48f0002a101b24004608142bb0001b08008080011b080013703dd01001c08164a1000f78801208032d100cbc480ea050310003008010933fefd0800c08154090000a881920337bc004e0803661032da8802608062530002bc80d208010f103770880041077600008029e9000282b104000302adaa0000c08001c15d3b28810a0800ceb0e285c8006082771b0000e8804207475c001e12dec800940825ca30000c082580800eed028e3080ae0b8a0400240800a3d00395480060804289000ea08008c36370001e128aec001e080002b37baa8807e0800d69497a3480880a6ac40096,
  0x80044f0d8d80802608261a700008c8012843130007c029a48000801bb48003c986a70001808007b50c746080060800f4d1258f48018080f89f000aac80040800257080035900d3ed006e2bd6c000460cad7c00660801df9074dd8805c038c3000069885bc0010080285b020c6480260ab3f8009408001190af5f0803208014cb049034800a080075714647880200a02b80352080cff1008394854e0800071948ec880ac675b400002080230b00b69c803c01fde4000403c6fc00480804291054a74803208249430004d88040080183b1c08d880240800ad909e7008044028538002a080e0d700100480822f86e0002008000b5028720801008007bb01e6c0804a01e32c001e25abf0006028ba30001008d1f1d000030800e081f4ed00074c806a08005bf012960805008034af074c8080043a06c8003e0816a41000154804e08003cb022ea080ae0801eef143434808ac601100048,
  0x8002b329bad080786ea9600032080008b1eb3ec801e027100001c034188001808009430044b8801e07e4d4000208069c5004418800a0801a210e214c803c068dfc00420499080054058e6000260956a6300002c8028082bc7f00014480240913d0d00002480600803bb900054c80e40831e29000264817440c47c05280bc49c00bc08015251b02fc80960815175001b88800c080041908d740801c0800709009a68803008003b9010ab8804a0802d490056bc801e0a3afbf000008807c080205102f6a080c822a0500042102bbc005e088350002a080616f007314800209d90330000088006080492b007034808808000ef13416c803c0bb68c000608000a30f18d880480805e4900be08800c08004250468f080380800107080016107f301005808012c1074670801401c838000a0bba4c00029f691000780838fdd0000a087f0080ce2f0005408110705ce0006a0820b4b000b7c805008007bb0055b48016,
  0x80213503d35c80060800b1b005460800e765d0c007e0804be5025f588016054d2c006c08000fb0e3f1c802608020c515c0c88010025998000603a9bc004408082f100594480469e8d28005008016970143688004080033b19aa3085781b2a20000c0267580006a26bec005e0270000128080021d0800355013ab1000a05c2ec008008054e9000904810e02d580000a0295bc001e08002cf0500d0800e48a0b4001e08008530033e8801c051ea0006808051d300575080240800685012c288070080036d1ff278804e0c597c001808044fb0392ac804a050368000c0419b0009408128dd000d6880740802b13040c608082080713300935480a81905fc056693e300013c0800cbb00aa2880c608000e59a3f14804208fcb8002608532f30000ec80a80808acd00ffdc8180081b9fb000d7c801e080156702e2a0804208007370034e4803a06fbe80002080263f004e5c800a,
  0x8014b100921080260f9d6c006c080cea700068c8024080121f0012f48076093dc4d000018805a0802c7700090c80ec05c53c00ba037888038e080538703402c8434080c1e10018c4803a081bf29000ba0808605a1e4000a1e41400002109d54004c0800833004bb4806e085fc8d000028806605e3dc0012338498003a11fe5c002c1a416c0042080909d0029a8804009bd067000018807a0214540054180a6c00100827b590000e48024192d14003e080033d012b1880420800359080039700b60d002802fe8c00cc080029383d53480500801db7038bb48048080074b00dec4818604bda000300805e45004a80811edc1e4400e601fc78016808022b70135f88424082be43000060801e080006d0800277083de5000e1d0918004e10000891c0a848022080112701cc9880060807a6500030c806c08004c1bf5a1c802a5a843000181eb1c0001408003350af4a880b4080003b103bd08082,
  0x1bd71c013a03d08801125690ac02820800e5d0063608026666dac00481cea6c000408013ed00474c801802495400240801ae3015b0480086115f400fa0874df70000c080a2031b2400141c268c007e01c958003a56b584000e0800c8903b888802a5b81fc00721421f000c408381cd00010882fc050db000ae1aef94008a08001df082d20804008002650065a080b0042040001608028490b7cfc80303c030c0036080823f013ed8800e080c88d0001c480247779c400040a39e9900000c8074084dfc02ce08004eb175fc880c80808fd5000ff88294080229f037f60801008006ad009780803608017330160748048080fbb1001e2480540800dab00f3b4804208002f9249a988014080020b38b010801c02b3c800060f411c001e081a91b000e70802a06741c00bc08087350013fc800a08021c100ea30801a0800f0b0ee5948004080014b00af748072,
  0x80e25b002394802a0bacc0001e2b1fc40026086b25500005880f0352e98009c080035f767860801e0801475002d1c8024632914005e080033b00a7a080420815b8900030c8018080040790b19c80860802b3f0359608042081490f0003c48040c5c2740066080008308000a3c2493100e4080413f01a2c8824e05ebbc00cc0844bdb000214806403af14012e2127b000cc01a6780438080215f05e6b88028080041b181a5880060ab204003cb1a08c003008036e90065dc80080441ec000a06fdb00002180000b3e5fac80300803d19000d84803a117738000e080878500031c800a08b7a9900001880080802cdb013d088046080a805000384804e080017b4e2c7080540802737000c188096537e64000202bc8800dcc99900001a0805efd005a1480e417c4a4003c08003d702f30c8042080064100daf8801c0825e9b0001508030059790000c01d11800b60837c690000748358,
  0x8002d701ea90803a080011b9a512c801e0e50e0000802d41000fa045c54001401ac0c000c081947d000e0c8016080293f02ff10804a08181010009f4807c08001990136d4827808001af03aeec84b0029bfc00e40805e570067cc80121b3e38001e0800ed505e31c805808006fb12561c801e8edac000020809301005fb4806c08062510114c48004080060716413c8066c02af0000608011e70453e480a20803533035640805a0acd98900000c800601e180000e0800805004bd480b20800a3d001e0080720800305056904801272adb8000208010b101669c802e08039dd002c888020263728010c0800115080068300ce4100366675fc001202dd50000862d9a000d61259ac008a7ba6e000e41bbc28001e08020ef00f92481700801849048424812604195002e2080109300611c81e40800dc7001944800e01ac18007c470a300024087293700004880360975b40024,
  0x801b41000994800c0801169018bd480460800a990129f08056030cdc001c4b25d4002a08019150ae498803c4edfe00078a8ce1000680ea220000408005fb1210088092029f84009c03041c00520a85b80020030578002212d794009c33768c00c842e2b400f6092fe007ba05b2cc004a0cb2480024082e4b3000070802839ee80001e0fba6c00020800dc70017c0800a038d24002a268a28002a08003d14dab4c80d8080059f00b004800812cc34001618a4e8002a84ba9c007808003cb080074f0073d50002,
]

theorem S0 : RSFrame.seg 52065358000000 52065358997822 0x410410400110510514115155114100455414454414554504145151550155055515514555515555055455555555451454555554515555545051555554554514550551551555454555555555515554555555555551555555555515515515455555555555554555554555555555551551555555555555515555554455555555555555555555555555555555555515555555555555555555555555555555555455555555555555555455555555555555555454555555555554555555555555515555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555554555555555555555515555555555555555555555555555551455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555455555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065357991808 0x0 D0 7579 = true := by decide +kernel

theorem F : RSFrame.finOK 52065358000000 52065359000000 52065358997822 0x410410400110510514115155114100455414454414554504145151550155055515514555515555055455555555451454555554515555545051555554554514550551551555454555555555515554555555555551555555555515515515455555555555554555554555555555551551555555555555515555554455555555555555555555555555555555555515555555555555555555555555555555555455555555555555555455555555555555555454555555555554555555555555515555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555554555555555555555515555555555555555555555555555551455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555455555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065358 * 1000000 ≤ n → n < 52065359 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065358000000 52065357991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065358 <= b) (hhi : b < 52065359) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065358 52065359 RSData.cov b hb hlo hhi
