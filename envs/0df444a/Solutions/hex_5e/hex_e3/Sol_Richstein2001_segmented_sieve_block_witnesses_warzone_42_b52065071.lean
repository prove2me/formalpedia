-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065071
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:47.373658+00:00
-- url     : https://prove2.me/submissions/2d3b54e9-a8c4-4713-9708-a9ea974d08e2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065071. Every even n in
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
  0x8d9c8800a0724ff8025408010bb0049a08114083f9eb0001a8824008013870c28a882ac02e8e0004602124c004e16ada8004e547824002adc0518005c0801fe1001e1080060196cc008e219708002007f2f8001c153450003c8ff508007491bbb00010086ea4f000030804234047c004e084b697000030809008005993387f080060fb66400060802ba9033fa88036100002f08000951842250002081b3a1000cf88048080246b0e948882443bab700452080a97f00820482ca0769b8013201a8fc000608000c70564b880400803eb902fec880240337e000564d8b04000408038c500adc480060814441002ee0801808009771bb4908006080007167b9fc8030080103f02742c800c08029210006cc802a09afc800020801ebb01ee8c80060818101001478804e080a9070015ec807c73172400020804ad50085308036052474008e080010705c5089618,
  0x1aa940060d5ef74000408040b101ad3c802c080667d000304817a08232e70000a081ae080003d08000df03de3d00440a8364001e71b700007808016d913b650801608001b7080025700c5950044080830b00031c80f0c4fec40006082747300061080040800c5b06ec88801e01f5fc0038057dfc000a08000d303aa8880600b94d8003c080d951002df0802c080327504af08802e08000c507d5148030230c640146080191b0929b0813e083b285000454833a080035b02e9e0801e45bafc00200804eb50072ec801c080098f059a8480141ef404000429e374035a080259f002e68818008051350004f8803208069bb00030480180806fd70009f4801e20efa80004080302900f9f0805a2299a4002a0802fab0014e88092080005908002a5037295001608103cd0003188008080300100a5c8808212a1c40002080003b9dea00800609b33c00422b08b0004c08012470f46c880f8111fb80034032280005c,
  0x801c2b025dac80500a4734000c080034705f824805e08073bd0008a0806608061b5000a8c806c084a60300006c8042572b08008a0801e2b00078c81f403608c004890ad0c0012890fc800480a18c590000088028086a4800260804243000734803a080821f00c82880440809cd90003a0805208017ff00a104803e0804c57008f00809401a658001e07bffc000c13191c01205ec5540018080b05300024c80d803995400080800257a9234480420805671014950801814eca0002a08156bb000b2c8036bcb720001e0bb07c00ae01c53801180804e6700c5b881561e6c8401ca08051a10017d880060748040094146814009626dcd800960800eb9001b9c8426080020b0df8008042080010f0691a480500809715007814802a0844fe7000068801e08da34001e080281b0487d08048082327f000e80803c0800af102fd88802e0823a0b000744801254073800aa,
  0x805e0700034c82385a8c7c00a8080050900344480ae08020c508b2f0801e080046900dc2c80620c3dd0005203b8a4006e1ea790000a08029a101e3cc801a0c3c0800300800cbb771db8805a0805b1f0156ec801608263b100007883aa0801b37002e8480dc080448f00033c819a08034bb0046b8800a0812c770017048006084195d0002b8807208711c70000fc800e08052270003b8808e9e8aac00261c7420012006b62000aeb8877c003c0a9fe4001cda267400a808000fb0c4dc4800208026d501e8808070087efc1000120816401d85803880d40b8004e623d540084ac53cc000e0806ee90003f88022175b54001289c2e00018080215b050fd08018080028702fac08074081421f0000b881000801a3f0016f88062081672f0000c4801e0321e8001608001af01269c81a6080096b09eaa0817202580c001e01b540003207f784005a08016cf005698800a,
  0x1af3e80072087ba5d00009c801e03c2b800500800e59047bd8802a080250100930480421e9bf00016080064112885c803808030c701c16c813808d37402e61ae338008a7f650c003608099c70005e880ec07cba0005810000e302757080560805d95006c1c801c1af10c000c11e68c00120800239089250805c08003c705f558804c0bf7c0000802e75000b408000ef09287880540801145002c20807e0ea764036a1815900026080035b5cfe04802208003290084c0805a1470cc000808004190095a4801208048470004d8800a57c2f4005004bb2c003608682d5000038801217e8a400fc2c8e4c01500a652c028e080118100eb60813e09028c001c0ff5640030085470d0001748018080076100a52480200804c2d0273d4802e080001725b48080780800fa7006f9080360800c6d3b090480120803a1f0057008024080094d0e3fe880200802051000e388036,
  0x383ad80036a805dc005a0811eff00097883aa02409400a60800107022098800e0803e330003f48010033d5c0050350b040010094dd7f00000c80080802a5f0bd25c85460808c5300053080600800593004750808408024a100101880120800a6746c94c802a08015c52611f080226061140012128d78002429190000200867b7d0001408034084cc270000a8808408021e500e610800608002512f14bc80140802c39000a3c800a08000c702ce988014583ea0000a046c44004a0708b8005e0ff27c0048b100e4012c08000d3be404c8066020718013e080555b000bf4835c08f030100001480280803ca70004ec804a080121f0bc1508022cd96bc000201f5b800a2047b640028216564000c0800061080028d060f8500860805e13000830801079fad000b034b61003640800e09011028801a1d7e24002808000ad01932c80860818c7f0025b880cc08404d7000440804c,
  0x80267b09dbc08062080109101051c80280800241029dcc8018080023b2e81d4801a080004308001392d6579002264f404003226c4e0005a36f1e400420800851156ba880065495cc007205c998000c08002770d11a0803c0875c800700802beb005fe8801a0802429035a4480460860ee30000a8803e0833cc7000064800408125b90009fc8068080772d000b3c800465af3c00140816e7300019c807e06cc5800f0165ab8038a037084002e0a0fc8000eb73d84003008011a7001924802e11dea0003c08a43800480800065080016f07e01902c608d74f7000064815c04b2d4000408001af8115cc814c298e0400a003a2cc003c108c84003808097a5000ab480220802a9d02a7688012d9e00c00200811d350006dc80220a4520003808009eb00c430805408010f10021f8800c081854d0005f0800a022ac4000c1d1894004e08004630cfaf880cc080001f08000712c3d310024,
  0xdb3b58000e11a34400ac080085f006084810a080085300e74083222a2a3c005c11fa640004080076d05036480025997280004082244b0007b080240825b7d000618804e080050b1512cc80322d23980034080003d14280080c2080042d097a0c8028085ae2d0000e480e6735260005a0801e2f000cdc8144080037715964c80060812ef50002988040026e38000c0801c81088680803207d4ec00a20800fa10399c8861803447800c008002cf006778802e5e0e0c0002080017f08001990b2ee9000a0800cc70122348060069ccc0018083a07300006c8012080df69002760802608003c7021c44805428d4c4012c087350d000094801008052130061d48054080059904c704801e083b3bd0002108006080094f002e8c809248aca0011e080664d00adac8096026b3800265a3dac0090080fe4b00485c8034070734006e039688005a0843e67000394829e032e0800326e26cc033a,
  0x4a7938004c926f4000c00279c0000283d90400840842a9700011c8012080472900a850806408335410001c8801e080015b080025100bea50038080b0e100127c808207a688007e08000610320ac8134078fc401f60431b801ac080ab9d0003d0819808043eb00eec081980801d7506fdd081320417dc001e08035c306eef0800408005110069188018a25a48001e0212c4008c07216c004608a1af500001880382acde8001004cf380030031e78003c08017ff00111080480807879002460802608002c51b0964801c0808a850015cc802a42d3680030106e18001808149c5002e988018080cae5005c288002b6e5a400a01cd16c00183dc7f4005408028d5034854801e0b079000022572cc002a08001b1083d98822208039b301213481c608009ad02aca880326ee94c001c08104bd004074807208065c50008b880f60800139016ddc804a0330f80040,
  0x7ab2f4003c2ebc340046080038f052e48800208058ff000bcc80120800a1f001c1080220802f4b002cac801408007610847f4808804f23c000e1fdf9801c008002f902a73880021b536c000a1b6a80006202a83c012a0920a8b00001880c815d9d801f6080d0150029f480c20eea3800041b8760002008009a91064e080d60807c8b0027b4809e0814699000a58800c0805c330199a08018081bc7300187080703aa9d0005a0800d79012354806c08085b7003384811a302cd00174080112700b4a882b40800871115700801e5dcb9c00240803533001234809a08023a7001548801e026d24006207b0f800ca080303708076c8024b9f2bc00480858b89000084802ab7b5c800c204472c00720801835009f2080fc081bea70009c8816c2aba30005c2378c8003c080585b016b20810605f3c4002a08000670defc0804e080164504f134804402e0cc00a2,
  0x8004d5015bf48018057fcc0014304dfc00223fc18001280a7c90026207755c015e08001cd0348708226203ebc0038080215f0008cc802404130c004808019c700628c802854e5ec004e0cf990007a11755c01680224e401d40242d400280801cf90038f48032080026b4cb67080180822fe10010608028090bd09000030801eaadb04000e958808000c0411e0000a0801f670e52cc80180875d090000848018081b5930001bc807e0801085167fd08018c48a80001808398510002108024080010109e3e8800631d0ac007408000e50173a48058080078b004d34805c043b5c00de0801e4d019630856208399970000b4800c0870f790000e4801e0800313316218810208de98500003c800e0846c8004c126ba0004e062b14002008002231d9264804608018a70024188300080683900091880020800089197ef4800a080035f030de080261e50fc003c,
  0x805cd7000a9c82bc0800a49238a9481260800685009ed080aa0806faf00a53480240224ec0024080044300a0b4807618c9c000180806fa3019ef080429c3fe400984f50ec0066081b3d90000b0803a0892d7100003c807a123628003c0381700042080363b00043c8088562d6400ae56fac000980849ab700005080d0080094901d73081ec032b68024c080033d01530082be448554002c080543b000fac8018082b14b0000a4801e080094d0555408028080ef45000f9080240800ed1001278801475e200007e1c37d4006cd2f52c002e0801fa50049b08008114740004e080056508009350029a5004808137e70001b4800c1c45c4001848f064002e03aa10006c4a515801d4080161b117150803c08004e15a4e48813410fb50021408134ef000e88801408001d31714c08054103f58000a080042d482d5480302f09ac005c0801c7300b72c800608006fd0297208022,
  0x800581004ac480a4080a301000fbc801ebed1e8005e37f6440006d5cc600008080072700b830800a2fd024002a01bf18003c19d85000561da13c00cc08010bb0082cc807225bff801f608029ed02727c8048258c24003e0800e950378b0811e0802d490006cc802a080036d025a4080200801ca500508080601b1840016008000e589fa0080f2080756b008eac8358080a2430014dc8018174bf4001a080000d1954d88046080006d085d04802c08043f9001bc4804e08018d7001f888034080552b00fa20804e084c4f30000fc804857dfa400560801aa70180388022080082909224480180d0194005c082d953000a64801c0f5bec030e082dc1f000398803a0845203000054803808011c500112c80120805f65020cc0802a2fd98c0028c6408c007408018eb00b98c80040a0b0df00000c802446b414002608025e1004a98802e1870ec002603c67000600422b0016e,
  0x802da10008a080c80800bb9060eb081a803eb80005008012c1001660803c08ff9950000588228080dc0d0061a881d408005c91e247080104ee79000540803f8b007938808c0802c9f007ff081bc4717a800d20801bc5000e448016031d2800420800a1300740480300800269080045d006e4d0054080013d0a8414805a080015b079bd880020801e170b2cfc8004082c6810009e48018080132d0a5bc480140d0d3c0292030480001e065694000e13e0580010080353b023c5880120800d0f02dc3c800cc0114c004e080015100f5d0805a08060bb004ee4805a0802a9703e5988072081374d002a3c8038767a4c0064080050900656480b608000835c51c0801c45c91800180809f7700b058845c0801d2300522080a20a0e2400440fe6ec00220a0ad0005c0811de50020788060445b38001208001cf0091cc8018105ea4004836de1400280665c40062080011508001250140e1036608000fb01298c8094,
  0x7278c00441d49d4009c01c38401b411a2dc03ec080b66f00013c8124025a1c004a08182ed0009c88022a5347400380fbb3c021024147400de08000d30800125069249000a0971f40056082249b0000c8800c07f1f000120202c4003a08014b1000cd8803ccc85200006846e4c001e080026b0a57388030080023b009d9880300caf080008080900d0002988084062200001e08000e50d3b1c80642f1e1c01040800cb900143c800c08003cb14881c8102239b780118b52b8800fc080122b010230815c0805507001608803608000d3029fac8248080092f003454816c080188500768c81a60adc2d500000880400801597000e588036080285d000804800608cb19b000060804ab09264002a08009a90bc5b8803a08007550b2c2c8032096dc6f000020801005ac00002a0a55dc001408083ff00053c803a08e08970000308020080049300b3b08078080082300ffa08040,
  0x80a493002804802a0800d3f00b90080820567fc005c08013690079fc8034080007f080010f07ca05006ea3b20001aa1423b4026e08064ab021150801408005b30037488016080fe1d0007d4804a0812bed000428803c09a3df7000010805208009230a512c809604452002124a6b0400300800bcb7f86ac800c0800557c3b5f480180802333037c5480781309cc001008026ef0008ac806c08c7f0f00008481a02b22540040080052902d024804a048de800820809ded00024c805a08c6bcf00006080960802fdb00df44815c08014e3002274821608873fd000030801819b8a0007208008330126fc80140806fbf01ebfc801208020e3019af0803c0806e7b01614880480e1ab8002808003df012168804808015410686e8835a1efd74002002168c00040812fd70023c480020800529011dc8801208004490b68848082421fe0001895ff7000141ca968001e080009790bca4808837911c000e08049630003e08016,
  0x87d88b00006c8002080abfd001168813c08004fdd8a77080c25d8a8c024c911cec01320802ce90008b08010080075100c9f0803008002e37ba53080f80800acf02a9e08066082cedf0000a483f005495c002201e7b00018204fc0000e08002d7c532f4805801a96400f0a047540032483d70006419c00800025dab04003409fc51700000c800608000c1084b70800c089402b000108802608d55b9000064803a081dea50001f880020800b5700148c803c08008a5002c9c800a0802ee7000ca8804a0804bbb02845c805e0d7268002a0805d05000c6c8096080089b0c0648803202fcec00280807e61003e948032024fe00334ae03a800500811e930006688034094fb000322f9b3c0058098274002012d6ac0082098d5d700001882362fc04400400d143c024001b444001a0612f8000a0802f4d001ddc8060080099b015f54800208001cf3e47608006,
  0x3f317c00580807bc70001ec800804f2f4004606745800e40802a65002610801808034370045c0807e6015b40014080ed410067b4801e08022030090e0800656b78c00100800b1b67dcac80020800515032ab0802a16e1cc00580800cb53e6fc480b609244000a0355b0000080d343000880805e8b0002a085340dd56800020800a8b00230c806a546060007e0801f0d00eba4806865adac000c0cf274000c080282104f2ac800a08005c9025050807e080c0b5001d64811c0802eb10008a480300d1e8400120809145004a08804220e9340054081c40f001dcc80460800833660f60802003f7a000120822627000bb4800a14500800c8080d1410041d8808808013370c50e880680803b03004988801e08034af0004fc80480801fd301273c801808024bb027a34803a0800dfd33d0f88050ac2de800460801d53104ebc8080080085f071f84803c0808fd50001cc8052080ebc1000480805a,
  0x81efc1000bfc802e08004d517160080f008013eb0079e08020081b9d7000260802e49a574021e0cf5a802c8080156b002fe8801203125400b4087735f00003c806e3fc5500030031610002202d8f4007e080ba2b001a1080660802e0300891c801819197c002c08fe98d00001c80423e26b8001e0a0084002408009ef2898948022080bc77007c50814009c86fb000010810c299148004404d030004e093cac009608000830579f8800c080033b008a708070033930008cc90b7800ee080025714472c813a0c3aa80022080036d00f4a4802008357710002bc80042b664400f808055c9012a7c803c02c474007601b288002c04e5900006080025954a6dc8130080033b00acec801a77f33001a8080008b0bb02080080867b0006a237654007224de18027e077ccc00460800977002df08212376d74001209e34630000088042,
  0x86f2b9000078802603fddc007e1c45a0045601d8dc007c080026500804c801e08009070cf90080540800b3f030fa8806e08016b50941d4800a0f64f8007e0802185002b8c8066a86ba0002c0281d800040803b53018b40800c6004c8007808017b300340880320801b05008cb4804008014992252dc80740970d0d0000148018080030500fd6c808a08010c94192d8824c0805f99000410804008011d701e570804404e4b8000a0804459032b748006080043f299328803815bd0800280802501003888801a080c64100024480460800107080058100ecb900960834c2b00012c812c0272f4023c080095901ea348012ca81b800580800083c79e48805401b39000fc27d51802cc1fd42000040430c8003806a0b8004e080552b0007648024029f4400e2080028d02634080260801ead000d64805253f43000a8080002f08000530a6081003c1cc368000e080026500622c8024b915fc0024,
  0x800eb10a695880060866a5700007c80be0801cb700f99080781363e001c4082d19d0001b8801602958c00480801ae3000e1c8036088a86f000030803212c99400966fa5200100145c20004208000ad08648480200ca346b00000480882ec614006e0800d2d001730800c01cef8000c0800c89001ac0802e4fb51c05060812c2f0009b880a608001d315d86c802672d840000608025810019fc802e097d8800500801b83022e98801608b48c3000084809e085f21f00005080400800acf009390807e081473d0003fc802c0800d4f13ea6480300f04ac00060807633000f70801e0801723001d3c80540804f6d02b8c4801208331250000c88004080648d000a8080064aeb24008c03da5400c006dffc013c0e481c0002080064102a760812c024b0800220801d23061aac807244fd6000022edccc00180850abb0000ec80dc6c2f34000608001b70c95b8805c2023100184,
  0x8009ad2c96108030187e300038091279b00002080780a3d857000010805a08145c7000f2c82f808005571ec00c827c081cf5b0003fc82283212f4001a08022730027508040ceca9000320804847000ac4805ac8f6c8004e084ae330000dc80280582b400126f154800020805cbd0012d480362e2f38001883d2d8005408001d300a760806484bfb8000877459800165942f4001408007270136248028530cf400d40804c2100220c804e12b3200064152448006203a8a4001c0800151080037704920d0002487e98003608046b100ada4807803a6f4002408153b90028dc804608008330de0a8803e08030230336ac804e4c6df00054080187d04bcb8815a0800043080004f0d8ded01e20807e9d00e71080b4080afa30007e880b208086a700d05c81da02edd0007e0804681000bf480080821c470000f4805a391c30001e9bf8c4000608101ed0001d8809408016cf002a008014,
  0x8017f3006164818c04351c0052080002b080010d9f2be1000c0800a9f0032588012088fec00a80800dff0010a4802037fffc035438f26400460800f593530a080060c91bc002008002b30a5cac80880806ff1003114800208000430cff80801c0805beb007638800c08089810011d080a808087170028208006080386f00a6ec80c8988214000a2714d000129cbf04020a082d51500013882244d0c3000300803f4102341080c01c8f10002e0617ac007aa83b80002a28f814003017d20c0096080011b02b2a08046080075100567c80d208289810000f0801208114d3004854804a88ff4801901745b800bc1da92000d291f1cc00402b7f0400867fdcf0002202be2400088b996c005471c29c00760869ee10001388024080017b55fec08014143eb8003408001070248108002021d64006008b0a6b00001c802e126f900150,
  0x8027ef017060801c0801a9302b1b88066081670500015c802c12ee340004026814025408001c906bc6c8244080424300147c80aa0802665000e6880a2080031dadcb7c805e080246b062a18804208029a10018248086028fb801ea90147c0050081378d0015ec800a0803c1100312080360279540066080a05b0009d8800c22ccb000080800463069280808408002ef08004c7005a0900240559900024084d20300003880d003763800c608000830d668c8002086679f00005881f2090e12b00001483ea0801345001000803a1c36440020080d6610045a4803008079d500968c801c20cdcc02c6080002908001fd0b262900665fc314001c080152b0405e4800c318bac003608011fb2fdea0801e08002a5011dcc8060080009501d4fc80120801e13049f80804a0800aed00244c801c25bffc00682212dc001c08093950033e480a208000ef0c0d98801408006830ed2c080400d17c0000c0801025060d3880501e47680036,
  0x80028d4f398c800608014b1008d3080603851d00018085c98d0000c0804207d3ac00660800af1006030802604d7740058040fa400248bc1f4006c0800e17012a44801e030798001209296400da0800a9fb671c0804608002cf05a75c80180801d870105b4801208008591d11e0802a0a098c001e44d0f000480806f5300024080d20801ecb013c1480800bc707f0000048024080010f08003fb01f73d052802c92c001e96a62800400812ea5000b28801408004070c37a0801608005a7a48dac817c17f52400a60800c11103a10800c06b2f8009c0843a510002a0803e0914c3700001480840800d810025c4803c080bc4500aebc80166e7a98005a019f2c00240a3d7c000808000bf01636c800a082d34f0000a8800c0800dfd083b80807808003d1144510801208001250a5ffc800e080425b01afb080a0481d10001e08115f10000cc802a08002770c2b80800611a864003201b8500018,
  0x803623002d1880480821cfd000108804a08e18c0090080d82900047c801e0e0708002a080082900737c800a1260c0003251ae5c00782e0e4c0114080208907b1c48136100000b08000839981a90066080083f0045b48008169d9c00c00802735024cdc80160946500014080259f003ce88046081a93f00033c80920963f630000288036465f5c00e4080057707ad5c802a080006b080015d063c71003628a89c002e061de8000ebe032400160e55600008a021f0001e0800c951007b4802e076ba800380800be9572128815621c61c005216ecd8001409445db000010805e152c340036b7a518000c08ca90009e069bfc0010568dc4005608003a90153f883c6080017f026f8480ae56b36000be080e90b00015c801a080363b00e0b0800c080544100dfa88028080063d06bd4880660af7f40032351778005401b1f0009c084b88f000038805e,
  0x8001c908006a100fd8100480825f07000930803008006230323d0800c081f6b500085880f808083d7005518807062aa68009c032af000505d9cb00004080146f0aeac880cc08004b103d170802008002f94f9430808e550a94035001aa7c04240800f7f006fcc802008f2eaf00004c8070080e2af00744c800602a6c0000808002a10a747080060800557021644801836edac0028080a943007434807208005db0b6f40806005868000420e052c000e08007ed0076a0805e01e984006e08004fd0ee9d8803c095570008408019fd17409880a88e2878001c08003a1003fc0803e0802737024de4800c08829eb00001c801c0e3a8400b494a90400b6050ce000f40801127063dc880060800751005214806208002a5073c18804c086171b0001b08054080609d028158805008003fd0afc1880481356f8003a66744c009828f6c4004c0800503011b5c8168080b2f90003848066080154103f1e083fc,
  0x4e0714000802e09c01a808257090002ac817008012c10ba3c4813006ac44026c0800fd92236b480046ea684001e5de538006e0805117010dbc802e039ab00042080010f0212dc80cc08006a30045fc8014325864004613b180003808075910007d0803009590fb00001080d605226c007a081e053000110804e0205f400660802b4b00fc388054080008317e60080281df670003c1cb708000e8c7f4c00285d5f940080083cc2f0000dc8058080e2fd00018c808608542d700007080880808ca700090080ea067b3c000808006230637f480ea081325b0004b8805808000df08001c119b82904100721d802405ca1d8007c08e50000320800d7900b69c805232ec0800142d36d000901f2b30003c988c18000a08037c90007a4808455edbc0084080016f03c684800c26f25c0050c23f9c00be05ef20001a03d6940016,
  0xe1a08005401a160007a01b07402e208088cf000b48821409a14000ec0953733000028801c080b62f0007508006080645d000fcc80242bc6a4005c03350c0060d40b4c000608002a518a7c880040806c290007b080ba086441b00015c802408006d90a5924804e080a9b1001c68806e0e480c001e08006ad2c97e0801608127a900092480080800aed011624800457d434008c5512240006b331c800169dadb4011a323e3801b808008c302624885d0201d1800520801cb700f08480120800b11210840808008001fd0574c0801808019810166d0804e08012290e8364802208001c1029610803c08059570049c8804a082a4d300052c801032f91c006012b754005c11fd4400c008018370bf77c801002cd6c0008947914002e080017b022200803c57e2c80026088c20f00001c801c08000e308007d30156e500840471fc008a080534101768880c60801115006894800c,
  0x801a510240b4800801b9f4005e080069d004d288018490668002a0800b470237e4801e0800097055848806c080031d0985e0800608007cd002e14802c06eedc00a60800821020a90806008000892b0a7080300801345142470800e0801c45003ba48030081355900024480700a79ac009c080425b03e48480c235b2980028080065302edb8801e08004a30071c4802a081561f0013c8807e08001d304c37480a224ac380008080003d03d748800408001a508005d1009901008c112eb80010165648012208005d5003b2486360562e8008208000ad0164048068080159b0487cc80280802cef01b2348068080890b00083c8048b282d4008a1b4a8000903a4960000c0804e91003cb880ee080011b09318c800c162f3c00cc01ce2400060302100006080055100ae24806e080042d014fc88030080028304d7c8808808005cb002ec88042086c04007208005c9072990801808122470006c08018081169f001f508024,
  0xdb8b14003c01af94003201b7e8003a0800595297cb4804406ccec00280c540c002453589c0014a141fc00b801a4fc0060396dbc09b42314a4001e07b4380032080064d003d24800409acbc001a6988580034080238300ee2080321b998c001808b1bef000034806401dd84000e5b2a58001820ed1800a00800b5d686058800808010e70033688012601fb40024082481b0000ac8004128f4c005605f51800220815b1d0000e48092c323e0001c086fcaf00019880d48720000024719a58003c0802335003340800c080247d09b998801208044ad0018ec8034080002b172cd480142183bc0042080083f002db0802e08019810036e4810203915001e8080123708b4c0819840f1900456081642f00043c80b40468dc00100443640026028070000c08020b10c65f880220812e270005ac8018,
  0x125d8800060800dc900590c80060800059186a008094098ca99000018805a953f7c02be146a18017408038c9033fc08152080052700a6cc800a0534a8002a080c32500161480300800a7bb38314802a5b2000002609c4791000014801c1362b40048080204700506480020800aa90062c8802a083649f00063480121000067091f70804cc69d08003e1c7a8c0072be8428001233fadc0034080187d000c84803808003a91dca7c80040bc31c005008007610f2ad480783b6bc4041a08037a900a790818c08320db000488837e08bc9dd0000a4805e08023f300f1208084146298000e45119c00061111100030080086901f4308004bd7e480012080bfad00594c803c08004a901af7c801e080d70b0002d0805c08004bd01a1c8800a087c7a700009c800c8f16cc0024080009d1983cc80661af508003c0800a13013e00800808080ab011e9080180800de500c140800439b2380072,
  0x805a3b02a0b4802a36cb2800261242340058080990d0107348002080366d001708803c082aa0700049080161a273400140805b97005134806008000fb983f3c80587643f40092ac6bc8000a043614001a080268f000c80805a0757c4019e0834d000460d93a4002408000ef02682c80320800b51009628800a21bc7c011608007d300e7388018753368008453d2600154125ec800d20808e750013a481940290b402f20800137028728800c0803e63001e3080540800ceb00bc5880723d3c5c0080194074002a042c1000060580b400221815c000200800095aa4200801c0800977098388800c0533d000142d6ed80012093b80500001c802e027c780038026ca80166080b69b0020c4820a08002510262088032035cd40006191ba800941003e000380a5007500001080a008002ef02bcb0801808031c305d5408014,
  0x801fe706c828800c1aadb0001401c4f8001e9e15ec00360b8b80002808006834cc950807e08025e1002f94800e046ce8008203ae3c0008080df6700012480120802fcf057ee080547a8fa8003c0809e17002d4080240800199024068802808005270af758802c080f99d00031080040800641003018802a0ff65400680807baf00169c80c49aba8c0176080b6ef0056f082ac08027b90a6528820407f3d00184080312d000c1880e66669dc00240830ce500005c80520801a69013650808c0805125005e8880167409ac0048080694701725c807e080005304fec08008084eb000de0803dcf05e5c480289acdc4001208003fd59be00804208004fd0041ac800801add4006410dd5400666e2d8800620826e4f00005c80c6080116f0034a880be092f68b00003c803c0801d3514f58c80300802afb001c2c843208000892c6f1082dc4f4118002408002bd013290800e0646dc001c,
  0x133048010e0801381006724802e08001c1029c708048081227b00042080086a6490001e0805383002c74802a091b94b000040828c0806fcb000af8802c080a7ab000f10802e080046325c464816234ed50004a32c6b4005a0805cd7011108805808002830119b8804408022090634d080160801d69000ce480140c803c00948f1504009c08018d7003f548026080015b080049d016911006a039eac01fe0baf60033e080010d0fa48c807e285ae8014808004fd006168803008069c1000f788012091a223000024802c0a342c0006080013704753080103498300032080565f00056c801208016af001258803c082710900007080120ce19400dc080008902187c807a039680003a0804efb0211748066080341b007a4080a80801d9f000870815c08151b50000a8801402f6f000d6108bf40008080042d08008830038a506ca01d94000740802e0d0236d88004080e4f50003f0803608005d12122ec80302a90cc004e,
  0x8008f5025274800c08003df0044ec8010090f583000054801a080021d75964080b8080025f00fd5080020802c87002fbc8012080355100b70880220856a4001a080399b024010804608084a9004b6c8002082505b0000a080162cbdc400bc080580300049c803001d29c00b8097b41500000c80505ddf4c002a034a98005e080136d01ac04802a080024b009588821208011d70a68748012688820000604ed9c02222b1dd001f608008335699dc806208c371b0000a0828208019db0025cc801c08047170040ec80480816d8d000bdc80f8080006108005f302a6ad00180800edb02de0c800a080229d02c3a08042080025f0202ec800c081b92b00024c8062080014b612380805e421d7c003c0801087001b3c802c0800e27024ac4802e084e28007e080153702612480861d23d00046080675b000f6c804a027e300054021a1800160800241645d8c804e0800805002400818c0df9c8013808006bb008d1880a8088ad010000a881a0,
  0x8000492d2c00818c08299ad0003f88048d4b8680022080006d0aad5480120800f43101190804401f1a8008e0801223004104802a024f78001e08008ef129b4c800608003e50f69f0802a01c314006208ebffd00002881a4080079d04a65080780d1f60006c065138000a0800d3d0a2c0c8006080094f001a5880960801529000c848068080cb59007a8c803408018b900468c80182b63d4002401cf5c002a333018002a0801343000c54803601b6a800208e4248001808034d3009688801c0804555001fb0806e0803eef006e5c80a00378b40006032a1800380803d73000dd8802206d23c001e081aa07000588800606f1d4000608019810de8a080326646940016080951700b3708042080450505004c8024080075700248481aa0800af301bb7084f842b100007a0fa93c02686ba15c000e080a1870027e0805e0800c070020c4801408264c002e080491f0043e0801a,
  0x1aff0004e08012470d5b74803408746290000cc807e080011b04dd3080ea0261cc0044ad168c006c08013f9002c6c8024080323500128c80d826e684002201f440003c037b78006006e4d8006ea3ca3c00183d2704003608091990003d0804802ff80003008005a700aa60804808006fb0041f082700c7090022008003ad0c5e5080060be2cc001e310878001808012df0040c8826c080283f0039e0809a0800bb70633fc810a0801afb01c178802408000e918d8d08036b1d2ec008e37b798006e08002b363991c814211c1480014080244d00098080100805b4900882080425cb4ac003c09ff840032080005908000b359ef01006c089588021a080b9030062ac80960800053044778806208a0e1300009480060819247000c88805e29805c001808200ef00015c802a0800cf70038e8809e08936a90000c4803a08001b7011b9880f20801e89033a34805a08019ed0020b08438,
  0x80007f2858fc80400800d0f344814800e38333800340800427da7f00802008009230100c08058d95b7000303baff000240800c838fd438806c0d9470006c64b978005a08038e3000c6c81445894640122080041b037e28848c0813e0100016080f0209d4000b408013870837c880169cd1dc00a80d0dac000e160340006a080035554a85480560802db3005fc0802852fd700060147d500012080526d00afa480241521fc00420801aab0030c0812e74a8bc00640802b9705180480442a58b4001825dc8400040dd37c000c080052974c3f4803c4a1a14000c1b462c0002080290300e05080828b5a4400320800a67c6f3c8807202b0e4028c3d539c037408070390033d482260800841003468800808022bd02d788802e60bc940084080ea2f001284803008001f306c204802408016ed0026048018044cc40002020a58000c,
  0x69b98800024ed70c003008036ad001354804609b22f100001880c208161a100010c801eca08f8000628b5440010a885d400262335a0000c17af880004234a800444080e42b00070880187453f801dc0800373020210802a032864002e06582000067e95c400680804b7700fe2c8072080004308002650a886102400800607015a60802e1070f400301d877c004e05b338000208034f10355c4805a8d2330002408c5d800040800bcf0018c0800208000c102938c80b245b2c80026100002f368b84815603aee003ee127fd4019a08003fb080062b003e51006004d1b0006c8219f8001c0810a33002580801e080055d16694480260cd22800880804087018978800808002e70b1e9880ac1f5780005408003470dc78880720827e53000264801a08101590002c080180e30900034080999b000198800e0cb9e47000004807024c3cc0014,
  0x1bb66400987caa7c00040806a370076ec8036080011b00eee08084131ce80032080157d0053e48678b4d78c003a081352f002250808402bcc800440dc60000720b5c2400e851d734000811319400280803611003114802444e6bc007a08e6387000050800c0800c77900928801c08003b30eeb608014080e98f003548804003df98005608001b10800355040c0500be0801445302730806627e24400740806ae7000e0c80ae4d6d80002e10dd24006011ce440044080e04500072480240747f4011a0812a0f0033e0800401a44800564a38b4003a03c018002c08000fb080017b0300a100fa08001cd02f84481340800ed50257ec8052080019108002ef048961002a14973c0074917044003a08008510bdd50808c0801c8b045c38835e0800445016044800c053c1c03124e92a00074536f980046082668900027c80240bef8c00207c2aac002e,
  0x8000fb180270c020080006d3597708006080041900382c80660278d800341a745000c613ffd400620801f97041780802a07052c00160801e3d03e4008092bef6f4004e222dc0000c0803d7b00741880340bb5c0006001cb0002d208002830207ec803c0800611015d4c803c07aabc00460268e000200801a69000a60800c01dba8001c08000c1080015102fe51000c0807e790026b88122080696b002a34839c08005270b0204804808007cf001d9c8298080095507dbd4803208030a9022978801c0262e00066202dc400967238b800080806ccb0015f880161e825c0036080226702f3408032087cc390000348024080293f000b44804608003f5032fb88006080092b25cc2c8078d26aa40014080038f139ffc8084080149f00fe0c80ee2bdb80008a084c7b30001ec809024c05400020802fb3001468802eaea95c00b68583800030080756b0096a08078080033508006f1004ab10016,
  0x80009705a22081b4080c8ef000ca88062267ebc000608010910023d8800409522000ba094b57f00000c8024116c6400447a5cf40016083cdf10000f080440802fdb0015e880600803d03000f88800a2ee7d40072235cb00002080026b080064700966500700844375000054800608000c70800161015601000c0c5418000c228750004e0806ca10002948014abb134006401b7ec01940800e8703c7ac803a080044f09d4e880260809a7f000a64800a217fc80246020a24000803875c010c080032b2ae55c816a5242c002b008002e308002e70278a1001808001d308003a9009e1100380800133080065500e44100c40800e570ac36880140959a1b000010802e0823e91000f3c802608109030009c880188f4ae8003c080078d09c440803c21b048003c047870004631d2d4008c08df44003a0800f950082c880de0caf1402300800e270c6d4c803ac6211801984a0a78004a4ef5bc000a,
  0x84ebd100033c800c0277a4002c082a419000a7c802e0800557007da08018080210d007c50808606c77c001608062ff00b0b88018031188006208019930096d4800a080112d0809108042080125f0020dc8020084c39300006480300806ff701cf1c803408000df0115bc82ca11d21003e4166ae8036008012b90446e88008080a9390007b88048223e980036030e2c004008054c5000804801a0803bad003c388004080051769dc8080a808001cd0deb70800e0c20d40006081c5c70006b88028bdfee80080080082701299880060785bc00120800cc7005a88804608011470b667c801e0801697003540803009dda0004a085f95f000134801e427ff0007808956000580800f0737269080061b7dac0014080030500745c801e084cb3d000380801e94882c005e0885b19000108801408ffe9b000020800a080079d03e334803c08129d9003bac80b6043d08039c172a9002f2a4454c00b6,
  0xc54a5c0062234740010c080550d00eb3880240802777021ea0805601b724002a116da000349c955802e80800cbb0e263882a8a6b3880018080055d465cb8801008000d30399a8800c0800827044250813e081e84b0000cc803eac5418001e08002f900b5548004080c6130091a480a408007e10747c48018080afcf00019c80160800c25026730808604a4bc0064080008b1e1d048146020bf0000a034e6c00085ed5dc00ee080094d022dd0802008079570063708078150f80001c0800133080043f00bec9002c1ba73000100800137080031305cfd1005c0827ed70000b8801208000ad0564dc812608001c9080023b054a4900ae0808d01004124852008007f700210c807a0809c6700771880640801885045f9080744882d8004c01f0b0001e0804955006e7c80140b80891000004804006d20c003e067ed000460800cfb008994807a0abf70002a08001eb874da4800408016190079ec809c1b57b40018,
  0x1508f8000c23e2d0001e08008210046c4801e071e7800ea0c4235d00000482320800a932d79e08036066174002c0800acf03565480700800c9111b50c802c027f1c000a08007cf1f43d08054080247f001a88801a4369340022080501d00b250800208002a5080032902d8d5001c09f709500000c80360824655000138804e08006d353288481a610008230063a0827401c72801ce080059307062c803808018c700136c80400833ffb0000cc806c080013d080017f03c655000e4509080030080562f0117f88042ad5a6c000c03e4f400360464f0002e0db27c00d40ae53c00101e798c00241549d4001a0324b0008e080083f00fef480020801b230fa270807c0801bbf002568809c080016108001a504a161035608eb83500002c829a0804d5900ae80803008018551b14e080661084e4006a072d800012080062fbfcea48036302c1000c60b8bb4007a3cceb000c0080051b004eb08076,
  0x8016ed14f8008042099c64001e08128bf002e40828c15946800306b1f4800c0104b9800444126c0012008001f716808080161a83bc003c080015b3c78b4800810231c00060803d4305b840802801ccb000120bed6400020850b800220800943042c9c80fe08004c7008768818c04be900114044828005803eef8004e044b74002c0803bff04bae48010080010108002650bafcd0186083f24d00034881c20848b6900003c802c1b9adc009a06c9780014080002f080003b0bd6410042082f6bf0000ac80287b921c00cc612ef40060154af401b80856e450000bc800408000e30168fc80b41d592c00560802b6d000c9880300a1e18000603f374010843e2140196080775f004da08038080040902b510806c169f78001008005fb10285880180800ae7004c98805008000ad1c8368833408000c508001b7053041002a0852f25000054806008001b108007ed00918d0002,
  0x597c0004229106c00980800a3d029a94810208003b9006d888004080017f6f1c8081e6080089b2b6614814408001c91f87bc80e4080067f01d72485160800167242b98806084bfe80026819cf4002408012bf008bcc8006080025f006fb880300e550800422edd34001008005bf24bdb4802a0801b59000a808044080206501d5d8801c0801da5003540803e1281bc001808000ef079744803a0800b1b3446a08056a8a76c00782ce564001e08009250056d8800a9b6cf4003808099bf00d0dc804e08027950553a880240342200090082cfd1000a40803c0806737000998800c09e1561000010809a16eaec001e08002a108003cb0096c1003e08003c7004e5c801e080049303e6988076c48b4c00926ed628001c08002c563e6408014436168005a08241cf00012480160802a1301c218801408005514f3810803c553898001e05bbd400e4081357d000cf4801c080082103591c82881153740326,
  0x80037700eeb0801a08003a1b53cac807019c8b400a830fedc01dc080004f0831d480fa0804f25002be080320808e7f00110c804208000c1080018d0199d9006608095cf00d39482920800cb301f248830608006fd15b964800e0800b5101e920800a08d2dc900006c80924f5748006a1cc26c0002080276d000e50801c715638002a0800cb553a6cc805601ac18000c08000350501408058080065b00a3508036ba885c00bc080ce5100017c804008a9e5b000054811601be8001c0082261b000f008008080673f000f70805e080553900267c80ec04918c0402080ed79000308820208008157abc448050080188f25d6d48018023614009609e0d8001c2d58200012080205100086480240800d8100174c805a18e100001460cf3800360c436c0016080035905244080080a5430006408043370087d88036135d74001a08012531c9fd88016080207d00074480680810993000ff480100802a890021fc8036,
  0x7115000b2080036d0cc0b482ea08003a9022b8880040570f000420817d9700084c8068080184911d7f4804c0801b73004b848014080006b080014b05311d0078019d14000c08035ef0081c4802a0802a2f007be08016080232704529480060ffca8000e7ae46c000a08003ad066618807e0383c400122e1c2800020832b69000064800a080565d001a40802008010870855808046080020901ed74803008005ab41751c80f2080019908004c1016ff100961ab81c03f408168cb0027b4808c080033502b4748400b37174002a077970001e103a4c003218209000220801ec51694ac8078080262700dac480240803871003534802abdc84000240800043080023b25ff99000c033720002a080100f048f54801a01be48002a08250730004c4802a1bc11000120804dd7005fb4801208009c7003ba880643304e00086035fbc00c604fee8001e081895f00035c806c082bd750009f4801e08120790005d88004,
  0x805a5b000f188002ae89cc0078bd7414008e081548b0002e88188080215f004fb882da080028300cf0c80264ab018002e020ff4000208007610027888034080ad5f00255080d402ff9803a60862cd50000248024044a6c000e08149e9000128800c0800581013100802a1439fc0016080a70f000d8080ba080060d004344803e0826c8100061080a01993b00008081650100014080580800b8d1a895080b008001c108002ef01481100a60820635000384801208000d30690c0800c080007108004810435a9003608376c027e46844001aa0800905002efc808e0852a830000f080364b4c44004485b29c002808015490868ec80ec061d2400640800955001b0c801e08064f700b910802008307c7000190801e01fcac005a08060cd00398081d40804a030030688126099bfc001c0800c8901386c801e01afb8006613a424004204d958005491f4a0001208004ff60291c804872d344012e,
  0x800b2900300c800c08028bd08aa74803c0809575008ea48084080353b002a9c803c0f1c44002c0803b9f0005a4804208013f9006d0081780800301014cd0813e0800175012894807e081c06d0004c881080245880150080052900562881e6080222500ea9c803c08de6e500003c817c08034a5001aa480120b804800060edd4c0018081546d0000ac800c0800ae500986c805a4c798000180800f4708e4f0809c080077305dfe880ac0800df3057b40807a0800bcf0017148012080406d04425880880334f8001805bd28015e03562c00c00804fcf005c3c81b623a740000ad2ff24006620aa200068ba75b0001603d914001208218b7000fc080d22267dc000c08007bb61ce0c80488a210c05c40804cfd000aec801a3aee08000a0800c5f0126fc8006080038f004308800808008690e55f88048080043f324d588012691c9c000402066400120272b800980801d750064488010,
  0x81266700015081f807fce0027c080f3c1003618812214de8c000c0800269033eb48022080a373004668800ec3c37c005208007c3007e18800e0804945008a7c801008053ff00191480c80800d79005b7c801c082515f00006c807a33a810001c08000e508001cd0e28a900a40800373080050900e41100160802e3f0027fc8026505a68006601b8fc003c055da40018173714000a2e311000382a73a0002808001d3080021d08a69100420802fcf008b74806c45b1e402848b8af403e408008dd066e84800608a088002808002cf57db78804280f19c00c81129ac02a0080752500063480640800c5b0028ec801a05b2c8005e0801c4512df8c8044081e347000b2c80040bb2cc000e0806c5b004bb0804c0800119080037302ab59001269687c002a08019490018c0803008270bb000060802a080048bb344d4800808001af08001e70b1555003424f06c008608004a308a518801808127a90003c88034a9fb900042,
  0x1eca140074075424001e0269b000102b1fd00044032428000605be44005e3d8f0000260ecc5c007c19e9b400e02ebaac005a1e8738000c08068ff005690804809b2831000020826416c6e805286611180102084ce2f0000ec801c7937f4000e070db0002272f78c008408000e30e658c806c0c19140036080127104caa080026c8dbc0006080d535000550802817dcc0009e0f25040004081d8cf00057c802a08043570221b880240803bd7063060800c0802a4f0023b88078a4c178001e0800fd304a0f480660801ae301c170806c08017092a4758802a1bb7e40036080016f01603880a2080a7e3001c5c810408076b7000cbc80120801d5d00b138803431dee0002001f7600010087875100018080680800757a68e90800a0801b2500231c800c01e4440054080151101cecc800e0801093028c4081240dd2f80234,
  0x124e2400120d90c8005c424b1000e40821fbf0009e88064080a4ad00108081e80390d00148080105100e220807201dfdc00209335cc004610abb0009041bc5001d6080101f002dd482fe2de988006848ed08002a2526dc003a0d7f70001818ed600026080316109cdc4800a01ab8000308351a0003608132b500042c803077a6b4001e08000e3080032902afa900080ab4a8001e64435c00669bd200001c081a49700010880180bafd8000209fdc4001c1a87ac002a0800d0f161da8802c08022250028d0807c08021e5001bd8803215ef4400842c89fc06ae0800c0b273370811e08028970026ac801208017b312909080420525540056621e20001c0800257006618803e15d98400461438e00098191d70008e08059210004d480360804a0f01b6d880ba600f3c000808000bf8d2fbc8028,
  0x809df10001e480b20800095080015124ec59000c08016db2cdd20803808107b70002f08016085f57f00003c80201b9a84006a08002e3336f908174082020700025881b008004b1009378813e0800d210bc034808008002a500f19c801e025ab00064113e680366125bd400ba08435b90003788032080fe090006dc800684df78003c0807c070008c0802a0252ac000c17be74001208a7ba50000d0808a08000ad09b47480360800dfd023ab0802403cb680076b37fe401b007317c0002156718004e0803d1b005a64813e080085d005680804608025f7000f0c80242b35b4001e6dadf0008a644124003e05156001d26c10ec00960801b550483f0810e08005c91f05cc80140803605000d3480780807669015acc801c08079f300243c808c049aec0078080170900a6948046232fb000b6080002b080015d0c9375003609ea3801980800b1500fd88803c080029300c1f0803a080067900e04c8018,
  0x8000fb08001010168cd003c28e17402dc08006a129c84485a60741a80018080a24700c8b8804e616dc40092081a8c300092880180802f6f022ce88024be74b0001623bd4c000c080028d00dfbc803802699c000c080164f1cfa5c80660b6a4b900000880160800853003144801e6c5130004a08000499e6d34801816cf3400280801795006cb4805a36b8c8006211588c005408098f90008b48060080d1870004c4801c080116f0011dc8090047c7c0012a6554000021b3a5400284ee48400960801115020f40803002562003f2080ce99002e7c822815a4bc00420abb9801e4195060000806e7d0008a08d9f4001e0801ead148a00805e06b31c0026080037102f968801e237ea40016045210000608005cf0063fc806035ff6400747abffc002a088392f000038800608082f1001d848028a3962c00380812c6b0002248030,
  0x8063b300024482580198d4036602e2700004348d680012080a5a90017948030817194003e1361d80024080dbcb0014e08082080035f073044801e0803b45044a6080fe08100b100052c808208072110026a0801227ff24001e08011fb02184080020801c990012c48006080dc99000430801004a9d000060800ed1005eec80540800f47015e34805a08066f50032b880080424a800100392e800380ad4c3f00000881e00a9eb5f0000088718239ad800a8080049d2424d8803c0806e15014df080540800151034278804e0800061080042d0df7dd0048080028197c3ec80082e77140052080014b058c6880660838da700018c8044219614000c0cd44400060800f59042130801e0800161254a04800c4d23dc0016832a1000080910c00006043e64001e55eb1800b819fd88009602b47c00322532b8000ab42fdc0008080010f01951480ac03056400b4,
  0x2beecc003a40f15800320800b9b008e6480240c106c003608002830c4670804c08014e7196728800641229c000e025a5001ae0803109006264817008006ad00fcac813808012d1066884801e10c2680004080098f16cd40800c0805cbd00d188804e0800eb900105c80020800a97003c28802a08033410245fc802e0800eb1020298802c0b420000303007a0008e080059300de24803013b384008c1c83ec0016080021d027de0807401cb5805fe29190c00b601dd70007c080d211000408800605700c00ec084285d00008c805e10f9680012080003d08000971b606d011a62c22000080803173015290803c083f661000038801008002ab08004490151690002083acdb00053c80d00a32cc000c279624009e01df000034021048000c08012230010808008080049300ce90802a08004070128fc8012222dd8002a080a79500115c80c60800a1309dcd880a20aa9d401d4,
  0x87945d0000388004080001d7b98d080020800e092bd2c48076080392f004020804806a110004208296b9000c6c800809320c001608001b10188d0804acf50540028045e94001208c28b1000018805a0c0da400060202f8009011ba880012ad60c40012080001d892aa0c0846e20f800121d9ae400680802c2f00abac8024135494001603615002f67be38400ea53fc9004720800e6b0715d4804a08544800300800be939a088800c080045d087bc08036080033d62a61480ac080e3d10002948050153164004808007e11d3bc480100819b7300096c8060525324003c083672100071480da0800a850031c08012140e4c001608c5fa100009080ba0801697025eb481560528f0010e3c7bfc00080818b5700113c80220812a870025e0802608064f100067c80ae08010a50012b881c00805e730005b8835039b18800400800239028f98809e3192a40030,
  0x8018670079b880520800aa914be24807a0936a0004c323c2800ae54ef640452052508049c0800551015bd0800202dafc002805868c001208002572459288008596b580024081cb710007408018019b10000a08017270028d4810e0d356000f6080384b000fe480261445a8000a08007eb010704801a080010d080011b02f86100340403f80026300fbc005a082780f00009880062bbdcc001e223e10001c0813b110009a8803008074fb010068800e08142610009dc80e208000a31c360880140801d21000eb080160824b9f0000fc800cdae884004e081370b001cb08032272f8c003c03d5bc0006080014b080028d010c590096083bb0d00037c80a208007510ffde8832408004bd00991081b6080199701b7fc83f0080073700508c804008000bf1e7674805408019450011dc801e0800dcd0046208050080038ba1bdc0803406961800200803af30020788024080169f00edb08004080009d06edd88038,
  0x766888000401af70000c0804b0702adc8802011322800460806493001efc805c08016d90045bc814a08032b303f4a080ea23a9ac015a080026500a098802c080119b02108080520d60ec012008000c1071fc480240d0a0402e809639c002a081ab0000e080022d26650480180808cad0086cc800c0800b2318efd480160801d63001aa080ce048b6c002a080001d080004382b1d100760802fdb0007748078082a9eb00005480020803dbb019a50807c0de2e8009e08268eb0000748142335868004201c9bc000e088ca8300003880360803c890005448036082746d0004a0804808024bb0054d0801008151ed000690804a04f67c008a28581801f60805d050030e4831423d22c0006080ac1b002758802a080496d004fc4807019e80400f2082401f000070803c44b868001007bc78000839f368001068f6e800749073600046080114501c494801208001df00f9f0805c,
  0x800e87073154801c08af0130000548042025f3800c608ca1b900006c8012080fb2d0001688066080b6ed000174817a08029ed002c8882840800f671c2260840c01a478006e29b3b4000c0805029018acc802e0802831005508800e080010d6604648078082d0010007fc802e08051f50010b0807236440400a20801a2101c428801a08091ed00bdec803a01b3c0004a0a0594004802a59c004c03134400d40805d13016e14802805727c00981e0d2400820801a8913c458807208001b7026f948050081610b001174800462d7440050080986f00343480240803a13002cd480220800ffd0053a08024205db8004a080033d0184c481e6080292100266880060467ec0136222a8000420800dc91a3a24811a02b128010a03f1e4022842681400d0080ad5d00036c8020c8493400044ded1c017608005f303fb30807c072eb800aa03754c012a80d810002c,
  0x800f67001884808c0e249c002a080ebab00073083e2bb7d3c000e08009ef005a10803c0298a80046093846900000c807e9a683000600b7b1000e601d4340118c4656c003e08002a5034df88034088fd9d00003080080801b2501358080529d24ec000e03dc40001e3df204009ad598d000ba047e7400541fa64c0002467dd00058d79580009c08000bf08000fb0717a9002c080472300c5f08060080233500a9708010080002f08000a70f0271003c08001bb0538988068081e835000b4884e6083e56100004c82e2065f1800460809343000fb480680800239014ccc800406ab24001a08031c3003aa0804c080077307e3d88066023f04002408001df00a89c805c083019f0000648016080183b0019b080c0080017b00d1d0809e08016ed06346480580800bc3009aec800204e860000c781c5800100800be9001ba880140800821002440804808020a10258708030c1b5b0001e,
  0xcda66003e42af44803d81b2728000a2cca6c00840800a993503f48026080013308f80080ea0802e9d000dcc800a27ece800120cafbc00180951a8300000c8024080f45500083480847427f40006602118000203235c00040803ac01340800e21001d0c803404b72c00120818e830012188050080913d000428809c0820eb50003d0800407867800300802e3701b738802c0802e190088f080900806d2500ee1080ae4f2e5402269120480224730b400274a25f88000e27fcbc009c634004001611e9c8000804fbb800640800059a40e808014745a0800700800a3100a2a8815e080c09100017c814e08005b3db2a60800602f4cc0020082c5bd0000f48006316a480004b59740001a0a886c014208001f301e8e8801808007cf12a9c88018084e7210000488024080296901f020801808070cf000b108006080014b00e64c8054,
  0x9d8bc002a080bbcf00016080c407aaa800f210ac6c00707df7b4003ccbfacc001a0987679000028812020a0c80024032420009a080010f01c134804a08000fb0800223056a59003408005fb00fd50812609b0f4007202688000200377c0004e088177500001c822e0d6cb800f008253630007a8818a019e540060080013304ccd48102080340f068850800c08070ed0027d880361f76f400c6080052f5d28808014081aaf7001c28801e080ced70017548028046734001e08001a5049fb080300c297000a408001999ebd68801e0800d7900226c800a9d135800c608002870066b4811a1f65d8001808000e5049ed880020801dd700d91c802808147a10010a480aa080030503f700801c43d508008c3c5510001e08009f500ac3c801e080070929acf88036a0b29c001e09b16450000108016081cdad00042c800608019a3003c788002080416b012314806a080003b080007f0979810050,
  0x8002f50276b4802c4bbf5c00220800f7f078948804a08a3340024080045500737c8024025bc4001c0800755003f248024a026cc00200801b650018c4807c0807d0300d8e480e493adf4006e05c3980034041e8003c65a021c0032023b9003420813f4001008002510c993c804a08b36110000888054081a993000b5080061140bc00227da2a0002c0800989332b48811e08000591f440c806808020fb005284802a1111a80030853a38001e02f8040006080008305210080a603a9ec002408015c50017ac808c08058550075bc80182e5b3c0058b2b84c001e0803b5f005da88020098ea80040080c7190003d8800208dfe7d000014801c080097125101c802431ff44015c046e3c02e2354eb800c618390c0002082a1e7000938804e0302ec00040344dc00260803b9f0007588036084b14300003480060b33800066,
  0x111b2800360800f950bec2c803208c7bad000058805221ab6c0062a2b9500048092ecf3000040815a080147500c8dc80660d1f40000609876cf00000c802c080265903d1b4801c080733d00bcac800e01a0480472021a140008080089f012214804608047c3000618801e59eee400c80814fad0016948018260dec012601ebc0012c0822981000bf880ac08001610800209069c31009608006471a1fe48020080028708005bf010dfd001008068170031d4800208004a3cbb600807618507c000e080049d022198804c08001750139e0803c086442f00019880480800b6fb01378802c08040a300290080280800445067410801408287a7000068804e08068450049548052080062b0121f8826a03bebc04b008001f70188c4803808000470394ac804208008cb00a4e08012cea2740028080894d00141c8032095228002410000133de100803c0d74f8007801d8e800480800db7029c48800c081c9af0015d0800c162028006a,
  0x1f75800c8081e199000b7880be2bf7c400240d2aa4007408079670001f4833c03923c0132287200002e0800dd501dd6c80681c975c0042080109314677081923f51140102080042d032078807c080015d0209708042080ef45003264803c0828b530007bc800206f850003008007eb00e6f080040211980030081b99b00196880447f1de000220808ec70025ec807e08000430565e080d40591b8001e1be224000a3165a8001202fe2c00540441b4001808000e5164c04807a0801c4b003728807c0800eb7021540808c083104b00014880a002761802941e63c000e008018c10e248080461dced40066b1e928001e08003df0fa44c826608afe000884a5bf0001405a11800ae0c6c48300000480040a10c400b608055fd022628800c0802bf30bba00805a05339c0064080065b59af6c81c4057e44011408008c305b7848166,
  0x7fb48001e67497c04d0591fd4001605c70000380800e0902d370806408006d3142ff880c60ed744003c080e9330040bc803c4d5ac4002c0801aff1906848028080624b004c8c8002224aa000280805111001c5080080f46c000488ed8100088021de000a40f686801da080266504e52c8022081de0000c08026f501b85880440ded4000164cbcb4003808008bf001f7c801206f800015603238406901d5c5400340913729000024800c07e5dc001808000a30800101030dbd002a0800edb001d1080260694e400424878e001de0800347043884802033fd0c0094080110500375c801a16f1c80064078e4000389cc3b0002801bd800012038c940012080919d002058800e07955c004e034780004c05770800ce08001c109e1bc803609106000040806253000c18802a080120d0095948036,
  0x826c1d00020880960800ce507bee482d008011e7000f8c803c080165504336480400802ac509bf7c80380801d7b006734812a08002c50057f080720800cf100243c8002b73b68004c0809185000870802a080023b08004a900cd450120ce778c001e054ba000080800199112570802e02c8d40030087bd0300009c8030548bd400260805c6f00107880643ea960000248709c00c0080052770b7fc82ce08158c3001e00808c11a968002808003ad07c12880140800425185fb0800c0500d800b4080293f0131b0801e08008a503af6c8168080375d00151c811e08015371f384881b8080098506201880480bf108005a091aea700001480040800c410564fc8096027840000e0f26bc01080f08ec000a080006d0800107139081000694b1bc000e415a0800c429ee30000602dbdc005a0803a8706e7908030080079d03dd70805c02fdb8005a2b225c001c080201d008b2c80a802565c005a,
  0x807af9000260802408012b3002be88030156db800702feab800540f1ad00074037708001202e46c007e07958800d003652803980226480420b3da18001e08033250115cc802e08051a3001140803c409f68003c0d49d0000624dc2c001208fe20001823bf500042080044300417c8174082f179000834803c06bea40018080003d11f40c8038080944500094c800c08188b900068c801201cb10008a08221db0007c480180801565140944806c67ba2402c40800e2100200c80ae1665100238060cc000365a5acc00780816183000bac818c08622850000b4803c08007130328d480665d96d8002603e1ac00362d27d0002e08008058d417c80a88361b4004801cc8c002a0805a950015c080320803c1702b6fc801c0f0384000e080004f08001c1052169003c4a3570002e12195c005c2f6ac402e2,
  0x679740222080078d2f085081c47e74980070074ef80030189b2800f80806c77011a0880a220266c002a08027e300b00080ee27c77400f2080007102fcc080280807f43002c7080080800ab5001760806c090348f000028815c08004eb01e0d080420800cf7053b34800a05866800060802ee7009dbc80125aadb8001a08fd77700001c803c082f55100005c806c0801a1707e604815015cf4400c00d82d4001c080503f00138c807e0a06b000120800313007d04803c0801f8501ac64860002deac00840830bf50000b48066080020b08002dd00d4410014080078b0048888024080f0ad000c508024080adf300950880100800295039af881100784e8003a054984002c0878a1b00002c802805d3fc002c0801525008914801608001c100f168805c138f1000840805435024128800a080204d000954801a041320007808003730ae290801c082642f000678800c0800f29098b2080b61e0754002a,
  0x80085f095e98802a080003d04b1ec801208007ed01f7708018081b1630002a0805408173210001f880988c0398003008bb3b5000068801ebade04000c083d35500017c80360800fef03cf58804208003fb0cc07480520800283095d0081c4080037300486881980849c5d000058836c080008308002b306f67100160757ec00540805fd50169d48024080315d028d348012047430004208379f30003548056080191b0181008096082de2f0001cc8096020eb800ea1bf14c00100800aed05d4bc802a08824db000060800608106c9000edc80420a4e50000697fdc40020080071301076c801008006c528317c8032092300000c080180704472880d249e044014208988db0000c080080814ca7001130802808003a94b9060801e080061f002e2c8036085db4d0002b880fe25a45c000a080bf89007ea8803c0520b00048080480b003a20803608003cb00bd84801819112400d2080004927db6080c81e8f50003408039010223f880ea,
  0x801709000eb8801808007bb0022c8800c036ba0004a0299440082080368b020748806805378800480812323001928832860fb280318081fe5900007880081fb338000c083beab000140802a08b3040048080035f080036d012d6d00046ba3e4005408005d508b20c809808093ef003f8c802e08658d50001e0800c080049d5cc418805c080decd000130801c22c30800c00801951092da880920239ec003c08000c70143fc80480b3ef40088080bb2d001ddc807408036af003d34803a8595000014c56e28004e0806a3700c36480280800cc7001b6c802c0800ef9002aa4807c05e49402ee24264003f6590bec003834eaac00240c7e70f000004804c085cddf00003c800802861c003c0800c4108bf6c805403e71c00120983f000300801a3f0b3a7080b87f6260007a08318dd000994810c043854001e08135cd00049880120803229000744807a080007f08000c704de01001c,
  0x7b12c002a0801069002670801e080d7a1000654800808000d3080050b03c1850022acf2c0000c08005d549807880420800c25046a648062045d60015a0e808c01200800ffb53b8fc822e22ffb0004807cf800008ac2f10005208031a90011f4802402cd240068080242900073480120800071080010f211c910028081ba070003c0802c60147800a802907800ee080bd9b0001a4825801dfc400f20804bad004f18806c0804c57034b70800c46b358002a01d6d4000a075c9000420803f910549fc806608010bb05da80807409c0c80096080129701316c80a0080f5cf000a74803c0802e6f04d70c805c0809b8d0001f4806c35de2c04e408005cf5cc31c80300800c9500c9fc803e08000612b4a808016080035f009f54801e080057700394880620803cc005a07b020000c0809ebf0003f883a0030318000c0800883028d108038a144c0000c4ac338003a080e8790002ac8006,
  0x3f214007c2cd09c01dc080026b080045d00e07500ee080041b006600808602fb64013c13eeac005a0718c8001a027c4c000a080069d069a808030085b9d9000060803008000470800329176c410002080013d08a56c8010080392500069c805008033fd0050ec807801f8a4005a109b580082283d1c00901927bc002a0807cf70004e0807e080020b0ee764815870e6ac00ae0801c4500716883d808017d511ea4882e2037ec400224474200036175c5c001405fa4c0010080c97d0081848038080109d11c77c804006881400600801feb03564c800e080132d0012e0800a0800b1b19914c8006080f01f005280802a33b6940074080035f625b448028080045d035ea4801402358400360dec20001c0800b9b001ba88018080ded1001ed8801e1db164003c08003e501fa94831a059890002a080b39b00053c802a0800455005ff8801c080000d63b370806c0e8158005a,
  0x80085f012e10800e080079d1c6b1c8016080f0f10039a8803208013ff01160c801603f558000203813400100afe9c001e08011e70045d880264723b400ea082aea500024880161764cc0032080072700c77880120b4f1c000a08032b30007b080140801dc50034e8802a134ce4035208000717aa1b080a804afa00110080368f01000083d2083027100005c803a8f7ca8006208001cd08002e30139f500ba0be790005808000ad5bf500802608008dd0162c4804808cd1400160802629018c48801a0cbc8c000a8f45d0005a080041908004490065f500080800515007ec4805e0810133000210803c30ac38000c08019a3000ae0801a0328340034080010f06ab0c804e15646800500800119055d48801c08361d5000270805a8f0364003c0ed18c00e008ae10d000074804608001eb009048805006414800ac080f2bd0058e080ce0569b401860dc52801420816ff90000fc8134,
  0x80590300266c82380eced402960801c27166e20804608111290020dc843e0800da30169688072085c5c0012047370007a6a643c0006027d300018023de00040080391d0028208018082b0c900039080082eac200028152f70000206bc14007015843c00c20800a81002c78c00c5d8770000a451f1400120800611015cd880920806e8100433c806a08012290e77208014865808000c0de6a0003c0870037000178802a0c070c004e0804e5f00f0b88028080055d003618805c8eedd000426c03a4003016162c00960f7d20004608008bd55767c823ca9c6e4010601cd1003bc0e2418001e1715bc00180800239016f0480122a40b8000a1cab74004a0eec60003c08001c903bc78802402c920005e04230c000e08025d9001bb88010081de210007688006080cd3f000a8c801e08052ff0169e08018,
  0x36970c000a08009ef01e3608036025a34001a6a564000704282e0000e206bdc001ea59818001c0222300060081027d0023d08018080beb1007920800608cb0470000248068080036d03057480160be87800180802da1010c68801808100b7000d688030020d780018040ff8001e080100f001404801e398c70004208018b300cbac81700549ec001e0802a830ce5708006080179f01c1b4802e080c6eb000348819208af8b300002480bc046bf404f0080097700360c8090ccf0b4008c080dc49002714805447e05400100a5c9c00565c4740001008021dd00cc608036080004f080025f0be165013e0809f3b0003d8806c354c60000e030044000a08008f5005c708032080480b04050480063d6e40004e080197901309480240666a4001c710934004e080012500fbb88014026b6000280800823bf397080200800683025e508006080a0b700d10c8024,
  0x23fd44005a76c47800420800eb116baac804014db64004e08000bf1261f8800c081337300051080060800b9301665c80500800cb5651b0c8066080153d0101c88042083bf390004b48034081b1810000b4802c0805f65000584801e0b8d48003a23efbc00660800f4d07daa88014035650001c08036d100586880300811eed001158802c08027af020860831c080e90b00070883667f26b4009008002a1016cd480427c1898000c09c66000601462e0000e052ce40012083d4630000a0807808005c93f00708058080e2af005700801a08331f1000094807e3d6d5001661db14c003e4e6d58001c410250006008000670dd3d08044a6601800660303bc0004082fbc700015c801404d504002a0800f0b006928801208d301500005c81da0413e0006c080443b006518801c074af0000601da6c01220800617d6288082a626cbc401d408014cb00274c824c,
  0x857a27000048803208018f521d724806031c514001e08110b1000338804e080096b0023748070080092f001cbc8012080badd0002b88074093b80007008001b700b9a080200808b0d00c3e0806c0e92780058080708d001c08804a2091c40048080178d0c5c0c8012063b30004640e90c000808000d3080022304f9ad00181d118401900800c07002b1482ae18cfb801f608016ed0103148032080127d001988804801ceb8007c0881c4100003082645a84a8000808000613216e88034462d500014080025f1e6428800a0803653009eac802008000c1080015b0997fd003a08007eb2bb240804e049e0c00c231e76000423908e4002402a9bc001c0801e49001014805008514f100007c801e80adc0014a080135d27c61481720563b8009eb3342c023e0a01d0015808050e301cea0809a08005cf016a648002082830d0000b8805a080144d0039ec805a08006bb045340801e08078ad001e0480b4,
  0x15ed7c000632db08001008010792c20088074d3b490005408000a708aa888006087426f0000dc80480800b230446a4800c231a6c001e01c2b8007e08032f30325dc80ae08004bd002fc0804208001bb120c8c805a2a19a8000408003710f0600803208016af000cec805e08001a5797fa0800c08014b71a5ab8800e0800e7d207ee4801e0800265048290801808030fd001b408034080a49b00dcc8805008000fb08001193406e902b68adb54056c12f2a400d83d97cc00060421b8004208079c90043e48078493a54005e0808f69000678803c3b877000140ab19c900000880220945ddb00000c80060801b05120eb88054089070000e0803103004384803a080001d08002a136bfa100541db5d800a80807883001f98800808002f55408f88018080458f01d36880124e077c00b208410fb0005a0802a080007f40e4ec81280801115006b2c80c4830ab4033031cc5c037e07fed8001208ab88f0000cc8006,
  0x83a20d00045880163bdbc4004a0ce968000a080030500660c801a080035b01943080d80822a270000a083ea0800137013e8c81860807dcb001fc0801c148f98004e0801ca5010b3c801803855c0012086634d000078808c080132706e0008016083b401000084806008000e508005d1029b8d001e0801d7d009978803c080100f102d20802008007c30033e080400811e4b0002a080180806607000810801e080040f14856c80724ff1d0000c0835479000108801a025c9c0018648f14004e5972180034147a50003801bda0001e62159c003031ab8400342bd43c01e0024fcc00300800f5b001b2480200801337016cc4801208128a500027880d22c9e34011e0802e0100343880ba080051500920485ca16d4f0004e3eb14c0054080160f000e34805086f56400040800269141774802a129f30000e2ffa5c003c024bd4003c71a454001e155c780012,
  0x8e89500100084ec5900015080180801345006f608026983d34000c21c7ac002419a15c00060800cb9004c4880220800a5709a2248050c2d5cc010608000ef02668880209db7a800880ec02800204aa03800d62bfadc00ce080242901efa080be080016708002f9022c2d000e08007d32b5118804c080085d01a8b0805c0ea2f800c00b08180330073bb801f60809e810004a48092109dd800163ca794004e0801efd02fa00801a06e914001e08140930000d080d0892d10003e080460300212c803a080023b00990080305fc3a000980ca7f0000a03fb9400140b30bc00468e20a8003003b088006c158310006604cdc40002080195b000b2080100802ee7001f8080540800565020868801204527c005c080087100239c801c080159b19d73c813a0854f0013639320401ca081561f0003d080243b69480018,
  0x801d090d7034801a08007610110a880a205f09c002409089c000c080050b031e34805808e1e350000548068865d5c0012a71980002a08001a5b1d90c801008022f701982480b07de21c08320801b25029a48812e056c74001004392c000c5ce7040006084a8f900013880320800c9559618c803ca5bdac0018022d140016081725b001fb08044080059986b59880426f8aa40018080010d043e148010080024b080031d0064d5001e030ee8001808003c7007db8800601cd4c001e0801d710013208038080136707c4b08010080016f437790803224c21400540800b1b02de3c802e04f03800180802047004a28802689527c005a080179f00b378808a0406dc010c396774001e083d8850002108024080d49300382881be0803eb9003bec810c080039701d7248024240564004e27d77000d80559e000cc2800003cb93a8c3e40801981006000806603159c00f2,
  0xb70f0002c01dd88001002e3c8009c080c119000ea0803808004630068b0804e08020a10008b4802a080092500aa0080946eed88006e0416e4001e080039700bd40802a08001e7073e4c802208004fd0049f8800622c3ec000c080b85500185480440841fa10003d4801c080022300d4f4802008003d144b45c802201a4c000aa177254013c080120d050334819a080084100d0c0807008000831261e085ac1d0d780060080080f16ec4880020803925018a6480e4abc05c00160800329344670800c080042d12f768802c0845e000280800295007dd080aa080112d09c814800c08005ad83dca4801612517800da08008cb0146a4804822d2b4000ccf3fec001002556c0020081315700014c800abb5588003207d36c000a0253b0002a0802209000a5c802408728f900003c8048081a28100042c801202fb200014095fd19000028800c08012c108a320800a01b4440048,
  0x4927c009408077e100fe4c801808613cf000144804e08008f5035be08038286b10000c93a82800520801f49083cdc804409c7e4900001480820800301010d88819808017b9022728811a080006b02b76480aedaf088001211de94001a4267f0000c08001390196188028080cbd5001248803c08002b30c9630804a08044f90035a482b633ce1002780800eb700118080480a39c75000010802408026ef006358800403e2e0000608009250031d4801a1f73600270080321d0123808084806df800cc08f3ac300002080a608024d905b98c80661fca280096080109d0085448062a0ee980034261030000c0807eeb0023e8801a0819b3500035c801c02ab1c002a095da8002c09be40006c0801e2b000f88802808278d700013880060802fd102fa9c803208013f3002d8880161ad09c00a218ecb8019a08017231131ec86ca08015970011d080200801c3d028f9080060805701000344800a,
  0x80c75700068881260389a4000602b33000302da7b000880b8da0002a080025100c60c800c08000e508a2c4804208016250721b0801eada03c000208250390009b0822e08003f507121c801008013f3299c4c802406f48c00207c710400a20803f3b000778803c0335300004080085d0077288014080535d011900808e2cf5ec0020021c7400102b4cdc000c65016c005c080146b00de6482da021f0000060800c9d039edc8038080184d02bdec80b20800067080015b02cca1001e080098f0033fc8282080d4050002a0818c881e6800147d79e000220858b3100027c801e08000b309cde0804e1bede4000c7a44740032d6fc58001c41c6d00102086b57300003c80204a8894017e5ad17000149265780018034778002a0263cc0046080049d33e1188008080d1b1000188808410d24001562d6c94033cbf507c0084,
  0x800e9b06ea9c803608005cb6a6d88802a01efcc0072080013903087080180800fb31aa2a0808c0804679005af88198192058000c0801d41000f4080a208291c00180801c19000e2c802e219270008a03987c001e1fc560007e0801e07012324800e1258a800d0080005919af28800c080092500dcb080ba44cc7c00a214c6e8001e872b5c000c080070900a854805a0800a670152108030080de19000a50801e08021a100396c800e08033fd0028e8802e08086cf00549c80180cc12c0012080564d000948808408001f3184860805a04602c02ba10000710abad880c408004ff052ef080200804bbf0014508052079f440150080247f002154802401c194009c0805ffb0048e4801e46785000ea0800101080052f010e85004abee6b8003c0801475000bb0800608002090119bc800a046dd000144ea8f8014a084468f00005c808a080aa4700536081a202e89c02301007fc00ea,
  0x8d4d6d00002c8060059df4003c080040708004bd009545001035bc44004e087121b0000a8803c08050ed000ab08044309008000a08ecd7f00003c801e18f49800120800bf5045d8c8060099854700000c807e0801181008c28802c080ef71000100833a656634012e0854fc10001308186755d5c02be505538001c08944bd000030801e080079f130af4808a080040f01f4a080080928f000160801087014d0c81342b5914001047b68c000e080c019000ec080040d4748001a05368c0064080025701fac4802037ef4c002208003a10800611009d9900600803e3300d54880363cb97c00ae6c861000180800e75267900801a08008cb012544814a0b19f800c001e20802161a72ec00c6082d9af00010083f00e8c6000280808411015450802a5c2044005c1634a4005a080358101e3d080a008008ef013f5080380800053080037712b7e1003a080202900fe7c800e08011f50178f0802e,
  0x1a5f70000608004630a8d7c802a1a6590002a0802be70bb63c803a1b73c8002608073e5000d0c801208001af01e098802a01976c00ac080201b080c1c8032046d78006402eec0010a080042d00755c80e2bd754805b208006b94a9e148258dbcf9c001a08006fd0719608006196264002e081a5eb000258801e08523c00020754a8001e03d15c0012080047f03180880340800059080009710a191004853ee6000620801a2300f23c802429b1e40060085bf4001c0800d850020ac80260366500018d767e0004225d47400280800fd12e58c480020806751006688806a025bcc001a0d454000420805f110178cc803c0812b5700049c80480813cbb00034c80581df394002c081400b00037c80c60801279001960826e0548f400140800b2900a53480781da604002806e6ac02de080013d00b420812658f67c01020807057000910802a,
  0x480c803784b5078007c0800071038700801808b2f000480809efb00d5c0802c0800b8d008308805e07a25c008c080ae610043f48010054ef4004e10d0b8000c0805585002c40801e080127902904c8036080031306c708805602ac640094080163d00579c8080036e84014e08203090000a880a408013ff040120800608006fb614ffc80be0800f4f0013c8800608001f7007404800e0801e71001e7081a80478e0000605bd34002c141e5c000a3b1d68004a080105103cd54804608019fd05b8188044a2044000120d41bc007e0339e0001c0823cfb0004c8802a08004bd6c15fc80540810b95001f5c8104080cb3b001bc481620800641799ba0840c0800dd5024df88006080028710a514803c9ec70c00560800d81007be8818a0801d410241d4803808036ad0205e480820301b000cc0ae1f8002c0f21a000220801a7d02067c803008034c900279c804e08000ad0674a08038,
  0x576ef8000a081406f001af48032100006502648080180800745240f50800408a0b850000a880180807225000288800608013490046a4801a080b27b0017d88064080062f00d3b081140308b8006e08035650006f48096080dfa3003ca0805808000650ad49080066e8ecc0044080065b04d2f4802808379cd00020480244bcc3c036c01a064004a0805e8b004ac8804208da940010089846b00003c801208001b70267308020953ad000306052f0006a9bc37c000e0800071043ac0808e0800059080028717b9d500300800a970074c48014080877100241480c01a827c002856384403fe27c730003a086962f00003c804492e7cc00480810223001b1c805807ffec0024080568d00057c80140800e8f059774800408000617b123c803e0c09e00004024ee8005608becdb00001480360800f4d00c8808024081bddf0001b8805ad75a14000408015430010bc80920858a8d0000c880ae08404170002b4808a,
  0x14f19c005a080351d038ef88056080c1bd000a9c80181a954c001608025cf0009608054084f085000048800e08004a9036d2481180800b29028b248072230c880008129058002808000df08002d7014e39002c502c70001c091a58000248a28c002e08126f7003408805a0d4ea400a208003a901a280803208030fd006b1481a40b75540102080d6ed0019f085700801945001cf0800c08004bd02a92880b2029f6400b4082746f0000cc8044040d44000a08929d10000f080369a0b24003c080038b1b9ccc8018089c1c008c0811cdb0013f480100800f4700d5e4800814b3dc000a08000ef03ba00804e14814c0026cf8b480052080002507031480681af6a40012024f80001c080556f000348802c24c8f0001c03ac08008a08002a50766ec810801c434035c42dcb4024c08001016c200c80be0454c8019a0800611024074801008074b9001b9c803e,
  0x8007619320dc810e080023309aa7081c80800199080024b02d1e1000e54db4c00040e0a0c00c2080f9110000e88190080872f00e298849a08a37c004e080144d15b668806a0802ea5001e848050025bbc001208008ef012830800a1096bc00083e290c000a0800e17003138803c08003a1179d00802a0fad64003e01c49000e208003a9006b1c803c0800089080035b04d1fd0036cad1d8000e0806f85003fc48048666df4003a02092800843922e001222d24f4022e080044f08006b90041c100601b8600002e080040f00a35c81260562080018080038f0527e8806e080150500d724800c97eb2c003c1b66ec000c08000c508000e31cb92d000a036210002401a028000c08034d30386d080c80258a0013836fd90019c14e06800c8034b6800f44b9a8001f8080244d014d908200bc59f0001808003e5abb6e08016071c64005c3504d40010,
  0x87550f0000288124a44810007408004450b45f880703d2d6800c20404440010466644006c0802a83025b54801eb54e500072083bd8900005480120802ab901ccc880a208001d35aa8cc809c0801619008d6c803c037fd400384581a403d20800593070340830c0801b410775a8804e268964000a081b6010002588050080060d004808800408a21000381217e0003c080010d4f611880760a75ec00660800a93002670804808002ef206e20803008006f1017ac08072847a340014081a66b00098c80d85086c4007008043370040d4804808004490253d480566fe668001e0d4f44004e08031f7003350800408002813f15a8801e7845cc001208b5943000078802a080206304c2cc802a080175d1bde00801a06520c0016080064d070fe08030500dc0003008009a9011be0805c0816b49002d288022025e6c000608009fd26af48807a08000b3192d9c803a2118300072,
  0x8461050001a48062932450007e08001b101368482a4100003b5ec20c8206195160008808075fb003330801e067a4c007407dbcc007c080098f5cfc9480260aef58001007c0c8003c080336b002af0804205f994001a081181b000c088084124eb0003c0238b80280080127101d478801208006651aef1480120558f0005017f5d00006071344000a080019900963080609ba69003240800cb315c078801a0231a40018051c7c004208006d308007b500226102525dca6c01f22d9f28000a027dec0002080015d0ac00080642c05980024246d50001418224800163076bc002a0800fd90e5ba8803008016f9086b688038029398037c60b580000808332e70000d08082080229f01731c8002231ce800340831f87000900803e08162ef0004fc800a96b790005005cc30000404cfc8000e12bd14008a,
  0x8000a708000ef40f101006408000837f3fc8800c1300200048080010741187080f80800b4715b0e0810c08002c52c27e880b666893c02a008008cb002d2c812628351000060803c5b003d3c8078027e6c000a097f80000808086b70026b0800607a5c4004008004cf013104800cb7144c003c0801807000fe4828e0800281007cf8810e028ac4001879c3bc00500ffd64004c08009fd00243c804208000bf08004b101fbf1006c2ae05801380807be9000c788018057ca8006808022630ab188823817fd1800fc9fcd8000240800df30a89788056086132500002c80f4064b3c000203cfa000180800cc70369108054263dc8007238e12400121a50400066077264000a0800d0f0022e080324bca64001603e55000500b8c3000a080e9b000383e30000036080120d1eedf4809c0800107080061f010965009408006b91f641c80f2080483d003bb081ae,
  0x2d18e40006080bdcd008a48801e400d94002a071c5800140801237002b0080ee08006c5044bec804a022090002e0802eb1001d4c802a080006b080062f0573610024b3d9d8001e07f86c001a09dc28000a080454901d514801201e990003c955368006e9b476c004208017d506f8688016080014b9fa1dc80120816d59000a38800602364c004e08aeabd00006080080aa5f0005e1a69ac0152873950052e0344fc00160826fd5000078800c046530004208000ad0243cc800608021fb00408080780801c8b095610801807f02000020214e4001ca32d14003c080246704b8dc805008e656f00002c80de0808491000eb0810c061c98005c08374b3000280800408046d3033d0880080800511002d08807608002593e001c801401a1bc0090080016f009cc480dc1d2e9c005423376c004a16c340001c08000b51ae9388084081417d0006008080,
  0xbb9b800484c988802ce080257300416480a408081a7016cfc80549dc1bc002a080110503bd0880ac16aaf0001e0804783007f5c80c01431cc04d40866d0100003c806e021110000c0804ab1000308803a090837900003c80140804e53000974801e456c8000cc080092f5d7d7880065526340022080134f003648801e0806fd300032480080380fc006c0802345009a4c80040e262c002603c6a0000a2c43fc000616b30000380800d4f001190834608004ff01e1ec8012080011b12eb20806c0806593005da8800e080025700cf1480300800e8f001504803602efa0003685586c0028080cc590045fc802c35473c009c08002a500b49480f00c3d3e7000004820a08000b307c06083000493600084159118000a1c479c008a080002b06db308042080368f00b8148036041ac00006080080f01551c801e13162800141000a99001550803a01b6b4000c,
  0x71942400ba082fccf0001e0811008016b504a3c0802401d7080040080b713000918801e0805f090006e48030b16b4c003c080096b00efc480660801e0b000f18827202e20400220805ad3014610805ca24c1800960828c870001b48046663a80000608001cd924924804aaaa9e0004e0810bbb000814804208089ff003f4081ba08000e517fcdc82be080035b006d50805604c60400060820e97000248800a082d553000bc4806260e44000660800971002324801c01c224004202ba28001a080a02100046c8028080006506263481260c1a5800b02030a8011804786801e6080005308001370368950068080438b00589c801ebd4280003c080002f33ea68803607d584000c0800bc315e08c802a0800509011b10801e080005306dfdc801008002e3080033d007615006e4243b8000a08006412a012c803e08014b10992c8801602901c000872e3a4000a080006d03b358804a0806c9100a5c48006,
  0x73acc4000608009a302d4c880f606d86c003c080025708004a30119f5008c08000e5a9f6b480b877418c00141268fc00b208004c10095a0802a080ac7f00039c814608000970217008342080074500d57c801e01e4c00028080035905d5d0800608041bd0157d4800e080b8750074f88072019ebc0052080116f3708c0800c08001070929b880382198680040080b6e1000678802a6b54c4005030d13c0088080026b5477ac812e0804ccd0004b883f00800e21001d3880160802507002acc802a8d4c38004e080115f00d6bc804e0800061040740800e1c27cc01aa0801b910025d0814242f42c00488dd40400540800aa90119dc802a2edc40000e0800c8900644c803602f1380024081ad19000170804c080025901d62880d2083143b00012c808a25b12000320809e870069d4800c080050300797c8052054a80001a01ebe4001608001cf03156080680800593196eb08396080dcb70007dc80e8,
  0x803fe900fcec80e808000ad02e49482120572a80006d9178c00341830b4001e0802dd301a7188078080032b14812883320ae6140058080472300f774800685498800060afadc01227a811800902af0b8001c0a4eb000501097b0002e0804219051ccc800203caf0004e080007102a08c8060046fcc00240294dc001608004932283c081a022a800001608004270a143c80aa08008699db980801c2716f800900801c8116d3b881e2080529d0036dc80ea67c5b000402ca5d0002608023030006a4833c0b2edc00ea080015d2fb9d88010ca7568008c024440002e08009d97fa964803809acae50000148052d4f6d0002a0800eed00801c801808de739000054803e080044500d9d0805acf9bbc0066d27090002e08184df001a4c8018089ba4000c107c04003808015251fdfec82a60256d00004827a180042,
  0x815ea700100c82ee3a565801b604ea04003a06dc680012080004f1f2984811ac3df20008005482000364d6cfc000a08002cf00cf608030080009508000a31204810008171550017e8555ac002c080083300971c8022080db1100496881040800be1074c5080280800c8300378080ea82778400800803fdd00c4f4800408003b932b97480680831cb10000f4809a088ed3b0000608030080058f006540822a0800053080055102e33d033403605400ea6741f0001e080028d06acbc805445bc04002608003fd4fa380800c0801a17002ab880640800419853aa08002231d94008a080150b10b458803001da3800ac0fd830005c01a0c80102081cf3700011c82be0800b11095758801c1b73e000620800191894cd4801cba8ab4002a080296901a6d080b602f68c005806b54400360800ad997e378803c0800959229dd0804e08000b30a917c808052fea4002829dccc005c,
  0x4cb7c00b40322b4001e08452170000b8801608360110000cc802c029354001608015f70766388066074fc402640800ae71589f4811c08023350e0ce481560800ec3012070806408000c5220218814c080a28b0004d080121e16e40034080045d715134800208065a501b50080360801a3f004edc80ba4aa9a000be09012c0062080a1c30007a081f0080582701f50080060344ac004e0253f8000c085194d0000c080a40800eb10b2e98800608021850014ec804c082149f00074481020318f001a01809d0011e080e6ef000ce4818e080058f00f21880400800c2f00307881c239345c00da42b800004808217df000830800a08bf2c00120800137051798802c080732101c0a081b401fd88000e08005cf064b4480125baea8002e080023b08005bf00bdfd0068537074002a08051b9013b68804c0bfd60011626030c019e0a94d1f000008802898b06800480e2bd80032,
  0x8001eb17c418801803aff8004e08046f9000d5c808c09634ed000014800a08066f5000d20801e7c78ec000e0821bad000ae880240856b0f00028080780499d0001e08050b702af4480cc080360504f3fc8054080061f005f44802a08006115a67c0800c040888002e21f95400725d427800920808207001f3480540c569fd000004801006468c002c0630bc0028080247f0025a480aa0847d67000380803a082322500021c81260811d4d0009c0849a295ce40046094b00008408099cb000288802c08001cf00dc60800c212fc8004602970c00020805fe700f698802473b83000420800ab5031e4c80ba08053e9002468818408003f104ec3080f2080079f0062d480340b5d1c00b608030e50049a8802e091699300003c800808012290020ec8048080826100049c800c08251e7000a9c8028a0d40c0002578930002e080017b9905ac800c3fd6a4017a0800ceb371b0880860a37d40030,
  0x8002690101d480109f26f400ce02521000dc1000049080010d03eaa901b008007eb0cb92880c610cfd4000e0c2b1000780bc12000122ec774000a08002690383b880f2080365900068c805a080ca070001d0800608011fb005adc802837da0c0062083f6fd000310806008005a7967b50808208001fd047b5c803801ce94000c080ee7b000e8c80824a57a0000c08230e90002b8807808002652456b884222fdc8c0024be100c00780800083080075702943500246bd704008a080098fb7ff4080600807d3b00020082aa0803f3d000a14802607ade0002808002a5070f50808408003fd1eb478801803b50800c80211580022080027702d1bc803e6697480028062ef800206921f800a81df308000c610750001008125d70007508006276d44001a02d9b0007608005f30255b4803808e58c009a081f5c100036080365f226c070408068d10002a4800a,
  0x8023a7090134802e0800089031ec0800c0802717000b28802006e0a800e208000e908001a30603250008081410700032c8082080425b0072f08002068dbc007001abec0024080a0010043ec80380804e67010f9480043ceab400060800035080b20807e0809f53004d94804a080387d01b97080100852f0001e0803c290394a4811008037010238c482e6080017f080018d0f6f79001413a3200004384a68005008118610002388034035250009008099bf0002108050044db0001e087d521000134801c0e9f94004408057a901ab6c8064080010f08fdcc82f008001af22c00c801e0802b6d014930801008000bf08001d304eab100141b1f2800049718e0002406b088004801993800c0645c48001e52ac1c01ce6739b0003808001df08004c7021341001808021a1001490809008010c915a730802a0804bb5038d4c802808005a7d5573c81b0036f0c024012cc54001a0800119080012524e649000608005290641a48030,
  0x806be100d9fc8028a04a3c0056464cc801081f3f1801ba0f3f9c00c20e15c000e82b827002b401c808000c2ecbd0002e0800503002d3c800c080a76f00072c80081b001c001202da480010080310301ed38801a080098f00292c8066209308006011ecd8001e0800d4f00e2fc807c0a047c0024b37ffc001e080077386523081bea6c57c00b808009a353079c80b6080035f00b8d8800a080041b534c9c803c08005e70c5cc480c60802f6f0006c0803808000a70ba190807e024dc4003408015b500462c818891716401c0080044f0d1a3c804e117240000808000c5038a10802201a244001a0829209000418804608947210000cc817608000979ae8c0801c0800017080009d1243c900361a3d3c00620803a63027008805a26ee1c024c080383501a4dc82fa12ad08012008001cf0544e8803a9eb0140146080e6e3000458800a1218840014,
  0x80076d003264803e01f3a8000c08000e501708080469cd02c00441f2a940096080116301bec080100de2a000326fb3ec0018094144020a457e08007602f40c00144a2f9400160c676800b001dfd800780b7688001c0704d0002a080881f00189c800c05fcdc002405cd84003e1f6a8000640c29e800180802f270016388054086dea1000060844cb5d2780016080473503a674803e0668e0003a0800d2b00657c803208018c70174f8804808002f90087b8800c9108e0009c0800047041de880ee35652c03a8080452b0006e480420eaa38001e03f87c003e1383800030080017517d4a0800401c968001a081b0b30000dc801e7e0ce80054080091d0f3400803a0805dd3006a5c809e8d91900040032f100056091373b000014812408000590925d4806e07960000060282740018,
  0x837f7500060c804e0800191024ae080720801c55001a1c80365738d0008698c33c001008027730e5e9c801803c024005003d574004248d130001e0713d4001e0450c8012c0802d6104ae40812408496b100007881260269c400240800e27666534866808dd30f0000148022082094b0001b08006080015d0800241092f7d000c087bda500018c8002080008b080021d2277f9001c14f9d0000253a154000a0800dc7718f98803210dfd40006112d080028080e471000348800204a83c002e080047f7b9318802407cef0001408001f7345a78805e080240b04bcfc8018080dfb7005c648092080035902d7b8811a08046390008d4814e019f9800080802597002398801008001510b5a88801808000b308002a10d6ae90032332434002a44f030003a089d00100008482220800cf7213a9881100b4de800820814425000384822a034160002e2d990c0066056d18003e0a4c2401b4,
  0x8003970684ec80605a2d6400123ad368005a0989e401ea08018b91f2cc081e20224d401c00802353019e3c811aba5388002a08007278fbe3c80743781fc00c003a00c000c99bd74002e080036d097db88018080374f0185e880028055bc000a080002b08005d1083851009e13b86c0060080107b0097c48010080015d0800167020ab5009e10322801ea080013300c93c804e22279800680804c21038bb8837801ead802680801b2f054048802a42569400307e62ac004210001190bb140c0b415e0e8001e080120d006ef4800628695000140807ce50033b8801208bf73500001c800a080657100051081260c801c001420bcc40042080109d0c4078807e01d2e40108048e3c00dc08000ef01db2c80ec33702402da15304800088db7e8002a13e464001e09ea56b00000881004f6938000e080d29d0043fc80400800095bb60448018,
  0x80bbdb004da0802c02f8880028080cea50001c8804241505c0038083db250001048066080c5470027f880460801b55009924802405177400320800d1f013e4080220d91f4000c080024b00d91480440800e8f00ac7c801008005d503549c80363c95d00030b93070004a080421900124c80e2081d4730008e8815e01bc4c018a0800089080028302c41900e498d480005c202f7804b40812805000f60803e1073cc008e09dc935000018802008273a90000e8804c1fe690007802c100000e08359ff00022c801e03edf80006081fccd0004c4806408003c74241f48026080015101da68800c08066cd00023080301a8810004221a88c00120839601000068800601ec7c0028080fa430009cc80024cfb58004e3dee54002e029fd000ae0318b4004a95b2a000a06b952001ac080892d013948801c08005ab003ff0802a080199700fd5c803e080132d02a880802a,
  0x80055104620c803e080d5f50055d881de65561402727015a800662a586400e809e4c2500000c801a081a3d1000ba8800a059b44004a08097a500df408012080010d01ce1c802a080034700a138800ad2d62c00e60ab32800ac08038dd051e70806808004930130c080e83a4a30012e21fc7401684c0f6c0006177ea8001025057800a8080221b022458805c0805ed9000470802e080dda1000294802a08011450047a080600e6d60011008006550028008478056a3000440801aa7095e28812408009a910fbc0800608048e50011948030080122300557480140804717001a748060080bcab008404800642176000f40801ac910ff38802c0801ad50062e08004080063d005e688056630364007e520c90002e101a6c003008001fd00e37c8096080ee21003ac88078b268d8012e08a011500008c81c20862c0900002884f005392800080855a7b000038800606d8ac002e,
  0x8030a30076048018b88d6c001c102084000208026c904442080104a964000540800617007818801e022f2c00020b2881700000880460802197017844802657e200002e080068301518c80360800095080013d0a03c900200301b8011225347c00380805bfd00223c80b219890001100801af303faa0803c098f680012080038f00608c801608e25d7000048800e0ade4c006a023d18005a0804b0702463c80d208002ef0779d08092080501d00850c8066080017508003ad00b6e101cc0800ab5854a4882460805bc9002a0c8120080010f12567c80c615b2b001b007173000020813d810015ec802409873670000148012080094930dde080606fdd20007829b25000ae0828b7f000d648006080e58b000778800608060bf006af48012578818003c0cbe600016af3944001e0850f3b000348805a048c9c004e019f68000e08121c10001dc807e558a30002a04766c0034,
  0xc2e3c001e0806c7300103080280803aa50052e0802a08003050b070c802008034bb0008ec80100bdf84007e01f5f00068d1ac2000b8d22c7000b608023c90037cc803c08077050011b4801c080e4230001bc80380800fbb00d97c800c08080c90002bc800a08006fd04fb7880081f8368007031c9c800a208004c7004ecc807801fe2400123fac5005be081afed00038481681461e400ae095fb80044081ce97000800802a03ed4c000a080370703115880781b862800c2080f96d0028848070080068588a52c80140800cbb4719f4805a5fce1800047d5020009e127774006c080d70b000c94800c0a5cdc0006056ed80036080d315001eec800a08030290341888020a93a18000a01c4ac006203da500028059340003c08001f308001f7024ca9006208019a31be6bc80ae0802851002e4880281999380254081193f00037085aa197ae40008,
  0x3c81c012c08001a30b457c80300ada24007e0cc79800b008003f1191d68803cb58eb000f499a8a800420801871007e6c80420f41a000e008021b30264a08024080de9d0001b880b495fe70000a0800d8d021f0c806e05050000b8256410038c1d7cf801eca0dc20000687625c0046080004f080092b02d169005a080187f0d0c8c80140380cc009408071db00309c80320804b4900ec2080220800c619bdb1c803c080aa4d0003548066080015d041ef88008080025f02aea8804883af2800187559f8009a08001370d2b4c8006080079d5adff8803e08000e3015eb480ac2152ec003e080ee090034d880240806d9300023080b28f50ec005c080064701f39c802802c5ec003c08017ff0159b48012081110b000138800655a0c400180bb434008408194a700198c823a070cb000fc080166d047148845811fd3800240238c00034554ec80056,
  0x205a800e80800e59061a28826a089e8a300003c803208001fd0b3ec0801c08017090015a88074232960000ab89adc0102080138700238880142efc600060080743f00a6a08018080015d0378b0802e1a6c64039e0874a8f00005882bc0801d9f00132081580384b0000408fe38001209638400200804c1500263c805a0800d0f00499080300803f3b04f510801caa8b1800780800c89091ea8818202be64001008026650024cc801803cf6c00120810ed900027080b07987f000546e73680006080155f088fac800601a5f000540317d800a20806ac100d46c809a178fb0031a080bf7100140c832e08171610000c0808a08000fb0388ec806c2034b400200854751000244801c028a4c00483bd60c000227d4a800241b0e80000c0800e3521383880400807853000fa8806c0800971003ff080507f7f90002806e3a0005c0ee1a80046,
  0x8017f507104c801a119d280010080091d0072d8801e3640d4000e0800b8d004a0080a6080048100fb0480ae0838d7300013880ba494c4c002a12bbb00056080175d0400948072080215b001c0082740804aef00322880de080c28f000684832c54975401c20800ec301268080460800a1300aaac802c080149f29e10c8028080060d00c3fc806e0800751004cd080669f9cdc000a6e6e50006c29a198001a080c3a700821c800a0e5ef000069b07e4003c07efcc001405d3f4004e0430e8003c0a399000040803b1b002b388042d9659c002002c2f401f20820f27000100826e02d6540048080075502016c802a080033500d8c0804e079cbc001224c4800032031aec00ae1661c000b8033e10002408010a3001ed88018580c08005a08002a101599c80900801a930071048030080146f02001c803eb86f48002808003f11ca3e88008,
  0x8001c10800209041315000c754504006408081a700d764802c08001df080042501d0850058084b88f0001bc804808031910006fc805025b5ec005808005770070148044080da5f000514801801dddc00f008005b3012a6c801c0800581015b3480500562c400780808fb900295c8120080003b08000491a30250210086bf9f00020c809c0801aa7000e0c80220844c2f000048800c08000b55e1a00803608856f300005480960800b9b00d6088018189708002a080855d000474809008020b10028d481ac080079f01d73481600800aed1903ec81820b27c800040b1a200044047ea800d27c5bec000a080089f45afe0801224dd1c0002080033d02709880341552b000263f5bdc0030080a6f700427c802801edd4002a080010108001d3015a8100420800463048bc48014254c140304087834008c026084003a08004cf2769c0803e0f5e4c0036522328000a0803f8b00048c80323bbe2000460800407005cdc8054,
  0x18f288001e080019900d194807e08008f91c0d40800c15da5800420800c0b052d348020601ef4001608032c90101888012080e161006aa4800c697104001e08002830ef34080480801f4b019fb080420803ab700263480c20806f8500023882bc7584f0018e6d6124006c22746400160801e890032d0802408011691c6d288018314028004208ae34000c6bd92400546f2ea4004208251a1000690808a170a24001e0c6d800038087a70001004191000500589d0003c0800fa300d5e880040800443087ab08090032bb0003e077aec006408000b502a95480e0080a6bb00164c80b21b30d8007a080222b037f4c800a08000b31488c0c0c2080534b00c31c805408017c906e9bc82b0085770d00003c81f208002510185d08036080019908dc6c801a080a4630029b08070057d50013e0800dc70059f482b408001b105a7e4803653f300001219b95c0060,
  0x6061040018080312d02dc7c812408000bf33e3ac80685fe5340060080089b06843480180801cb5088aec8136080004904cc8083d8096990003e21805400160844c1b0003d88032045884001e0800b2313d5d8804808042f1000638803c23cd8000282fab1000300802abb002130802a2c7984007e062e8000480800a8b006d50803008005f3155e50807a0800d3d0749d482e6021b7001700800a67bc4790801c080410b00043880080821da50000988004080b79100b160801a0be4e400728f457800520980640006080052f01a83880120800f7f075f848014063b5c0016080045500bd60800208026f50069ec803c03c7c40010080d9ff000144828a080580d00af10811469425800d0080097724f34880f80800047080007f8bf629015c03884000f00d6360002e080444503bafc803810bb5c000c930b3c002a1842b80088021408007208000614f722c801e,
  0x8000970fd2f0803001bc90002a08a38fb00003c804ac42ec8002e08004cd8552dc808c080b0e90002e4801274ebb00066080007113360c8058081885f000234801e08029e907ee8880320800d030e7bec802208008ef0077d080320306440012034378006c08004554474f08018081d31100008080060b37ac0072080421f000f70801e08056150179b4800c0871b4b00019480300800dc90014fc8076080585d000c30804408525af00003880ca03681c005008009fd0f170c826a025fa000342a2e980026081bb2d00028c8070080008b040efc802c08e230300002c801e235748015a034ecc008008070e5000e148090b01ab4048008001a308007e100964500462f0e0800120807603000edc801208002cf22533080180377a000380f23f0000a08011c307c4ac806cc32514004808f92cb00003c80360807255006168801e803b740056080b8bd000320808a080019101351c810608000257f2600c1ee,
  0x803bcb000e2c80a80800ed500568c801608004070dce78803015b0e800600811be70001f8802c021b80002a81f10c005e08002f900cc30806008d476d00003080f01d0550001a10000711d0d94804608005775f6a9080301061d0002c4f2fe8018401df10000cbebeb80138081bcad000e28804408105830001c0800a08021c100126c800808085db000424802a085bb9b000058809c080266f009f5080fa0800b6f04f89c85c008f71f90000148028080006d17055c801808f05f3000054801a0801d1b000ed88012080023bcdc5c48016019de8005c080667d000ca0801009b0400014080f4bd00036880f008003fb01fbb8800a08001bb302c7c802a0802fb3025ad0807ab59c3c000c76f6640096033028002e0d25dc001e02b200002008036d100e1408006080b93b00257c80640800209a480a4802c0815e400460803c97039e58809e7f5cc4047285750803ba8fea4c0012,
  0x8008ad001f7c801804c8ac001c0800a7f00621c800c0801cf300b64c801408196d50000a4801c02190c001e0b77e0005a0800ae5004854808408018fd0081cc80360d97e8003c08001330b1600807808001b700999080ae0800883060864800c0d6224001a0800a490667d8847e0808a790005dc8062080049307c79882f26c5d3c000c080021d00b5748038415744000c029074001008003df005c34801e4882c8007a0815d93001a2c803a08001c9611d608018080d711000b708002019fe400060817ab90000a0804e07a41c001e089ec59000038805a0853eeb00007c8016080352d016c38803c0438f0014a3ae1d400bc0800dff37112c809a0800f594875f0801e0805945000324808c08034c90764548012c7d918044408157450000d0810265253400b4080136d032b0481bc02dd64002e0e7bd0001e1f2d2c002a0807ea7000720801e08003f5011c3480847f35240014,
  0x26c3000a20e4bb402682117040012080040f08007450055f90036080c6eb00020480fc080e6290024e4810a080044910126080f40802a8300b26882fc021c8000f60806409000394800a0801d41001380802408003f108d798803c080019108001c10920410002080096b01663c803a0803983001248806c222930002a2eb68400020800503019cb8802a0b243c0012080187d013d2080a00800067034e608008082e8f7000050802a08018b9005a1c805a0800eef0025b880d0174918005c0ae4d0006a0d1f1c01440809ebd0012b480200800223080023b07e95d00100800f29011db4801222f7d0002c087fd17000068804c039ae0000c080b051000168802c185e100018080042d25258087aa9f01b4007c0809b270097ec801a08001cd06a900801e08007f71e0ab480ac08082c700bd8480380801675003f7c801e08028610029c0800406bad8003e08008e9005f9c809a0800f6b0032b880c21272ec00de080079f018fc88006,
  0x1f4d0c00180801d3900540c800e08041f30045b881724b7dac0140080100f2156cc823408081c700641c80f603bd400408080050b0275b081260800e1714d5a480420a366000040800aab024a388030028d58000c1af520004415e3a8006402d090001a1617a40046080008b0800565038551001e080302903282c8006181728004a080214904b34c80700857c7d00030c80022599300030080210d001e50800a080083f0084e4806608001eb0c94b080060296c4001408005170b1b4480d61c1af000de2728d401580806c83000394818a2efa7000e40800d4f0dd0b8827e0816dbd0008cc820a0805a1f005168803c08051df001360801801f070002e080035b05f8d4803c08015d7031e0c804e08004cd01a88080020954d21000014800c080d9910002b4808aaad2f000d0080308500e310802008003f50057d080ae0805a010030a4800a0800833073b008012080141b00f144807e080c8e7002d608068,
  0x41bbc0128080037300536c81560811e4b0002f88022dabfa4001a14fc8000220fab84000608001010add90805c510f08000c080058f0055608064080c3d300139880240c6ed0001e0800c311fc0d4802a08001c94d064080e4080017b0611e880180801f0d0096188024080006b0d3680801e0b1ef4002a08021950128d0808006c6b0000c08014b70f19e88010080135d0087d8807a0b2034001ea2d2f800fc4811f000e2080003b08005770da97d0176301ea000f0546b00053a6fad24001c0c930c006001b084002c082449900059c800c08000c70fb57c8064080179f000a8c802a08000e90285a880bc11d23000520800419680d3c801208025070016f8800c0804945000630803008002d70fcb70800c08001e709e238800c01a160001a08c6540004317fac00240f1b6c00201fcea400523b8398006008355ff00007880080805fa100f3588052,
  0x80024140639880084c08b8006008000c7080031d0645e9001c0800b65005d60806c08009a3048288813a06878c01f0ca76dc001401eb2c00220ad4d8003c0bd4b0006ea4918c00300805c4b00028c804c0a1236500000c8066173c7000080802b3305d220802e1852740038600f7c01080e524c039c01caec00726c9c2801fe08004d51c9cac801002ea1c000608004c1005100802406c04800320e9624005808006bb14691c803c081262b00285c805495340c00a808000a308001d317037d001208072d70177308014083dce7000098808408021f5004e20801c027258001e169a640056ca2440015c06b518000a0800239379a64800604ae38001808030df024048803c08025b102de4080a208018c1003eac808c081aa11000214823a0278f000e20867a6500003c80120cb71800561db6dc00607d5834007275d1c801a2,
  0x8020e7005f80801c0804a570042188012c4967400500800fd316dbb480cc0b804f1000004806c19cc4c000a08036af015900804a1a236c005e608310004808214ed000960806c1c80d80084080013708d540807a0805afd004454800a08075eb017d7881202ccce8006801b56800f40800e570017408318035070015601c35c001a0807bfd0002508018080079d047800802409d196d0000088016080013928ca94802c0800779075f4c801e08024b5021478813008011a50026b8811408025cf01011080560804c21000d0c8142ab564001ec08003f1004cc8806c08279dd000510802602353c00120808891000220801808000a708002410f6cd1000608001a52f6b84802a0809c2300a190801c08154d90010c8800208029bf00094c80360803cf10004a880a6080023b08002f5044f35002c0823e570002d48022080477d01d70080ec0803ec5002d88804e080006d080009d2bfb9501d20803e2303f49881eed69cac0006080004758db0080340bcd180258,
  0x800209080025f019191061226ec940060080457702c114800c081692d0005cc810003bbbc003e080026b097a68800408018ad00a950805408000170e9028807e0800b470ee5cc801a1a975800401525080024153330000c0db708000c0800647006780801e09984f900000c803c9014f4001e080ddf50007b0802408006fbd75758802a080402b002d24801e0802d490028088006080065b003b34805a3a3b1800240801d4b00fed08008080008b05bd2080102e5480000e12fb8400120802519042a40802211649c002c9b3f4400901e875c007e080275500e7288034080098900aaa0803008009231434c0803e08193db00024481120800e6b01ae208054742ab800ae71e1f401b0bf8cec01d478d6d4024e08064f10065f88030080015d07f9b8801c02dea000201414a000341a63b800482fc32800da0b6c6c017a5000002aefe20c0360679c4008a,
  0x2e3ed4000a08001a5021660809608005994b012c800c080427d043674802a0857a690001388092081443b00170c804602a37800500840ca50000c88016066c0c0012142d28003c080020b022dd0801408003a112153880400e77380072111414000c0b66ac001e447c30001ece7f84002a161940005a0593dc00500c3fcd500000483941f69ec00208f64d401a2080320903c0c081640800d1f009e0880a8062c38004608c05690000248006080105101551080600800a1f00525080720809ac300018c80ba5141e800120370ec0062019870001608007d3017eec80b408000e308001191e57250008bf4cbc001203daa8000408011273d0d408012085079100003c80b60806113000710800608ef04007011100c0014080064701c1ec80161abdd000080c0ee000700804a0301b180803808001e700c3b080a0081a101000f9080680493000198,
  0x499c0004c0411480066080283d01e38480180802bfd001a3480180802b4b01a37c8024c76824004a08c7e00046081fcd50000fc803e0426f800fa0803215000a14803e1bc68800587fe798033205bf2402c80ae90c00260809cbb0006c880420801c3d000bd48072b384f000060809a750019ac801c08074b700149480020801f7b002948805e08000b526c64c801e01a5b0005a081503d00090c804a080279d0393e882140800611380ee081a00805a6700316080540800df300af18801c080003d080008b2593810014028b980064080406102e7d08024c9a7880014066860000a08006fb00246c802c0b81a45000004806408000e504efcc805a0800cb32fb6f88026080bd610010048046080341b0686a0800e08003d700446c8046080298f00856880060800ab5070044808a080b7d3001d5880b6080031303a8a4805402d5cc06900801c1318fbcc807805decc01da45aac000180816217000430804e,
  0x5aaac00345d71dc004295e110001e0c16ec00782463b400b62d9ab8030008011e7005d9882640955f003d008030ef010a10800e080227f00c1cc800c083c9fd00032c80280fc1bc00440800b9920bbd48066080082301c348800a0a27de300000c801812feac00420808bfd005b5080180800815031020800608000bf01de2c80680a20a400167f1ef8000e080637d00842c8010080016700fc6c80184aec2c001808002690a0ee4800286d5a800280800709551568801e080009d22932c801201c8d80024be2c00006208047510062cc80de083f80003008003a10051a0801e0c1c9c004808205bd0001e480cc081309f001b0485c4115ec401e608068710165f8804e08e2d3500002c80160b09a0008414ad6801040800b150020b080061dea74006408059b1001d7c804808002f900a5b4801e08000b3044bb0806e08134ef0002bc80044f377c0026,
  0x8000c1080025707de0104a40479c8030abc9acc00720809007000240800c080529d0006d88026080055701d75c802a09c699100000880041d8500001815e6d0002a08000ad84d4f4801a035f48001808005d11fd278800a080025f01c56c803808263cb0009ec80340809caf0030b4800805c1d40030080f043004634802408337f100016c80828a42f000325b3ae400820800cf1001e4880180456a800b492769000ba0224f40018c1b1bc000623acc0000e0806ee900038c800c0be7bc00220802c57023da8808a080099b002ff4834a08001670278e08346218e2c003809fdfc00109d773c0024080035b10f374800ccbb7c400082f2c5400d657fca80086033a340006080044507a4d080040805455026ec880c259537c0010860a54001402a62c000a081c079001818800208180d7000154800a26f070006208006b9003c7c8018,
  0x8000fb080025f01368d000e0801d990431b080960800eb148c05c80240e4ee4000403596400140802dc70433e4805e0800199020eb080020fab7c00180235cc003a2d3498006c027e70003208001cf080052f00e95d0040082494f00039c801a08000ad043b98802208006fb075054805602cb2800520808ec7003aec86c00331bc01440ffc540080080009508001b702af35000c080285d00c0ac80720800c7319d8c0802e41e83c00260800eb709b5a8806c08006a1005140801e08001e706bd1480b8024ef400260816bfb00017880240804b0b00aa8080240800b471486a880041c9d700024059598000637ca1c00440802303000bb4803608011a503ec088064080076100d9e0801e08064ab00213c803c08006d908008c3002485001ab0d1d8011a0802ce300be648016080f96d000dc8801e407c7c00200bd9f3900000480183bf6a40028080016111c0dc800208b0857000028803c76e26000cc100001fa109d880e4,
  0x10000c7022b6c801a01a6480060087ad7700011880723ae3bc00ee0982b2500001881dc08038a70006b08010080008908000c12d7d7100a408014750217b880280818c65000378802406cc90000e7d204c00a61eb98800b401efc00096082e3c03d4080023907643c803a0805563000b288074080003d08002cf0c33b1009a97e48c00261d5150003c08027af02d938801e0800593080062b00643d0016080170f1e7590801a08008db011c2c80640807e6100c1448006085bb1100004880320801d7d0064f48004568134004808006f1006054809608000c7c88200804e02381400d807f8cc003208031ed0065b0800637b98c00280800d3d027114805008011c3001f548004b4bbec000e0852dbd00007080100804bbf005130808c080089b0f2d6880d0138408031e0801ec5000ec4837403da8c01a80801a23163644800e083d3310000688012640dd40012080079f07e380803c06bf980046080016f11a2948048,
  0x800043041384802824d70400180845b170000848006ca3d700012080478700117c800e09a768900001080580760200018080025902faf0801208012af2d14948006067380004a1552dc006a08014e7003018801808009e300af68800cd06e3000062d828c002a177f90003008001010669908018080049d11aa20802403c9d8004a03a34c00300821c070009048052080006d091b00800e431204016e03f83803ca02dd14001202f37000d202f70c01a6080004f04ada081de08009f5b0229c800c777da4001a3b30a8003a1959b4001a082465500059080180800a57118b80802e061f2c0042020b20003c0b3cb80090080065300e3b88036080b9e70003e4801408b9f5100003480702ba46c000cd61bbc001a032f48002a0800b1105026c813e0803215002f38802e2444f400740809e8f0001cc8016080062b2d06788006,
  0x801855007fbc807a1d644000d8080011b0ddb10800a0800f1700174c80060801e070daeb0800608018370014dc808c6cb54c002802f01c006602a150001e0c60cc001e7a392800061c6ddc002cae682c00288e6554005a080031d45ce708026080421f00049c80466b6ef800aa0800209074dc4805808062270011f4807a0811b31001180800a08319090000b481580d520c0208194d54013a08041f9015238813c08000e532afc0806208002ef0052fc82b808244f100007c803408001510168b4803c0800779a5d14c8008aafd8c00100743dc005608053b9001c70803410ef180024104d600036092c60700000c80380800b3f241a24801e89dcc800f40800a670160e08006100006b898af48018081097f0020dc8074080243d026dac802a0800be90efe488028080083302e8d8802c0833643000100806c081a0b9001718802808003b993d1e8813446019004320801e8900187c80d8,
  0x803173004c948010019c440090bce19400420800d01001158801e77739c003608003013416a0803c18433800b408000df367800805605d0d4018401e41401ee0809f77000430803c0801039000f38802802b96800322db14c002a08032cb000a70804c0800049167358800808029bf01e23880cc02dad00016081e461000ad4802608002a1019d7880942863b000d40808c9f00686881ea0855ced000204800c1dc334002c08034f104c90c803c050dc4001e126e50007006c570010e081064300099c80fe337b68006408008830043b08038080002f791e40803c07de88002a023e34001c20d0b40134076e1400ba0800a635a4760809a5425bc01f4080240b00598480163ee7e8000c08000290f2400c0240c74280078b8a4d8008c024170016e080aee90090ac80ea0801549074b0082226b662c00a60802947000690801e,
  0x8003c78b85088028081920100061880f008007274cadd8835608725c50001848022031a280032117c5c00220801c27000f30801408001cf21b018803a03fbc4000808025430034f4806017df6400400978aff00000c809820d62c00180b293c00c40801d21019dac81bc0959c95000024807809424e100000c805602bb38003604aecc0076080b15b00a830807e0800b5d0013d4808c02abcc002e080153728ddc0808a04df7c00260803eef00e7e0803a02166c01685a2dcc000208002dd7af968803c08000fb088d6080181606100036023be400160800f25003318803652bcfc000e0dce500366081e50b0000bc80d8b85b84000608024d7019898809408010f325d76080020841ac0058080100f002f64804808036050007bc8086082fbc7000070838a22ef5c00120803dab0003b8802e073e0c00360802a8b0005d0807808055f3009c6080420801931001b9c80c8,
  0x73584002a080094f007e1880ae08016b500665481dc08006832a736c80360834baf000728812035c218005a080075504bbe481fe08005db002d3880be1ef4d40024080092301bb048032083597d000530803c0845c230000e880040843edd000510801208001b108001cf10f89d012e08018670110b0836608013f9000fec802e05a738000608010f101e594809c10485c001808023f301c5cc8038038a2c00040da874001806b514007a08005cf011648801ca06560007a0806ae7008264815c03e894011a06cac001d4080090790789880408a7cc800120ec16c000e21db38004007ea0800a2080007f08007c902f88d0054081268b0012cc804e08052430005708024080016f32f448843218a1f400080802c870197bc8070052c4400302595cc00781465a400260915f8000c080675b0002808022c3b0ac00a808044bd023a2480500800239008f2c801e09e8369000010806c,
  0x81f7d7000088807c08007c902928080421bea24008409306c001e080767300ceb8800260d094000c6eb2f4001c0803b2100063c8092082db35000940800c08011c5001a188018161918001e0802cb308dc4c80360800cfb2b4890806606e62c00fa274a7002480800cbb00b300813c08018ad079d88845610467c00a4bd9de400b40801591051dcc8030080239509a084800a6bc5980006084881b00006c803c08026530031bc802008022e500454c8018080156b000c8c800a080043f069ed0800e081494b000374801e08da0db00003880d608007c3034614804e08011fb11bc5081c402d4a800240801115261d4080c45173f8029c033f8000780806b590005b082a46821b800e611df340070056cac002c398b4c001c0804e95001d1c80060801b47075f00801e08004e100996c804208380ab0000c0806e08013d5004034801c0800d697accac80600809a570008f480680606ac0010,
  0xd95754000a0801aff04b408805c08003a1080063d004991002e08000b30140dc80180822d0900006c80180dea8c02f425ab7400e4080025fd314fc80120800ef90d1e208336075b4c01ce382d58007e081260500030c800c02e41c00260800053080051b057059003c147bc000de0cc3dc00100817d0b000e6480500800a61132304802a080276b014a5080180f86c0007e0e806c0048080143b07624c80061c4278000a080029513e8c4802a08000e91e744080140eaf88000c06aa0000240806f9b00ca48801e08013930c09dc801e08218ed00074080600f1480041e080bcab00906c802a08001c9080038f00af5105a008005274eca50803204d83c005abb1c78003608dcc4000402cd8400420803ae501c0e0801e9e9ff4000e0804f91010e588036081ea450001dc801c080085f0a3f5c8050080032b05ef9c803a08938750000308024223128004e08009251eb2448002069cc80018,
  0x5c27bc009a0806a870035a0808608000c10158a48352080fd9f0033f080480840c7500042084220823ac500012480242489a400340802285013e84803209a1c800345b896000620b74e4011a102b180048041fd800400805071006288801a0462040022538ce0001e08091c10019d480420823d4f0007e080600802afb0a032080360801fff00156c80140803ba5004544802e080003d317e5080080800a7b1b74e080964e4edc008208008bf058d7083d85d51c0003808022e100ac1083420805cd7000acc800608fcc0001682995c000808005c90d19748004057dbc0030080164f000a8c800e080229d01a200809a082da0300008480de08005170d5b108002083ae650005d4808e08063b30004508024080087113e8b8802a080121d29e50c80560807a93000428807e020f8400120b940800480eaba80004080022308003050108f100ae080026900879c804297bb10000e041cb4003c,
  0x80003d0ef980801e08017f5000bec801c080038f28d664805a08002870800641009e89003c01b720002008000c71f56e080d0aaf7000110080531d03526080360c3574000a0807c19010320800208164650003d480180803b230282c4800a59be180042080039708004a30062ad004e35b1b80020080001f080002f080db94046080047fbcebfc80680801e0b001e5c802e05370000540831f7b0004f8800e44613400e808004cf0a341c806c080008b0f000c87d60800727036728800a7f4db400300832aa1000084803e0801c990076b880060800a8100599c8022080091d003f18803808006f70d5fe8800a080229f003e948012080003d04da008006562be4001a8d89c0008a08012fd1a017c803c08005d585e1f4804042daf400660842c310001f88012080279b04f0a4803e2b3df8001e5e2a8400280822e730002c4804a4d114800600834a0b000058800608b9f21000014802a080903b000878801c08000951f095080b40803653000438804a,
  0x2049a8000608021970006fc803c0801e170042fc80c0080a12900030c8012cc4380001424b2b80070080006b0513d8800c0816b17000420806608007ed8533bc80ec8971b406cc9d2bb40214086443f000174805c080a2d70048d480120810ff70000e08010080150b0b6a00808608085cd00460c8010081bb590010d4809c08000f1080040f01f855000e128d800022138b4c00328cc128001c0800125117ba0802a39d4ac0012080135d049db8802c081bfa10006d080040803b2d0022f880140801a23030a6080400c58200020080614b0010a08028080094f0a2090801a0c36f4000a1d53f8005a10854c0014080db3b002fe48072881218002408222d70008c0809002fde0003606fdfc005208006bb0e3a3080360805d17006cb480320867a6300004080580804e35000330809c080221b0f835882de18eabc04b647c9b0005a081d41f0000ac805208020470043088018084798f0000488014,
  0x200000bbc154c846a1f0388005208085a500048c8002083869b00007080181b48a00024081d61d000148807208942c100003480660b1a580016067f2c016808000b3080042701e15d018c02931c01440814e2d00026481507afd0c006608208790001e0800e0802417004fdc80100bec4400020808c1700842080480802221001330800408030670195a8800ebadaa4002e16f65000d4080042d003548801281631c001e41e748003636b86400280800ef9002d9c80200806f8f00092c8042080d5fb000e38800c0800c9538f15080660c7976d00000485a6080013d6913d8816c0807e2f0027008008087b355000070803c0820bc10000f8800a080014b871df4801a087d6930000d0800c08ac95b000028805408121af00067080460d2d14000e08228a9001358800407a640001e07d0c401320800065080009d028861002a8aba9c005a08bec8d000078804a0803599007934809408007b5009384804e2790c0000c,
  0x5f2ad00008080048b02f5a081d20800b2d006bac836c01ec6c000e2005180018056b18005e080010d03f42c8020080074f003c7c80040a112ad00000c801a056da0005808051470092d08006068d9c0032199400000a080a4cb00051c810417a6dc00ba08b498b000070807cab9648015009ae18009208023bf004de4800c0be28c002e0803cbf012e40802a3ebd04002006eda4001e1bd33000240c6b78000a0401ac001e16dc2801e208036cd005dd482b608c448028e061a3400ec080090576180c803646ff88001e14c2f400169061e0005a18e8a4000c08004cd00ce34802004066c000424bbec006e7e0ad0004008030550061b08006080871f007ee48050070ed40036037df80006087c97b00002c8046262440003208008bf28af0c801e1314200048080006d02dcd08082,
  0xaa678019e080179b0009ac82b60a455002180801bef036a40804008022db00084080480ca590006e01b1dc01de08001eb00a1e88030a8dd88007240a07c003604c0c800540800dab1ae740807a56a1dc00280800869005b44805a080035b051708801a01f144002a057740000c02a818006008000b508001070304a9004808001a524a438806c0802755009880800428000037819f8802c0802267028e20800a080008b02fa5480020806803015ce8805e2a57b400b001b97c017408021fb00118c81ba0800139045e108218060d600246080299b0aedfc80c608014a1001a188012080cde5004c64800a0805b250026d080c80808a0b00f980804c08296a10002288008489c0800580801271020328803050c838002408004a303bb80809202d2e400ae52e200001cada2e80048080063d020c5880540801a210353d08036081282d000c54803008002ef006a2c80a4191d6400a6,
  0x80109d0017b080100804903031ef0803608011a5001d7c800e0fe82800b20805e0d0007bc808c08bade1000064801607818000bc08047510030e880280840ab900025880360800805035c1c800e080028d00c19080707ec930002a08057a102fe448024080025f019374809232ce10022223c24c076e1a59d000a0080141b06ac5080080ed9e000120807a5700cfac801e59abc00036080043f0808b48010081394f00354c800c01b51c00180800d7908961c80181694040002080ae490003e880220244440030080132d00462c80b6784d1800460802e250033e4800668e4d00012c2b6bc002408006c562628c801406cd9c000a056ad80036080564d0012b4801808007d30178ec8002162d88003a081bd6f00024c8002071b30001e080166d0b5634803a08001e70c942080120816abf0006cc802c063eec00104f626c005008fc8c00824e156000a4,
  0x801777000ba480220800a8bce7d20801409ef0800045b6b30008c080011b13fbe880483435c8003408151c30004208080205120000a1c389c000204f8880016553f8c0086080076108db9086000802fe7000530820e08009c70116ac80801874e4002a461c20000c40d248009403fde0008401f3c8000c01d7c000440802a6d02cdb8802802ec08001a32342c0024085ce010000448030080164f000a54804e0ef33000162f0f64004808004eb004a7c80360802a1d0a7958802a429a8c008a08002e30c29a0800e5311fc001008013690048fc8072080145904734080b601b6ec0006ca5a58002808046a900c918800205c21c006a0581a0009cb02578015280dcc406b433415c0006060230004215f20c001c08000bf08000e50503f5001808a99c100008480d808004630726e4802c02bbf40006,
  0x336dc0516b232500114080059f04ab78800a0803d3703260480120804ffd038070803808002b30179208058080050b02f4308024080e369002e388048080f265000348806e0803bcb00a1cc80220801a3f052cc8806e0362ec0082080387d022a58804e0800e7103b15480060801c8b00b43080242131c8001e0840e1300009c8038084690f000064801c0a48a4003208c198d000020800608069010061cc802e0800097080041b07f3c9001401f2700082080045d043a1c8090038934000672bfa0001e0806fd30053ac8048080146b01c4f480024eaf3000a6080f21d000ce4804809fc20b00000c804eab5748001e08000b35a0fb4833e06392001d80801843004050800211d124001e08054b3024bf080281169a00008080029301b070801e996bec011808001b12c169c84fe12b8f8000e302a04001208030fd05d1a880164b096c0012081071500013880bc082fe550006e0800426c868001a,
  0x8150610001188054080004908000d32857a100280806a91001fb0803206184c0126080008b08002c5089ba10042080a7ab0025dc8130080215b00b214800c0d4a6c005c09688fb00002c800a080229f033648801408023830035308034080028d168cd8800e081427f00019c802a09242800160815593000bac807a0238d800d208277eb00014c8006080173303a598814e02019c00421959d800fc15e0d0010203177c0438081dc9b0001a48068080427d000ca480060c2ba00054080dcb7001e08805a07bbd4001c5a831c00560baee0000c697288004e6e8a6c00a608114350025e080620813931003d8480120854805000118801e6b95f4001601a79000500801a7b003470805a0800eb7001dd4801c01ee4c002c080082702d73c803a09b8aef000018804876bfa8008a09cb44500000c8050080170900421480640801ee300d644801e27fcf0004e0800119080028101e6cd004a08068ff0007008012,
  0x8031d5006fe882e0080176300106882580827bb3000258803e03fe2c000a080055d0d07b8801e17328c000808029ab002c9c803c19d9bc000c080950900109c80104d6db4009806a144003c08028c1002fbc801e0800137080017517bd090064080bc03000c30804e0800059446eec802a0e33a0008a080cef50018e48002d00138001c4754d000ba08000ad4987a480c203a49800360ce81c000605fc60000a68f88c005c080326f00521c814a0800d55017d40801e0a1b2030000148040320afc000e08004eb00788880280801c270ba828806008039ef004a588702081c3030006b480e01913cc00121b61100028151260004808349010005108044,
]

theorem S0 : RSFrame.seg 52065071000000 52065071997440 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000051044400515550011410111414414041541101545010414514000411010411100410400550400514410455014040144511411014414004101045050414454011010010405501511545014455055110451050451455451515555455551545555454555555555515555555555554514555515555555555555555555515515555550555555555555515554555515555555555555555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555155555555555555555555555555455555555555555555555555555555554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065070991808 0x0 D0 7632 = true := by decide +kernel

theorem F : RSFrame.finOK 52065071000000 52065072000000 52065071997440 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000051044400515550011410111414414041541101545010414514000411010411100410400550400514410455014040144511411014414004101045050414454011010010405501511545014455055110451050451455451515555455551545555454555555555515555555555554514555515555555555555555555515515555550555555555555515554555515555555555555555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555155555555555555555555555555455555555555555555555555555555554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065071 * 1000000 ≤ n → n < 52065072 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065071000000 52065070991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065071 <= b) (hhi : b < 52065072) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065071 52065072 RSData.cov b hb hlo hhi
