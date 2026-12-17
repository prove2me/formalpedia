-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065315
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:12.846969+00:00
-- url     : https://prove2.me/submissions/2d063ce0-0cf8-45a0-842b-425cb61def3e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065315. Every even n in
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
  0x44b704000e22ab60012008000c708001a30264a1006665bc0c004c0800aa92298cc800c89e53c0042418860001a1e70ac000608173f30000a0801c0800287027378800e0bef90300000480060800a49008b40804808000b50eda30804e267f34002a7358c00012080b8af0004ac805ab30278000a89ec2c0002080026b0800359017ed100120819c2500010c807208023f30065f88024080065306ac00800c080035502f288836a08006f70033e4810a0bb30000a0124bc000a8d409d0007e132ec4021808012df000fdc811a83173001540d87c8000606c05400329a30d8003608007ed3bbccc800c07d434001008003970076d4805a08000bf132ea08026087a0f50000448006bbe3c800300801b730037a880460800cb300222c800cb0f724000e080a1110007e8800a0d53fc00844b48e40008080146b03f3dc80040801e710067a4806007ba4415de,
  0xcec3740022080004308001a30bb741000c0c0738003e080006708001d30bd80d009c0812eb30013b4801e256e88000410be70017008008bd029f90806608000c701e2cc8286aa9d78018c044760004e0813c87001fec8014080d9eb00637c8048bc87ec001008000fb080031307f0bd001408001f304252c8018080271702285c80120805e0d005bd0806a0804ecd015ccc8014080061f002fb480183c680c001008107f90001148098080094f00916481660822e830003a882a008002411234c880cc0feaf000240801dc5001428802033a9e80096086ff7d00004c807608042dd009c908048080030100a3e0804408009f5458be8800c0886e15000100800c08000c508000e902eda9002e19b5f4000808046c702fd2c80540800683352e3480242cc6a400960801ab9099b20800c1420a800a808023a7002488804c080130d0013e080384c53b000660b34ec00e2080023b15a6e0808611404400b2100000dba20708126080258d00441c82f4,
  0x3e7a64005e080a72d0020e8800c0800b6f03345080e687cea400fc0f3fdc001608009f515444080960817f3500138c80300803c5b001b84800c08001b152ba2c8056080d74d004330800408068110082f88012084155d0002c4803001d7cc014a5cda50022401c648016c742d100006581f640014080543500149c806a0819d59000a3880bc0800c6d0be7b0804c01d8c800240800503063cf0829c0371f8015601ecc4000429c2ec000c01f11c002a0804f0700202880020805f630009648078077e9c00c6081c0ab000f38805a063d84012c164e8400120801cf90f69288070080a98b0001f8804408007b51eece0800408002bd047088804208004190039e4803c0828ebb000384808a08001a50974e8803e0800f3116c09c80d608001990392a0802408023c9012e58806c60f600003e08003ad02614c801c10124403f60db1e000d45b33d8004c080166d03b2e0800e,
  0x8f384d000010821642cd340028080008b17f07c80021c60d0007e0801df500e81c808e458dd800060800ce3001e5480b00801c2d0036bc800a080031308003c7009af90012080033722cb5480603d94f400068fa438003240ac1400300800fe905c984801c037884009e0800955039c7080d808059e9000440801c06046802b408003d1080040f00d221001c08000e90f4248802410242000a4085112500029880a6080bfdd001b3c800e080094d0f9e5080340801567033df88072080006d0b89ec80c80c1ccc000a08129e5000480805608001f323962c80e2080127304fdd08066080047f003864806032ee240018080020900b76c82c6080080f004ca88150080042700d73880340998400026c3505c0054ae5764008261e348005c08018e501099080ae080114702606c80526f90f001e202bfc4000a080017f052db880840c80d0003c41203800c20df48400480800bf50067848090,
  0x80071301143c80382c9ad40166080247d0015788038080214100402880221cc8240038080047f01544c80a065451c00243085a40002b66068000c0800c25003ef08076080d343001434805008000a717647c803c0df51c0048a6846c001802983c006008aac400d008003c70194ac80ba080cac9002d4880549a6dd005d002823000ae081e517001104804a01ebc0000a08099c7000b348092080690b005738800a1850640086080015b037ec8803408001df017700800c0801247001848803e08020ab0042bc80ae0800d0f2355d080060802be700137c804c0807e7d00092480d408000fb03e8248030080455300afb4805a0819bad00073080160860940026080913d000c08808a08155fb0009a480601ed9c4001c08004190397a4800608003fd013b60802a070b8400266ad68000fc08000c101fa188306082021b0013e480b8080033d04c71c80180802983001014803e08003b3044c208018,
  0x80015d0c9250816c918cd801f49b8a9000ee78846c011a080003b080043f0d0861001e080a91b001a1c80260800cf7004ad8802204e504001e080152b00580880246720f0007a032d7c002a08018d116f6d8803c0fc310001257de44004e08345000040800511013758804eb399640066080a6df0007e080d20977dc031e0800067d002c080145d09e800120801f39012ee480120800d2b00b0508006058a2400fa08058150008d0808c07dcd8003008000e3269e2881205d5ea800f008003d10ab0688040080e0450033d8800e080285d02570c80100371c400d246594800ba04511400200800b8d07e8bc801204c90000280818dcf0011d0803c080001f25f788800208008bf051aac801632ca78008cbd40f000a6080a0e500173480682827e4002e3d6d28005aadba4c03f6081e0890001088344080195b10d330803a4a15c40024,
  0x80e2cd001830801a0800a611cabfc808e0805ca7007f808404080017b0bb268826808036e9000d6880800800c5b001268801c6c97b0000c246e880020080175d08f758807608003050146dc800603efa00014074dc800540c0d300096080016701b33482220dfba0003408007bb006108804808002e7006a088024080003b5a22e080060800065129c5480386d17bc0070042684009e08000ad0345f880040800a9f00660080188a02100002084d64004e652a30002a0526fc005a04238800cc08043f1017e708252080307101166c82281db4740082176ad800123452ac002c1ef3a4001caa9d6c000c19214400b408127a300093c80d208003b312c9c0801201e654001208000470c94f8800e2f161401020800b1511019880827e345c00541f2294007808019ed00ae3c81460800e57081fb080ea16fb2c010208018b9002b288114,
  0x1251d8003206fcac00be080007104f998802004b33800820800f5305130c804873ed2c001a080006d0238c0800c0800bc3286588802e0802eb100e43c80a208072a300043880140a47e0000a0804b0b01c7dc80121ee298009c080164517c85080681a61e00066082dfc006c081f46f000c14804809df9401d40626cc017425a77400120800f4700251880cc041b6000340812eb1000138815e08099fb0024ec805e0802225135b40802c0805fbd000308817259519400508acd4c0148820c44004440e424015a154db8004e9b9d54000226b318011402dd70000408069d3012c1880080814f81000128809408008710022b0806808305530004c08040080060700c8408024080de6d0016c8801208003f596578480980a81dc000408008590054b4801808061b5003c0c808a14b608000e090364000443bb640036d0b738003c,
  0x8f28c900003880101c9a5800206899780012080094308569c80700807277000894802a0f55e000188fdd5000542626c8000808000ef08001b70318f9000a08004630056048002080134f0bd260805a600e5c003002680400820800aab004b78803e0828fc1000764820e93abf0002a04fe0c048c08022f70146ac800801c90c0006080017500dfd880480801a3f00098880c617dcbc0024080a52b00b99c80460802e9306d8d880260800a750122cc804c0800059064e84c050081ac1500050c81121344f0007408048190042588042080040f040b348024c783640036040bd0003002e9700030032e1000949fb778002a0811213001dc4803008005e700324c803c080f121001944801a5cfb5800ee08014e30802a480140800a6710af84808860f11401d054128c012408011e702ef14832a0800167080028700db19002408002d704353080361a31fc00366b71f80048,
  0x2fdc80070080545f00157880ec08027e3016e2080a22480ec00780815841000f6480040246cc0044180000b5f345c803404c35c002c306c64004c2c30ac00060800ed537efd8802a80a15c00d408189f500014c85b209e6a8002e34389c001e376500000c08002a1171678808008014a100e7288034080002f08000e505b681008c01c1d8005412ba400072043324000a04b828004808002e76012d8805008005b30ce338806408003e500a410807a0800a3d01d3148012221078005e04e894008c01e944000a08dcf000062166b400302bf5e4005a08007cd02b830800e0803f7d014df48316080016108002f500b3e9008a08000e31d8cec800c39ca5c0006182550001a05ded4007206f6c80028025ab8020a08104e700021c820008003470053e4807e0806a67004018800c0adde0003c29259800b20818a750001748056,
  0xa57d0003c51d858003c080387103a520801608010fd235d4c803c02eb54005a080033d05a6d8806609eea400420808551000258803e11d8bc006a4e2598005008017f518d8b88018080430f0009f8807e4ff3fc0438080a8290004cc80ea05c6f8005810ccc8003603e664001e08387790000c0804e08020b9003e7c804e0804d65036948802a0e1d4401040801387000c5c8048080289f0e3fcc8060082cb0100008c810608584bf000270803c05f1d8007e0690540002081e8bd000398801c0834b5b0000608042094bdf500000c80300479ac00b603703000a602b23c010408008cb11524c835208016db0a41788018080169701f63880080805683001da8800a080c91f00054c802a0803ec905d6308018039f0000240802fcf000558806208140d100109c8048080644f01b424820e199b780170124168000618535400040801e8900294c80200807ef70004c4801e,
  0x802507005f7c8042d43928001801e9180044aa929000300804133000bf080040803b1b001458806e080562301d1bc80a88126bc01de080078d0c216081b808167270002f0800c22977800fc080089fa5ffe0802455f048000c080016100e740801e41f3d4001e422ae8000c8d58f0004c69d668001e0803701000bdc802a0cb86801620800edb3be20c80144883ec00e2030f48014c09c4c0008e49977c00260813153000128800c080015b09a840802408005f3d1f4e8801c0804eaf015b40802a080178d001194800c0804a2300036c80de01cab800542e5cf00354d789080062080490300424480063c2d3800602614e800460800a8b0a68248050091256d000014800c047684004211d07000540800d1f05abf8804e080206900373c817e3fc9f0013427300801cc020490002aae8c940024080535d0019748002,
  0x8172f10002708374080024b080027700fd19009617b16c0016043770007203c0fc00780800283024bac80420801139004ab8800608539950000b4802aaf61880048082242100076880bc0808041000f70805a2c36ec01de0c22e00144089e425000018801802d978002c0800bcb0043f0807e156f4c000c08b31c006c3a5d94000c08029c302dab4804e080f503002ef0805203b9ac003208004552636a880460804205003a5c80e080f0b4004608a4e1300003080380805419000aa0807608007db007c2c841c0c95cc001605a9f00048080010f00d740801a08002690e35e4804608000c708004c1017e810062086467300004c806a0816a6b0001988014080006503cbc0804e0ef6bc002423289400660309d000dc080024100e8f883aa08016972b697c8036080751f000808801c053ca00014083dfd50002a8800a080acf9002c4c800c835a3400ba4851d8002408258070006308012,
  0x8000d308001c92348d10054080038f080045d0081a9000e080132700a91c807008046cf0023dc800e08344c30000d08030814730001c08002dd086088805a08049370055148020080118d267e5c808233738004e8080011500e69080363c4324001608005bf7ab3f8800608faac900003c802a1c1ec800a8023988000268c5b4008809dd040126784f68001e0a4fdc0062057c8800360800337080044300580500f608061f1003e3081ce0804bbf00efe48078097ebc003a02f2b00002034d74001c11637c000c08325c7000054817a08004d5142968810808068570045188008049378007896cda800120804adb0154dc801808023d50022048042b7818000660f421c002e02b6c800060803fbf01a4e4800e05a7f0001012ae9001d6086b4910000448186080931f0003f8807e08020770007e480180b37dc001cc3216c000c0800cf74c701c80600804b6500164480c6,
  0x80a70f0002e880f6437cf4000e0801115005990803c0800d8505f8d8805e87be740042a8af08005408000fb0800419011d31001455f56800d8030808016e08004a900f9c480ca7e265800ba93c32400563cef6800780802581058a38802207d5ec00140800b510cec2480fc1f20ac003c0a1fa4000a019fc80012080f35b00135c8090ca57d400a80e85e400440361f4006008d314500001c8046080110b0224a0816408001850743388082296f1c02d80ca4db700000480c40804c6100033c81dc08006c51e6bbc80460800821038478803c11e4a0000c08018550620b880380d07d8004808000a702dde8802a082285b00036480c4080027700e6ac8072080001f080006744320900b6080018500cf8c80b208002b3648348802a097caa300000c8008080c4d3002a5c804e08013431d12f8800c1edbe0003a080002908001b10db54d004415da8403fc110e4c00700489cc001e,
  0x8005a708005ab0029ad007e08002230138608222080026909a1dc808a080112d00ab78804a1a10f4000a08001eb080055d01296100661604ac00320b561000240800d81111598802a08dacc900004c800a0801d5d00e1c080020801c0900352c8036482270009608006d9013bbc8006646fe800a86c33f8046849f8680030082736b0001a880820a85dc0132089323f000030808a05cff40050082581700029c804806343c00e202eab8000e08008832d69a48154532c8c00b008000df533324801c0800c9d2bf26c8092349d98008a16258c001608016ed00100880300805cc90005b8801a07b33400520b8fb000e408070ab007998805408019450339c080800c9f4000780800cbb09a1508048080019900fac081f2081ea430002e481fc38db4c00141c568c00061a3d7000040a519800de1800005751e6c806e0b8d30004006d23000380813b1f00122082d4,
  0x46062c019e08064f7000d80812c08d2f31000018824c2c6b50004208305c30000fc802ca8da24002e0800061080018d4842a9014c1b56c000368ffd7400760841273000048802408018431835a080540800283008538801402a3b0000c080191b000c88803a01cbcc007a080386500e21080601702f0003c023fc800289cbb980152080085d00f23c80cc01a524007608007cd129120815817ad1002700800551038ab0803616c4bc00463ce508000604026c000e0329f0004c08000ef051318800c7461c0000c0aa268010e0bc42400780819ba300053480620800a1f002968807204d794005a067b40004c08000670641b8800892bc48000cc8bb8000163881c4000608d9a8002a080060d027f2480e488590c02ca05e488023a083bebd00006c806e4de7380052080220300618c80fe0807d8f0041d88046,
  0xab4138000a0800b03127bfc80740845b7700032c808e083c9b30005a082c405a378000e45ccc4000601c6f0000a7b4bb4001a04ee78001208cd99d00001c80701ca00400680862c4d000044803608072f500053880160fd9d4008008000c508001750263bd005a165298004626d3b4001a0b6d88002a7e8efc00a80800373379bd480de0826f3500066883420809a4b0020cc80a00800745101e8c807e93c67800440816889001b20807c4a01d800b4081f8590006c0806608002a502b74c806c08017e9001ac4800259c258000475bfd000721ee3ac00c60813ed3000960803e0994ac00f05226f40012080429d00f460801c749238003e63cc34005a080099b0266d8826a0c7c4dd00000480281c2084001849a25c001e01f75800a8080095f0044e8800e166c1c00a0080055ddb37d48030026cf40006081813d000450802a,
  0x4a04400101a62d40018080491903bd9c80266b56e8002808021a105dc78805408172e70021f0800608009a903834c801e080276b01f15880082a19d8007808236c3000098802e080008303e93480540922cdb00002480680345c400960801d3901b2488094080f2ef0023a0803c2303e80102080416b0018e4816a08000350c43108624120e380024022e80001e080307900938c80641f248c000e0aeb60015c0800eb1001b58805e08eb03f000024801203de480012080427d04b474802a0812b57002f10800c3b4d98002cc4f5a0000c080043f38c5e88064080968f000f00801e082998f000dd480a80800b9bad21dc80140c5d1c007c02f214009e180000b48a5088034bc1030005618f80c0052080d77b0014a0817439aae805340da2b0000e0800f4332ba3c802a08026830119e0801c0800e950dad48805417e8c0003c1b98b800200807ca300321880a8,
  0x8034a501207080720801c55000b8c806a0800511005e388032023b040018080013d014e84801208041bf033160800c053fd8004e0815f67000bbc8048456b5c007cd0aba4025a70909005ca0908b5d0000448010080059901c7f4802a0800e8f000f788054080006d056ac08006080013d149b8c800c083fdc90002c48012080005308000bf064ed900a4bb96700042080033b00a8ac803608010a300b740803c6baf88000408000e51704c080420817ffb000a2c802c08037ab019acc803c093854d00002c80042f8efc009c0801a7b03de54801424d96c00360800607005b588034080166906c270808c1d421800586cbd48000208037f1017d3480fa0801a23000990815e095bf405a008007c904c72480300803c110052b4800a080025908003ad008d01008a2c1c6c000e027ad00004338e08000617f6dc00ae0a3ce0006e080e78900047c802263cb40000609f9f6f00000c80560838a1f0005088012,
  0x800b1b00533c8012026b400052080006b08000ef0363cd004a0851e15000308803c04d5f0008403905800fa16ec84011607c5680010d557180240080033b0866288078052f08002621f13c002e04c110001e08001c101d8ec802c9928dc0028080023900d37483082e5b0c0042153f3800340272d0007e345e1c001e080025f024c18800c080016f01f680801876b75000080800115107ec08084080184308514880182fc288013c093c03f0000308026080239500883c8006083782b0005f8802e0803cdd00603c806270445800640800167039390807a03e4bc007277e6a800be1b930c0276023f100480082094b0006908084089754900001880a80804ecd01fba880440801b830061708072103fe400280276cc00080638e4001c01d3c4003618fd68002a19ffbc0072026490000208003e500ab2c801e,
  0x107e68001e06ff3c01b6080235106054080e00800977681b008010080018d08001bb02bb6100080826ca10000708088080240b092c40801e44937c005608000bf080019901d3090136932a24043a02327800dc0800f4d01b840802602f864001c08005650035dc805a08009f7004698802c100001d5a83b0804c0197e80020080266f000a78806c050b00007e089d6b500004c801c080380b016dc4800c08009fd0027e480420800cf1024f90801811bb00000e7a40d400660801a7b006568812c26f84001723f807c00260320300052b3fde4006808005b31c8214800608d83190000508130960ed0013a8ec3ac008e08008512545e0806204dbb4006403b42401a6080156b00cf088034c1aa60002608014e7310e5c81fc177b94001808002dd03c60c802008e2ef700001c801802e6340046080063d0086d0808408008e10135d88044080159b00292080180235700066,
  0x77653c012ad2a7a001148c44c800240800115207ab0804865a2a005102442c000fc08853af000078800808132e9002138801e21dfb40090028f040006080366d0022f0803408014cb0036d880080800f0d032c4880040801fe7003a508020080049300f650807208030a9003f4c8028080618b0006e4801aa8c958004e099ddc003c07978c00ca2b2a8000ba2b4ea40014080018d0214e4801c0ffb94000208001c10114b8805a05800c00e80354cc0020080dc3f00159480e20b3e20032c03a928030a08005cf08007d3002c4d00500800f4f21aebc80040801625145ee4801a08001f300d3b8800c08010250061408016385a4c005601df38010e0813a810007e480400ab429100000c802c0537d400280800139080022d0b6f6500067c372800180802e33002f2880140800e1701d54080521efe4c001e3c50a0002a080139300696c803c081b9650001148096,
  0x2ce70005204f044001e08004810096308056080e1b500296c801887e8f400280807861002e14800604c8a80078080f7790002e8801e08003b9228e94800e080d43b0003108012080076d0b00a480221770d8005a182424015e0800067035848807c0800623b2c9808018154cb000620805e0d00530c81c60802089006c0080ba90879c01ee0800b990065b082b208010b13a79d480645c4c5400ba08132eb0002d0803e06d8ec00a6d2ad88005c1d3cb000ca26d38400bc534224005e155328005a08026b300068480140800c9d14381c80640801c3319c6a4803001e6240026c03028000c0af760003c0808c7b003878806a0800301049a94803231225000ae177d24009c0812bbd0001ac8036137ab0000a02b7c4004215bbc800362524bc000601d8e00006080033b0d1cdc80060800a97005988800c080006b0800397077a31009e,
  0x8031b1000fa8801e08011e7003c2480660801b3700171080060d578c008a0800e27106950805a076bb400060800971003810803243175c005808009891c0f8c80120800d69047fb8806808065390007b880ba0806b7500067c83480800727002e0481ba08016930bae708060020d90001808001510101a0800608020fb03d07480326c7b70009a0806341000aa480120febc802100802e03058ff880fc0800a579607808032422e1c00122fbf28003c080043f028e80805408113ad0002d8800a070c8c007e080041907c338807208006d901065c802402361c001408001a300fe5c80a20803a670004108012063874000408059b10008dc801a74cbf000f00803b5f047b9080360800dfd00191c8064019dc4023c08008595bc814804c4abadc00541301340008090c981000044800608047a5002948812c080094301bf5081c808012fd01280082ca0802543000acc804601b2a00048081eae50000f08050,
  0x80485b000a9c801e109220009c2f85e8013c1cbe7000440801763009118807008003cb006d388002cd93240082080b0ed0033c084760cdccc002203de30008c08009ad003bf880040800e211020908006080014b00f81c800c080009d0251ac8068573d9400120dfa38015408082d5008550802408b0137000048801a08039cd000b84802e0803611007a5880500800aab0033b8803a246a14001e08001b70303488038d53148005a05dea4002404fa74001608dab0006e08005930055c4803a0b892000540800043067a588038080020b07f1488034188be001200847cb30001e0808c08043bd012f9880a202019400fc08033ad0256cc81c80800b51002b0c8414080ddcf0016348096bd8a6800180801a2d0952288004522030000878afa000940800d3f0011888032aa30bc00220312f000b0d88530000c08001b789e2e8800a0804f1900189c8066,
  0x801c990009d8805a0804c7903267c8030080002f08001510d12ed001a08000b529e0c0802e0800139080043f01881d0054be3f4400bc080cea70017cc802890bd6c003e03692800b243b8c400060976593000018800608018c105207480060800ae55e5e70803e1ac9a4000a08006fb14c9a08006d4b11c000c08005ab0544d480262ae570008408128890001b8801608005a7007a3480a208001911abde8817663fa0c02c8080e70d003cb4801877fcac0008142dfc008e08024f50058e0804e0809a9d00d44c80f0118ddc015208013810e7680825c320238004e08006790040a48066088933f000120802c0807bc700bb48800c08004c70e4a708054351188006c03a6f0001c08b3f800682689e800280202c800540811dad0006308006040284009c080af6d003a5c803e16a2d0009608009d900254c802e08c11cf000018802a080363704a48480a408062fb006adc807e799a50017a,
  0x812f170002e080340803b2d0078d8801e028aac0044952ba4001608008290b701880060803e77000ce48108080004708001af225d1500060800d3d021de0801e0800fef02592c80260800293080036d01ee9900a00800c5f007c988020027a880016080bd0d00744c8038713ccc0048066e2c000414a594002609dc1806b80800a31002208806c080016f04ffb080140e61b800184df7e8003608026270028cc80180800bcf01e5ec813cb24a5400d4080003d2ffbfc806c08151ed00010c80660800115080013901b2d9001602283c0152024748001c0810e49001fb0800c080028d070968801808038210475c88024080029500564080083a2d90007008062a50002d0803e088e33900009480460803f6500be0880260fdda4005a080d4e700183881800814c6f0000e8807c08009050082b0807e0801f0f03f954813482078c001c08006df3b2eb482f613a52800360ad99c003a08021fb049db880cc08000831d0cd08024,
  0x800d0f022cd080180821b5d000080801e080044f010204801e178138000a24c3e4004a08046f901e86080165d52bc009280309001ec2105a80060611398031c3a6d4001526559cc002a08746d7000088801807df38000c08017410014008064080008b08001a50552a90032080017f0311b4829252c8900054080472f011478804e071ebc000e0d0b70002e08703ab00012c800e1423d8001094eeb8008a19aafc008404d454003c0b73cc000e08019150360b8803604a134002408db37300004480222ab850002a080136d173c34808408807bf00002482a685c48802c61141e4000c38aa3400421402400004077bf800442c3d5000543d3f7800366af2a40066062ed0037c02e4e8006032d34800140800fa30062f080360d016c003c0e873c0094026a840002,
  0x806b930014dc8242080415901e09880b801fe4801ec1173f00254325d980012082f6d7000a1c8052114720003e1209ac000c46fa840028185544000e0dbda0006a0801e07006984807408002bd34a15c801ecd8548002802a738000c080089b0939c0806e02dcdc001e082772500029880300800199a323e8801c3a2150008c0800e7d340898800608105cd00013c807802d13c00ea08018550d869880520805c89000a8c806e08000a301f388800a023c1c00b4028cbc026a147f48060e08a77c002a1b80c8008e27114c00300800dd31d8a1c800831a1bc004208002770ebd38800601f4b400220805aef0219188074019be000160800cb90037d48038d92a3c000408000bf01f854800c08007ed0230ac80560804bcb007738809697c1ec0004243e64001e0e93e8004a08688010000a4800c082a97900058c8036,
  0x802dd30739f880380832b370008f88048080006b08001a311e8890012295c9c005408013810014d4806c080370701edfc85b801be8c01360804b65004c08804a0814b8700061c8010084c0f10002dc8042080006b076f208068097009b00001080e43b8078003c01de3000101f81b00036080009d2c62a480600a7617b00000c8006080038f09caf88030080046325b918807e0837ead0000e4811c0803ad501ef94804208036590039a08034089875500007880ae080064103ed24808608004ff0902b080e878618000f20801c2d008f3c84680801223399f2c80720452380010057198000c08108ad000150800608001af019134800c1b86f4000247f1980132261ba4000a080022302bb90801449152800460763140020ac501c00582d11dc00900803cb50014f4805a080165516e3488084143b50001e08029e9014784809208026ef002170803008002cf4b6e30810008121af001830804201fb6c0078,
  0x1c27401900859ca500005480380287d400105c2a4c001208004451dc7608038065710009001bbf000ac1cb94801401f4ca800ae08025cd001154808aa08c3802080800d1f032da8804408001510901f0801c080b4770030d880780800dab006a08801849d9880134257dd000160803e650199d4801e0802f450011e8801a0800a61223784801073632c003608008533cc5b880aa1a5b340024084974001208003730041d8806614e88c020e0804553018420869e082155d0000ac80220802b6901ba20800c0a5ca8003203a804006c080747b00257c802e08052b10015f08030026a90004e72e8a4000801f94c00181091e4001006bc1c00388d3094004e080025100977880dc9e1690000c0cf678001a08020b900224c808e0802c170005b88014219e00006c85c2f8002a031874000608003a90055b880b8,
  0x8001d331c36c804608001011ddfc080600805f3b01fb008080100001f415400806a08027b30071f4803c79488c0018081c2010005c480380800fef00da2480240800f9506f10480120a5e10700000880482f1de80006080015b0187cc802a3b2c78001602421c0026080055d857e4080600817e7f0018808060080033d049dc080220803091004eb4802a027d0800440282a00060c7766005920cf51c000c44ed34002a0800f7f00279080546a50d8004808020fb000f7880080804609008158800c0804e05000cd0800a0e112c006279d9f80034080008b0883b0811a082d62f0009cc82a60807d53001b30805c0803577047648802a046f84001c0801da700ab3c805a92a25800420f0bdc004a13ada0003001a2c000a00800089413e8080020800e17010604800c100003d0f60dc8040b19e1c006802b2a4001606be0800060a7b5c000808026f5023234830c,
  0x943f15000038800408006fd08973080300800aab6a3a10809608001b1030e1c800c9e93c4004e08578c50000f0800c08036bb000828810e08001df02cf9481f44db03c016843bf1c05560800aa943b588805408001cf040e3080600907849000030803e080043f006964801e971008000a0ae63c002a85839000242497c8000208001f702f5e4801e11811800460800407a41b7c803008620b30000248014080a91300070c8040adf49c002a08009fd1f9b00800801f7900012070d8c00a008000e904491c806608007e1002f40801a06094400460801a89006000807208837c7000054807a080123701f4d880d80f9038002a031b04003a0803f3b00a050863008002a50064b080ba0e8a1c010e0800745164040801e3eb3a4007a5e9a900052080223900aa7c804a0812fb3000ce8800609b7c400060277400012164344011a0800137342088803408001250800139033d81001a,
  0x31329000a8061020029007fcc00018080045500cdd0802a0292040024082f5970003d480b80800dcd0098dc843e02eba801c208001cd01f20c802001eaf400100830b8f00060c800208000b301eaa0807013d7c00008080062b002530800c0577e8001008088cf00b868803cd6140000c20807c1b00f124801e02a64000100801181188fa0800e137a34004e080213500192880901ae8c8000a05ff4c0014080a0fd000ecc8006080094f0b1800803608023590022b4802208010af3a5ff0801a584144001c080152506477c802a08040210264f081220801297005674835220d04800f80650f8009c080229d003c80804045ea000048083a991000150809e030e540264080a24700067481c608010030533a080780801ddb001650801e0c5ba4000201bad0001e02731c0016080000d080015117bd89001aaa126c0004083ddc50003b48008019a8c0012,
  0x87bc770000488078080003508000b5157699005cd84d800096081374b0005a482100af57c05080800f670b1954800e0802d710113f8801c080056532b11080661d2b54001208044db00d4a0804263cf84002c080a379002c448046080591b0010988006080019905dbac801a08031c30010a8801e0801b370396f480220803ae105149880182d59e80084080157d3442808038080058f008a708022d9e6b400ea08000fbb36ce880421cbc6c00264b8708000667756c00a0021abc00145c0674010e08008dd0c43b883f4199dd0038c46c3d8010e0d36ac0006080701f0007f0801e0800119080052902c62d001e0804a1d0421b8800a0804a810008948006025d28002a0a1d6c00060dd268002a280a6400e40a140c00022bbb7800360802add000e548004080176300b3ac80a20803367000960804e3c89640054080062b15d41c802608001c108006a100e8d100c008021c70016908070,
  0x80079f012000801a0815043001c4c80fa0e08c8000c08002bd0dd7c0851c68caa801a01ec57800580800115012258805c08006d9400ae0802201ceb400147f9a9c006a0834277000060800e0800347006cf4801608002e7005208801e084e6a300003c800208018b3007108804844efb80024080019108003fd0094c1001e7ba9940036163828007e080153d003ee4805e5905e00012083d93100005481b016734c003808f421700006480300801c8b115f54802808001390137ac814c080c88d0032b480aea4d02800d0081dbfd00163882d8288ea800ee0800dff001e24800c08002950891848066546dc8002a029dfc0134080458f000904801c0800e7100b07c811601b8180028a4d58800180e91a80014080621d0002508034080009d08000a31181290014055f6000a8080158f02255080162616fc005613df0800fc08000970d484081981a31500028092040000c,
  0x21a0a400065310a800180752e8000204318c00908b6ffc00182eca240012d2d07000b417ccf802d04f1d98044a080011500dc7c80100f0c24005a08001910193e0806c0296e80012064dac00200984de700001c801008006ad2084ac8054080044f01958480741bf9d400660811de50000c880040b44e000bc32af38000608011631741e480280a5cccf00000c80723af788005a080c691000b1c8048080035f100794800e167a28008210efe40018080fb8f00023480320b137002881596e0035e023acc005c10ffdc00420800b230287a8800c0800623007bd0800c0865e250000b88022088811b00006c800e043808008808006bb8b5288806608020ed0f747c805a1a3ad800e6080392f005c44803a0902329000048800602a57c001e0293400024080118d00610880bc082761700008080240cb528001c,
  0x3211c007c9ced6c003c080166d0023348018153b94001a0808663008f80800c0800509488a2880ae08041770211ac801008c197f00003c800e080baf10008b0800667532c0004081228f0001d480182087dc004802259c00b413d1fc01c4080009d1f02bc81ea074e680008080035bc00f0880340800059ce37c08020080060d4eb48080645df1c8004a08004bd0084ec802a132e50006c08003fd022978801617eb8400361a5aa00092067c64007607bab000b00804061021b50833013baf000907d30f0004201b4f401020805a850274b880700800c110a2288804e0801feb00414c80420807be900ac68801209084c001208fca000840800971005508808408a9255000030815206fa0c018412b4fc00440320ec007c099b040012080007f02f94080180511b0001801c1a0005c08017e90767788048088d18000a,
  0x800ed1025f6c802808002e3015a2c8020080051b0344fc80160efca00068080049301d4d0800a078f9c009c080035903144c802408007c93c79a4800202c968002e81bcac005634993000ae4de72c000a080002b4fa340803c0803acd00a9c880902bf8a801340801e1703a840808a0230d400b499342401120801e4d002a6083080977d97000010828658404c00c8ba302c0028080045d006804803608134810009a8800e0331fc002e9c8ac0003c128cb8002a0802ccf000ce4805c0801de1029024803a080c911000708800c0800013232a70800c0800853002ec8803204462c001208000ad080015d0533b1003001e230008a0bcb8400340806da500074480c8080080f03c0dc828e03a388001825fa98002e08001e71c3e0c8096092d9000120801f9900818481520534f80078080009508000b5101a0900ac04e540040850175000500a8b90001e,
  0x42723400161cf710000e08036f700412c801e1e8e4800480800cc702415880b808000fb07bb28809208004090040c480b2b9301000e6080762100564480ca08066eb0002d0822a0805189000cec8100080050903645c802a023ef800200693680018a16608000c0807d770008c08118080233503aa70817008035bd0007f080a008369bf0006308014060c58002a0803ee1001e8c800410e48c003c0802a8902418c813e05968803022964d400122859b0003c080468b000e38803c08357790000a0801c03f37800600d56a8004a10ceac009a080047f04d0a0809e0f8d040030081fa4700014c80a2080221b05a6408004080878f0036788062bc17240060087bb40016072ee8000c120bd0003208007b50061cc80ba08000c105d1b881420828fc00b60a0d7802880808f9900f57880d00800b89078c188128436468004012802801a6,
  0xa8fd800800802485011af880120801e4d0bc7ec802408002f90056fc806c080097701783c802421a8ac005a0959a8002a5b0f0400fa080534500ed3080e008082b101429080940424f801be0801bf7007c7c838a080370100060881e408000b5128370800c0816ee30017e8801e8930dc001e0802fdd000960801e080328d00459c801808005e700f66c801a48c88000120478e4005e080045510bae080120292d400200801a21011534808809970b100000c81740c204c0032da78200016080faab00018c801a3d2380002a94e7c40012213f58000c080144d1b2c9080ee665a240092080159b033890804c080026901c368801e080017f037d34803225e9c8005408001610f685080580803d6f0029a081a608014b700115c80100826a790001a4811008824e9000074812008002c502b714802814d624007208029bf01f0208030080023971a60080d80318f00138153f600002,
  0x3df1801b00800e7d4164b8803a23535c002a08422ad00042080200fc7a00046ac7c3400d82e0cd404b8d7f98c004003af740066923d18007208043cf000c848032080055d33812080c008000fb02a2608070027e4000e614e774001004fc1400029cbe900028286680003609464b300000c80240858b6d00003c80188dacbc002c01cf2400420800641153d4080300803bcb00c7a08024036c88037006f438003e87b7d4007630d5f00192082f54f0000b48306080083f9983a081b602a0fc0012035610000e0805435001e9480780801b9d004bec800403f384001aa25888007608034bb02bd4c800801b3dc005808007c314aaa4801402eccc001e0e2df8000608001e7c51a54801ec597b0005e08b06950000848050080b9990019ac8060080e22b0040cc80181aed6c003c0806493009ebc809a,
  0x8012b30341b480160802e33001b90801208000c1080094f0139bd000c0800b57015d5c804a02e4e0002a080011908001c90e815d00180262f40028081c09f000594801e088e1fb000030804240a40c005a08001eb88ace8809608321290001a4801808005030093b48014080ba0d000b3c80240903e910000148066530780002ac6d4d4001208008dd1877f8809c0800a6110e01081860800d8b002a74804808c1811000064885e01a49800460809e2300192c8024128f94000e0437f800580803d7900a6688014082690003c07c35800040802965000b10801801ce00002c1405a8001608359830005ac8030080032b28e324800c0800e1d007c5c8090021a44001e180b58003c9fa41000200804fa900b9f0801c08008ad52ed08803807b08800063942ac002a08ab19f0000b88042b8535c00400a724400ce0804ea1001628807c0801c33091d10800608411bf000084801801fb3c0026,
  0x8584d7000150809608019fd00519c81700803eb9000a6480461a7e58007a0800e09021484800a2ac69000c8087f9fd00004080420819c390002cc807004b12c013e08000e5080026900ff6106a82608b0001204e78c00200801bef0dd2f4802a110f780012577e2c003a080f4ed000b4080020801ead0331cc801208007eb28ac08800a0800161016a948018080066500234c80564e22a800ae04687c00a0080cf6100476480180be50c002a08007e104639880200800bb901dba8801c080136700285080020a17f40048b2b15400540803001002c14803408000531487dc8002051a58001c0807b2b00c3f0802a08005e702f22c804e08007f71737c080f8044230003c08009fd5af0b880780cefa800d608010a5024e34809608000e92423d08206c8a76c05bc08032f900105c802c080d1bd0004b4804c0209ac002417d4d4000e0804f75005d68802208006ad00393c806208013f3000d70802a,
  0x801ba70073f0805a08237ef00026c808409e984010c10e654002c0800e2700ca5480b401dfd400820800f472c833881fe08188c50013d482cc0801d5d0135ec80ca03837000924c9a84000a080034708003550089b9001a09de4400be47c9e800080801e2b066c6880ba02ebec003408025d900425480120800b51327888821e0807d8f0017fc80e40c9ba4001008026ad00494480060802d4d0005288036025aac00121fa148006c347100006e453cc4006c080f1af000b6c80100a965c003008000e30193bc802a0282d8001e0800617002d6c80c208006552230b8801e080605f00268c84aa08592f100006880167a694c003209e46801480800409127c98802a0800f0d337d6480245a9aec002008035b7015f64804804132c006408006419e1bc4801804f1c4004808002595722a4800ed9521800d02522e8004436a970000a02b6ec0066,
  0x2b37e800e601a46400c6870790021c08002ef2fa9c880de84e464011a0812adf0027f8806c0540b0001c0d44d8003c08000b3133e6080420ab114001a28fe88003408000ad01a700806c20b36800140805a77006e008004080051b209da8805408000a71e0b108066a7c31c001207bea00042080dd5f0023ac807e0c9ea0003e64f034007e080e9d70012f88060028ce8001c0460b000320801813042b5480d808018d10c82c4822c080071f03bd0c8006080024b21748886f804d6d800102819280008080091d006b688004036db000420803d1f02df54800c5bd40c0002080013900c55080060800fa301ec34806a08008f5004ad0801e0816d7b0000cc8008a9409c008808000a302e704806e38996800ea44917c004610a8f8000c08ce20005409f4f8001a0349c4004242f7c0005e06abfc001a,
  0x51c9cc00440a1194005ec1da48003608003776f5a3c801e0800095021cc0810e0801639013c5c800c01a4b4007a083c7370000b880c608016cf24249480b40800b5d245f5480282b3dc4001e0fecb800360d0734000e2b4fb0001e08018070022cc80a608af039000018806c715fb0001202fcc40012080043fc80bc8808408000430b946082061b609403ae638ff80004080085d17a690804408069c100a8b8800c4950d000460276e40056080021d04e868802a093484001c080213501719c800c0892df500002480380c0bb4d0000048022080002b076440800c08006470c8478806c02fbb002220803bcb001344800e1897d0001e3f46dc00120254900028080023b0396c0809008211250008a080240800599009498804e09cc9c000c08032ed0030fc819208000c7080014b254881001403170801900803ea1001848807e0880c3b0000548074080047f355aec8196,
  0x801fd800480834f13000198805c08007c30090a0802e080086901bc248018080720700e88c801e41dfa800143f8c3000240801ea1000e38800a0804d0500102c8048b84904001ab21b300016080eb0100030c80620d34e000e805e650002c01cdc8005809cf8fd00001880ce0806ef3000bb4811e606bd00018080380501df408072080142100252c807808227e300041481380811a1d0005048284040e7c004808839a700015480b20800a1301998080149c9418005408007cd00a1b080520800a4900894c80260541c0002e0800067027594802a0800337056130808052d95001aa0802b97076e2c8094084372100009c80080803fe9001acc801c08004a985de5c802c0801b651412bc8088061f5c00020800199c87260802a080032b0ac22c80340800683009a2c802608006113f812880a6080aefd0003cc80180800e270017f4803e125860014e099fb403560805bc90026a88102080049d18df6c8034,
  0x51b958002008071210077788010557c88004e030114000c08050e3004524805ac5a120001808a2ec5000090802405d9a80014080037700c580801e08003df37cf1c8082080020909f9c080300801b23003ea0800e0807441006c44803a080b4c1001770815e0800eb7013ccc80e80800d8d1d47bc807a0817eaf000170844227fd2c005a0800265901ae8801a080031d00bcfc80700800a3d21d3d48030030ad400080bb2dc002805684400200a0b7c006c080025f0800443019ebd0034296634002a0800bcb00765080d40800a99073918801008030a901eac880f2b38ccc001c08008ad003bc4800c080ce150001bc805620dc68004208195070000d4804041b0d40038083c6490000ac81500805d3d0008d48174081d07700023c805a0801b250014388034115fb0007e06264c005008004d5081a24840ecfd8b8000a080136700174c80540812a7300024c80120800737018a38806e080090501b5e481ea,
  0x801b4f1100c4805a0804f6d00099080424a1f54009845a81c005e021a80001408008f9001b28801c0284a00012080065330cf3c80e40197c4000c04383c0168080011900d6ec81ee01d9f00324086b16d000068800a08001a500a2fc805a0801b7f1ca82080140201580034068970000202cb04000a0802eeb029c58803808066010015c8804608057a1000bc480560800cfb0773f0802e080004908000e5a0484540c20a64fd100001080d008003730057f0805a554b5c0030139b9c0002080007108003b9032a09002a08003590cb1a480820803a6d04b66080080802363013ed08024059c08005a080059900b29480cc080e84f0011a4836c080016f0754fc8258035cbc011e02a0180024080083f01e4b080360810d21004f8c80320800eed0071e0801c1701780006069b4c004ad463d8001c0806f7d002df0808a16c644006608013af13d49080204a0f50020a080009508000fb03605d003a,
  0x80130d054fb8800c1c093000660e09a40046026e980246080069d03501c8132080289f00acf8804e02ba04000e0998cc1000010803033635000780ba860000c1f80b800a208096cb009494801c3ee1dc025e08020ef014970802c0803ca7027e38809c163100003602a05c007e0800a8b05af08807e4f966c01ea27c2580036bd6dec0018080013902a3fc80260800551022e208016028f4400cea0d468003c35d4600018094c100042081a9ab0006ec800a08105670001388066080010d02010c8012038898000e08786dd00007c80ba4755e8002e6ff2f4017c0262fc044a309b50006604ab4c001e5abdc80010080136d060888803c0638d0003e1dbcac00f601e21801568d985c00160806d2b016770804e0800161137d9c806e08002c500b4c881a2080013909ffb4800e09ae38000a,
  0xa36aa00062080033b00d60c8006454af0004c4bbf28002c082e00f0000e0800c080059303f68880be08004450829ec804408001150a552c81a40819c1300023c801e02a34000220802fdd0214d48014080044907ec4480480807e2b0013b480ae0ddff801aa53eebc009accb16000542652a8000c0801fe7000ba0808a080033d01a64c80e40867cbd00003c82ee080023b7e691881a6177dc40010080b2c300117c800e3b8f600012179bac000408d338700008480240804751041fdc80260ff560000a080004f0357e480920804045000638807c080013713d61080b6b3c0cc0136080022d00a2a88008051368001e08849350000d4807e081e87d0006d080540b16c570000088060b5451800540805e690034c0805e8c3cf400066564d803660800dbd00858c80b608003e5003d40813018b6a0018c0806673000348801e0823c5100102c801e01c6b00008080bcb90020c0803c,
  0x8000490f4c2c803611892000080803cd10047b08028030f0000244afef8000c16aee000549dc278002c063be0002e85161c003208000e53e6da080100802f450443408002080028d1e44e4800a1bc43800300800f6700b0b8800c080120d002b50801e080110500348c800c1df3f4007e283f20000e01e434001e0be598007801bc6800b809d8529000018849e7b960c016ad6fe08000cb1f400001c0828aab0000a8803027af3800660802ce302b13480248b9464002a2f3a00008608002510596a480360657080090048028006408f8777000060817a0d61dc000274cf6800a8155e7800224209e40014044a4400040800d692fbac480a408035650008cc8060080210d00b7a480420806f0d001078801e080290300120480c60825367000070804c088daf300004881b008009a9038568811008018351e5e4880ac,
  0x80005930d560800808039fb0226f0801808018d900b6608018022d9000160ae81c003208000ef42aae080b20804d8101b7148050082179f0003f480ae1529c00016080010d0bb05c80621ad95000845c5d98004c08015c5006810823c13937801b4b280f00542085d70700010c80180878d55000184800a0805d3100040880380800a1f09e9c8806018d8c8008e3d74b4001a0801aad001d988016080179500245480020800185089a68801201b79c003a08002f901854080140804e1d0021f8809608008530432d4801009ac74003809233af00001480040d4b2c00061b86b8001208039dd0017c48048080141b001734800e3e8c7800b209064b9000054806001bccc002a2373000032080025918d6fc80220800097910b78801e26fde400360800493a2e9108002080dc7b00071c80a808098090040348192ac9888030c0800301015c20823a08000430351ec835a0800be9004e088016,
  0x808f53000cf0809008060cd000510807a0808be100357481180802e1f00129c83d20800737006708805608008050722b4805e08157a500018080240804fa9000d6880b001c1f800424133a4001208007eb015af08006250acc00420805fa1000be0801c02d4680024080009708000ad01c1a100da0802d1f074584800aac8648003e0eb31c003c09f62c00540801c3d00991c801808908400660845d4300004080060800283016c9c8072bf4bf000222775240128080b9830001fc806404020c0038080040712965c808a23b69000161fe924003008011d724bff480b01a2a8c00be0fefe800440801e8900d30080d22cad0c00481b86b401cca953fc02947b345c028e0800d850065708002084bae5000424801e08008f900c2b080287f85a00174080026b00ad88804e0807c19003cb4800e36374000720801169000fd4801611dc3000326cd1e40016,
  0xd90d40006082904d00094880aa0269a401fc080078b004914823a080018508002cf00eb99003808d689700003880640800b1b186210801e08042290064ec806801ff340012b7340000d00801d0900132080720874f9b0000548092924f58001802ff68001208040a3018cf480a00800089080018d06903d000e0244a8002e113d84007a0832a8008e73b38400aa141d180088068718001e08002574e8d2480480801979040dc48060082ece500098480d80801127000e048218080024b07448c83de0e5ab00018089c1c900008080600801c130008c08004082f2730004f8800808a7471000058805ab82ac40042311d500070453d500018080036d1f3fe080681800013080003b129bb1015049b0d0003608d6340004498a44000208005f3486a1880e425c250001c806f8800301d6598016808d2ac9000018800c08935dd0000f08002080580d00386c801608023090432008018,
  0x8053990007d48200022f3c0046238c3800d808001cd086178804e08002b3080063d00e365002a08007550b3da88020080150b00465880280802d8902dc7880800800265167c1880b2080015108001a30c3e95010a0482900072080804b000644802a8336c8000a0818b5300012c80020d21c00028080111508d87080668a4bcc00380804067008e9480fa08000653af5c080a40801777019778804e08000dfd5629c805a080045d0fe1b880700800a6f00580880ce13660400ae08057e5003c108036080157d1dad2482f8082860f00024c80c85fbffc001029388c00120807f63004320805c0813adb0004e880302b2b480010080227f056b68806e081231f00095c807e0800fa30ce23080a8081b5d700094080640800df300cd08800214438c002e0800c5b130998805c022160001008008c3019ec08048080028d080029304f8310054188bc800380809f77000898807c080288104eea080ce08013d5018c2c82be4fe698004c0800515003690801e,
  0x800053052fec80420806719001e78800808033250048988064945e100036265794003e0724d80090081f55b0016888064080698300e04080b4080b3f9000498800c080c6650003c0826c02c85800646ce760014c0818bf30003b88384081ea0d000400801608000670362648032555170000a10cfa4003c0800dbd00905481220831ec10002e080540808ac10019e88010362598001467a45000040896f1d0000a8801a02fccc000401d49c0002080028320b7c8801c89ea7000f0084afdb000390806608008cb06999c80a4080083f0d9384824cd7a47c0034c0960c00260802c77013090801008117ef0001508050080101f006af080160ce1e400de080285b002fb880d418302001a403a89800d2d81dbc004008095cf0016ec825a1e2f800052080015d01c104806c1a769c0032080041bbbbb6080300a5c40005208065c50009248050080028101ecbc819c,
  0x804a7d00f180803076c260004e080030100747c80680d7eac00ee09e208009809cb5a700000880240730a00022486834006c1e6d5c0030029784022a6eac10011e08013bb00ca4480620803eb9000ad0802ea6e9cc026c08026c3000d3c802e080002508000b510ef010030080028d0061e080180808e010094b080260805a850022c480340800d6900588c803008015290034bc80806db18400060812f97002230805a0800ce50335ec8060083525b00035c805808013c318594c8018085bcff00006c80420a37b80144086730001a0805df1001f2480220800abd00bb98801a01c2ac006a9744f0004e05769c007a08008bd06b5a084aa083c79f00004481da0802fb30019a880280802a8b0020288006081e5cb0000e4803202ec580004062910006e0800fd10023bc801c01ffa4000c080002f08001f30c8ff500422912a00048080007f080021d03b011003c029928002007ee480016,
  0x8bbf0002a08011c50381b48026107750000c080210d001198802a080074b03c91c829eab4878003c5dced0066608003b90374f480140f0d1c00060804b1f0318b08024b2a3c8001808010bb00315880100807771001c08801a024a040018080161b00608c80601cff0c001c54678c00740806d3901ca2c801e05d388003639578c00c408005cf4267d4800e37c4480046080047f0082ec8006156570003001cef0001a0800c070cae748018019e4400068a4960007c97504800066f52440018389acc0032c039e800120d4c240082080008b080013757b8e1024251b6e4014a2956280450080b17f001088801c0800f0701e690802c0f52e8008a0833f6b000044804e080bd8001682a724000c086931900011480a408006fb002254802e1871400012080ae050010bc80440800c0b0070e480720f12500118,
  0x8013d5000b8080f408051cb006a988014797e90002e0802e5700063c80687069ac00880579e40020080244d000e74801c082657b0002c4800608000ef0109b0802c0d2508008208087c50004d4801e08001c1017ad8800e0800b11041e3c800a0814c1d002ad880268e8014001c0831541000264803803bfe4002e08002ef1d5a88801e6de00c00480be1ac002001bb3c006a038298003e01fab400300804c9900986c807c01df6400a40547dc05fe08000490319e0817c0d87d800a2080110b028684805a0802e39017ff080220ea744002a08006170697f880361dd99c001408518ad0000ac801005553c0014080042d00b57c800a0800359080051b004e490008117548005a05006c00ae0812d25002cf8808a01b8b40022080150b001710801ab56b5c007004e1d4005a080066502329880960c7974002a11b248004a080029300c91c8052,
  0xabd4800243343c0001e2cc9b40082032a0000f008010fd387a20808a080033705bc8c808c034bec00180803d73022b7c800c2d72f4005a160438007808022bd000d78802209316ed00000c8014083e7730000f487000801c270357b4817a080119b035aa88020080ad5d001c488016080319f0306b480560551b00004ca2408001a787004001808039bb06503c8082080082915462080441e57f8001e1a197c0046080755f0004b0805c08190610012f8801c08019a9239e20802008135a9000a60801c087618000c18def0000201ba64001207f95800461621ec003806e1d400a2030e0800304f8268003608057d30007f4803403912c001a025a80001cc8257800060800ac101233c805a0b26f8008c2d1610006c300c5801000805dd30023b881805b882802f6080047f08006c500420502760ca9400120,
  0x1595f80160080e80f0008e880360801ead004bfc826a01f7b8001e08001f303531c80063309c0000603f3b400089f5d7400120801795006b80806c0805c77002c18816008070f9013e4881c422c4e001cc116c5800203f3308001c0406b000300806f650002d0800e08881ff000074803a08001b7080760806606d9a400620803145007270804e0800959133d14801c0a9d04002a080dd87000d98802a502a4c000802374400be062a4801d00805b4b00f8c8803608003011d4adc86040ea96c00062e1b08001805c1a80048080098912d158805408012290615c0801e0825d6f00006c800808122d50002848082080242900ced08174081fc4f001578800e1889e400161451400020056a80000a276a5c001a46f1a8002803853800020804417036a9c8052080017f21bdc080245db418000209f164000408296870006848032,
  0x80074f00351880120aa474003c0dc5dc0018c19d44006a036c180026047254002e08000df176640802613c87c003a08000673bc400801e0801357001554806640a388016811a3a805b4082f3e3000ac0802408001eb5d0a888064081b8170003f0800e2f1884000a10bd800048363090001e1df15400500806467000b9c805e0d58880146085c89900007c80580800469008d6c801a080087102f078803c32c5f000040b1fd8004401cca0005e10e5ac002c08006d90210bc80460504c000480a5690006c0801565056418803e21523c01da04b8f800725f70ac002814c28c0018271eb400120802501001fe0806803871000060802f4d006694804612130800440803bb7005c508144080035b0391188078080010d0749a8801608011d731376480360800b933680a080360804be9001014802608001670129588030,
  0x81bf91000c48801408014e31fea30808a1d6fb4008202adc8001e1bf0e400660803a2b019a70802a080999500435c80f608036af000690802628807c002202b380007808011d109a2f0801e0819c2500041480321ff7b0004c0f4ea8002a080454102afe480122ff8e00072081735f00009c80620508e8004008001af0ee9c880780e2668008a0801139000e3483800c001400880ce1fc000602f14800186d3ea800f60838021000564811a08021970007c88038090488000c0800d792edec08040080365304eb4080560801c4f01e76c801c094bdb3000024804a355e28002413fb8000f00bc560007c1d3ec8000842ba5800b834fea8003616aa0c02ea080ff0d00186880d008526e70001f880140719e0000c08aa4ef0000888064a21ec001d4037ff8001a4961fc00100807a4b0037bc80740238ac002a,
  0x1362d8000e083a36700004c804606a17000f00800133080013d047b5100720800d5500b664833648e940000e08116f500146c80240800a1f0252f48022080188f0028f881ee0808747001a6c80d0080010d08001190a5ec50036113a30000e3c4504003408001330d7e74803c080013d00d8cc801e3daec80026608b24002a08004d50983c8800a040a4c002021551c003a08002c5d7ac3080621f8f94005e051d5000b0080bf390074b0804207c054016e0d9fd002bc0267780072448a1c0030073b8400600800955aa3b2c804a0815ba50032c080a6113ea4026c04bc74011a08100b1000758803a13451400840c2c04000e4af210004c080147502389880a208026c3059a54803208198e9000130808402420801860e662400400471cc00020809bbd0002a880220800ffb0036fc80240800eb9014c9480124959180006080568f002b448012,
  0x5cc28c024608006df4c1e6880c20800a6300a2d48036080a213002f78800c080cfb30028008028080009703f570802c0a9f791000008800608003f12abcb480487508d401ce68ec60006a9c18b400e0080007f0ae6ec80460800557222000801e08000ef03e1cc809e0cb4e80028080024108002ef008629003203d4cc0006c0baf800182c0408006408076b5000630801a081db070000c4805e0482a0017c61f44801f2cbfbc400a2b59c40004c08fbdc7000018802a08002690c09cc802a0800b230f8880804208007b535f724804a08000a740631881d4295cc0017a0805deb014fec804608028bd011040801e0393cc00200c268c008a08054a90087d080a2080011501688c80160800167bddd4080241bf2e800b0080113901a3a8802e080029504b6cc806c08351110000cc810e08000c76e8d8880180c7e18006e02285c000a0b94480006045b04002a080001d1086788018,
  0x70ac8006a6eb5fc00062aa7b80038081d02f0000c8828e023c74024a03aae8000e080057757965c807c0dc0d400b60886cc900002880340800e4b0030f0801a08a9ac000605dcb00010080177b007ad0806e01ce4400c60800a614848c8800a0a059c000e080006d0260c8c03a081e41b00012c8078080468b0150cc81c40827adf0001dc81f002af0c002a083b5cd0001688026072b44001608039dd000780803008001a54435208032053cfc001608003fd0386d08002024f1c03fa080826f00b38880de12720c004808005151bd98c804419a3b40010082912300009c803680812800de43db8c004e733fe000082d6a90000408008bf0d21388008080bf8d000338801206200c0012b123b0003698d284000c12109400360844ab9000380803408005270039a880c608078d90001d4824008035330014ac8146bd9e800076,
  0x33aa940002081052f004a3880284497d8006e0801855022b1480660253c001f0080113911dc6082463baeac0008080119b000dc480240801bd1000a9480601286bc001e0800d3d003e8080340802383022ff8801208002b30120fc806209133a5000010801608134ef0001a4804a0f70f0000698dd0c00129802c000480807f330093d08058c9de000104082819b00018882b2080ac930009d481723e4d50002a080047f0189fc801e0800209039c60802a080156729be9c80320be2e8000a59cea40038080458f0004f4802485e44c0030217a5401de54c18000e6c74c1400900800c41047a94800a0800d4f042780804a073ffc002218cc7802100804b43007a58800e3fe4d4001c3759540038c4a0b400960800b23075fc8800411829002c60803ba5001ccc803c04c2bc0016080141b05fd60804a919c340022db32b800c8,
  0x8007cd005900801e08016690016f48018080132d0cbccc80700b27ac00740a12bc1000014807206bcf800280226f8000601ef3c007808024170015cc8044bd8bb4005208000df8b2bd08018080d74d000cc0804e04ab2c0290db2dac05f21b2e2000020800be1008164802aa529f8000a83a924006c080612d01005c801208011ab004d588032c99dac00340800065024474803c080179b005004800808032290012d4808acbf9b000788466a0008e781734000808079cd0002148010043c5c00ce080019102eec8801e0747340058116b140032982c28002e0800a6f00294c801e08000bf0800199061591001eccb8bc00ae054828002a02088c0030080009d08388c8018020a0c0012024270006e2a9cac005e080006b2437f8800e3506cc022243dd6800229b83ec01e6a7797801687e4e7800ae,
  0x482d800180803b59004b588082080585500a494806008000e59a509c8002065b60000c0816e5b000ff880420800313064834804e05cc9800f624d5bc021a030be8051e0800065146894805208018130028f880060850abf00003c8078647cc4005008119330003ac80283debf4022408002ef013a8c80360d2998000a0804f670006e4802a1c4fa00030080ddbf000d80807a080db55004c0c80100801e49000dd48026067f60000c0801bbf00a5c880040802ec102e500806e041fcc0046072f78001a0593bc01260acd2b1000008803a0800059080009d073075000c0802a6d060ccc800e9988d000100804a0f001b9080ae080013d0308c480b69a4818017e22f73402d86e2e0403b40800f6b002b5480f4080166d0aea2c80300bea64002a052de8000c02fc40002c08206830006f8800c0800b4702fad0800a080a12f00567c80200809b6300cc8c8034080100f0107dc804a,
  0xa287cc00aa085c15300025080540801d231625488396080c82700053c837e0800c5f00332080040802983004f688036cb25e4009209ef583000008814a01df6c00242ecfcc008208016690758b88018080fbc300310880200801381004538801c0847e970000c0801e08019c7000a748048310524004a08bae0004c0800b230b83f880965e806c005c080006b08001a3042f8d01603b52fc004e021a080006080068504f7dc8018080a5290086f48038080036d0079948028080098500482480243f1fa4004208044a1001a40802a08739630000fc801a11c7c8003608008db015e0c802e0a035000480800059099a2082dc08002e30501d8814608070bb014a4481620800c89096218803006d268001604112400de0800761064650819e297c54003e0801c9900606880640800bcb62df90800c080684b01db38805c0802287000f408088b727300026148ea40040081f2cb00147c80120800125080037700f3c10014,
  0x852d2700019c80246e848c00b4088cd1300011c813208001190108108174082655500032880dc08107b70009f0823c08031db02d62880240802d4300c350801cd7a7c8003e08028d900161c80400800cf10116c4801e038700007e082f7ef0001a4806e080052f07bc28819c04dc700050080405d01061080480800a9f188a408010054f60006207ad2c00f624875000d60c816c005c08307c1000064803a080071304b9a88066080edfb0003fc801842881400140b7f94004e0975980094080025fb8a3d08018080325d018c008080070f000124080135d02e848810808032c90111a8806003c91800e608199270019e4823e0800d2d23d1e081be0806f1100e80c80120801fe716640080060801253001eec806460765c005402490c0048085c357000084802408001b70800259012d2d00660456600012080020b045eac80a8029ba400141731ac0004080085300525c807a080004f6222e88022,
  0x3e50c00e205fe980060087bffd00004881580809b5100767881120800469013be480440802ccf00ee848018c67814008a03a888002a096134002e149da8002c08002e73c5380804008003ad37440080020802285003b9c80180dc06c003a184a58006e0ce74c04a20806a4b01d38881642441f000360829f8d000074802208006550540c080081a2f70006c080521b0383f8802805cd48000208001c1027b3c8028058c8c003e01f5e8003408015651623f0800e0801777003a94802e080075700bb98813439ded0006426ff28008020ff08003408002ef0144c0805acf0a74018208011270243b880ea8f98f400ac1724dc0006646d10004408007550053c88100080058102e75881a001b0080046080026b173e8c805a150e280162080403100152480ae22cf98000c080010701ec3080980803d1b059fe0801e08024af00b1148060,
  0xa1099800160801aa704449c8302080184d073178806c080181d005f3081c808004c7003e20813008000a7029700816e0800a5700161480682fe0b40006080102150ff38800450dcc000440313a8010e0fd214005208779050000a8804208042cb03dc44802a08026d504cc20800208212b3000494804e0c1e80011812ae3000781000017223260c0a823031002b4086669b00002880520625440032155560010cd77918003c080c115003cf080500352f0003c080031d007af880a80371d8001808005ab004408800a074d3c00b626a248003c01df8000640806efb00076882480802851004c48807e0800ef90010e4801e084d5af000070800a03f75c001208002e7073368804208005151660a4801407a20c009a8563c803c0082ae53000af880ce02a6bc000a0801e0b101d18804a0807ba10006c480162f38c800148485c00076080123122c1348014,
  0xb7240003e039cdc001208003b91aa8e080280802831018b10808408c996d000018817a080cef500032480f656c418003627428400b0188fcc003403ff0c00021f79f000780800277015ac0804e0809ba7008aac807608029d500532880720800065080007f1cd3dd006c0800053093c9c803e082773f000880800c08024850036e8802e08021f500279c800c93bd6c004256ebf00338025000001e21962c011a08000c708000e9015f51000a08227cf00032482300800a3103286c80f007a8f401781ac6c4002608018d70e5c0080a21eda8400b408024a1006d4c80040806f9d00042c80120823329000978800c080018d080035b00c691000610000490e11a4803e61de78009601b2b4003a08002f5ba8e98801e0802441001b6c8018198cfc00060e763000ae03d8fc0018080134305d8dc801801c4f4000c0322ec001e080010d1db26080781e2730000637bb9400b6,
  0x800fef010ff4806c080013d01018c801811285c004613da90006eb6a7040010045b34001a08001150800337046fc10310080004f13c260809208000b506648480600800c7709ea34801c0c3594001850e2fc001a0f5f6000460800b9314124c8048081c0910004ec803e2dee58048008017b9018ef880dc080015b08001af01cb310018080055701e720800208038710013c4801c12b70c0042080005908001e70fdce1001e0801d09002dfc806005d9e4008003bda40018ae1e1c005203549002ee08a30c0042080e90f002df0800e4584140036408bf8001616c614002a100013710378880320800095165b448030080625100042480825d1ce0008008000c780cce082460802d1f0012348288251aec0022054f00007e081286b00180c801e0804f07014da8802c01bf50006c0802f4100e218804029f3e80018083da750000d8800e0903c4003002c90c0016,
  0x8004d500be7c800a08188c3000e28807291425c02300800fe9019754819802425c03360802d710007b8800c097fa0000a01ff5c0006028500000808104b3002470805a08afa40004312d140012080118d004a10800e0801ddb0017ec812a0800035080071f089fa10014080169f137318802a78ceb400a6a1dd08005a08000c108000e904b4ed00181d33f40042080153d00177080120802e5b000c54801802c10c007808086c50001bc801208054190024188048026bf8003c08013570bdc00815c08041bd019668801e080078b00549c801808015910228cc80080802a010045948048523274003c08290cf0004e4801206dae0000c171ae80046080577700c4ec81041ca24c00a003f66c0438088cbc013e080003506589881f2c880d4004a08003e500d2708006080017f021dcc806c0801741000e4480280d557c0072d18458009c080043f06750080020805bf3000f14803c,
  0xd82c9400a80eb884000e04dfc0009a0801f01005c34809808006550fe52480ae01eb0002ca041b4c01aa1b9808004002ef98002c08006c5006140802401e1e8001e05daf4000c08001b702f56c802208002830977a0803267d974005e08001cf1212c0800e08016450bfa44802e0804b13005dd880200a7e18002828e498002c060520000a080003d56577c80ba08000590b119880b4080003d080006d07b931026a03402c0084565d4c00a2036ff0025a080c7f900432481721f648802101097b80024445650000ea85294001e09dacf70000088078080b3870001588024043040000c080e0530002f880160f519c0002080441700cbf88082102d740126326448001a0800133016cfc800a73db20000e606d7c000637c77800040800199080026901911100602590500044080152b0c90288208027eb80056,
  0x3ddd40034a7184c00441513840030024d9c004e054ca00022080043f01143c802a512b98008c082214d0000b0813e080202d0096ec831c080197907e81c835c0803841002984802a7954f000700800151090bd0804e08b68c009808a03f300005c801002964c00607ffbcc000e08285710008388046061284002c080403f002e6c8028081d81f00159c8026036f38001e14e3e4000a036a38002aab9024002a07bf900162080e35f0000fc804208608a500019880140a1060003601aa7400c40800ab56eb08c80260806ebf0138a08544064b18003c08006fd234f6080cc7ff1b80126087e640006080055100a830802c16461800460c870c000c080002508001cf171ccd0008080c8dd003514804808002f90e8cc480b2080015b013b3080740802807011e5880067eafcc00120803e57000ae8807e08001250214cc801e85c5e0003a,
  0x8001cd0285d880449e3aa00078902ad00094080001d12112881e808005570468c8800c2503a0004008657c70000608072bcdd2c000608003d102bfb0802caa6ed800dc0849199000060807a0807d53006f2c8028a080fc003c080003b0fbf0480180866f40012666690005a0803b1b00dcbc80200811eed000a6c805e54e220007423af08014880953805241beb60001e080307d000cd480340f9e3400a46899cc000408000470337ec8068033a3400960502f0001c1201380066080d1870028d48008075e2c00180801b4f0010248006243920000c0800eb73428488088246888005a0e4a2c000e0801723005158808e228c6c0006ad91c0004808027a7008370800208001c900d9c48018080142f00a45c8006075b90004e0800f310017548016095b68008008003d104b3f880520834a0b0001bc804e08006d9057348806e,
  0xee5980034088e045000090806e02569c0058087da530000b480265e2ed8006408018131652d080f008003f10118b081680806c9700bd008150a456e0008ca97c68000a03464400140c872ad000004802402fc24000a08002ef8234d08054048ac800380806da5000938817a33272c01783377ac03aa08221b1000220801606207c00321bcef0002eb646e4004a0800e1d002ae0807c0801069001368803608033cb000d148002618d18001c08046d30143408008340670000c162d48007e40c0e400522ceea800080d7c4800180ad864b00000880e4088360f000050801678bbd4000608058b50018a8803203592400060440d8002208017ff0231b48096080130d023c2880020802fdb0178cc810e5458a8002808012df09b208804e087e1f70000e480960800f5b06a320833e0800a81047654814408002c5013f34812012f994009a,
  0x80f5b100063c8050b4184400be0814e09001c0880fc08004ff0e8170807a081396900032c801008000a30a998c80b001ab34002208003fb0802088362b3ec54005a080067f4d320080b27182e404ca0806f2f01afa8809a834f84000608000b501f4e8802c08000c10143f08024209488000408017f301d4608026559e5c004608003d100b748801408fde0001608278e10001d4806e1aada8003a08fb1d100003c801e081e5950009d8807202ac54004434f63c00a8169504007615e940000c0808c3b010518801e080187d07f314800e08001b1046c108042b5f34c02500c19140032080003b04dab8806c027bf0003408199e5000198809668b5e400200802fdd000cc4804c06c44400662a628802f05dfb780144080007f08001073334d10124080007108001a50ae949008608025bd019e6480040800b29003e4c80140c572f50000048070080062f00c60c8188080206300b86c8012,
  0x89425c000a084f83d000258803c0800d031d6730805a08303bf00012c807a0800dd502daa8800a027ffc007409adb400b4107ce40006080022314a0e880b208086ef002d5481160802867002f08806407f80000800888aa1000100809a0a53e9100000c801a080044306336880d23763cc015008008e100478482f20336f000e004a2f00066125c7400d008027730012548008080017508001b100c1fd0046080015b017778801e0803d750008ac80aa0836cf5000118802808015651109b88008082ca950002188034057f30005c08007730261b880b208050030035ac803001b99c005408006fb00f95480840801f9d000714807812bf1c033e0800e7d001e0881a8080b5ab0005b880e037cf7800ac3238b00078080029308e020804e02df2400320700a00024035b7800340595b0008408005bf0e11988074080042d006d40800a0e5b0c005c0802e330467bc801208093dd001ff08046,
  0x47e0f8001401ae90000c0804553006e78802ac4024c003408002b300638480cc046aac036c4a7b6400c6080490300516080740800c0b432ae8828c080002508001fd22902100d45ecc58001e08004bd37567480520802fab005c8880441574f0002a080783d000434801c7e240c007409957400420f11d8001026356800121c4b44002c6a03e4006a080008355e4f8803e0800101daa0348016080468100540080121ebd240026066910000a01ce0c004a01ce38008a03d0cc0030080652100c3a480280803c1700045c821c196fec00062a4ce0001a080025f05c51c80229ec658001a0803cc703d3c480f40800445013c5c813408080ff0004e4848a08005db002f1080ae0800133080025904d04d00b4128ba4001a08002a50305188006bb3294003a080be21004e78801a08098c300c344801e0806bff000358802808010a30033a880bc0800d850184a08012,
  0x32ed400387758ac001802d6440052083dac9000270805008053fb00031080061be19400460800043080025904a449000820aef8005a0caa8c005a1d5280001615a20c0014081025900085c8052040f9800241a5ec000500198a000549f1088000c0811e870009e0805a08175e5001064803008003fd00485c80160ba660002c0800b47250f2880ea0800511953bf480a2158bd0001c0a7538005c05d1c000240954fbb00002880640804e19007cb0804a08004c101783c8028756d440438084c1b90001d482720800ab50088b880fa0706d4002a0cf870003e0803091000a848054080931100019c800a0800469008e68800e080394100c3ac80a008089cf002b448062080112d00719881080a22c8001e5fb90c003c019f0c001805e4bc007008005270117248096082b35700007880aa0e1ba4000a08006fb02e590800c086e4ef0000488060,
  0x800029080006b46d61100b6081005d00083c819c988374001e8b1df000246c5ef800020ee8d4001e080f3d10018f8804e08d56670000148186080078d005aa080460800043066b3484801e3a2c00200815bb10014d4803a080792b000a208084143ec8000804605800b2d136ac00200bd4a97000004801608000fb080bf8801a054484001608708b3000138800c0802ea5006c00804402c9f8000a09d66ed00000c80381a5a9c00400802f4500060c80080858dbf0002bc8102038ce00016080020b080028306faa5005a2b54800044025388000a100010f01689c800e06663800d208712400646de95400120affc8003208003c70364fc8022080050900f150801a10165c0040090b35b000024806008001070205bc80328e7c18003002c7c80006177a9c00646e871c00ae0483d8020a08033d300a5b48144080b72900015c84c20820cbd000828814a,
  0x96086500000c8062273a00007887ac10000a070674007a02fea8002e080f70f0001a4809608002bd02508085c602cf84001e05b68800180805ea5000788800a112f8c003e080849100d148816e0801a1100d55c804601f770000c080023b26f74880020801e4f00841480120898d0003c08003370382d8810c080022d0b8ec080720800a67135054803608010210033f080f60818e71000c3c800606d308003c08002090800445012c010012190d9400200803b2d004f4c80040ad9f400503c54f4007c08012fd01503c808605cc90005808006530666c08138080269f00b3d08294029358029c0800a1f250c108004089b5c1000018803c08020e700bd9080265d1bf40052b7ea00006803e11000040807f6d000228802022ac38008849621800020800e5d00ad6c8010080023b5fdd74802a080187700df20807a1a0f24004e1fe37000d26c76cc00be,
  0x8039bb00f36480ae020c30000602ed0c002e0b8308000808014bd02eda880f09214e8005e088025d0000cc804e080007f06b3a0804e080107b000d7480186eabac00487d53a4003c0c576c00380ab7fc002a08009ad3b127880520801025018cb4801e08010af001398803c0800a610092d082660810ab70001848042186da0001c08005cf2804b8809606aecc00a2080015d08002dd03dc39001a01ac84001859585c003a0810dff001ce080480800cf715d95080ba1d77d401207ff704000c2c694c01620a7dc0033c080346d002ec8801a089633d0000d480420811fc90022d080246d47c8000c26ad30000c080020b00aef8800a5f0cf400ae083f1d900004880380800a3d00a53880180801c3d002db8807e126dac005809444c000206cd88010008008a50a48f88252068964001a08002570800269042b81003c08000e9039d28801e4ab4240004,
  0xfd1f40024085077700003c805a0804c4b00c3f0802002a4d0017e66e48400060800827019c088014439180004850fb70006453c53800440280a0000a01b60c000c547f8c003c0800065024654803279ac68003003ba38001e0800935011d64808e32e4a000066a37dc00680804d2700185c81140800419008b04857a1403e8006e7316e40030208d3c005e0802e070029d080020814add0008bc81fe09219d300001080126e773c001e35a470004e21e6fc003a36dc8000140c85e8002808072f5000d688020140ed8000a081143d000fb48036080149f01b078805408132a10002a080500e110000180849d3f000110801c08002f500e178801252b20400c00318e400660800029151f9880ba08231c500024c804a75d4e000460854a1b0001148062080009509b5f081c601e86402f60275180156,
  0xc88368003c08000e308001e718e8e1001808009eb00183080068124b4001e0800511310f38805a085d1670000b4805c0800407060e74837c080119b00c32480323487a0006c080094f0f8e4881d22a8034023408001f3245fdc808a1d1258000c6eb6b0004e080296f0258b4802a25ae2000440800d8501a888800a9f2d9c00840800bf5016cbc80260800e5d0050f0800c0804a8f001fe88046073914000208015292abd38803a0803aa500054c804408005650606bc80a00801f0d011e2c80204e76c40016290ee0002c082e680036c3e1ac0046080366d016fb08212080024b009e2c816e2fa290004808000ad0398008066080bfe10011548010cf5034001e463218003844e3d8022624339c042e0817a3b0002c0800a0bd41400241b65ac006c0800577056b8c8020085970700008c800a08128a10043f8802c0a37e000407ef06000540800b290e61d88066,
  0x88c083000020805a08016bd18dcb4807e0783100052080013d4dfcc4800e0441d0002208059450014f4803613f1400084cfae48002608002f92b1b1c806a0807589002e9881da3c6384005a074fd0039050cb500006080179b00981c800808026650192f4800605d2f8000608002771c519c8018080177b1623ec80a00800a3100af5c807808009fd0040a480a8080090789b37480aa0af756b00000880e20ac3d402940a634400200800b6562fbc4805401de94001208082f900f260800c080038f06b5b8803c08027b30006508010080001d080003b0d917100260805989000e8c8046154f68000e080343700254c8066081d857000d30800608049e7001dec812a026790015e080163301218481ec0bb5bc0078080236b0b23cc80660a1fc0005a08000efb57fe480120aad980016081539b0005f4804208005b309262880c00f65b8006808f2b8001001cdb8002c1d9fb0004c,
  0x800f0d004418801008003a10041e880bc02d890007005db70009602316c00c208ad17f00002083a20286640006080d1bd001610800a0800dc70a0fd4805a04a2980150080032ba0a11880c8a30d68001e2c635c012457cffc00240800d816fcd748024080026b0129848036225258001a08006d900220480040f5724001a814268002808004250619388012257afc007a080edf10001c0808808276b30000f0800e60a59400c4080063d0dd00482f6093babd00002081240803a2b0007f88018214f9800780812ec900184880140adc300082a8b12400b005f564009409f635d00000c8002080001d09e980808438fc0801720800dab003ef4805c02851c004008003a1029fac800c081aaf7000d5c802c080018500f784803a0817e7f0005b8801a098d29500001c80700812e87001be4802c0809c7f00902c8064a0c94400682d283402bc0802029023a84800e,
  0x80045503f150801807abe000240443e8005602074c00fa0800a310054d880442b27f00036cbf20c040e0815d2b0004d8801608027b900494480069bf4300018581ac0005a342aa4006e05015001980802027011f80815c0e181800de90381400ac154284001a08093e5001d8080a6080037102b35c80600800277008afc80300a4bec000c080016704806c801e0801c9901dc40804408030e50027c8800a080038b080051700699d001e08002e764f90880ba080134301d6ac8014081b3fb00030481440800b03102434804001c8fc003c17ca0c00aa0800b9b0087b88076080042d009ccc804e5bfa1000aa02729c01ec5d20b400fa0800b1110d79080d203609c0176080020b0136408120427f0000c4033fd800380804ccd00f65880420800fe91305ec801c0804025010d64804201ce7800561c13bc00280802683078834805c0802ff500cbbc8006,
  0x8464c006a4570200002080a98b005294810e0800577093d00804808002d701e6b0802e098934002a08019970021c0800e197e6400461d2a8800126a2a44003c5e02b4000c0808d5b000714804408004cd00cf7c802a43386800220806845000c54801408002f97b89cc80b8031674001208020b9134c28805008003d100615880340800061065580807a0803325001fc4801c6ab6e4003c0923517000024802401cb6c002c080085f00ffec80a8564e9c011208011a7003528800e0829b150000c4800608008cb0040a0800408003b300a06880f6083791300006c80aa08002e70438588018683d08066008006830301d8801e083043300017c805a08709c9000028800c06c86000166c138c0024c8a3fc005a0d2258001208000970b3184800c11aa4400a28890f80006080136701db2c808c0d5ba4000ccbff5c00340a086c300000c8084289494001e,
  0x800b111b0dd48062080b93b004f88802a10979c002e0a6d58000c40a010001e021da4001e08069b3000ca8807208003050fb31c803c0983f6100000c801208008e10353288012824c7c002a0803857001560801a30d3e400ac08006790119f4806e08063b300f028806408013ff2aff3080b40807b9b001428851209554fb00001c82a48b55dc01dc037834000c0818d3d001114806a0801aab0de5b88006051bc400260800bf506d4e0801e080028d08003fd016785005208002417ba2c080143becd8001008085cd0066a8802008041ab002ae8803008240550000c8803450dc3000128f06c400360801efd011e208012b421240014869bac001c6c5afc00260350b0000a19863c007221a03800380800b2d01bb18838a094451700001c8018080129700cc14836a4dd1b0006e08005ad09aad4804835002400460807a1b012fa88024d32cf0008c01f56800a2,
  0x28000038a4278c04408028f70385408028080017502cd308032164cfc001808023d500549480100802303000d5c8054086c977000084804208043f9004830805a0800fb5013f7480440e56e4002208005aba47210807802622007500800101118380816e0806e17002ae480488b14fc00440800e593140d480961a4be00054080207700ec38803c03fec0000a029c4c000826fd9400520805bd50077288030080166d015468800808070ff0005c880300800cb3185c488096032704003408001cfb4533480080801c4b0012dc802a08021af00f5f080120800bb9016714800a0807af90003a8807208002c508b17c802001b914001e080163d0065a880a6080018d0f099c810409eee4011a080032b03239081ce16dfa4025807e42400a808000e56131ec826a08021dd04b4608012080c92f0001c480520801d890016f8805a08103cd0003fc80266d806800040800709004b90802408006f100a6088002080099b0053d48034,
  0x8002a547c200801ea91dd400ac085247500026480f20822bf7000068805a082b373000274801008002cf08004eb007e550018080017f787f2c802c08037f1005b8480220586f800508286b8002a2cd2a406bed8fa6800540800853003990804e080033500879c80300f783c0002a75b500058102a20002a0576b40026080050903638080580816f9d000db0805c08002950efc688046052c740044080847701249c80820801307048c0080fc031c68001408003fb005d208012d0ad4c003c1add7c006a038d90001a08199910003ac811a080030112ff08803401bea001760800167078c5c80c00b2f8404ce08000c501a51880340803eef02bd10807808176cb0009c0800c03439800420800337012174804409eb34004608000d3012a508066aed29c0098080f0f100019c812c0806e7b0004cc80480c5dbdf0000048046150de000420f6e64001208010390015788018,
  0x548e8001409a85410000108022021b34000c536c7c0008021c5c0066080023908c348800a01e8ac005495c63400180800d0100852c81080803d210020f4834a080d5350076888262080033b080048101097500061047a800320802593003dcc8018080160702279c806a080092300c5d080681425a0007608071c900033c804408007510054c4810c336924000e04fc88000a19584c00bc080b40d000adc80a208004190a7c98805a08061cd0113cc800a08002570a5de080140806c9b00735880660dd8340018a179dc0004080250700540c8024078c240042080127312c5b880620224140046080007163d6f880aa080118309d99480f0095b0400d25ec58000ee08031f7001cd4833c10070400680445c40046080e90b002cd080125632a4000e161b90003c8aef7800a009d5180038455b28001608009eb0c0edc803e0271400060,
  0x80083f02db88802408001e701db5080200800833adbd50808e3b205c002413a934004a5b15b800e408017d50273b086780800b93010600802a08000650800071060cd500161a6b800014936ce8006a0801e9501005c8078080089f01488c802a0805aa3000b4080b4081b031000168805c058120001c080003d08000432f389900140820b9700014080180805efd003d70806a08009591cd1e481ec080008901fb5480020800b650016a0802413cec8000456ec500012080a4c300a86c8006c0192000060800fd902949c805a0800065072a208032080097700a4e4809c7d576c07203a41bc001e1ca038001008001c12649188014080064708d2c0801c0803bd7003ee880d81585c800080588c800420800377007cfc818c044fe40028080181301dbec801e0800c61002a608042080124101836c803c08000f10245f4806847162c001c20dcb400080950fa3000014801604afa0006e08029d50c770c8016,
  0x800b89004fd8801805f858004078d5d8007e2aa88400080800d218c3d6480be08001cf080020900b5b1035c0ac0b80066080319100214c800a08004bd40a6b88060080009d04c24881ee718a84014e080e68d00450081ce10e21c00208be79401420801db30337e08036080c347006e9480200803b8100067c801e083676f0000c8803c080010706374080400423c000140801279000c98803a093a64700000c8038805bd40022080019105d81080561018cc0022080c941000480804e0800bc30014dc806808147a100018480220ddf100086080264b00101c801609448803bc083bfcf0000a0847e08542e70002948194083b5fd00013c8018081fbe500007480160c5b20000e287a1400540800269011c44800406378c001e209b38000c080003508000a3104e81000e08cae050000348060707f8c00940801ef7014cdc80060821d51000210801a01cd3c00060794f0001c0298f80060,
  0x813d93000100804221de1400281bf8dc00ae06ef7001941e23f803b8080002f1ce738817c080024b194ec080160800511102e648024033e1c0014081181300037c804608015b5073d28803c2eafa001ec2505a8000c05d6f000840fee08003c08030cb001050808054bab0001c0801b83123978805c08005ad236fc080120801021017444802a08019db06fa48800632e8f4006a080013d0103c8803804a3a80072080157f01c2c480400800f290764c480ae08003b302abb8801a08004cd009bcc8232027420005c033088006036e668004208024fb00243480420721a002500800a39005400811430406800ba0809bdd0002f4808006c6bc008e0801a690288d88006178fa40068083c4df000194800ab26cc800141a5cf0006c0802881087178800a0800161080024100bbed002408004070481bc8002080607300d2c8802a22ab4c002a0800dd30035908024,
  0xc91ec00a8080004f35ac3c80bc08054f7000a4c806a056aa80042023b2c0012083c3b3000150800c0800335650658800e080a29b00064480460a0290007e023154000c08003970303fc8014080251903cb748096123f98008a0800287007814826a080022d006a6081003c98a001700807121006bc080ca43a70c007858f404026098569400060865a0100013080240801183000d88804008073570036488078b19af8000e0804679006724802e08008f946f4408038050bd0003a0800f25002604805c08061c900151c80120800fa1017c80807e081485d00038c8034080031308003b300af8d001e0804511040560802a4db13401acb6d49c01c203fbb001260803b5300043480f403714c000c34478400200864a35000094806623d02800100805cc90004388032080429102c344805e0806a690008b8801824958800240fa5600030062dc0001208047dd007404800e,
  0x80149f091254807e0800c0b0495d880420939b400420801a4d12dfe08036a5e8d4002608010791cf6a88030093cc5d000028807008000df08003cb015ac9030c0a515000f008034bb0131d0813e0800e710ee764800e42a328001e0800f0d00214480361e7450006a1f68fc00500800337171f4480600803e0f000b548066763c300294086914b00006880e808030d10019f8804a0800233211fcc80d60c50e800260801c1900795480481a339c00243d919c000c080c4a5000d0c800a46e3a800120804eaf0009b4805a89487000020801d8700b57c800a08000bf08004e101c1890012193b8400184aad8c00064a3298008c29cc8001b0080009d023aa081c6083f1750000cc846a21344000042098c80054080044f049dd080320812521000cf4801e08000e3080015d29def100160299c40054089ad6f000054800c02a0e400140803a4b00116c800c3320540012080036d0130608016,
  0x21396400cc116d44051a884028006601fa94005a2522580008b93ae8005408026c3016ed08042080470501acfc80b25dc3d8000c080144d029310800808012d10215008034180000d3acb18801e24f93c00180c537c002c0805029019c0480b8080040f029cdc80201a4e84009a0cf090004a080048b00ae2c800a080e98f001938815e553b040024081223900028480280803605002994805c01afcc000408039fb00b51480380805a010030d4803a08001670714f080c80c424003b20802881000f248170b7f7ac01d8092a53100000c805608008e9006860801c01b498003e080021d008a3480340800c8303927c8006080128f004ed8803808002d703bba8801201a6cc002e081b6e90001f8801e9bc46c0108080060d013764813402308c005a0800c110fc9e08012080dcd300037480545a78f4001e0a040a700000880ac0204c00044099388000a,
  0x19afc009c0800d79465db4802408292b5000734801c08003051a1d2c80e60805b4b002650815c61a008001202585c000a08005c90d17c080060803b21020244804eb3de28001e08019fd0ba564801e080007102982080260433dc002ab6cc80009c080e639000158812c080013901d450800607af0c003004501c00280800cbb93b22c80300bb0bc004a0806cf5000ac0805e1f8abc000e030808002e03336c000602dc0000cc04afb802a29029d4033404440c00780802eeb0062c4804206d7e8012e080749b0001f480a80802b4b00a664805e080094d4a74208026403904003a08004c72818e0802c028828001c01b7b0004a088ccc0036080684d0017f0800a058f2c001e0800a7f0207c080ae0831cc900075c80380d658c00540801fe103614c803c08002096fc7fc806a0ed48000180800053035670800c080245f0173588092,
  0x15451400b40808243002f6c81de080004708000e30c663100a4080031d08003550161690142080b40b006e1c804a084a37d0000d080460800a3d002f648254ad837c0010040344001e0800a8135eda0800808055f3003f10800615fde400540c06040018080085d028c348052080249b0032e880300803d3f00f828808008000830800119031a39000c0217d000600801ab10039108004036dc8062c01e35000160811a13003f6c802c080089fb366e480ac0807e610100a4800e09f686500000880400806e750012a880601e42d8000e4c5dfc0048080079d502b5c80540812dc10008b482700800665091d6c80de0852c8001c0803491004ef0802c4c4458001c08001a301590080200805c09007f4080160be7ac00060801e49014a78802a0816a1500150c81ec0803a2b0025ec8074080132d0898648094098c35300000c81c40800a6315442482b00813d0b00312c800c033c8400b60507200076080021d00c864800c0352440014,
  0x19e86400fe2614d800c408003e500e760806c2bbb580060080c9bf007218802a080010d080011537ad0d004a20822000060e27fc01ce97f948001203884c003a0800095027ea0801a08032350021ec80100801c8b08a5ac804801cefc0048232e24003802641c01b0080399b0287d484020b4849900000882fa080038f3e29fc802208004090674a0801208051c1000c3c801a26f1680022565df400500806fbb011254802e45a7e8002002aff8002803c9d8003608078dd00186c801e0801607000cf08054089dd17000018801e0803b89000594800c0800ac10bfe8c801e08119990003488018080017b1ca478804e803f6400c002c3c40006080170f038b808018081c6a3000390803808000ef02cba0800c067358003a091651900003c80c208082d5000d9080600800407003a70804003e7f0004208120170031ec804e08012732419b0801405e8c80034080044f0169e081d6,
  0x8b55cc02f80800a6f0077648006080433900198080500801c130042a080a008002870077a0804233884400368d411000740f43580018080051162c998801e46c8ec0012c62db8001c0800ef9011d00800e4dad9c00540800d2d01b37c8042079fe80006080c6a1002f44803069640c002e080c5a70027f0801e02dc240006042e2800120805f990016a4801a23eb700040081bf2f001dd0804208012af0d851c8266080031d017d80859805f370002c080044303ad98801804ad680028618c4800560803cbf002014801255394800960e86940046080007f0338d08048bb78200078027c30007402ac3800ea60d19c001e5088f80010080118300d188806c08026f5005580803c0800a1f006ac8800208064c10015f4801c085ee5300006c80185ff9ac001a0806f85000e088024080c0d70021e0805a064c540022080263f042a088042,
  0x7f09140036d03cf800021c372400ea782de0001026be00004e0a046400320816a95000100802802421001200809eb300e7908032023fb4000c080273700926c803a100006756ec80808c2a17c801840800655014d60800c080010702aa08800831d0d800fc067ac0044a1410740048081494b000a6481300d0044003c0807d770138b4800608000c5031a88803608000f1074214809208000fb47f518805a080386500116c80de0803199000508801c080003d080006514eb01002c08048ef005a0880040803a00038098ce77000010800608016c300e09c801e081039f001fb8803a0800fd30035048098080020b08002ab01a14500040a923c002c38bde400340802f2703a674802a08028210077e880420800d4f0358d4800203aca00028074a90002c037cb8001008008330810d8803608001d30175bc804214dc78019a8d3b8c02080855fc02880ba87c008c,
  0xd799380052b3694c02ac053604068a0806d2700fd388036083f6370004bc80440816f1300010480160800eef084d0880080905499000028804e12e11400041a921400020402a00010080026b080052900c3010050541d200066081124f001624802e08002dd031b1880560800a9f001f24804610005090114008008080f95f005770800a083468b0002c4800c0803ae5020a0c8012080080f4132e08002080247d00395c803c1884c4005a0a540ad0000108012dbee4c002a08027c10011988004075f90000e929854003c0366f402fa0b46f800300808b5d0029a8807e080403f002d3480f40804bf100033c8404082bdd70002e48072414818005865f3e8003c0847d6b00033080061367040024080006d68f99480120800049a215a8801e080025901b054806e04c880002e08002811349f4801a08017c9015730802e08000ef62c6048018082818f000234810a08015bb0037f080480801bbf0628c0802e,
  0x800a7b21b04c800808012b90028ac806a431268001430cb60000408001510f7b188020019898001c16e7e0001a03133400b21b6dc800b008074b900963880660faec4005a080058122aa388016b399ac004e08000470b2b60802c036de801785be528019422c010004646bad400181087bc00540237cc00bc0629e401980328b403ea782f30002a080917b002d2c801c0800c9527bd84801e08009490dcc08802a7f446c001eda782800508a9f28001c0268e000184ac0d00024080298305395880080800e5d00870880700caff80066080016130f12c8062093ad7f000028808e0800a31255c3c8006135840003c412fc800420615fc005408001df080070900fb35004a0800329010808800c01a0b000780801a2d006980814e26b0d4001e08045770447d8800e048004000c083426b00007c8036,
  0x8069e50009f080240e04d8006809c238000a0807a9b0002f480203837a400222548e0004a02d9dc00280800641006f84801ea77cc0001a86bd14002e518f10003c08001f708004c100b839005a088fa400f2080570500152080e408002ab00e67882e20818f6b000094800c080008302d49c8028084d8c00120804be300031880ba72d88400320800b1b0090d080180800071261800802208005272d7a04800c08000c7080017f09768d005a08031db001290804208009e3002bd480021dce880034080018d2e6e0080aa4041d4001007155c0018450b1c001e0800a85069660803808001e70468708034ad8de800a208bd5b30000248090080f0e90002ac8006080125f02c2088008165bf8003420dc60005408000e902593882222a023400500865a67000164815c0800b7b61f52c80a60aeff001742d91c802b408be44d00008080120800593111a8480280b21c400f0,
  0x5d12800308f1d7800120802fd10019b4807c08007cd004b54804e05a990001208001672b68e4804e0809809004c50800243718c000c08b620f0000a48060080334104dbdc800a2f8020009203ab44028eb27660000a080007104953c80c808d51ff00001c817834c8cc002408000e508316c804abf84b0001001bf30002008002690232108088062d0000fe0807bc70007c48402080153719d300801008011e701e420800608000ad08002ef0d6ca5001e08007c302dbb8803c080346900cc60800c080079d0078488024d4c340002c0804109000608800c0823135000110802408039dd0090388022080001757fb04801e243918003c0801271001230801e08947cf00002481080800745009174801a080453100793080ba08002bd04075480180813705003d9481a406d61c012a08000a3070b3080e60fa1fc00164697e80054809010014c0803191025418830c1b8f0001fcc8fbf8003c,
  0x8111a00006036a8c00326ad5900022080ed5900384c801a080050315b168804202e7bc001006c084005408466850000e4800634aee0003e08136ab0001848078084c8a300028c80241e08540004080017508001c101f3a5002a08007e11bc93080380800d0f04402080ac86c9b8006ecda6ec00b45a1ebc000a091650002a08000a304fa34803008001a500a164808408010a50029c481b8400d0c031009381c01b209460000520907795000054809ccb8b6c01b008010bb01b17480140800841007a0c801614d4b0001a08009ad004844802220a8b800146514f0001e05d94c0022080094d02bdd08068080561500cb80801c08001df020f5880084a5d48006408008cb4a2350816a0801a870175fc803408000e32fab4c802a0bc2e0002c080078b00602880a601aa3c002c99606400e208008bd003ba0823608090b90009ec8424080908b00899480c2,
  0x8258f1000104803c080254b0055dc8046080305508aa20801224bdcc003e0803a1f00668080720721f4003c080152900e464800a080940100a890804e080015153508c80423a96500048080033d803220804e08053230050f480321eaae000a21be7d401860800223012d9081da0974bc03780800a6f0048ec80a227a8e8010e0802e3900b88480e457758c00160800e8f006ca8802408001672c637080147724c8001208aa7c0054080606b00d3e4801c1f6ddc002a080005908000a706b19100480800ae725a640801e02c06400b4080f2ed000f0c80060800a7f003ed0801808000bf080010d1003e100060801471000bf4804a080e09f005fc08012630ea4004c0800191080026501479d007203162000020808d790004fc80ee08006470165c0805008003a914fb60804e0801613042a7c83e208020290069c0842e08026d5008564801203dfc0001e3e264c00c404c50c001808000b54883048014080032900c82c8082,
  0x1cd2b0004a080267b021e2c80d20805d050245388018080856d00690880120800fb34402dc801c9fca5c000e16ea7000480800a490a1c008028083d861000150802c112c580046080afcf000c548072080005307f90882e41e412000a8052c100142080006708000f1030685000c91623c0012080b9a1001a70800629f814003208202ff0002e0802208007e12a875480d82a48e4022a15cc58001c08030710a4a6080d40800d850777f880100807703007c08805008497830003f8818c0ee460001008059e90061808008039ef0004c021df80012080018d193b548038047bf400520806faf001fe08030080157d001140802a50e434008008e39400362f72800010080051b0099608072036d14006e080010f08005fb0106a102589aa9f0041203c894008a08010a3068778807a08015651e6e848024489f7c004607a67000bc06a318000a09867c0020,
  0x801139003390805a0804dc9011ea4831803f66c0032300da8005271252400ec080019902a74c8012121b3800040800a9700828080120801c55149754802c08073df0003c4805e0825b7d000df8802008272750002a8801e08089270098e4800c0801d8700ce74801208001b783ad1080120808f8d00196c805a08024cb03d148806008005650049b8829e0800bc300243c81620800c77017e3880a2082ef75000654802008094e7000524802e08003c7254c88802c109f40001c080040f1f0c98804a0800dff09f74c801e0809e5100140880061f106c007c0d043400da08002c5034c0081680801d5308a3b081a207ecfc0018060294004a08195df0003088084080094d0fa5a0804834801000a00801675003bd0804824f2400008682150000a624bf4001208000530fe808802a01f9a4000206aa20009c056e7800b808006d34d87b8828a054a04000603257800ee5fe56c0006,
  0x80015b08001c101580500600800bfb009c9c80180806d3f01b45c8062082411f000398810e080025702fe548130080157f000c5480e6081de9f000760822e0be0cc003a08001df22d2b080020804adb021e9c80700a43f400180804d8303d29c810a0804f75000418801008009a3007698804408012b30013008006081cf8d0000a4802ed90b4800a2276444003808171130018648054080009708001150b720d002aaabd1800dc0800fd9001bf0807408003a1004da88076041dcc009808093dd0001f482a608518cf0002e080a0021960003c080014b071388807a02c6b4005e01f2a8005a0be4640018080ef6b000f6c80360802ddf003f18803e3f8c6c0018080100f06b62c808e08000f101086080960814bff000e4c8048086ee43000054807e0829afd0000a8800e1f93240034091c8c0072080002908002ef14fc4100e0443480024408004eb00b2088014534890017e0802e79002124801880f40c001404a71c0106,
  0x2f06400c86f90ec00220815edb0002108018080025f06b6408024912ac800061b8f4c008ab7eb68003e0809d5500245c8010080badd004ca4801201ef48014608131cb0006ec80d008087a100132c8008305f5c00940800527009714805a08029bf000600809c08025930338e8805a0800049107f64827025e5ac024050703c001a080004f084580803408006bb2aaae88012100000546143cc0121dfeb0000e2fc80400d20800f4f00c6d0800601a15c002a08001a3039710800a0934a4007a0240f800a20802c5904d27c831008027e301da548002038cc000300806a91000860804216e434003ad38378009ebbca9c000a968fe800020452b40042080058f2c3bd080c00810a750016308120080128f2d7ed08240702ad0002e08000c708003a9037dad003c8cd804005a0830c6700007880300800065080036d022f690038080059502bf188076080928d000ffc8078,
  0x8015b5129974801018ff240068069fbc000604788803602b358802202eefa8004a2e74d4007e08004e1088178801e0800c417ef9bc80100800f4f00a6ec8042596e380018190d5800ba61353c00666d6a880008080fb4d000118803408002ab069360801208184130015548044382f6c0022080015d00c330806e2fa2bc0042186430004c080091d0019088026080095900576481d208013d9004578800c033f90002c08029c30381e8801c01ef60016808701f900015082dc50d378027c0800191015ea08014107548001808002ab53c37880060800a3907d26c80960b455000284cd10000aa2fbad4001e2225900048845ba00060997ca0000a08058f10009fc80240b5bb40014080062b480bec8094080038f080044900bd0d0140080f23300095c807e3cc658000606febc001001c50c00b608034d3000e20808e,
  0x2e8cc006053841c00aa080258d001448800a4067ac009008084650008c48026080c6130006b8804e463d6c004608023510054f0802cb8a638000671003c004c4afbbc00180800e5900e42480240905ac00720801ce1051bb88054080e3c9000db080f608051250036fc81105432240004100018d34c82480325b18b8002e080013d08002c50170ad001e0801b25016440800804fed000227ce954002401e8940144080157d0082bc804806bc0400b00800e7d001004814e65343001b8022160010e080164500557c811e08045ad00223880de54f0cc003e64fdb0006008524570002308004838578000e0a0b3400220811167000108808c0803079002830802408025cf0007e880ae02b4a4029208011fb325758805a02b67400e0101f84002808001eb01380c803617a16800060812d2d000864800801b884003c0805bf30009448048,
  0xa9da84007a0c52d80036496244005a57c748006a080501d0005648158774bbc008a080015d063200801c080099b11b45880541bf060001e04a6040018d0e384003e2a3cf8051671266401c808007cf0296ec801006f3fc001e0800199020160801a0ec39c0036080a553003b80800a09ae49300000c803c0644dc00364b60780066080102b1015448036080207701eed0818c03a63800da030c1c000601b9280010080036d15cf488044093fd5900001080a203c44c00700878d330000cc805aa05f18005c0b3e4000100bf220000c13bfd8027e08b472d000014804008003df004e6c80560800aa902a260803608000e308003fd011a4d041a0d9540003c0801a230d0fb880281475b8004a907204005e0896cdd0000188008080010f3c97b8805e078624002402d38400483fb5d4001a08007f71dc6908022,
  0xc0237c001a2e68f8004c0b36a000080800223037430802208004eb2fbcd480440820fef00017c80a20800d813ee6c0804e1160fc00fc0a9744067e08003050f45d080882860e000020397f40010080025950064c803608024cb0009308084223f68002408001010e7540804408017f500105880040801b65015d508062080127112a30480040801fa512beec8006080177b0585488020028ce8000c08005ad26aa0080546e3a8800540528d0004208001330800137013f95002a08071fb00b338809a080c0050076bc80c808038050020b4822084b10c01a6572998023e080031300f51c82c0080462700181c805280d2e8002608003d1009e8c8040045bac00123f5e08003c080001308001c91b4681003e3e800c00060800115023518800c3fc46000720c4bf4b0000048030513be400be08003ad73b960801202c7cc00020a0198003a08005d52acf9c803e08002230137f8802e,
  0x1d6ec0004080214f005c4c83e008132650002bc81c0090c8110000548098076d2c01720802ce901b918804408157b7000130801001b75000680803edb007820802205fc7c005001bd940016080076d005310803c03e2f80030080008b02f2c88074c684d0007e0800107016ba4802e289218009e086306b0001dc80e20807f430034c8804a020fec002a0800f5300163080160805cc9000a2c801a080025900a15080283b78a0004a080e77f00509c804808002f508007db0053bd005408077b30005bc814e56b84804ac04daa000ac0431e8006c0804483016d7080320801e95054c94800a08011d10010c880a208001250e8224802c083df150002d4804c08019ab012e948014080d82f0005b480968eb11000760818afd0005ac809608007eb007a28802a9bf424006c203ed400aa1fb60800360822507000ff4802a08014d5000e7880060f59ec001e08185f5002710804e01a6840064,
  0x82f59300035c80a20801f0118bf98803c08051470014208012041dac02380835c770007d4808c29a47c0004028b9c003c0806dcd00423c802408003fb023de4801808085a9002a84801418cd94009608127f7000358802408199a50001a0801608391c30004ec802a1bb2200020092663b00002081f06e988000d40800059041fa880f605dcc40196080059f00b940806e080015100fa7c800ac3cdb000140807e91002578801c01eb1000c8080059931d72080be49f22400300b366402482651fc01e6080051b43f328803a05e6bc00a4490b14003012be84007008016d91ce3e480660800251af8d208038081ab1300127080d292eeec005a100000bb11c2880520a6aac0026080016101e848815401d88000f2080236b000964803007105c00040803079000c24806e649148004608256ff000174800e080206500f6b08004091ae8000c0800827244890806e,
  0x806629000420801a08004cd00c56c800c566944003a0813c0f000d208012bba034004208011d70839e8802c0b18200232161304006c01db7400061d0598003801d038005e08469730001bc80365a5b800018080246b117e10803808028df005fe080d8022f3001980802b6d000d008102b69a7c00340b3064000c081260d0018848036080035b08cc70800c0801a69009a38802c0800509004ca08058217cb000300962d0002a0801c3d0104ac8134062a3402a60b66107000008800608028f700d5a480040800053080044302ae1d002008008590a53ac808455ed2400103a0adc00a20ddbf8002008000979f041880160803e410213fc8072080025100d0c8803c036c0000240801459003dc8801e08170db00225c8026022df00358080048b00e58081b0361e6000180a65f0002c08006b9070c788004145dd000320aa20c00640801bd10ac68c8224,
  0x80491903d88080c0cfda00019c080690d0091f88006080571f000dbc800c08010a3058a34804e0ce0280042084c92500006c8014080dfa3003a1c82b20807f6d000a58809a0800cb5002dfc817c0800293019fe4802857e40c003c0806a69000cfc80326e5420002a1892b4000c16809400527afa900018172860007890d7700018080f2db000840806c08cf28001808001f701b22881e00c7338001a6bcb6400fa0226500192080032906894c8138632334000e0806571001460805e07d82c0062a292200048080011900d270806601cd4400f603c938002a0802e330ab04c827c08006494c8284801008016e1001674804a02ee0800c0021818007008009710017b88078080335b00c048800c08008ef6674d08044080035b21ddf8804208023a700881c802804104c00f611eea8004a981a640234080a3db0069bc807035d36c0096,
  0x46c80c022474b0cc004608051e300fa98803c081dce1000180809e036c04001805d56c005e7e82f8003c08009350623a0800e0801915000934802e080a2290023588048080023315a6f8803201a6440036b700c8016e08061f10012ac81f8ce4de4005a0c027800d8074ab8004e09c4ac002e2bc9e0001e05dfb4001808005d52132c4805a080031d056ac080420801f990bea048036080004f087990803608024d90081cc801208029d706b940806c08004ff0e89c88078035bf801e2036e84016c086b23100009c801eb609a000180350100084080008b30c07880180801c190014e88036093d58100000c80180803d2d012984804208003292416f8802a0800359144a748062080037702b100802e6d977c00f8076c3400f608002e30c476880041000047099e40803c083dccd0002e880a808069b50066a880085350880066065dc4004808025070dae248006,
  0x42b08003c08000a30303e080180800d8b0058f08036080188509c23c8010083969700041480620b4520001602bcd400140be91c00820845db10003a880386be4c800940800eed006510808c08048010292a8815008001cd07c2e880300244880030080017b20460880040800f59568a70804e1b237c00260ce5180028080011901c908804e0a12440032080276d002a988126080b99900082481ae080be93002f708012080a897003c3c80f80801777083c3c820e787aa00030279a8000564dbf6402140804e670004748096080022d28cf80800e42b50c00187809340004080003b09c54c8060080295d00143480ae08006d90ee0b080421dc55c001a9510680060126da8005a097a2c000a08021c10040b0800e080b6b10015d481b4123edc011608017ff01e1a0808201b2340024080159105b1ac80780c4d64001e609fa8009e5d143c0250,
  0x11fc88003e084d44d0000a4801e0d2fd00042343afc000a0376c8011408015cd08cfd08236085458f00026c80ca08022b70053d0801a662954009007c17400ca459d08006e2e8094000a7f91b80032080487900036480ba0803d7b001360819e0d7abc02c4080963b00ae5c80061e9590002204d3f4001e6664b0006681a644000608112eb001c98801208ab94000e08008ad007678801c28000035b6a80c16808006650051908288081e121000ea0810808160870007b08002080446f0016b4800408253610007748014080013d0f659c801e02fc20006404834800361ab3440038081b21100010c802a080b813000208812004e8f8007808001f70086a880066a6dec00280801093002934804a95cf08007008000250bdb2880e4057ae003360714e4004a0800f47018520804208008f5002a1c809ab5f6980026080bac10001b48102,
  0x58790c0378080088300d2d48012b625100016030c84007808e14c00560801ee3000ce880464f50b400141337a4000a59b2000038080af99000a308024035f48001608039250035dc802408018c10807cc800205d61000a80802eeb01df80804250ab3c00103944dc0198080052908006cd004495002a08000c5091cf88018363588001204074c005a42f5d00044352ac800be080092313b99c805a05b608002a8910e40048080009708000e505358d004a08000f1012760802e080091dc2a4bc82ac081858100009c802001b224001202768800ba0a3d8c0024db752c048c08b361700005c804c091b02100003c80020432b80028043b18001a0800e570c8224802a0d8f40003c105bf8001c0821383000150805008123d9000130800a0523ec00540cca8c00a837788c008c080842300206c80280800a61001dc4805a,
  0x3e22d8001a0b5cfc005a04939000c006dbb000120830f410006a4800a14c058000208016e50a4324801209c31000767af994001407bc7c00ae031c60001208004ff15985c805208005290103c880a808004bd003b88801e0f873c002c030904000a0801583012f60809203073c00d2cabcc800cc081842700034080220e331c000c149cf400900800067033b4c8062080011924a300811e080015b00ae6c81d022371403ca081a3f300105080420803bad00135c807208003716324d880500a8c3800fa3b046c00560801dc510fa088040ac9f08002607f01c00183a45b400b8302a9c006042675c001a0807f5b0006b880186e7d88004e0800599bc89fc800a08000e308001b7023cb9004e03000c000808006c50186bc80e808001cd023e748096a1c70001b2080fc6d000ae480460800eef0047d080445d0b780372,
  0x8d0c4f0000308024019f08003c080e44700333080660800d7916920c80546ca7ac001a08000610800101086219000c081e835001570802a66e51c00303a8574001c02e2fc00620805fd500200081860801e0b168fac80b80387b404440800047031ee4803841e3940016080001f9db1e0803e02d0440270183124000a3a1d90001e0595140020080b79100017c8046023028003c4f4250005a08023f301d13c81205dd77c001808482ef0002ac806c0801e2b016b84802c0904cc00300825c6d00012480c006ff4c000a0cbb08003208f981500003480ba100004936c770801808006df00812080b208492b5000114806e0800fb501e220803c080018502a21882bc0800199037710811408001f3015dc880020800233104794803408141f5000354801e080018d0eac608030080de410003c080680803d03011c30826808004cf06a0e080c608012fd07a49c80020eb0f0000c0217b80070,
  0x8016af0bc4a0800a0ddb740054080032901d64c807a092076d00001080280800c11221a608006082743100012c80180800e271dacb4804239ed60005c234cf804da0807f7900043c80060898ed500002880406789a800e002291800d86e2ad8006a08050fb0015cc8206080aae900162880040cad100050037fd000061af35c000408d4ecd000024800c080018502706c80a80239f400c65f14c8005c074fb0001c0967080008035128005e59cebc009c19e804004811f454000828ec94023403fc74023a08013490236d880ba0802813000dc480160dcb18003c82afa0006c0800d13002478801e080037300612c803e08001c116ba70800a8337cc001e100001dc5d000801254c774003608039230005d080620807d1d00597481bc08005a7055a5c81ea0ca4a0004a081c7e3000cd480be0ad4f00068047d800028,
  0xb5bb0003c045518006a0802a4f090fcc802608ee980006081075d000a7c800a2242f8002096ab6800300a85f970000088024a3555000940b6ce8039008001e701d7a8804408059f3004d00801253285c00226c6b88002c080069d00904080840807075001e28804e17e3fc01120801a35022db88008088a68000c0804e19017230801e0805c3901a76480300808c1d0041b4804e11e858000c0801241020300801c2d68580002080089f028c6c8108bcdc6400d82b1dbc000c080281b0155d4800c039b3c003c02368402520a077910000088004080096b04dd90807e0800dff0069fc801e080076d020d48800c080035f0475e08018080375d0271b0804acd0f4c000c05dfac0216080021d0092c8805a0800265009154802208002bd00b46080d241559c011c4bc08c006a0a8db000180800035184c8080261602c4004608004c7004e488044,
  0x809145000dac801810828c00d65e2f48020c080bce1001300826208001250c1dc4804408021af046d5c80b401d4d40046081ff0d0003c0815202c714004001b384002608003df102a7080c00d9ed0002e08092f3000a5c80b40667a4003e0801bbf05d7f080348a8e0800c0897b8800780801d210a5f48802408015c12e3830801e3d43ac000e08001990421e8801816077801780d87c8003c08013692caa80806e12c6d4001e01e1e80006080e2ab0001548096080c9d900073080640804d51000f78802608009a306061480c40801db30012b484c20805897000e70800208350b70000ac8046080f72d000180809c08dba2100007880020818d57000bfc800a080003d071a90806e081d7470009bc800caeb74c00ba020878001241da7c00420803481010820803c11fcc80058080323503ade8801e08072d900054c80800800cb300a15480640801bd902ce5c81f801c8b4004a,
  0x71e28002a080470f000794804e080019908006f700b2b90004107dc000080802737002710801e08001850ad0d48012260fb0001e080057700357482e008225b90008dc80ba0811677002ee0812224e9740072080ef930028a8845c080005304ba0080842c2a480046080016119b714804e08009350485d0802a3181a40012093af800800822855000bf8801801aa58009c0800fd1001ed08028080044902fbe0801a6f617c0028080694f00213c80900a5b94001e08002b335e140800c1ae0c8007a1d6c8400ac080042d007dac821808168cb001694805201ab68003c020cd0024602355c0300468f6c00ba0803fdd0090f0803c6a162800140a48c87000010801e08006650069c48004082d21b0004bc802646f0a000462d4074002a080005903330080f216ed54004208174fb00011880180924b8001e08182b70001c4804c568d1c003e5aa3180012,
  0xb0244001e0806191000b58802a2b5a44001a08004c7003d4080280802303117330808a0805243002ebc8014b241dc019e080069d0b0288807003ca68008c0800b8d008b00807808220850002b0804c08005cf6397c88020032458001c048300000e2ee4e4001008034e1023244805008012b900f334809a0291f00024080008b080052f026779016208035410007748056085be9d0000288022080130701830c805a08003cb0093c0805a092514007e0805491000c30802a081e661000dec802402e0bc00861af6c8004c080166f008010831a0cc1875000004806a080094f002e98800603dd94004e08011151ea0e080e608226f10003ec80a608113b700064880fc0c2790026403c55800c60800371185cf4802c08035c30005748054080823100034480360800d870022f0803a197a6c001408005ab0037dc8004080a6d50006e480120800d85010d288024655d40007e080ede300072c8068061d84001e,
  0x89cfa1000024801e0802f0b0052c8807421e860001613bfb400681bcff4001c0800e7d056454813803adc4001805a7ec00ba080222b00736880260d67bc00660802717002740808212a524005608008f90cd6908030076bd000e81f7ca003c00800427317d608126052c2c004e0219780062082250500132480d04efb7c0066080015d080026b05abb90216282e3400500954dc003070be1400061a8cd0004808000710dac0080760800119014cac8050a48d2c001e0806ccb000b3880064ef29c000605c8a0003a38e3bc00141cab34002a0801247025d50802208003f1005b14808623c1e00054084fc750001e88078021578007e080078d002eac827c04213c01c0083e60b000114803c0800043597d5c803c08003a100f2f480c0080fc410002f480300e862c015e054608024c093a30000a9982d4000c,
  0x8002871973c4800c080018db2efe48012080069d63b448807e8c1e7c0068082a99b00034c80100800301014bec806e0805fe7028c0080723be93c007e08000e908002090784a10058080040753e3b08008119fe000340c3eb800420abf0c00328b8a90030c0808a41003a788142934644003c080094f01b51c804e04d52000860bbf3a5000004802e16a868001a5eab34004208057e50076c0804605ab040062808b500024080a2b3003e188010080cea7000438800c0ea57000300802969000c308012083deef000054805438426400f808004d5004f9c803457305402000801d71001e4c857c0e7d64004808000c1013394801208000650328408024451d6800360294d4000a08003550a0248800c080034710bc608018084d27f0000308024080b5730003488014b7a34000be04464c000c080524500158480327b2a88003c391b50001c081faab000078802a,
  0x801279004038803c039d50003e082feeb00005c8012092ef0006c08002e30aaa688054083715d0001f0802e080060d074f6480c00807ed300e4fc80780809fe500bff481fe0810a83000e888170bc8e6800dc0801c191a5e908060405b700026264c7c001c0bc91c004a47e858004e0c8005b0000048066080517900053081980c046000c00689e000720809e8f00d48c81260801d2308d0508066b33a4c0028094fb2d000024802461f65c0032080014b08a0e880ac26a210002a080151f0a1fac80bc08003734c3ce480945b6a94000201bc08004632ad44004e0800a6f011fd081ce076d94036e1980e800dc080007f02c100800809ecb0002e080013703f03c801e0835177000048806808006d3019fa880ae0801db300d31c80100800ef91b4614801a0875e2d00008880820802983064194801a080023308006830078a1016233094c00360802b9700103080280804a0f000ae0810e,
  0x8002776af98880360803e810004cc80840821bff0000ac8042080345703e7b0801c0af428001445e330000601bdcc004e0809c1100713880a208007d300e32c8184080139d005d6c819a3a02b8024408742000a282b72c013a073d6800060c0064001e08030d10023e08088080e639006090804802e08000740ed5d80010031338001a080aa950005b4803c029e64001608001610ff7208006092edef00000c803e0aacf8000c24d000001c01fe78005a9f34a400540803dc10027fc80fe1cb7d007480800049033c6080420815bb100026480200281cc00fa08010f13c86888002082f0470000a4806a080160f0f9750804808002dd059c40808a430014000c3f2c94000819fe640024081669900086c80b86778a400021464280064080043f376e008008814870000c080c0310004d880120812bd500029c800a08000ef29a5a0800c,
  0x8010a300492c800e69c358000c08023b1001900808e0801e71004a7c8204961974012e081618f000280823e0800ce300d3ec806e08000f1024c288018034528001e39562c00f63884b002c208000df08002a50219e5000c08006530099e4801e08015b500394880440800d2d0ab4f080521f22f400a803078c002a0800b2901a3b8801a02239c007e0a97a3700000880761021d4002a0803afd01cc98800e02341c002a0802b31083e78806408060f5000780802a0800d3d00fb64802408001d3050ea4801e095d480014107c8000a0082a1e50000c0808608047cb000484806a08495cb0002a0800cb5b738001415bc60002a0800c7301eb5c803a9f97c8000c0802b2700864080c6080c8dd00209482a00cf14400260801d89007aa8800c08006a39fd6108006080091d049394809a137c10018659288400320800ddb0031a0801c088d139000078805c0a0f92300001080160800685015594800e,
  0x3ccae0008cc9fd7800a0080a63d0001c88008b2c41800060ba679b000004802e080164f0105308090081724500135080b6117ac401cec4d6a801720802fe708351480f808005f352ba3480761e6c78000c080001708000efc32c11003c08008833c3a98800e08004190275e4805a0800c112529c88006088068900015480a094839c00320802dc7005618810c08001150a950080e008013ed043b4080ba4c361c00160243600086262a4400d2096530001c0800cf70316f8802a08006fd00273c808a0800175080046300d5910042080012509a32c800c0807d8f00281480840800b9b01536c835c90abf401fc0823d370001a4803c080bd1d00387c8008080363500674c81ce193958013608001cf02673c808a5fa7680002083a1d700008c8052080b3f90009f080060981540006080003b17bcf8805008a40210000688078476b58002e3af85400543e8c1400301cd85c00320821a8b0004c08106,
  0x8012290e4868800c18abb000580800209013920802008050450003e080700800517cdbd80800806d75000300800fd3081b5080040d66f8002403084000506dcd60007008003b300984080382130b00084080038f015a1880ca067a7c02f4620d0c0126cdb00000c608005adcafecc8156080152b00a458823a0804c0d001d94817a081dfa50001e0805c08307270002188024080d50d000220800c54b938004e0854fc10000ac8042084b4570000b88036080121f0013f48042080022346e50880061000047416f2c8022634ba8001a080514701a5548012084b22f00007080340800cbb0246a88014080033b47e000802a080a463003254806a055b78028403289000d208006f1010c248106080963100312080ce01b31400520801a6b006120801e0acd5e100000c8020205dbc00360801697099308805a080026b016ab48006042bc801bc08183cd0005c081cc080b659005cb88006ba9e1c001e,
  0x8f1e0002a0800cb90090ec80180de8fc001001cd7c00ae8648a001fe080ae4f009ef482e2080197906be208426a4c904000808000e3080069d01ab4d000c080d5df00589c805411e78c00481d7b44008e0800959015c78800208003f575d184803c0800329017f2c80360a1d4990000108042080036d0c627480360800dc9001d80801008000e900f420801a0f2ef4002a2384180010080035f0cfe88801e0806b050008c4800e08011f515c0e0801008009fd2aeac080020af85c00220800047ca3188801a8c39440012536de0005e94f344005a0bf1f0010413a258009c91ce10000c1a6fa80232080198100cf84807e08ea221000018803201cf0406b40804d6b0066ec80120802335000e988016c16d4c005a0800cb90267188008081c763001328806011fbd8004008010f302d588802a08020ed0078e48006080015d28da48801e064d34003c028d34006e,
  0x1a3c00010080221b0337208002275dd4001208005fb024a1880120800175050cb48028891cfc00e023f9e4001251e32000be7e014400020900021000020801c080138b2a73f8800e080467f000cec80220800be9048228809608752e300005480180dd94c001e08ad1fd000030803c058038004e0805a2f00344480900585e4066808025810095d48058084a140032080045500447880060805e1300065c804203710800100809e330085988030080032b004818803215e14c005e0831edf0000a8801e024d4401882299c4002e08001cd00d980800c080157d129a38801409354b5000040806408067df00673880ec16c820006608006117ca25480040e8eb4002c387c7c00040800bb70a82348032c16648000c05707000120abdb400247871cc002e08096e50018a880140814c8d000100802208041cb05664c805c080246b000bcc80040800067080009502cf95000e,
  0x800f07051d74803c05d8f400e426ccf4000e080020b41c938804e01fc0c002808280990000b480f208008a510118880a80800a810845088300040d18001002878800cc08001a300e0d08018080007f1c56008008080002b08001e7661ed1002a22b5bc006002005400040800ac1002cac8074080031334405c806a080097700dfc881640800d4f0034d0825203e08c00a008649b100009c808a08ba69d0000488002080676f001e2c807c02a7a400660800ad91392f080f8080976f009fe08090069080001c3e5a58002001ac78001015da280054080051500eac080380800fb502be5080fc35e6e8003a01f65c0048080050b004a4c80ea276600000608025bd00b1e4808a08045f70008a08002081bc43000f8c800c0802d65000d1c80102c2b0c000e5caae800b46b46a001ec0800c2545ec4885144e76200096324b7c00c6080001f080044320c8c9007a08004fd061da4805a,
  0x80052901d280c03c63b83800506d2088006408064490046e0801a0800611a08a3c800611f4e0006408006790035e880e606735401620507b80078080158300d508804e080672700198483a22bc31802260a56fc0026080003d080028d0704e1004008000e508bc2080960801529005b8c804a08181670009e0802834fd7000724a9ff4001e08028ed006f308074082183f000128804696eafc002c0e13dc005208003b9011880801808093c7000f30832c08065e3001658800408001b70ac23080140b3c1db00000880b40800fef4e95208082080738501aafc80728341c801aa08033a10590dc817a020c70001a08052ff0273d4803c03b9a4008808008dd05e74c800e06644800181ead1800060b034400360746f0004e080017b00c4cc8018080010701619c805e08002e700a6f88066080ae23003624801471512400365dcd7800f003ca88027408026d5020700804e,
  0x1cea800d4188f9000ac081ce9d0016988044080c0470074f080a808018f5001ae080402836e0004a06fa9c016c080061108fbbc83f8cd202c01e4617afc004818c7140014080102b0035748030151a3c00160803af30509b8801a55bf7c00480311bc00d0080561700ae9c80120b1450000c93bc28001254b73c001e05eb18002401ee70007206f21c01080f6e04001426d3a4000c661544006a08417dd00007880083a49c80010054018003815bd280090081bf130000b880c40aa82005be130d1c00a2080085d0266a081f40800175399cc880ba0275a4009a08007130ec61080020800f5300abdc800408014b1017a9c800601d3b8001e080025100746480140801d8912658c80123d8590001215f694004e2442500048080f8ab0004608022083c7db00018c809e9d47e00010,
  0x71f94000c0800cb57be04c801a080c8cf0009b0800408004250053888132080001f283d7c838c02f1c4017408c91bd00001480543fe1f40004688d04001e042c18000c08002ef101d0080121708bc00560804b43002c5080400804c930061b080321676e400780802d3b008bcc80600bfa793000004801805d95c0106080fa130001e080a408009f53e80d8816c0800167500c40801e1fd64c000c0835d050000b4805c304b1c00760801c550c21788002042bd4002e08000670228788050080002f3f3ad880825bee9400540807ef1004a04804e08003730a320082a0080008908003590735c1033008025cf0013e0803c080089f03a0f8803e0f71d4000c08054190012bc80120800c7701cd90803a0816df3000c54800c080003d112164809e080366d0667788024080247900836080780223700036089444d0000348040080232f01f23c8066075228001808e32c3000048801498f7200018080067facde70801c,
  0x804f0903a22c81b00918940298080279d003fe4800208071c3001838800a0800f9503465c802608000df2cc30880480a33180064080007f08002a5032731000c08007cd0682c8808c080075101876080be08017bf03f33c80baab5790022808001bb080023b02bf210026091687300002c8084032f8c002a082162f000568800a08009050150fc8152080002ba15b8081ccb5f7e8008c080b98d00a87080587c062000f001cbc0001443293800700c5238010e08007ed01b1d4802c0802527001b4c805a080103f003050801e2860340012412f100034552b58004401e940008e416ba4005405dd44008608344930002f0805a13f414008a1ea8e800180815119000bd880400800821034758802037fa7800a807c29800ae18f79401e0394f3c00460c534000aa0809dc30052fc806a0822b6d0000d88018080006d0be7b880440801d69001720800a08218170001a48048,
  0x81148900272c818c08066d10013dc8028080025908003b302bbfd0096080015d00b32880ba10fc5c00c208002a5049220816831ceb00054074908004002f8f8001a0804d29003c7480100805fa100bd3c80127b3390005a0803eb9007d1c8026080554f006ef0808e1eab0c054c0808fb3001074802410641c00a8081d30b00008480140801e9501b7ac802a1602f8000405f22000e00862a0000a080040f01392c80080801b2f00346c8004080440b035eec803205a7900024081e00b0000c8812a080244d00404481a4083b3cf0000cc806e472910002a083bc8900008c80360757700046080580d01df3480440800bdd14231c800a08003a9007548801a3b7674002401efbc00a8,
]

theorem S0 : RSFrame.seg 52065315000000 52065315997466 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510404100151550514511154511410515510014455555515445510510545510555514455504515451054551444410555550150455551055414411511515555451515555015415510451555515455504551555554455414551555510454154545555515455150555555555054550555515514515555415555515454145551455515555554554415555545555555555555555554555555555455555555555555555555555555554555555555515455555555551555515555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555554555455555555555555555555555555555555555555555555555555555555551555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065314991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52065315000000 52065316000000 52065315997466 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510404100151550514511154511410515510014455555515445510510545510555514455504515451054551444410555550150455551055414411511515555451515555015415510451555515455504551555554455414551555510454154545555515455150555555555054550555515514515555415555515454145551455515555554554415555545555555555555555554555555555455555555555555555555555555554555555555515455555555551555515555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555554555455555555555555555555555555555555555555555555555555555555551555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065315 * 1000000 ≤ n → n < 52065316 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065315000000 52065314991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065315 <= b) (hhi : b < 52065316) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065315 52065316 RSData.cov b hb hlo hhi
