-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065040
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:56.938122+00:00
-- url     : https://prove2.me/submissions/5715e29c-6d81-494d-a715-ab0dfd76e0c4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065040. Every even n in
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
  0x48ab8c001c761a24001e0801625120390802c1e17f8002829c8c80024080004708d54080680801949001970805e08004b101b024800208002510257b080120800ffb4eab44801830d384001e080671f0035e0804c0804aef01aef880540807db7000360801208017b30198848002d48558001c2dd20000a80801c8d00597081222f818c06d0097410d000024813408010930261ec8016080011b0800265024a09001a1802bc0078081b181000574801608002e7028668808a0807cdb0023ac802a080002514f2808032080119b001004805a0197a8005408006f107f64080040805aa902bd58803208065a100c2e4802e08253790000a8800635721c0012093ac8000208001b708bde4804861160c003a080756b0003c0800c0800e6b05de28805a081d1bb0001448066080151f00193880089a9df8001604e84c00380810bf50000dc8030080025701bd1c8024112694001e08201b30013e880180800137080042702f7f91638,
  0x1f47c0044123a54000c4ff64c00960800aab02afc8807008019cf00e38880386442b8001e1c79740004da6c4c0054030a2c010e08001b108002dd06480106da17263c005a08036530066b880100800b154d7978805ccfae4000460801e95001a0480ae08064f10063a880140bb8b000060800e350018c480340804ce1013104806224e668010c0214e00002080002b4ec53c80120803833000718805e02af0c0044271eec003614658800220801c81100cbc807e47b99800080801a35184af8803a095cf4001e080844f001158801e145d34006e0896f6b00005080180853045000040806402c418017608303df000584871e080076111c790802a080017f05f5bc80080801b3100c47c802803260400c008007450ce49c80ba080e7c5000468802410b5a0000e036d3400163eeab8005a080161b0f4efc80021e84e000061564dc0018,
  0x8001510352c880027decc4002a04cc900018078c2000160416f400021a2af0002e066294005008002e3080051101334d011a1e6b80013852ea70019605a1ec00181f6b5400127255b0000c045e280008080143b234ad880ee08143d7000ef4825402bc84000603c6b8001208f799100001c800a064da000840807d3b0029b8817002a9380006061c1c004c0800d8734ce0c803008030bf004194808c081b0a1000d64801097344c00c204aa58003c096b8000ac01d088030c2e10d00002074d14008e0812713000f3080560806d0d00922c80180cd5e55000004808808521e900003c8036080094995fa1880f003eb3802763e2d340014080810d000afc804e0804f63001e88804808005270047f880063e9fcc0070080056514b83c8014021464002a0d901000060800209027ca48064040e0c000c,
  0x811b18003e563b6c012a08001750a3098804a13c51400a808038e300496c804608758801ce098125f00002482d00800e270018e4802408018b300756c801408a3b71000064801c08225310000e4802a0803ec901680080020801fd3002174800c0800b23061b8c801e0a1211900000880400802a130008b8805070d73800a201b74c0082080001f08001b70cd141023c08015910e2768827408000b508002a50299a1002a08b024900009c806208042e300561880460801931023a3c803e03a640000c71ff38001e08083510004fc801208003352dba3880c408335390000c08006081579900018c806801d5b4001e0611f801dad77bbc02080801c33001cbc803c031fbc00020ae2dd5000008803a081690f00024c80020807aa5000a90801e080a24d0001c480280801da704e8948056023ed8008e08032d100114c800c08006cd0023ac814a01fad000e00801f9701715082d617aadc0046180001113e73880e44fca7000e4,
  0x26c8c005e080378d03c4f8801a081c5790002bc800a0800833086d3080d20fbb4400127b187800020650a4000426aef400780801b2f00135c805a080202d017ce880300801949004668800c2420a00090085e00000e080012510d57c808e0953b8001e04aa6c001a3b5858007808ff84500002880722335040006019f28005e14921400421dca180026080034758124c80d208222d7000068819e89d754011808002f901bb4c8080b0f64400ee08086630003008516048a4400aa0801c27003e80800a340b8400300800df31cf83c800e080397d005b30801c6a8a38002602b34c009c033dac00226ce5b0001e0b604c000c69b52c004e08042cb018000800208002e301e4c480180806b0f00043c80280800047080006b8474c5001810841400560800ec3025160805a0802fd100482c808a07baa8017827d6c80138,
  0x8006f12b99088072362f640054080043f40911c80380800fd100278c803c080045d0472548004080429700414c8014b6e534000c0e618c001808009a9a58cbc80e2080006b363fd8800e145c4c00460800abd27cf3081da0843bfb0000fc80d20800b3f4ee028801208000bf064bcc801e08387fb00025880540800fb30045308014416e8800280b8818012080db2800262148dc009a08000c584f5b882b808cbef9000078800e1a887c003c08e85c004608011150f60d8802c0809ce900385080540800295027bf88010080156500652880327802cc001e0d6ef80084716ba0003610c2f4001802bc5400280614dc000c0800dcd1ee4fc80aa08018c101db7882703f0c8801a4080d03d0024a0806a08000ef059844806c03f33c0032083387b0000d0804808022e5001900802201f14c0090080075503e61c803c080fbf300018c80840803c1f002184809818415c006c,
  0x9ebbc0026023578004808036bb000908803a088ca1f0000b4807a26e3c000580800d3f089df081d408007ed013938825408010870037c0806012c280003a025b9c00140800373006634800a08002879beef080b0080565f000d9080100800ad9008bb080c803ebc0001206763400ac039bac00200809025000f44804808c470b00005c804cbbff4400360905700008080021d2f6d20801e080038f00464c824413cd0401520801a6b12b1288022d0f224001412b84c019608021af030de0800c05308800560c0cac001e08007f7131de08028083838900057080840801b4f000e8881a60816a950022fc8154080035900504c804804c08c00300d899c003e08be380004152760002008004270420e080300db50000720834d35000734835a09deb802e20802c590013f48052080004324db008090100000b189ea0800608021b500111c800e0922180028,
  0x8008dd00562c8058080567502d23481864b0990004a08003470800455013fcd00600716a400220a3578009809ba3800100801c2d04e4f8806c0800d81007b3080e008008f9004f9080820ae0e4006c085427500003c80cc08020a10144b484a00355b400060903fa9000010803008077a700de708016081095700138c80060870e25000078800e01f12c00420808a350002a88082080041b02295c80081bc1ac004208009c7a75c40804267fafc0048080047f00b794802a081378d000238822c080013704ec00804a0808a790004348022032da8000608000899c906c801a100000d567638803a15cd8c00481babfc00440cc07c00400aa29ab00000c807a0802e7f004978811e0808cf3007ddc803c3032ac00123ac4d00042080051536347480900836b830004a4819e080480b00c0f080380807f310001c0801e3e537c00240861a6b00007c8006080094d4d2c9080b408079b100a98882ce0824be100060c8054,
  0xd50e40018080f5b100252c805a26b8780098080049d1f1968803c231d1000160b0e44002a08004490c1b9080380800067080006d145dc10028080079f003570807a08039e5000d6480ac07fca4000e0821c9500125880880e6598001a99fa8400220800185273c00808005f9000466080067f052c14802a07b66001b0c1e780007805e35000c808008152cbc0081f6a63d04001408003050069048010563cf400440b9c647000004802ac95590001e080006d03172c80120fef500048026200005ac00ea4003a02377800a4033e3000520800abd212f7c80267c9460000a08002ab0605ac800c080894500042c806201c550003a0800b93112524815e080640301a180805a114be402bc080080f007a94804a2ddf4001080804e9101745080280800cf70b87a080ae01c4c400021dfc00009a080028d5c3694801a08000fb0410688006,
  0xc13ec0042080023b00c5d08012180000d165984803c03066c0042080122b003870801842cf60007e08000c701a40c800e0800df3298c7880cc07a6f0001c08000f108002a50601f9002a0800d7905582481224382200256080360701980c8018133ac4003ca0d40c0096080040f008760800808000ad085e708010045c300066100001f39a29c8078499404000e08e81690000388042080047f004f24801c2ea91c004807be1c01580cdd09500000480227d5278003e08052db000334829e080016f31722080b4289e48001408002a100d2508078063ce00036080082739158c802802130c0026082c99900012880241916f0002a0385cc001c08120b300453c805608013f3005bd8808a080098533d0ac851609ee1800360297a400d819befc00220801999005508802c081ce590008608010080001d08000591e3001402a2b0c1400c008001cd012fb48012285ca80126,
  0x800be12088208030080020b366ec0801059dba0000e0800de7188804807884b46400460b49480042080037706d284809e26f168022e24f16c001823adcc002e080025f01c02081020800175080045500ee4500140800bc3003ea4800c04b4c400280881e3b00012c80aa085b709000118805a9f90ac001c0caa04000c083c4310005dc803208008f50356b0801208020b90ce76480640800e2703bd9c80063d50480074080128f049b108172080042d0e9bec8110082b57d00013c812002ce34027608000b3087280800404fde8007208011a1301734808c0f94f4000608fce05000010805e080176300b034802a080006dce5c20805a0847b0700003c8026300fa00034083525700007880122413a401081b9ad40014248d64002e25f740002a080009d0d814481380801b9d020dfc81a60804b0b0053b080a808047fb001fa0806c91836801600801fa50aabf88006088e2410000248024,
  0x451d0003608306c100043480348a312c00c8080033d0067e4804e68c6f000580196e000300812641001d408014080970f0047d880a2a7ad640034080909d007e2480440485bc00345a267c009e08044ad0008c080ee3cf89400ea0800aed0141f08152032f14000c0802327002ffc803c080085907fda4810c0800347149934800208002950e75c0800c2b574800720357ec00520800f4d00492080020802af1002efc810632817001fe01a91c00780ca254000e0fa748000c0800dfd0d8c70801224b0fc007208013451107c8810c05dcf001160e1d24000a080127900309080c0080014b03bf10807214649c007238050800ea280914009e0800287041b18800a080016fbf68148012203d00004a099b3c0006080049d003a60809c08878f30001488024022a60004608007574ddb7c80620814d730033d080c402c1480434,
  0x2efc8000681075f000040803c7100703880301000053080007f0470b900441cf94000064985ec0010080c3c7005b2c8020080183b00457c80580526d4006208028490178a0802401e17802f804add8019408215d1000080803408005f3062ef88224080051512b710802a080e1830002bc80f02075740036151810003ad4f52c004e0804de10005a0803c080041b0d16288072ba3d2c00260800bb710566880240801a5103f0508018087a65f000100801608b32c0042080015101b990803623487c001a81a97000120bf6f77000004802a027178003c080032b025940801e080163d00a83480300779a4006404cee4000c0801471000b04800c44f88c04b60bdcc002a8080387102a470800c0800a8154c388804615965400260802ac5000980800c08000b34a5da88034d29300000215ccbc0064081340500158480360a56d8011a36bc1c0062,
  0x807489003ba48024080059900946c80123cff20001008003470789c0806e083ae65000044802817f34c007808169a50001bc80060802291004758839c080d66100036082ee080108507d55c810408011a503c9bc8006db28700018080195100b84080060801a89004b4c80400528fc00360800737080ce88050086b5800f00816e73000b08802805f32800509f269800940801f51085890802a09a4fb300000c8044080732b001cac8048080b0e10006dc801059ba340014080b573000374801041d42c004a0ed68800420800f6b050f5480600800fd1007bd480e8053c3400300599ac003e0700d8000c0bc9c000280801c270418b084ec0804e530059e883e60807051001dcc804c0272340002a80a700078080283f017d4080181fc6f0003a8e17cc00f60800655024cf08032080107b0ae8fc80040809c4900107480200823b8d000bec805408ca70900001c800407a91c002a,
  0x90c32400843b99f4004411966c000a080022d00d63880020807bb3002834805a0800d21001840803a08001c108003b30088a50026029a8000180801349008c3080780800493005ba0800a0800e210050ac80320801087001e9880100828e770000d8802c56af50000a080047f00ce4c802008032290037e4801806e3540066080001d08000973df3610052636e9400d443c0940018083909100004c8078088634018626d9b800780815b1d001d6880a20800b233160648078050104004608008e9003f48803004b1f80150080d96f002658828a1465b401f01c6e0c010ed6dd78004a080010108001af07328d0006080118d02f73880160802149000aa48042080025f03d698804a022c84008e0304c800906dfae80078087630f000048800e0b128c001e0786800006687bb4000608006a10388e88004080173301f560811c0803d3301e7b88076080038f62774480bc055c24003c,
  0x800ed10c2364802608042050005f080480800fef1c75c08010080346903bb20805c75c3080034080564b027180809202705c0750080233500152c81da475e580030113288000a08031ff00eacc805a0801633048420801409e626f000008801c080009d048a8080120d1a6c001a029998001c080055121fff080240801367309bb880380d3ef80058098c57d00001880241263c00006080191b004134802c8f149400660800a1f01c7f0800a0800ae75fa1a48002080062305297880580802b55001158804e0800e8f0b0a9c803e080045d08006b90041f1002a075584000a080d8670005e880060800f4d00603c80180801ac900f804801e0805c4d002a908006080e789000114804205d9c000060800c5b12da048002080289f00cef0801e3d19b40028080082909dc4480bc08002a503b6b480160f76800030831120013a0801c550014bc827a08393e9000108816808a2b8002c01b8900250080038f02127081aa,
  0xd69d7c00364dd9a8000e08001fd7ad844800a0814c9b0002e8800208136070040248078044d04000c01c81c0060081ab0100073480a20814e7b002be8801810e5180024080022d26b100800a08001850f2cc4802c08720fd0000d48010080006741a1a4802a0aa220003c1495c8001e0800d3f02c0dc805c7185440030ac90fc004ecb49b800040800a61039450800608011a52324f4802a5e1970006608006492e5564805a080002b0a3d70801a5729d4019e0e0e60035801aa9004400485b0003c082575d0001888034080006b08003a905a871003008001c100c0908060b2d550002c0224f800660a0fb4007c089d321000024801a08436010000a0801208002ef13e884801808005bf008e348052080164f002e988018190248005a021ccc006607fa58001801dd78002c14c89000a2569a1400a04ee814002c0842d4001c,
  0x3ac0d8002807d1a800060801b0500dbe4801e08000bf63b010801e080010d0550bc806008225890002ac801208000710800445057ed1000c25a7a8005601f66c00662e2140007008002ef00b3a080140bf998003608051d30002cc807202a9c80250a9fff8002c3a20d0001e0800833001c6c805e1e51a8002408004cd0032108014026d28002e1b3d8c0038080005304022c800a0801bd1000ac8802c080748d000dd084d8071e2000120658d40020a08e14016208c6080004021630001208077a70003fc802a0230b800260800a570c718c805e0843b7d0001b080f60802069008fac803211eae000360800b6fa02d7c80060801039000ed88046080413b059a9c806c55935c001e083ca030000a88068169ac800160800da31717d480440919b4004e1eca58007008006fd004488805c08008ef0a5bb0836a11e9d4055a26fa080052,
  0x8016cf051b80801608008db01707c80300800ffb379e84800c080015b255c54802408157c3000414800c08020ed02b14c802c082de4500009480f408003b9047d84801a741fc8001c131070000c08003474b0a6880560803ec50054748070080bdd10023f480020be888000a039a5c005a442c200026095dac007e038af801ce080d27f001964804e2165200126080d7a700229483ea08002cf0052c08088080009d0d40d080a401b2780102380bdc006a019e90002a0202ec003e22e740001008004a30e7de0801e1c1304000c0800fb5029f7c801e08000b304f0b0808c08024dd112948809a08002a500555c802408001b742f6e4806ed346e0004008047a5032a608090065a0001dc09bb8800dc080178d07f0b0822a08004fd027c74813608778db00003080d4ce80d8030a04cd640006b63ef800140801a4d0194e0803c08038e30075e8801e1c4e240012,
  0x45e33c00fa0800853002e208092b923840022080857b00067880242b2930003e080358f042acc806408008e107911c808c1552ac002a2715400094086619f000078805c033760000a0812f0500153c80143d8dac003a08680050000f080a2b0a2c4001a607748073c08004270396c0800e122ee40010080063d00272480a20802b6d00eac0809e05440c001808c91cf00009480e208000e5084b70800851410000183372b000a6080041b0d8bf4807e08009d90d7b38800e0801999048b6c8018856bec00c60ad1b0003008c110004c08009e3010278804e883b84005a080e8190002b880800801885019988801c9d4bb0000c080206501786880fc0a9c20004208027d1009edc80324a1c68019232f62c013e0824f6500060883060814a1d0010c4840608002a5005b80802a097a9400382e1404000a49d0b8001208003d70118748002,
  0x65f944003c07301c003c081a9a10001dc802208022f7007128800601edbc001e08003712adb30801208025ab000e64800c379aac004e16354800480381d800382c5628002808003550271c881262290a400080801eef0a2f7c803408ea557000054816802c15403f6851bf80038080bd9b005428801c1df040008c2cce88003c080221b0cfd9080ee081156f000a8c828808530d700006c80025201c0000c08082490047d88006080015b0299ec80540b008c002a080161300d7e0801208068590002d480600802e3f009d5480065e69f0007e0b822c00640b26ec003c01c0d400480800a8b00672c800208019db01a5a080b40800b290022b8802808ab85700004880440c08e0005a080116904cb5c80dc04740c032627a70800ba08f473f00001c8004080016f080035502594502cc5800cc000a083cef50000c0802608004a90c92b4804c13c92c00a4,
  0x47ea0002205f8ec006296ae68006a08000a713050c802a59bf5000180801a3f095040800808fb5ab000010801c08000611cbd08802626e91c00540803eb9013924800c0344fc003c08000e9080025f010f4d00ba080094308ed00841a0807d090017fc81f2083e443000508805a02c98c022808002090c484c80120837867000040801608d47f700003c8008088059f00005c80cc03df4c007803cafc0028082461d000774800608006a10059a080388a1ed000044b9d68003c01d250000c0808eb1012138800c0800fe9127f8080060f79bc0018020afc00120800f470010e080360800f67002a9c8008080179b05584c808e08007d300e508806004dd7801a60865fc065a08006df0070788090070718001c521f7000b6080003b04832c801645ad88005401b51000021306dc002815a7ac001842ab0c001e08008050082b08006081937900030c802c,
  0x80767300234880100c4e7800480800ae7009eb8803c02d60000aa080469d0474a480520801af3003168800e0b9cd0900000480220802f05001f08809e0801b7300be64801ca7d9fc002a080134f013560805008b9c001601def8001e8476f3004a40800bfb09a888802208075a7000d148092080032900580081f801c6f0001625c98c00065924280048111f18003e08048b90003748060080664d01511c801c083548900033c802a08000c176278080146625d800041d37f000304d3c10004e0801d2100af8c8002091bfa900001080661e7d2c007801a764003a10962000a24b85bc00cc4725b4005401fb24008a0217c8040a11695c0006080042d00d048800a083d33f00030c800c1a5fd4018c082464d00006c827608040bd00c5b88032067abc0006164cf800246fba80005808002d7017f10804a0812649000b24804e,
  0xa250a3000008800a1b31d400201d4944026e08036ad00157880bc0824f3d001040804e3522ac004c4f968c00ec08001df01ce1c808a1bede000820800a31007b2480860949e9f000010810c080035fcf0828824208105d9000374816c05da7400321abda8003c123440000c030a780004080904f0008a08096048e4c002a1e2b200012143ba4004810e21c00261991e00004030198003001f068006208002590108048082080048101029080420234fc000e01ed3003c6758bac007659df4804ee02ec6c004208001b100d0e880585f59f800420802f410622bc800608019ed00f8e8801408066cd002210806605d7fc0028080153d125a6c8012096ff000260809bf900430c800a0867d3f00003080f24cd7a400129196b8000c08000d3244ff08004087cd41000048801823f2680002da479c0036,
  0x180001d080ac080141c9eb800724ece6c001008008e921e88c803c6eeb3c00860811713001bb08058080038f00f66080d20808740008c4b1fc00d224f338000a24d34400c8080149f308dc4801601cb18002a0800955008184806e8758d801540832dfb0001208062080009508001df03074d001208a72802f80800577841bd880625b12b400220800025080009d09dc81006009bc40003808002c506a3f080e2080e357000654803e0802f5100ee9080c4090d8cf00001882ac0800251025c508014080737f00920880460842ea100015c803c0f717c0006080092b69f6488038080099b4f2d18804e486fec002a47a11800182e2718001626495400680802ba5008a6480883f6c5400e00a69ac01de0802eb1001ce082960bb81c006a4a2c200002baf584001c080006102673c801e8ea8c8002608222cd0007cc80280802b6f014a9c8014460cb4001e,
  0x8002cf067b3c80ae29bed800840805957009ab080620801ff30007f480420804d2f001bb88022080107b01ea5c80320801127000da0805a0853fd500005c806a0b0d78000608006cd00b34c804e08016cf27009080060801d350115d480780bb1dc0006080023b5024b8800ea151d4001e080008b243590802e20da8c01fe080058fcbde28873213470c000803b524002a08001fd00c190804e03990400162793a80030080018578bfb880206d00e80034021d2000148218a8006008005bf002968800c0800b51001420800a07941c003208010f300579880240804d81001a208048080003d055ff0808e063b4c0020a42afc001c044d6c001208072d9016b48804a081eaf300032c801202f1a0008808013eb00a6b0801ab4dacc00120800dbd03e608802e080fff1004764837a0800985025e2882581460d8012c08002ab011320802808007d36971d0804202424c0006,
  0xbbef48000808000e50665a8807c08000611c8c90800829fb60003c08002651b3bc880ba08000c1016ab482227bf2b000dc0800185080032b00cd6900ce0801ee309338c80dc04d2ec00845f4dd4000208655b1000038809a08001e7033d2c80f0080128f07b8648048080137b00c24c806808000b5080043f01481d00400471cc001a0811bd50015d0804e0e6f4401200804d510014b48052039cf001ac08261d70003988130080258d07cff8804a0ea32c01bc068a14005a1969e800160800655003fb4801408010870f93f480103fa854006c01ee940002684278007c380000373e41080fe08170e900034c811a08001cd01e140803608002a10800649008bcd0004080571f00609c803208041590015f8805e08000e9080017b148435000c561cb400ea080011b080058101b3c102842a980800de080622100318480580a3bed300000c801e0800f4d0b3cd0800808003e53ae58081080816493000130807602f22c00420829b810003008006,
  0x800fb50012bc804c48876c007808000e308004a301d9ad008c0f475400fa080c37f000258801208127f700231c8090082b4750000848042080001d0800301271531000653a7d4001a080009d310970800aa0edbc004a198e3800f608053f500058c81d4126ae400101c542c00260802ee700ae08804604fb0c00ce0ee580005217f82c00120800359016068803e08003370349cc808a08095b1000a18814a0800509189d84843e08050ed002d3880b4080156b01de9080100800cc7001770803e0812d25000ac48064407274000608005270165c0800e080229f02134c801603c6a800180800e2701c4b8814a107634002a08004250794a0802a0800e3b0098c4808c0807aa1000cc48088dbbebc000c0775ec002a080010d0189a880080861a75000028802208077c5004a648044080116f11618c822808016af0017cc814e08007c3007a10800208035990507bc805841d72c00ae08011690011a080aa0800047065ee4800a,
  0x8014990a8e34800e5b80e0003a0ecb440012054e58007a407c0c0016089df4f0000a8807a2ab6140012080017f00d7b0800a0801b8301f7f4800608002b300aa70801e08105430001ec8024082bb4044a098928013402d9100054774a58005e034a4c000c0800a313422f4800208004251747308088034ce0000e08143630013b4804c0801307000f9c80740800e350b1c1c8018237f14001e28fa080028129e88007e46dd6c012257323800607be8280004179ac000546669d800aa0801169002e4c805208000ef05622080aa08006f17b61b480340801d75013cbc8014082ca8f000b5c801e0809c23000b008042019db4005e0800833792cc081ac0d1498024438b62000020adfec0096816b5001ba09eeec00bc4694bc0034080149f06483c8012080346d0057d88074042250008813a1c000aa,
  0x29664005a2aead800720512f400b6214558004e0809805000674801059699400188b56e4002a01c90800360800b1101c1048012080fa130001f8800c067350006008005bf006810800e080a295000c14804208000a701a270800406ea480026080174103a27c806c08588dd00017c839007b55402c20805e1b0004e081ce080071f0a5a8c80722dcf6000122078dc00a8080ecdd000654807a078ef8001c08000d353fe8080d20828d63000384804a08010a5004d988004026940007808003470385b0802c080385f07533880127f2e84002801a70c000e080085909b6c88024379a60001cd177f8005608003a1080051100c2cd005e03be80000208f6b930000148082084ff45000078848c079b60001408022ed03b258807805fdc8016e0418ac00120808957000808801eac8764002a08041bd0011f8836608004bd008da48052023e080006,
  0x8006bb0144548036632868007408025130008808450390fa001500800ad900f04080521737fc001408067bd0004c4809008990c000a0d71c000542c542800180968b80050025348001023f92800140802717007e808028089eb0000226a41c005a08097c30012e8804008000bf4dda68800608009357bb6dc80aa01eb18001e348ab400de080149900c6a0800c08010850039288046034d04012082038c007e3e964003420258cc0470080370300496c801e24b5a0004808001d30106d0802a072a6c004c04af34000e962d6800283b79d800020801a1101082c80065466b800280800233009d08800e2efc7c001008002951719fc806808000a30800199080705004c02619c004a081dd37000160800608005d54c61d4800c080048b00ec1480300e95fc0012080040900b258804c04ef6000a823bfb0002a,
  0x80016f0800373013601008a0ff82c006a103a2800cc0801981062b8080b610f9dc010808003cb08ae84850a01bd300114080018d019ca8800a081b17900012c80200822b4d000d9c802a08128050001608010652200007a080d74d00032c803a3a09f8002a0803d6f02ae34801e01f09800060804e53028fa480aa080397d02e4d880280838bbd00010881501758480012089424006c08014e7045204805a080412100043880800801a6b050378805e049d940026080005317200080dc0822e73000078804e900da4002c08312c00465f6868029a08163f7001efc80a408008ad027c34812c02809400de173588002211c0ac001e23c268007e17dd2c001a42e4380054070ea000be54825c027c08005771b239480121df7a800140e7f20008408055b1019078802834ef180080080e7e9005df8806041505800940800f0b03a3208006,
  0x800ceb002be0802608002f500808480040817a350000cc80600ae63c0002083fbed0003f880b46ccd6000160f735c0026218bd8000c094ff4d000010801008000ef119a90802008050e300139080340fd578006e080735b003424809a0800815008118804806fb580032150b44006c06c9ac0004057cb400ba297450002c080c6a1002408807666b0ac002c1f9e14003014fad40012080021d01c750800a0802ddf07da3c8120047ebc018c0423e4037a10a2f002860bd63c00e4431d24001808b87530000548014080007f080008331ec750016114918009208011fb026f5c800c037a0c008e080002909f900804204061400260a4fb2900001080900818199000b30802a0a8ed4001e091a80005a0b24b4004c231f5400260826e750000f8800411b62000d208002830065dc80380816a1b0023cc803608000ad04bda08030,
  0x8fd93300002c801608001fd027d5080620801087020a2c81180c4ddc03aa08024d7002918814208015d700543c8104127e8c00100805ced024c54801a0bf19800c61e761c005240b4980014044210005408116db0000e8800a6eff4c0002371950008e08490150000e4803e075a7800c408011d71466d08012080111500285c801820fc9400e43000003ca5abc8044258de400be028fb001860b1e6402ae7ae8980064085119300006080f8c66c5000a22c899c016c08000297ae1c480c0c9bb5c0066086914b000048805a0803c89003b7c8008145064002a081045d0032b080060211e40052080002b0796808072080181d002b2c801a1dbd9800300800c9d4ad12881421b69e400200e83fc003c080055700ca3c80480800b3f007c84805e080013d01d58080aa0800fd90a2c1c807e081d6470005b083c408a8ab5000018818808115eb001838819c,
  0x8031ff001580802aa29e2c0012d5896800122a344c00c608021f5058dd8801604e3cc0084080dd3500060c802002ff24002e040308006e023f8c004e03b57002680800b9b00dec08086641f0c0018080045d00415c804859dbb400042916e400180df8fc003c0801ba707e3e480420800b2d0132c08054251628003002bcc800620800c770022948466b8e888026c06ec50002214a63c001a080038f080041b005229001c08003977525208002080c02f0057c48018083f2630001b480365f63800030086f5e70000a0807cba57180014080411103c70080100802861054ba08048080091d0052b080300f177000300802197002730816e080076106ac8c80120804f19000330801e08106c0030411b94003e045a58000604295c00660800137034c60801e084b28300006480ac04722c0014080269f003acc809c08016250070c48018,
  0x802a010c5fdc808a08232c90000788066080709100048c800c08005d1c147548018daa9cc0002080015b2800a08012080060d00380c80041b4494003e0b660310000088012081df4d00085480301330e4008201a8b000727c1c4c030c03075c01980800b152a8fac801a82c51000060d6d2400300808003002e1c80120a1680003a08002a101608c80020d9378000c01fcf0000c1cc49800ea1bf9d403720800ed16658a080a008051a70018608078080024108008690084310072927b1c003605322000140800c110021c880420800e9b00151c80d203433000041d3bc80078080018508001b7057ee9006607c4ac003c080010d10e12c80080801df501719482fe08006b9050808809c0802ae300d4d080980e9aa000123662e4001c08006a3045aa4801878abe40026192e1800fc01c91004ae750e04000c311db4002a6c20880044,
  0x8010af1532508058081cd4d0001e081940606b80028080006703ab18806e080030500a8a48040afed2c0024082d72500005480306b163c012208058ab012e6080ac0804ea1015d9880ec08005c900bdb0801608061cd011c948002630680003a08004eb007d1c803808ed4a300002c80100806ca1001ac48062626648006a080f8c900428480480800d4f21519c803608006a30bc74881942ae9c0019e6cf9dc040808031d50381a48004043944001e08020ab0045f08018080001d40200080aa04d0d4000c251fe400645937fc0068080004f0bd80c8078084980100011c80c0080028100b1bc805a04b6b8000a0804f750016448018451824003804c39c0076091cb8b0000188078024b8800480800101080023b0109c9008a2456f4005a08012b30012f08038b8ce8000101422600096026b7400480d43f40056080319f0011c880dc0804a8100a440830208020ef03821c80b8,
  0x81518002802fda8002a080374906a5b480aa04a620003a02b19400780800ec3053d0c80563a87900064080d03d0052c8803806f75800280e8b7800320881d40078080eb610004cc8114080114702cbdc80181e92440064080757700b364804e080032901b5e880b6086671900005c82b20cd9b8001207820c019c08e1dc02840476ec004636cac8002a080a1c50014dc804e1619880066088fa9100003c801408055390008d4800a08001cd080038b032a01003e4c807c0012080026b098120801c080017f009708802a1292c4003c044a0c0264080055d9956ac8182080524300aab081a810584000140809e33008ba880160811cc50002f4801211bf0800420803e41000f6c80180800355245a24806208002391353d080300801f9d00cf1080720807f31000574806c0806c31004e3480721093d000cc085e4d70000b880ca5c9bbc01402483bc002a,
  0x8009770122ac80060a39f800b4134e8000181175d00068080102101048080b40fd38800a6080002f0fed9c80062a7ec00008080040f003cd0800c08011631165488070026aa8005c08017c905fb008094081977700073880200815eb30014d880c6081fd21000a5480280478a400fc583944006229030004a2080017b137dcc82161631100020080134500527080040802681001188817c19bf5000668947fc000a040290001208002ab00f174804216d748001220103c000801a41400a81120b4004208009ad89eb40800a085345f00015c801a6f8a88001817cf38002408001fd084800805e2618dc0126080019905aaf8808c0800e270025a08018080c8db0001d0803008028310012708018065660001c0efb3800da0a940c0058080038b02f7e4815e02624800180808ce3000458818c08091ed00218082e60803b81000e4c812e,
  0xcf957400060800bcf03143880820bbf14001e66b568003e080c9cb0003ac80820c4428006e08001a508002570755bd003c1d4764000c0800e6b180fac805808000d3080032903ad7d0014151274005a3aeee00028d1c4f0004408032a701e368802a0800515022574804805ebd400640800fe90031a4875e080042d00716080360804a2300a93c802403a8ec001001e1d40006080074f0b2980805c59cc78005a080289700212c80780801a0501915c806c06796c006408084a90005dc806e090a41100002880160305c4003c080014b05202c80061438c8003c080025101c0808038315730007e0802581001f7c8004080003d08000c1070675000e0800a99007690802a080057705d23c800a1e0618001e08005db0310ec800c06a71c00847814040032080247d00218883420b216c032404bf1c015603c31000884a31c0000cd387f80084080684b0004208096,
  0xce5cc010c924054002c086dbc1000034803c032e0400e21cdd48003c0d8b700060080521f00111080060800ae700b1e480440b795c0016081aee70002d0802a080c4eb0008c480b001ecc4000a0d726801081235580012081248b0006cc803e0804b85002d6880122e65940072080f679000b5080100803feb02e9508002080013708001bb0c19fd005a080020b03a078801c080082300c300803e030efc00248fbacc00a061440c012608038410113d08198039a8000b408000490671888522080384b0129b480440397f4002e14ae700050c64c7000181818a0000608131ed00023c807c0801a3f0009848006019bf00038080075516f2e0804214137400c675c2f00060787810004e080062b00acdc801c080096b0a5bf480120800f17000f188098248768000c0800c951d57f0803055483000180abb0000360800a972f89ac8018,
  0x803eff021f20800a080018d18fd4480b60228e0004e76260400300800d2d0389a48028d3dc34003e08013490256e8805a080052f42adec807208002a51330c080180634900004080275500b0e880440807cf7002a8080166ba03c000870952c0064080e3110012fc800c5b413c00260808893007508801c08005950ea1e080900801d3900c540803014802000f809defcd000010828c080118d06a6f88054677a3000c869d960012002c320033405875801be3c79dc000608008bf02aef0800a0800f530f11348060080594d000744803602a330000808004a3068de08010080050903cd8080560ce5b400102584740008040a2c002a188030005a0dc0dc001c08014e72119748036057528009c080001f1a58c080480800449009330801408003596977d881ea081197500452480200805a4d015f3481020bf3b0028e08019c702881480a607ad7800aa,
  0xe4da000460800305a0b2dc81640800161080025101b07d003c047534027008000fb013f7c802208004d5bc2590803c1499280014089eb4b0000d0800c08066310008188006022cf4000c080e76b00091c8010841c44000608063d90169f880ae01fe240002190258000a09b76c00d2080005904f470806c3da418007e080115f0041ac822e08003ad02c16082b820df30021e0800c25026b2481cc0801025001554800206b408002808e33800020816c4300109c8058121cec002a080096b164a0080060800f950014dc808615b8180004100001f2ffbe0802c0803cb500180880305e5e480064080082100cc60800e13a224004649c4b800500801a3f0063e8802e08003fb3bc7fc8032080015153e5f8803017ad880006023ca400360deb80006a1c782c005a0807fc90003188152080831b00479c84842feadc02540c9bfc00360800b932c8168800c,
  0x19a868001808001850800745010cf9005c080045d01ea40808a080c29f00022484563f7b80007e03c824000c08005d5005b7c800a08000ef0800509022a890012a9a9c4000608002a1029b38801298fa0c009c06b9dc001eaada500024402678003c036db0008c08025cd04b008802e0a9614006c08008db153e4c80a4227c9c0240080008b07c79c809a0800c25004a28800c5b7cd00006046d340062080052702a0208010c7d280000608036d105751c800c08001bb04233c8006081cac3000990800c067908005a100002f675c3c80180646ec001a080071f0038e0801c0800e9b0a20d880360800ac101f674801e0809cd70063c0801e080125310a37c806c0800d6906f57c804a0800751004598801e076654000a073b48005a7d44bc00120802ddf0005708114d77c1800ea054ce403aa0801733012020804008089b90008a080923c8e1c00482ff6740006,
  0x83e4cd00008480560804fb7000320801e08012b5001784802214c5e00018d0fa1000180807217006b408056081619f0010848010096aa400f80d4a2c001002ef14003e4878080052080015d08001b1017f7d0042080003d1173c081d008000df0c6c208096080cbc300018480121251b000640819fd5001c9880fe21a1bc059408069f70002a480068f5058004c16f5c0005406aff8000e74fb6400521218180036080006725e3b480180820af500042c803c03eb14002a1542f00074080139d05b798801608018c700e3f4800208513df000038803a08013810995dc807e02ca780024080061f0154208008457d50003408008ad24ded880a808105d90005e8806029d22801640802da900d5b08036332c54002e080013900fd388018080089f002ef8802a12d194002c080233306758c806a636ac80044310c1000820ba45c00c20800257012f588010,
  0x64b5400301bd554000c0800e5d002ea480080800067080013305942d00640ea78c001a08007d30854d880540800ed53940c08150c0676002d01f7080005e2b9e24003e0800d1300ea888058a52778002a0fbe8c00180298440056086970f0001188004080b3e3001020803007dd000050c3dea000d0080b3e10030c081400811e9300014080ac01b10801aa0822fb70001ec800208000ad017a70800a8cf7e400689108dc00ee082a18b0000908038071120003408000b50271c88090086265d000048806e655a44004208082250002f8805e0830dc009295f21800b8082b519000498809e1263ec028c9ee644003608034d3000f488020081000700011881440826c8f0003e0808a1fa15c002e08228b9000ed0807a0a8d0400ca3b755802ba08001c9016ea4804e0800511015a8880240800493c7bef080280800125028e00803614bd7c0024,
  0x8003df0d9160816e080065b0189dc81480800a9700330c80ba09f000000e8d2ccc0016022cc800180432480018080ab9d0020e88050080078d12d958824c08097b10033e08046080021d35262c8066080049d06aea880260801a87006fa4822008005ad00ad1c80fed583c0002ac7a3bc007c0801f4b0028bc801e90d608006c080025fb2f56080780433b0002a0b5344005a33e568002608001fd00f1e48030036e0c00a808119e900400c802a0fb2e8005403c490009a081110b0008c4802a080013906a428802a0a43b7b00000c8030080906d0026ac803e08002bd04d60880ac0262e0023608001851ad13c81b00800463015fd4803a08009230100e080b6085cc3b00013c807008001df008fdc8012302610001e0ba624003024e334001402d94c001e080038f0075d080346f12a800620803c7100d17480640805b870007bc823c08012c1039d3482be0805b49005d88802e,
  0x255d000220b6b14002c0803611002b7c802808005cf3b7f8480b0081b60b00014c800a08147410007b08012080364f01cac48012080026503c7f880e4080036d011a60832c1813e8000c08014b10107b0853e085f58b000054802c0261d4001e164060000c080b4c7004858805208000a704ba74803c08028490050948084080a15300081c803008003d7179acc800208000954a6600801e08051f7000ae4806c0fdf1c00c6080007f0800083043121000a02ea7c000c0802069027ffc807424763c00fc080356f00f8fc80be08000890696188020081a4e30003b880a0084d7fd0002b8811008233b30009b8801e0800c91002b6c80220800449003cd880f6513ce4005008035dd01cfc482160827037000400806a1d634c011c080963500020c80cc02087c0160080276b02e08c806cb67b1c006c0a20e4002aca2f480024027c30001aa0d2cc0018080085f003934800c08021c70044d48076080155f0037688104,
  0x80410b000a8c800c117f6c004208001c100d2308036a367340084080028d012dbc80420803b2d045fd8803c359940004e2d408c005a08055d90027f080028b21e40018081023d001c54802861e24c0024084b74300003c80b4080398b000fb48002080b39b00186882ee08019cf00f5fc81b00806c77000b9c81c208010c120bc1880b408012b901d270804e02d844002808001c1080026505f1fd0062d78660001c0d099800060800aa900296480380800af300fdac806401f554000c0805d5b002064801e0dbcf0003c0a3d58004e080067f0b82cc803c176c7c0140466a5400841b782c00100800cc70fee14802a0813c690007f88030647958005c0801fb50a5b90814204155c01aa16bd0803cc4ae2000026080073708237c802a0f7760003a1a823c002a080003508000710e7979000203cf440030080018d008e94801c080158f001f8c807408008f900de5c8042,
  0x1b469400d0051e7c004808005bf3b057480d4022084012a080298f00096080d4080026b8a93f880120e8fe400180569fc004008028810778ec8092087322500004080be08037f3017c0480360805a7f0002b880ce080159b017b34801c02355c00068051b8001808024cd044058803c08008db001f5080660811d5300027c802c08231cd0003ec800c20e61c00e40822b9700040c808e13209004560800859039abc815c08023090166bc80c0080006739a224800203a08800e40800355321680806608004c101e4f4802e26deb8013a7b673400a204ece000a0080332f00ff6080a4766a08002408f3c2b000010803a01e95400020806053000f8880640800449018a50802408005fb380bf880720800869004f44802408008f5002094801408544b70000dc812c053df4016c32979c0206080baaf0003f88102d8e8ac024c08004a3004c6c80240284bc00966f2968002e,
  0x2e4ad0000a080023300e82c804e08002d71953c080a40800d2d003a5882d008052c30010a8806a08023f3003f8480ae2930e8001a0808587007364803408000832fd8f4802408045e30148448006765438005002d06800e40800e570052908012080010d7701dc80280817407002ae480120800133080020b08611900740801d39008f30801c0800773010c0880c82238e8001cd4409000720806f9b00026480ec0c4dec05400800821599af480100807633000fb4806268c2300016080147502961c800c995ab40030042b1c00aa7113f80118032f2801da08001510384fc801208008dd9821d080200801b3b000c10804e191bcc001e0842a0f00050880840800bcb33e890800405a918007265a30c00120800d87001e00805008303070000a0804e0804d8d00259c8016080116f012a98806808000f10159b8800a1ccd1c007469ec54004e4dce10012c04e0c802fe0800a7b001b248128,
  0x84bc59000228803c08026050009308048265c80007e41814c001812c39c01ee08077030004a8803c158300003653d79c00303e69440102082051f000170808802b9200012080143b0056dc805c097324b00002c8102ace8c000b40800dcd019b0883cc01a3c00022056544000608007cd010e90807208011a1005db4801408037a900115c800408004b13a55c480320804e95009c08800a080042d0dff44801208004eb02ae408018031e9000e4080007108000c10eaaf9007e044d3c00f00800b7b07e12c82b408023d500206c8036082ec4b0002c8801c08000fb02eaa0809e0808231003c148028084e8ad000294806c080aea70086348068080152900257c80ca0849f03000378800e087a8fd0000a4809008003cb0087448352589038009e04c84c001c35c40c004a16007000160800c7327a3ec807408001a3080056500f5b5000a08000c5176ad8800e0867bc005e08001e7080046902505100c8080b2a90045208018,
  0x800b1141d1f880620801b6b0011e48004327e34004a08006df00d708802e6faf8c00060211b00084080002b08002870b2ed9004e08005b303c5dc80500326cc00122fda18008e0800c61045f2480680bbb4bd000004801808000ad05726c80706ccce40098080090501de5481420b3a48011604b55400a8080131900107c815408004191697348170330064016c14022c001a0815bbd000598800a081f8490015b4801e08001bb2020c8805a08598c00380803ba7002aec81300809589005214800c055d34000c88401c006e08024dd014a988030059c68004822b998012008042b5015c98802a8429cc005a18db1000b21989e403200c9e14007c080045d0380c48036080034700ef58802a228a44000201d8100082080cb05006e4c80b0080145908b1ec806a081903d00010880a40803cd101e49080400800b47017a9080020800239007964819007f3740012,
  0x1e5c4004e09166c5000048834e080243d04701c808408007510182f480180593040014cafe340024081c44500094c802a08010212039f08060082e82b000350802a08007e105747c808e08a780003e0818f49000124801808033fd000c7c8016108678000808a2d800b40803b59001bb0806a2815d40006b6af3000260894ad10000a482441c75bc003e1e050001ba080283f00228c812e052810015408368e70001388074163960010201ec740082095b08023408005d108007db0030310062651224000c0800133080024b0222ed000a5ca240000215a33c00360801d090aba30802e0518dc00060800ae70084a8800845a5c8004c0800355080044500da410008759410001008000c7084630802a080fe570044ac804a07d3780012040b040250080036d0216b480e65ed1b8034c08001250ac98082480800a319a4bd0801c037578004a0800f0b00c8ec8076,
  0x80016f08001b102096d001010e60c00380800dcd09024480124ce6b000240804f07001508800a084315f0000cc806608002e7080075500877901ec1e01b000620272cc000c08468b300004c8012d80ef0000c0a45b1500000880a20800c6107519c808a080238303e42080169c3fe4000ec22bc80084080069d2e2bb0801819ade00030080087191ea0080162d00cc001a0802ba5000fa0801e2c7ff405fa628e50001e0806b0f002b8480660270e8004c08023dd0c5a90800e08b1c4100007480280def0c001401970c00280a4a8b300000c800808012c1001c34808208002ef1c19e8804408df495000070825e080052900677c807209f5f000162840c400662a45a8001e04e57c00063de3f0000e08052ff024e748094a4f7cc004e1215300054080001f570c488012080299b07b174800208015910360408016080229100767480420801b31002a30814c085240500005880ca,
  0x2c81c400483c6dec00500800eb901fd24800c080314300a20480d04bb34c0054080c3710002ac8018080138b0194f480320804fd9000d908070025530002a080d85500063c80980a3e4c004c08006bb00b694817c080041901bbd48040cdfbfc02060800c3100149082fe0802a5f0138fc80b60800cb30016a8803c0800125080014b019911003c08000d308002230d5a4900406b39580128080068301f838800407d220008c5477080010a1353800ae080356f0108b48014073cdc001808152c90000c4801e0b06380054080ca55002c50804645399c000202f200004c080003d03b35880c0080091d007338809e0822cff000d8480d60801b9d0b910080e41853e8004408def0003c08018f50276c88084577f70033408018b90041e882e22e7cdc006608000c104b288800623e8fc002a0800557615af8804489c110008208013f90e85fc80380808f4b0018d4802e01f680003e,
  0x80008b22e5c481da080011902b488c07208035bd000bc480020801697027980801831cd9000040800043072258801a081085f0001b48054080b9b70011b4802e036cf000320801d1b071cbc8006081315d000b20801812fb90000c66906800400266580024080a6b5004470815e08002bd0a6f0482ee0800751006bf884bc0800551017680800a086c29f000174806c0800f070237e4804a533200001ca846f8001e0c81e4003801d56c000c2225a400180804cf3010cdc8022080033b01aaf0801a07ee6c009a11bd58005a2d12b4007e080079d00b688801271cc04000c0802fb300785480a41a682400a60800d874f3ae8804e08165e50000cc8020aa140c000608023ef0058c0804608040f70006cc80b4080002b080006b29859d013803674402122a74c80312d10ad4026201a07000a294866c005008177b5000c1c800c08037df0086a4800c0805083026d348004,
  0xc9231000060802e1900caec801a05389000a8080040900dd6082340800b9b068638801c07710000540800f5b49141880422b3d4c001433dde4017e0800e71003bd08260056630011a08001c1080023300a0cd001c080052f00909c807806956400620a38500048080019108006110094c100ae87ee1c005e02eed8000c08004c10089d08072080b2f9000234804e135f30001e080aee90001ec80386f1ffc008e08002ab391368800e0823ac50001dc803a085d4190001088020421018000408033f1055c5081b80800a6313c28081600800ad9013740809608005d1014d0c80141eeccc000c7868b4005244d210002616cc34001c080842500542486480800a21023c34801808050c90002c480080800115037334800c0800be900bbf48048080156506932c80720368b00028a11180000e07a18c0006026f18001619e90c00482aaf74003808009f5003b3c8088,
  0x80013312bfd0800c05647800020891cb100001c80c6040b2801a4080002f71390080e408023450013b881000800e59001bd8800816a8d8002a5deaf4001008c064009608039a102c8f880729d3a34002c09343c004c04977c0078080002b080006780a145006e3b3128014e2af294000c081681d000ec48002738bf0001ca0f398008027f8d800780a730b500000882860813ed300357c800e08138a7000ee0800431f608004208009a9003a14808408043c7048ef482760574e000120c5dfc008c132a6c009ca79b4c0076080024100e4008006085925100008480140802195003a94802a844a68001e08028970039bc80840801bd100101c835a080006502878080121008340016080732b001ef0803253eb5c003405be9c00260802405020918803a0800883013a04803608007e1549ac8808c0806dc3008c208136081cf9f0010bc801a0802149005f808028,
  0x80be93001614806204fdc800d00802b3104d4188018084f1270003d8802c02315000b8043fe003a4080129703cdd8804c08000e943b840c0800801dd7015940801e3c39ec002208003e55e20c08020d28b00006409c37800068e551c007a0801393005c78806a0813d9300246c8006080047f005b088024080c91100069080021ef0ac000a08025f70064f8803e08005fb0043ac80540258f400c00803d2d0010f480a092fd9c02f01b31dc0048321b5400244f031c00120b50b61000008801608002c5224a0c8012080052910bf48801808007c30037f8809e9f9cdc007606b6d000240800269007578801208000bf01dd8480020a0e20000a09075ab00002480240800f251c157480f2080abfb002ae0808808000ad03c27080ea0800251c6d08c825406407c00644c99a4002a08004fd022b78800e082a0bb0000748078021acc02b00fcb4c011611bca00058,
  0x8097430042e4805c0849a0900008c801e0800a810016588054080022d063ca08012080100300159481fc2aed24018021b4cc00380804c4b00274c806402781c002a08011d1006dc8802408009f7003030802a95f664004aa81f18002408001af01b080803c0318f8004664f4c400f80723d400163db8a0030008004eb0b2da080b6208b2c00340803c4f0054b480200807b9b006344801e08002d701dd1080720b9e7290000048022053fb800aa08008ef017cbc805a4be4e0001608014e7106a4c800641935800660803bff01956c80320299d80084bce4b001260800dd542a4e4845c02a7b4001c0600e4002a2f352000120ea24c0012082b14d000348803e0800a750023e4804e080009502cd8080040800dcd7e6f78801e08004b13e0b748050a7bbd400a80bb8340012080011b278e1883220a2944100000c80f208005bf0ed2008058080011b50eb90802a,
  0x209c14001e0818f95000160804c054048009208001cf34f6fc80280801e8902745c80180800fe9016e9c80140803e65002ffc805808952c300006c802a5f701800920812b7b0008d48030085f3e100004c807208001191869d08042c00c1c00427bf93800f40809e87000de0806814fd50003aa3067400141eb98c008a080d91b007ae0807c0800a13dbf438818c080006508005c9066331044c08051c1002ed8801e08012790066ec8004b32b84001e080a8fd0017b88102080076100d7dc808a01d22000ce0395cc0006ac43d8006404b0f0000e08341c0012217d50003a080043f0057e4808c09dedf5000014800404119c00080e611c001c080002b0d7e7480f0080095f001824804e778ed8016a080531502173c803a08000fb1629f08138080044538eaa0800e080080501b42480ae0403d800a00800469005178802c080031d5b3c708262080078d00aa9480ec0c5dbc00dc,
  0x80327b00047c805a0a0e039000008801824a688003c02452001240800095051138813e0806f61000c2480de0db660001a0801e3d00080c801c17867400a2059b5000029502fc000c08006850081bc80ee08093c70002b8812cd7ee60003e05a0a4001e0de3e8004e11eed400600800335121cac8006d4f480002408005e7010c48805a0802197017264860408001c9b6a24c804827255c000c080748d017f04800e081b937000298800a08023bf000804802a484590007208001b108310c801e03fc90007408010730111988018bd2cc8006c08472a30000408006080813100175480c04c9fdc00d6080335f0004c8804408005d1009080808208061c9003474800c06c2c4001a0800d4f00109080a20800cb50e3aa4802a08070e500045880d60800c3174af8482f018c4b402f80801dd716694480140801105017aac802201f710000e080e93300077c80360b1cec10000088006,
  0x5585800184d3098000608006d30028fc802208282770009a880183402a800743fede000b4d37e780016080014b22a9348050182a2c0256080127d009c0081321deeb400ba021b88004e04d0dc00660801709022ec0809e0fcba400180a4c3c001e080098f003d58804e9351340064031efc00bc21d3b40096c2c0b0000c08000ef11604880820801c9900a97482461341a80008080002f084aa8805a0801ca50113b4800c09bb6c009405867400f8397f940046ccd848001a0801c1902cc8c803a0804d330303c08062080dea1001324818a54c8b8023a080076d6a074c80621c603000280804be300b6a08026081ad05000794800c0800ad90021a480b408603c00fc08037610005d480580804c3300054c82f407cd7c006668e188002c080e16d0058a0801c0801459027f488008037d480030090068001e,
  0x834d83000240803608a82e3000024801a08001bb3e20a08042080015104b08c81080809b1d00081480940802c0f00482482ee078cd80008081a23f0003e880120800c25402e0c80160800ef90435a88018038118000e0800b6f00277c81009f2cf403d20864aed00004881140800119080024105133100562bae64002e080232f0332e8800206866c000c72efcc009407cecc007808051df00894c801208049e500af508020080062f006190800c08a984d0000588036056764000608020c30052a080cc08000b508000c10cc989002a0809a7f00c134805e08198830012d8807401e730006408001fd00c918800808e0780024080173329f0b0808a019fcc005208000df055c9880560a04cd100001480ee0801813234870809808008cb02ecc0809a080b7f5004f448080081bd250000d480600890133000034801e0828b000400d1e50003c08007bb00a698803e0809b77004874804603e9d001080800199009300825a08006495c671480ea,
  0x829033000954809c0d2dd4002608042e30003b880a608002d702262c804a09f83e3000008801e04f8ec00b409a62400d208011050eb490808201df7c007a25a64801a80800a7502b00880c808df58000a54e04c003008d6cc004418273400760800827016dd0807e4cfe9c0194a432ac02a00bb9cc0046080004f0800599044e81002c0817711000bc8800a3fb784008a0820b690003008056065b3c000c0807dcb00067c80120b8bf8000c056e0000406202800036088e5400b4055d9402540352e4007852900c007611e72800960816d710004a480b68d9f70004c080d6af00025881fe0df58400ae08009a3003420818c0800e8702c808807a0800a7f075b2480e21f7f10002c768bd800461c5fb4001a083c79f000688801e0fe974001e0a5d4000720eca640048083d84f0000d48046,
  0x23eafc004078546c001e0800b23010470801e8eae8c001e08746800500800a310bd48880a611dd8c005408024fb01ae44803c080e3c90006e4870a08008051a15f880340800071cc243080b0082e4b3000a1080280807c67000360805c08007730696b880660802e6f0007b4802e0804c4b004440802c08054f7014a68802808006410040f880120800727006cfc806e84c71800a20812fcd00302c801ca0cecc0090c2781c001e057b4000264b71ec0024d83a340036a38bc0002a3e1ab40006080041b02c560803a081806b00162c800e04b8f000e408073df0008988220080008b0800139023ce90006286f2c0096080032b0087f0804401cf880054080136700fb20812a17990400a2052e7803fe091c64002e080110b03db30808008445fd0000b080280232e0001a080016f034694810e0806dc100095080b808004fd043b60800e086774500004c800a0801183001350802a,
  0xd3eff4007e0808d29005c308090767f30002e08085a300021c8068080875b00b83480541ebd5c02ee0800fb55db44080040802d61012fd880620829ff5000a648034081942f000ef4803023f3ac0078080010f080077900eb8d005a029ec800fe080fef500122c81ae0828c370003f0806e080014b014c5c801c0ed324001e0801645147f60800c5003b800ae080146f0b57f48060082c1400ea08230350004c8811a18801c002c08001a3080031d00bf8d001c082e247000084806e080084100375880600c4f480048080017531a8a88310b15bf8000e08009ad0158a4802802166c0014081f47100010c80b808003f5080098f004285006e0be6a8015c086505700005082ee0800fd30869d4801e08a4a35000028818608016070067fc800a04af88002a26fcc4000c080094d29eb8480360800065080010f3d4ca1004a0804d4100574c800a08009eb0742f8802a0d3a64002408000b518252c802008fd5c000c3bd2fc003c,
  0x19f8480096c3164400669c13b00302080061f015f1c81de0815205001ef0815e080f0770001cc804e081d297000658802a081e0a90002bc800c08092d5001a4480ee08007b5051bd0800808006df118ea0804008000e357a3e080420841675000084810e0818b4d000540806023fb800108057ab000fc085cb21000078800208027350d685c80120a5370003a1b65f4010a0873a0b0000f880180802051022d9880280803611000648814a080060d8bebac80ea08111fb0004e081380800329012bd0808a08023a70f123c801408005cb02a53c80060800137080013d0158a9000c0800df30480d08022080051118123c808c21754c009008c9acd000034802e0800095052908800e080906d0007c4807e08013eb1ba0a0801014cd00008c080de77002a588012047fb40084080044f028a1480640d634400440800a8114fb24802a08003fb00aca880d208061c700a0dc811208049b501a3d0806201ca2400781cd21c0046ba73b00002,
  0x8009f7044a00803808004690057d0801e41c83c00463b32380014026a20005a50ecf4003408002ef08eb3c803e080238f000b088054080055d00b4208024080092535f7388424b4111000180806191002e208084080041b00c55880620cd0f69000004805e0b63b800020803805048adc80f645f4e800120801837000f34802e260dd8001a0804e950264bc801c0803e81009bc48018080132d3a1ebc80382873ec0016d3bd50013e084ebe90000cc82cc0805c09000dcc804608084cd00c7508018080058f0bfca0c02c966cc8001605480400f8080164f00106c835251e628007e0816121001cbc80a40cbb6c004c83a27c000e8d66d0006a088c1400b48cfc4c0038080c1730009648010080e095000474800c770244002009adf3500001c803c08026590514f4805e080152909f6d8801a09104c00360800167018958801e080250105b3f4801e0800fb338222080ac,
  0x80008b06b5088044afc93000640e6bc8039203f8bc0226080006708001750484f9003008111ad000258808c447fa000220800653b4b46c80380386440030d1249c0048032834000a08378cb000078801e0804903019cbc808006d154014a080253d000f88803408014e3115710805c0800fa34303b8800608005a700334480100803103001134806e666290004e080f63700378480280800dd30154a48044080111508823480d2083e3390001188048181e5800a60803b71002a54823a08ec81b00001880060802a6d011064806208001f7014db880100803a2700355880a41286f0002a0800f594feff481180817233001404804215e3e8006c1487700006ac638c00c805500c03100800dc706d3d4816e08008bd00c4c88050080307903302880040809d97001a70802a080020b033144800201f8b80028097f08001408ad7cb00002080060f908c00180802351109594801222e9800040,
  0x8663e30000a08148080007108001910b637100200895d0005402e43800041d406000060800fbb01bc8480302139e40024158964002008000f128e0ec8018084fe53000034801e0866ba10001c0804c082ae4b00007880300aefa80002080186716777c80220427800096020c340078093d92100000c8032080092f013a008172080085d012c2482ca2930b8037201e56400206c51bc001004e054004a080ff2f0001108006080290502c684801e0814413001a78801e66455c002a05b2e8007c0800e715caf608030198780000c080a4ed0002e8802c27f050003408000e504210880081b0ea800540821487000bf080100805b1f000270801a0802b69005e0c804e08009a316310080060807a9f0006948088180474004a2137300010080006b02fe5080800e1e30011eb64684003c083fa6d00042c8056080430f0022d080240804043003d18803c080057700bd1080dc,
  0x80166d013b78800801f31800180801bef00243880460825aa700048c80fc0b97cc01940816cbb0025dc82d01ebfb401e602a370002208216f500009c801a08001fd5d01e880060812b690001f48028086a72d0001a48036120690009c057288005009562a7000028803c41b180000a080017f0ce07c802a0800409018a9880660df59c003008089450006b4806e42a9d001ce0516a40060095c2c002a034460000a01fbb4001a02dda8016c080141b249fc0803c08000ad080047f04f729000c0847797000090800608015f7080bec800e178be8000a0835243000054801e08003c7114ee880240800e7d025ad080140801a21220bc880042c82c0007e5abb4400de080058f0292f88062d7c4f4001c08003df0078cc80780872c4003c6753b400b6080310902d7a8815c08013272e2b8081182fba100050081e2e3000ef082640a322800a83eb1c800fc,
  0x8156bb0000bc800a02919001e8530200023844b1100272080010f01847c80100817f51001eb4801e08000f13248d0800c08028750036a8801406c770002e080050300d4f4802c080135730e62c804610fa1000200803d7b003ef0801c0e0fb800b408060e900213080f802990001cc01d628000808009eb12f26880660842f1700017c80400800d2b0044c48026080170f006ac08028027870002a456ccc0032080bacb00441880820808909001bcc81ee08c73800420805f77000cd48042085cab300005081e4081979b0000a880260800bdd002e3c803a01ccc80270080033bd0a17880120807bef001ee48030080006528080c8012080254b00b6408036100001d38bbe4802a0805a11013800805a080224f009c6c8008078c04000c4ac54c0036026608000408000e3773eb080f8178cc000340813e77000fd88206080024108004bd008535012608009e3081e00800a0283140006080163d003a20803c,
  0x80611300c744804419fb74000a1c86c0009e0d2bcc03100800c0713575c815e1cf058007608092210010ec80260287300004080a321000d38804208009851cc2e480200cb37400160800b8d004cf8805a090c6c00120807c37001ce080441fa518000c01d200004808005930bb130803c025628008a08de56300001c80ba07af900028129660057c080380500c4f88020104548000411e9e000680800c9d00b1b0805a08021b50092b4800630afd000a033a290001409eee5b000008802808081af0005e88002296f6c005e75e8c8000608002390c932480260802e3f03de80802a087ba4000a0361c80012167eec0002080de41000550801e0804897000cbc804634a5f800320800e17002e54802a694610011a0804a2303044c806c0244cc028018abfc00440800757b7b54c80a0080312100191480546650ac0008,
  0x800f4d001098800e08267e300092c807e0ae40000360800de7008ac4803c0800e3b00415480fa08ae217000048816402d260009a080235100534c80c830c3bc005408082bd000674800c0806b2d008a7c80365f0e70001e465cec00780851e450000f480ca080d4f9004470802a08db7c0078217a04004404d83c032413005400ea08154510012c88082080398b02cbec8006080018d00aa58807205e14c00a403289c00f0085f2970000ac831c72657c0048080289f01359c80a20524a0002001e3e0005a09065fb00002c80040584640054080022d2020bc8012080002f08001bba58959000e080030100625480060800eb126cc30800402251800303489a8004409e0c000040801549002c28800608005f337c04480e65a5320001c04069800f012b0e8033608019990bcc6480483295d400620803ffd000668801e080038f11a4f4804808004eb0073548070,
  0x8193a5000c70808a0ef25400704768a404620f67f80050081bf2f0000e88064080134f003f90803805672000160815c4100027c8048d3d0f4006e6892b802c2060dec0018100030500ae3c8026080127300348880962d893c00a8042eb40016080155f0017a080120818c010000b4804e080056500f4e0802a080769f00279c803e081d3c300061083be4579140032187a90003a0645e400a40c8e947000004803c0800f17004c948114d761ec01060801d7509751881d608048470012d480040afb8400120803b2d042b10800c0857dab000228804e081470700177c806c0800b1107722c805008009710042f4808e030c48010208e607700003c800803346c002e050ef80044081e9670000b08028080016750e4a0808a020ae40014100000d789c7c807238fb40013208bc7c00b8067c5c004e08000e508000e901bf91012c1a755801380345780078,
  0xafa4c00bc080015d08001fd06926d008e027b7000025dfe8c004e01b970001008002875060d08090394c500006127a4c0020080062f28189c80120800061029a2080600913a000280800cbb0aa2b0801208006c5914724807415d37c0540817abc018cb52e5400340808cab010554803c08087f70004ec8002a0e3e8008808001c1064e4880740b85500036968dac0072110240002a03dcc4002437dc1400460803c85000ac88008080b8c7000178802208002a507986c800608000e583aa98800e023464003455ecb4003627bda800505b34d80042085c4a700004c800a08000f14b17d0805a0686040054877d34001e08005cb034e48800c052260000e08004eb0072ac806401a5bc0008080644f001cc4800aa4b1e8006608001611116e4807ebd35d0003c2ae568006c080109d008dc0804210398c0026,
  0x80038b00e9e880187278780078080085f0dffc88044045be000fc08018f50027f8812c0915e25000010818a080031d10fb9c800e08002870267e080d0024900001e0801c4b03c9248018082cd6d00060c8012081fe3d0001b0800c1b7368012c08023c900720080547e9558002406dcb0002c080c119005fd88022c82aac006e0808d0b000328806a66882c002a08000590d02f0800256945c00060800b6f0039208048240d100064022128004e0802bfd0009b4815e08f770000a0803b5f00045c802a16609800b6793e2c0094080008b36a254802c02299c001208002ef080035f01502901840676b0009001d430026604b32c00e80413ac008c08b57400040802d1d0028bc80862811c800481bf4b8000c0afba0006a08007510050c4805c08001913104d4803c08011c3006acc80d008004b1a7d3b4813827bc1c005c08003cb0053bc8028,
  0x54ff24005c18812c000a080191b003720801e083c62900068480240813f070004d4808408468400c00800d2b006e34800c60f18c00860620b0016008001b10728d0808c0802bf300c14881ae05d4bc0270084d2810002c481a039040400120805bfd0029388004080035b1d8bf080b4080f107002dd8801208000490569dc80860350a80022091af400aa0800d03326840809a294a74003ec36e9000f60352dc001c02dfe40006080207d0089a0807208043bd014c7c803891a1d4001e6c6c50006c0800bb92e91f8806608001c17031fc80fa0801c2701348881fa08005ad00fd34802208005db033c008014080055150dd788078082735b0000f8807608066cd003ec4800801a1bc000a049728002a0818253001d7c802409d74c100000c8050080018d00a784805e088062f00006080480804db30291f08036096921900000c80ec080165500951480a823449403ae2f6c60004c,
  0x56574004e0805deb002490800808002bd0237e0807c03c5b8000208cfa1500001c80220802353003ae08020058a20007208257230000a4802832a8f4017a08025730012788314080092f3aead080700802063037890801e4612bc000c5b698c00620350f8003a080026999d374802c503d5c000608024d90028008012080ffa700016c80340807d3f00030c8026081b3950003c88130849048003801cfd8000a0801d35000f54800e0801ecb000a8881f0032b98000208041f30414ec807c0f351c000606edc0000e08006d3556424839614fb7802040f0f7001620a20ec0012ba09c8003c0a6a90003c02d93800a008002f5008fe8803008016f7012828802468163000900a22d0002004015000220802513016f5c805a080b6390006d880180800af30437b880020340e4005808000a34e0a74802457e8140056080003d080005311c601000a,
  0xdab70006a080575f0011048006023370000e080051701d93c805a0997c0007e08024bb00206c81fc0807e5500024c8434081567700050c8064374ba4001e03a9e0004e08058d502def48170d227ec001c080a693003384802c08008f901b0dc8082080150b033570803e0deb2c002e08000d3080026501597900ea17cebc00440800c5f00172480100800557062ba48024083c65f00033c801a14ff00006c080051b03d58880280801ddb0b12e8806608002830086c48090424fa4009e3e06b0002e5ad3440006080004908000591c6849004408011693e23c0800c097318001008201a9000258802c930e500028081542b0034e0801808043e700f57080a40800fd93b8c2883d619fe3c002ca18a5c0010654f840060181a64003002cdb400920800481152f00803a080006734d1b48020d7ff54005e080249b02457083e008031c30018b0802a0b21b4000c08018c100221c810c,
  0x81f29b000f40801008006c56826e0800c08123df0029b8800c08001af0242d0800204ddec00828ac138006214fefc00a8080a247001aa4801c097a35300000c80900227dc002404faf4000e080341b02bd388034080023300ce1080420800e87028d34801e08068ed006450800c08000e5993af880080824b870008488016080044300683480300801b47004d9481740812ea7001c748002080010702de90805e08001750c39b480061808e8004acd3744007c87c1ec0008029f5400643d638c003cb82324004808024f70858b480f2080161b003e988024048670003a080001708004490af4350006083f565000570801a08114610002e4806402054403f608033f10007c88144080035f044d0081401b6f80004801e050000a0800101080010d01782d002a09a60b3000018802637425400640800a61d81ecc80205b0a5c005a02318000300800a671019e080de75b054003470917c0086,
  0x800bb7623d808006070bdc008a190660000604c0e404560800b510053d880420207bc002408004c70a67fc808e22be40002408004b1009e58803208035e7002f248006080e94b00464880040838f0f000600802a08018d7010464801e0800d0302ed10800e73a5fc0010080009d07047c80180805f63000e0480540d7f04001809290ef00000c80261ccfa000040810729000198804208000ad15408c81620bb230036208000bf01fb9480b8085c83d0001ec803208c082f00003880642a86d00024080158f095bc881680801229225a388044081e5cb000350802808011450105c0808608006c51f27948016080615b001788812c0804717000750803208151bd0001c480d011427c0012038478003e080052f004dcc80940800fb302b05c80120888c0000e0800b4700a09480120801051019280803608007f7014ad4800603306800c008087b3000a48801cbf775000a409f891d00000887bc0379f000a8,
  0x8208d9000e1c800c080151f004ca4805a0800641026688800e097031100002c809c08015050011bc800c08012290184cc80dc080011507293c801ed7d978001e01e05400a203136800560802add065c0c803a080092308009f50018a901140d9200017c0803e77013898806008001c90a6ce8803c08f9a6d000050800c0803c4f0199b8803a02c9340098081829300127c810208010212a8690800a03da7c002c094fec1000034803001a4d4003008004bd0156bc801ec4a248008a177fec01381000481009b14824419c044006e080067901aa40804008399f10000c0802c0488f8000a0802ba3009b9480241000013aba40480f0080326b019e3c80300db0e4017420c19c004469686c002a0807d4d0009f880060378d4009a9167b80050080f0e90032d8805408001610fca00805208000e359d1d48066136fb00026025bd4001608019a30010c8805c13d320003a080032b01b4148236,
  0x81450300025480661561e8000c08026690d07c0804608044510314dc804808000ad37209c80140d4cfc005a82cbf8004208074ab008714801c0823b8500024c802a080664701312880121ebc6400240874cbf000024800608000bf08003350279c1004e539154006e08000470a6528801e080163d000b6c807008183070010a4805a080274d017598802c0800869003460804008510410002a0803c03f828000c091f50001e0800095058c8c8050080092391ae24801208005932f5190800c0800a8bc6aef8801e08003e54ccebc801e0c5800000cda79e800300801b6b01dee880764d51dc003616c2300044080ad530005c8808e0800ed10ac49480420a897804e808002e30069b8806c034220026808025cd001170825a080a52b003e6c801606507000320814467001664801ca513ec000e04fa68003a0b703c007808adca7000054801a2cc960002e01bdd400380815e470014b480d0,
  0x8040430133ac8010080099b02628c80080bf7ddb000004802e0229e000300800a396bab40802408009fd0388f8800e08030bf008b048034078aec0054084ddbf0003e4803c70bedc00140800509028ef480280804c73000324801ea6cda000180783f000ba05d45c00540800745003dd480a80868a1700012c8096610968001251c42c02d20801bef00253081b608007eb001c64819632c95803b40883e13000150801a06dfdc003608005d50038f0802e08008cb22e3e4801a1ecb6000041f94280002093197b000014800a08000950189c0800eb5549c003c0822d090002b4806a042b580066507f84001e3d665000080800a810844408064080004908000ad08ef090026054e74003c16cd74002e08004cf009ac880c608018e503077480b608020b101d320806c121d68001e0b1f74003402cf94005008016f90095b481fe080d44b0002c88604971ac0000e,
  0x806221005fc480180e9ff4007e093da830000308032854f54002408010b100628c802823547c008c0c3124005a249448005404f900002208030d10012cc8042cac9c800a208008f9006414800c20690400120801ad70106f880b63a7d4c006a045e88005485b7b00048084106f0000c0801a082c7710002e4820a25d21800a8088ff4b00011881444ba06000360804f3f00625480640800f4d0075fc80a40807e6100e20c80280801da7000aa480bc08018df000eec819e0229600234080554f008378807cb2e240001408089db000a88801067129800140802eeb002950804630ed9c000e0800e750023f88016d6d8d400360800329006c908006080341b000bc48030465264004801d46c001807da6c0014081c28f00187c804c08003b908004e100a675007e0804e53001608800808011d7001b3880040802b8d03d0508006080cce9006e7c80486160d400a4,
  0x314d5802e2082f1df00015480b4080025900b8c48130a0d96400360800db719adf0800c0820ab500007880a8083dda500004880140804fff01cb208034080786d000438802a0804fb7024f3c8038069cdc00461d5de80066080002507e2ac80120801ff3001908805007ce880004080138b002e508032940e7c00060802a25017ea08046080010705514c8146080d6ed0051c8821c09d50df00001085260801e950021e48026080100f00f6b8803c0800059080008905e4c100e48bc8c800340807e79007350803002e89000060838a0b00033c801a943f90000a2c8ecc003005a7140122080016f128648805208000b301b3b4801e08000c1016c38800c08001f700fcc08006086e11f00006c800e0803b530087588016047a84006220ec78005a080134f00ff7c805a083a955000040835a0802bf9000dac81720800653395e68805c4a22500010080050b00efd080c808014710098c082a4080b413000d6880a4080015108002e7016871000a,
  0x8096c100106880440800c5b0fecf0809a9056c400120800755003c7881520824ac30005fc811e080b8b7000648805608001e70925cc80840801807002e94800a064d100038080038f109e40801008895c90000608038a7ee50000c035f68008e3602640024084d42500021c80485f4084001a5178d0001008041bf0021f08014080005389b078807208006b9016cb480ac06840c0170d8ac1c03ba0801e4f00e37882680800c259aea38800c0815bff00069081e8b5d0e000e80800277065a90800e080a2f700e6d4800430bacc0002a462580022021a1400240a08fc003c0800647101bd480c8080321503bbdc8018ada1dc00283a8a7400440f7aa400109a9194000608012b30026a0800812c350007008001610ada90803c09eee67000018801a1e85840016143268001e080002f1dafcc81320dd6e8002001e6b800dc08001e7014640832c,
  0x436c50002a069e3400c008001370be8e48032265ee800460939b4006e0807d3f002770832e08f8801000024802403a82400720803cf701e948800c6d47f0002010aff0001648d7dc00300a1124700000c8042080242907ea80821608e644004204a2b0001e054e1c006eaf7ac800060fb72c001008ece3900003c803c080006508002dd02b76501ec394d6400921da9b80088080002b08000bf171829001a0800ce315c8cc800c959b0c002a0803a87011e8880220325bc000c28026c0002080e29d0018f8801c377670009604e00c008008006fb07ec948060083efc0010036a74002c080045d004ec4806008022b7040d6c8030080cbdd00013c8228080118300a30c83ac08001bb00920480fe080da5f000128809a0ac066300000c800c080257300675c800e080b4e300b0c0801c08167ef0000a8805a95e074001a100003b5612e0800c08022911214988028,
  0x84b0a700003c802c08001df735fbc80180810c4b002a748010081dec00da53c0a8000ccad4e0001008012c14347c08032080026b0da2b4807c048714004a08318050004708078080334101a6e0801008bd40003608007550df35c802c080a5fb006664801e0a96c000880800a856a0f5081ec0809931000e8881980802861000dc884f21f16c4001208009eb0b8f2080621090dc0046080003d6b0df0801408126490002a88054080c28f001600801e3a1854007e08018ad049c788030044c0800040804ccd00a56080300800011080001d12c001004a0802d3b04643c803c0800dff0a204c80a814f05c003a7732b0004408063b300096880340288c0001208003df08007c3003abd0018080007f19f8b480021068b800b41e4b80018c799d98014408000bf0274a0803c3bbd68001c0862c75000030808c08218ed0009b88006080298700a6e4800608052ab001700807e04919c00940801d870b04248066,
  0x80f07100231880a20389fc0012083a67f000080802a105a3c0030080043f00401c801c08000430a7d3c804ec8d6180020321ec801083e264801aa0fda0c004e080c83f0001488006080142f09667480460813561001320804202af6c0084080058f1c83fc82821e3ab0027e04543c00583b78c4004849f8b400c60403f80014875320002a080011b08002ab00e06d009c08009550080bc801e01d108004011074800120232bc006e0804859004a388016080e80f0009e4800866a6fc005208089f5011b68804808005bf01bd98803830bc6800040800f6b0806d080180803a2b0078c0803ebd85e4001808001c12d458c8012025af0012401e73800180801981017568837206ea3c0014080876b001dec801202e04800f008002090181e880f408001cd03b40083000802327058200802c08094b50003f880180859f1b000188804808007512aa5f8800a,
  0x3eb59400401625ac004808005b3002bd4801e080014b08003a9017a49002a0803c5b0087e4801409977c000a08009230081188030080002508f958802c462a000022080a2290001d480189398dc001a081c03700018880fc08028df041e608034080345700dcf880488ed328003c16ac70001e099ef400320800fa3001610820e92c30403c008a1ec01e008005037db734800e0803f5f00224880400801bbf0b8458802a08004cd01fcd480082d47fc00820805209000f30804208097a50024e4800e0802bcd018df0808237dc7c000608004d55ac840801e0800a6304c40480081b743c00302bfcdc001608013bb05a558803e1c4204007e080305b0034d0800c356278005225a94c000e080011b489698804808189cb0000c883a6cf9714005408e8177000024800208017bf227ef080120832f51000734806a0801c4f013098800808058f90005d88096144bbc01ea0803ec901a8688050,
  0x278840054080115f232ba4810208039ef0006e080580e1750000608008cb187584803604b978006808009a30bcbb8813c080035502679081dc08006d91da908815a081ac0b000dd482c6080bfe1005348812408001510ec5b0807a0800acf008e84809c080076d01642c8012080b3090007608016080010102880c8018064c8c00240800b8d10c05c8018081535500039c80141a54540130141da4003208388db00016080040803a63000b28801a080064d03e974801e085118000a08035ef01083c808435fc64009e08004c719d7b08052080adc3003714806e01ecd0001c0f3768000c3d860000c043c68002068a490404ec15c55c0016080831b002d308006080050b13709480183377f400da080012510e2808030080280d0017e0804c0709c800080505d800940803bcb021390808008013ed0099d0818608006d34f3444802808015f7000a44801a0800191014cc080040808a19000f188092,
  0x800f530013f88056cbe7ec009417e08c005c0803835003b24808208000b308008bd017e09002008002a50c16a881ce083c8ff000284801013c284002c24ac040006030688003408003714b6d20806c118ed80008080836f003788803408029d50c14d080360801d3f06504c80861ffe98006a0800107780edc81320807f330005a0802a080013d080033703012d0002d3a858002e09c23400660725a000ec0800f290c10d8851a08086090005f4802c10d91400520808f3f0127c8801e08010a3001464808a1ad9d80192169b6c000e08a4bcf000058801e0805c4d00055c804201db28003a042bdc0002080094d17b1f0809a0cc714002608076690009d08168b4b0c0004e196a2c003c08038dd002d1480645dba9c0014a3b5ec00700800a8b017c048024023cf4006822244c004810001f710d624801c080009706bba480260b2930000a085448b00003c8008,
  0x8058ff016b5480060800407004b188030a2fa38005c08015430200e0805808001991aacf0802a01db740026082f3990001108030103010000a98835c002a0cc7080006036bac006808476dd00003480580818eab0001a480620800c312921f880186e61c8001002a138000c08002811563f08084080060d008718825801c578021008009592e47a88050081c489000b68805208652c030c0808639000f6c811a080050902f1788026081e731000c2c801208adbcd000028800a08014e31b6534802c14702c000a08003cb04b318804e0663e4003e080cac300332080780b59d0005a080014b58d564803c080089b193dfc800a0835aaf000510802c413e88004c08a04570000c0801a082c1c700035c803a080acf90013c8801a080d72100030480120807dcb0003408006080021d00b86c802e9878e80056080a09d00044c806c168cec009c091ebb300002c84b4073644004a08d9200034,
  0x8003a1004bd8800808009f54dd488800c0801f9900e530808208003776f7a04801402f30c003413a01c003801d7040018080905300055480ba080051101d5d8801e0814ad9000154800cb8e9c400120c913000041697b8005a70c83c017a038280006608018070c0354806e08005291af4688102096ae40396080af43000a78812c08016bd00bbd0813e0803fad001e7480160800185084468804a1caf14004c024fcc005a080224b014988806608000830aa01c803e10448000c4080003b0800053064ed9006803de0800785176b800280804e8b0008288042080076101011c8012083191f0000c0800608000df0800269071905005408000d3011c1c80249938940074080393d02650c81bc933b8400100d11b4000808001330325248046080172702791880ae0801e010142d4803c0848b9900018c80200881ab10000f48180080422300432481e0080684b000a0481da0891a00010072780001e,
  0x8000e308000ef0917ad001a08184f30005c8807c0803a27017f4080141138d8007e0800833008e948018080beb700098c804e080183b22f0d080063ef854004008007ed16efe4804e034008010808005a702b4e883121c4db4028e08000a70abd08815c1df220005cb3c638000408146b7000120803808011690053508018080fca70007408024080248500383880f0ab87280130082cd550002b88002080003d1c889c8052226c500038081c3cf0003e08010833580000e0800bb700c0d480181b719c002a08005db00b2a0800402caa8011a2e7d54002a0807a7d009630802610af2c0216019be801f008000830701e8819a080010f035ee4804e2a560800fa086594d0001bc821e160a08000c01a620001c0837d8f00007880540800871006f0080300611a0003c029d48006e080070900a6348010081fce700147c803c080132d002cac80320800d0f022570805e028d4c010e,
  0x5380e0003c06dc68003265cc140036a35158007c080118d0205208098080059f028eb080cc0802a97059ab882f80bdbe802de080019914338483727da208001608007510044dc801e0804c2d00162080560802ff905a644800a080136d033de0803c0802d890005e88036080aa150003cc8012080033d005e38805c08008bf21b1e0803008000fb34e7c0800a0800b5100198c8012080148d015f78802a97d4fc003c910e24004a260b28001e080a8e50002b4804e026770006a0802ce9000ad4802008009710ae5748034080061769d83c80c8047434024608021f502a4a880d08e14d800c808a7ee7000038800a54d344004e2c5998004eaf1664007804206c0338030cac00d2080abc10007d88006c56a8c0084178e14003a0800c4101e210801e080227f04c5fc8042cd1eb000180800301559a4080d808002510cd3b0803008004a90800737005d910080080fe030005508022,
  0x801d23002280805c08d478002a0801f0d00286c804c03ec940042c5ad08007e08000df414894802c06343c003a27d890002a08048550048b4801808067c1018d14800e080058109a7b080e805fb20005a08001b70096e4800e02885000160800223018a7480b4021b4c03b404190400a49597f4008e08030230008108054080080501a3b8811a08051790004ec80487421ac00500801edd000ddc80be080028300e0b880ba080137b00c3cc805001c1bc0036a816d80028174138001a08004fd00a18c800c0917bc000c0801f97000764809c01b854005a79883800060824dcf0005a4801c086569f00009c804e08037f105674881ac08023a7000a7080b409cea8032e080fa990002dc815608001fd3d66e080f808005290f3d3080821933d4004e08005931477b08012080005904da24800208005ad1b9158802a0908e7700002c800a0800089021780802608101870001f4800a,
  0x80c1bd00089c8094080c211000a1480120800427088410800e0dbc4c00460803cdf00049880200809a7f00d6a8819e334c040006a99120005e3277440092080153d0164c080040d33c800aa96446c0054080742d001afc80120800ce50db7b8801c08001c903ca20806608558fb00003c801408011e72db84c806610001cf0bf96080641a8c38001e080187d0015e4806c0804c21000fb4824208019330085408100091ec0003c0800dd50287b8801a093508900001480640abf54015e080018d05087080d6aac2a4036e0a97d800660601f4005e08000590800061219781011a08018ad012b4c80180808dcb000fe4803089de040014070cf4002a2c0a4000120805449002cbc801e082a72b000160803a9a932c0036080510b0024008018774c30001403e7b80064904260006e080d2a30022b480840802f09002fbc82e23452c8000c0204e0005a0801b590010cc8076,
  0x801db700d624800a0800f430020d08018080002f08000d389c3a1003211faec002208024bb00937880180823597000b88802463bac000420809a0f002fc480320e6608000a20c9c400060f5f28002a080155f00f594803e081412b0000f880580233580008573a78000a9093cc000e05f098007802a65800580813c79000138811408398e7000150874a0802fa501ba5c80f008199550000cc80060800d2b0b6fd08020056e10001209e584000c324f5c007e078268004208523df0002148004084ff370002c4802c08002d7080033d01d84d005a08106c9000920803c080441704cb988064bb40a000080801a2f12bbf0803612137c00220377a0002a0802fb300873c804a0809ef9001258801201a50c00460800f5b2aab188084080085d05e98081440800b5102f2c880024c034c004e080008b08000b5b6003900480801307031628807c080074f627bd080c808062dd0136c08388081609f001530804a,
  0x376ab400d80800bb70a3a84810608001fd00768081980800025060db0803607098c0008086dd4004c0805db901db44800c7649040044019de400de01ac2001c2cec08400ac0a20b4003879a03c00160805b49002c88800e0808e7f00a8bc803008099ad0003bc8096031cc0005208000fb025aac80062940f00054080b50d0067688056080280d02419482ee08002e300c3a0803a146ab4005403204c00920806fa30014e080820804fa9000d4480a408002ef120db481ba1f97a00056a069b4004024e8a40024086f04100003c801e52521000087d90e00022080427300c99c800808001c1027f4c801c03687c009004191c01dc9d913c002210002090ca488803e080122b000dcc8072375f9800280800bdd274c6880500801f390244a880060826940010a2923401400801051001f7c840808038d500258480a80803ad50019b4803c,
  0x68cd24001213bd80001e5cb7c4002a069a50004455d16800480812f79002eb8800c087c919000040802a14359400360804ce100260080040800f7f007e488042022dc400500848c730002ec805a176c2000f008006c56c97c08024080a42100c9e8808a5bf55c001c08029210008ac80026e72f8006408021f506d4a0800c0800029080051b06aae9010837f6f8000c09b460004a0c9ed404867c900001b646fb0400040801a2f023ff4807e01d970000e07cb2c001c0800655002874801e080068547cd0080260802b3d0011e4805e5fed28001e080565d00135c807e0809deb001a40805a276fb4000c0802e6f03ac5c81b008007610a6ee4808c56ff24009a080c56b0001988002080091d0023b480220246000056641f54004ec824a80046082c10b00008480840e6424002c06d8f4003c31b304025c081610b00057c80b0,
  0x800d0137815c84ac080079f15dc84806409edcdb00000c801ecf7ed8000e0f1dcc000c044c74006a08000f1042360803217ea4400ae080010d0f5fe08028bf12700008080dbf70002c0801c080524b005b68803616721400320805e69008a88806c175ae001060801d690c144c811408001c90a7cc4802a08000c11d5cf8800c04df40001408132f1000e68806c75eb4000761192d40048080109d000f6c809e08006fb00728880641098c0025208004b10135e4801a852cf800ae084fb4f0002d48012080c1010001e880120801b2502bdcc8040080044900fb6480080ccf34005808044d70030fc80e0133624034612a0f8001a0800151156a24800c0df46c002a08031c300302880060807d1d00be24800408196ab00048c8032080179b03bc60802e0941e9500002480060800199a7152880060a880400500a4fec024618860000e4080199304440883ac08000495a5be0801e,
  0x8036b9001c80802008002dd028940801e08000df080012503a415000408016cf15e304800c20531400a208010fd010aa08002a14cac003a0800df3001b18801ab50994004608b938003602ff34006238939800d6080060d01682484505cc94c001e0834915000090804208092c5001b0c8068081a07b0007ac8018080107b3d6d2c8010080676f00035480180599f400060800853169fb0803e080340f0009c4802a63bb0000240800409013a488006081e1210000a480580800bcf004a7c832a0800a7513e798818e0801cb70016e4801c08019c70335ac8056080f55100299880400800b9b00c58880180800dab02c05880567f8e8c000c080843b0006f480cc071434001c08123dd00018c801a0303b0003c0a7518003c07ff400018081367900061080a60800c6100348c800202134000406366c002e81edd100182080025f07521480043a4b740002080bd71008660804008248e3000120804e,
  0x801af3000d88803c0939e0100001080420809c2b000f8c805401c85c0100080028708003df00b3c502e808003fd3bc2a480364e9438000e06806c007e021d10004808169cf0000a080b801cd10000e1ed904007c0c5ed402d61793d0007a0645dc001e3000002080008bc04235401c08002a51a9b38808408000d3569dc0818e03692c016c0800a7f2d249c805c3f130400540800eed0076b4800608000ef015be08078098290008803912000028cee640030475144004008015bb013e3c801417e43c00460801ea100136881704971c800ee1676640276080015d070620815204bacc003408002ef1e3ffc804808691a300005481320d84e00006b442b400140800dd5003244807808029030019c4801e080044f0c6dc08166080006108000950ffffd018e106b98001605130c001449d0140042088f431000100800c080028313553880180441c8001c,
  0x53b7c4005008e8f4001e080055d00f14880c408085d30002a08014041278004c08006c514b86081f2080114703bf64800e0801e010015a0812401d1d8006872f2f8005e11b44c001a0735f8019e08013c3001f3c81ea04705800244ab680000e6de0dc006607caf8001e028cc40064080012518c06c803601d3b80074080020900a7c0801c08002a1005d1881c2080ebb100045c824c080006b08000831c93150180080013708002e7077b750096080015100aa4080146dcbc80004c99150000c080161500106880aa081ed15000244803c08004ebc6a6c4805e080078b0045f0808c0806193001e58800a3596dc005608003710042b88012080885100064c800c0289c4004e63bbc0003c8777180124080009d08000e5036d8103060805fe700041481520974bdb00001080705b827000080f3e20008a6216140034080bd6b0002ac80120800a3d0a80c0802632f74c0006,
  0x3c8e80012046fd40020086987100017c8048074314003c04e98c005808028df01bbac821209e7c80016559cbc001e08260a100054080b60802db3001ef480b230657001dc1a325801a402635000180804fa900374080160a5f84003008013af1e276c80ce16d0f80064087e8a700003080560714dc000a2e66b0007808001bb175ce08008080dc9d0011b080942215c800fc0801d5300183080fc080096ba2c2e8807404bd700016804edc0014087218100007481ea0800d1f06d51880de0c206400360805683000cc080060800139016fa4801e08115e70001c8804a0802d07001664802e0802d3b0005e880ea08baf97000024827621c9480002db220c00120800e2f026c2080100800af1032100800e0800d6900117480061c23b80012080017b082edc805208017a515dcb080fe091e82500001c80840801d410054ec80844dd49400be0801e3d0108188042,
  0x812fe90034a8800a080175d00300c8008024ebc002a6eb310002a02d074008201d6e80056082754000a0800251057108803c0803509000ae080ce50f50400d20800c9d006b6082080804307001c50801808001cf0374a0800e75f9d4008a122d70023802f28001f40f92c800d60800fd3003bf48026080016700b0e08028080468d00a410800c202db8001a083f175000124800606ab38009a08005e7003d8c8072080586f0020a08050a3d9c0004c01a028009208005cf00286c80720787a0007c2f3478017a08009e3002ae4834a01cd20001008000970800233034201000c08011fb2497f880540803d73000fc08012080090500f48c802a120468010a9d9f04023e0801ebb008e988092066bfc003c080109100ad5c806c08052c3009d84806a030c9000c20801a7b005efc800a08016f9025188806e080f9b90001fc80420817071000158800a080394d0013d4807e,
  0x80f11500030c800c043e6c00c6080150b068178801e080013d010be4802a0801051009348800c080004f08000c72b5241001a080092503442c8076080050bba47a0808434b8b800b608012bf0024d480fc35b51400b8019fbc01c408003a15778bc84f808568f70002a48070080458f000a7480180744e4001a2450780010080260f0387488002c5c71c004c0824ac10000cc80cc09378c003c024fb4001e08023a701fc80804e080008908002511327d5402c0831369000404801009f18c000e629b90001e55606c002eb923c800a403ae10000a081cce5000aa4804403e59c001c057774001298e698003e0816fc7002ddc802a082e6c3000478801c08000954c4730800208072c700566c804e08318b3000050829e3fdfa4011a0b712002c40800923002aa8803c080002f17cbe08140080034712c320815c536f68008e0800301db513c8012080eb6300514880140709c0000c,
  0x80092f04d0a080a2020604000616bb10000e086d2eb00002c804078f1ec005a08000fb01188080320800c89005a2c81420800a3100340881b26cbd34007e4fe098004002ed5800260eb3e400161ea5c00072080024b037494805c08045110074a480660858aab000058807801a9480204081ca0000a3fa1dc034e08000df9cd8f0802c241cb8002805e2780036093a2e100000c804e3a188000a80801cf30953108020080092b001c70806c083119f00014880700802cff005988801408004c70057d0801e08321490000dc80160800c0702ba28801a614abc0016080804100dcc880500800acf009178808404c0a002f4072ef802040802d4301dcb081da08013ff03a9cc81ae080268f002fa0801a01aecc002e08bdd0002c30e9c800100802e5701a47880081ca64800220806949000354804408016d9000dfc800c0802353000de4810609f4b9d0000188006,
  0x1f4054003c08132cb00031480880231b40044080021d00f2b4815a0406b003200800d8d06bf5080160807ef701728c802a0ba2d000261d7e8c0004080443b002964800e08000c7cee34080340591780248453a4800060800c9d0049fc80280800b030e50ec801211e128000c080ba790002d08026470204002a0814d53000f508022122b8c00e60dad800006084025300017c801808000ad1e58cc806c2e0ba402a4080766f00a314800640fcf8003805520800400800f5912ea78812802b0e801ae080006d080015b096ce5000e080012500e72080240312b800700800de55673a880420841a3d000084823c080bf87001e1481ec94264c002a0802ce1003830802802664000120800d8104fc74805608000ad05a710802204e384003c12840c001a08020a10157008082039dd400ea08086a700478881224a39fc024408ceb9f00006c8008505d5c0016,
  0x2f31880064061b300014080254b00107880460d9b6c003006eeec001408064ab00a064800a080057720d000800e683b3c008a04c7500010084cf000540b1a380030080002f08000838f4a0900e4998fa00074080817d013f28810e0800bb7022d1481de0800cf1667fe080ec082ad0100077880d23bcc24000a0801fa5001b908006384084007e08005a7414588804e3fb964000e41a070000a01e8f4006235ac2800dc08005e701d4c083b00801051024320802408001df032b18807802b688000a4726ec000208006850960d0801c08000ef942258800c190bc000f60801ea100deb480ce595b58008a080bef900041c801c08001b13e853c800c353bec00f008013ed1caf4c80560803191027a288084084a3d100014080360801f850f951480462290f800180cf0180020d662580016095e7dd00000c8372080045503e958802c2a8110001e,
  0x80317f027d74804407ba94000a09ab2c1000018804e08052bb0356c4801e10c7a0007808015250548d080149ee41800040800067061380803808000f10412d080340cba78002a080023b00a0d48018921fcc002a0faf50002c565028000615c3a4000c03ef54001008002390a68e4801aa13300004eab9a4c006a2060d0002a0835ee10007448026080040f1978d0808208000a741658c82461ed0200228080060700e2b080140803d9d001958808202040c011409eca0900000c82a2080abd70034b880a86056f8003a080089f0392ac80a210761000325b7b24007c08009070b17bc80086c5254000635b7080060093bac7000038803c0209c0004008001f3009cc0804879b03000440311d80084080025f0dc0a0804e0830c3d0004948132088fc27000020810008000130dff2080620801f97003c7c832e080001f080006b0a3e0101a00972400054,
  0x1d394006201eca0000608004a3b50f9c80460859ea5000198806c08002c5277fb08026204964003608023a7002c48801c08674ab00018080c81800007458650805a08008dd2327d48076080398b0132908020a02110013c0c5ad80048082044900007880e6081b70d000794812c13211c043208a8a4500008080d8080006503b150808e03d2cc002608006471015a8800408000e36a81e0803c08024c5000a6880500800c83002a388022080c8cf002ab4800c0800d3f7b357c80480800b890020c48030081611d0003fc802006fae4011402e91c0022080474d046bf080140801b65000f3880701652b80018080023b006f788006718fbc000608000174ab5008032080ee40004080065300bdb4804e0d3cf8007408058b5002fb080dc08009710024d880147064b0006424ac0800320841d5300029c83c00800925003014838408a2df900002c80d8d6425400b2079ea80012080164f0024cc8018,
  0x8008f90057408028080703301b2d0804209d801300000c84dc08033a3003f04803601bf6800a20fe134004607ba680012080329f001b3c810e080485500154881c208000b5080028d0a491d00a80738840162291420000808645000d01a0e5000021eb92c000a0801bef0081488038b14d18000408013450447608038238190001008506b100003080140800af10097a88012033fdc00481ef9d4007e0860d4b000208800c0987237000020800c080007108003f102b0d900580802b4f00163880080800377080062b00ae3900545ff8a0004c1c9b4800f80851b4b0000388018a6a4f800a808bb28012a08015bb007a64804a13dbd0023a638f8c033a080002b080058109c64900181c18c800265a12ac001cac2d14001408386390002b480661550e000160c1f2c008cd2ade401720800883005448803c13fd4000080311500028bba3a0001e,
  0x81fefb0000c4800a08001af080050b00f7390014021970002e3ba714000e7f5958005802cad8000802606800ca0803b2d02727c803c2f574c00300804d3300057c80842a9f54002a0800a9f06627081b00585f0000e128d94001e080594d002de8801008088510001f8801208024d9002cdc8048080201d03405c819a175eb000d80808b0d000320804808000834a5810800a42e7cc0012080352d018c1880a40813895000a108022024d2c006e08005ad01c0d0805208010c152164c80f20808f530003c883640805da300096080ea083de3d0001bc800808039a100753480dc837fe4000820aea4001c67b6e4001a0800bcf035668803603a09400883c7d4c0146080edf1000a00823a0a083400e401972c003c08198bf000b0c8048081b0050000dc803aa2a8a8003808010e7002ac8801c0800283080032b007aa100060808edb0001ec804a0b0500001c08030910a1ce88044,
  0x80021d20b8788038080179503cad8804c080031300a6e0824e2d312401c00800053362304807a08007c3008930809004e730002e0800a21055e24800208013f9010c10802a60b87c0028080026538916c8062074438001e049b1c005209255510000188018080016f00bef8802c08001a301250080823c59f4002608322cf000050812611749c0268082b57d00012c8048019704008a08003a9038130808008002230141d0821601d37401f002f1cc0066080040703f3188086d870c4009a0fcf78007402a310003c057b08001008000bf0153d88096081c4dd00038480180800445011c1c8006152430001e08095b9002ea48030336084001e080283d000c78800c0c03000032194b640004080ecc9001ca480800800fad00275c803008b081300001480b2080332b080370800e080006747146480e4080319909d7ec8016080036d16c44083800808bbb0002c0837208011d10030d48048,
  0x8fba7c002408005bf0048848006081023b00036080300800617043680803808085a900b570800408000b303eb3880444634800022080028108003a100d4dd0078082ca9500005480180a7cdc007208009a93e71f8802424f150000c9c3fd800140812adf0009b080640844261000078802a080d43b00042c80380803d3f00b354804003a44c00bc1acad4004802a55c00460802653013c50803e08012bf015164809a08000ad0266a080060801d7d00180c802cc1d1dc00100802bfd0025a4802c0802173002f9c82d007093c009a01b57000dac670b40078466144002a0804445009d1883642b6bf0002006cd300010081a0050009f0803e08138eb002bac8004062fdc001808040db0010d4803808005c900a5ac8040080384b002dfc802408003059aeedc800e0585680064080cdf70039c080203662800072c2ec04001808006f1008bf48070723a44000c296c040006,
  0x80b9a7000234803608098150002708050080082100563080600832039000290809a1022040006040410000c327468000e57d98400180801655000cdc808e08001df3d99b0803e03836c00060c1978001e080060d00d0cc80221e6c78004e080039726721c82960801091044300804c54db18004209ed88300000c8014580d5c00cc0ba0dc500000480362170e8008406abb005c82fbda0004e08004490800745003775001a8ef0900022080422904d6c48038080ea2f0021dc80405335d4001e084216d0002a08044095d43b000028802808101f50007f880543349e0001408140fb00021881da0f604c005e0800e9513a928801e1b9c5400120807c1b0108d8803608000d3080023b011dcd004a08183250005688018020f68003a2e064400500806cfd00493480300c1d88f00000480223a848005b41d573800126361cc001c081d18500108c8068050a4400dc,
  0x800047136f508032080775f00026c804602616000685b1450002e09e6c40018080103d1fc104800e1d35b8004839a9180016953964002a01e9780014080016fa3a0b08012080f079001b4c83f004b49c001e453850000a080018d03a23c805408e68a9000054805a08001d303f3c0800e080934300091c80d80b759cd0000048028020ed4024e08008a57e34a8804e0c316c005808008153500ac800e0818f2f0002e0803c27ea0800f408006650036c080c0080062b176c4080360800b7b01a454807208002590be890801e0396240078a65b7c000e0800239014fa88012037b7c00b408000430800125099a35000c08000973c77b4801e78c818003a0800251162dbc802c01e52c020e08000710952e08008149d700046086ceab000024807e08022bd07624880120802875017634809205ff8000040801ab9000d08807a03dc4c025605e5a804041c6b50003a,
  0x801ea1006f7c813608002e7ccf948802a0800bcb0067ec804808018370055a48050853b4c000410001d3008784807a0806371000ed8804608003c73c9dbc801287c108001e08005c900b6ac805004a1ac000408b75710000848044b488f4001e0802fdd00d160817409fb0806540800b47045e9080d008095750004b0800e0fa774001c0800f95003c6c8032cff298004c080299b0b136080500800f174c1200800a2926d40042093355f000018800e097dbc002e080064701e750803039723000960803f3d001d048020080015b0e33cc80a60cfbe8002c080023900c88080400840c1f000300805453cfe800480801247107d78808c0801d7b09a870805a08001cf009b5c8010081165900021c801819e7d400a40807ded000964800c08006ad08c5dc82380d0dc4060e08330fb0001c080b808017bf0ab3f0800c08005e7642858807e0b250c002c0801b651f9174801c0802e5700f78c8044064dd4000a,
  0xb09c2c001c083c24d00003c80320446d8001219d56402701e23cc058003a0d4014c0801bd10b1f14800a08028210020e88008528fc8000c0801931198cd0803a0f32dc002a0807e73006558800c873c9000140b3ad2f00000880040c21600038080161300ab10800644eae4002808058df000564800e080128f025ad88022080033d01527c80025d0070005a6f3c7c000a01add800a40831e0001c0802e7f000b58800601dcac000e01b5c0000a02043c00480800115130b9c807e080017f0475e080540755880204033bd0002c33adc8010808396802c2b5ad8402f608030df01cfa880303a5b38001c1f4e80003c080ef9f0030d880020848b400e8080008b01b6cc80123d2cf000c208005cf03680c807e251c50000c08051e3002ae88006b52334000c08099d70008fc80162643a80062,
  0x7779f003900800dfd0cfe70800804600000360803191064e04803c080222b00124c805408003f102b89480ba5ac500014a0824dc30000c4811808032c9034ee4809c0814be70000b48264080f1a500069c80b40369b4003c080021d0ab2dc8006ba5cd0003e036de4004808077f9001bac801208007db1d01a0802204b354000807a21c00600802add009f648028080317301c7c4808c08003f54aaff48022080031d9f7320815c080006b039be8c05ca2ae700078080189d062800806c05e94802500e38f800060800fd308139c8128080009d0176d4805408044ad0029e48046145b48007417b1b002d408008ef00dfc880aa084a89100010c802ad66dc0003a080025900a044801408213fd0002b480060805a1f002768803a0807c07000aa4802608029f30691188022128cdc00060801c090d18f8804408005d501af80808208010a50179ac800c08009f50205bc802a08038d5001230816e081855f000ccc8068,
  0x8062950007708052083db9b00003c80c608003014bf8a0801804f41000f00800ddb007c50811a080008302f25c8056025fd0002a080e17f002e6c811a08006d9032e18805a16022c02b80801697002b8480fa08259870002d081941f8fe801da0f4f0400187aa424003a1ae9b00002080848b0031fc8058084b34008a08002e704c578807808f328002008005ad06632880220821e8900036c80180d8c6c002a0801229000e10802604edc4002e08095210017b880440800d8d005860801008037f100f6008018082195f000390809c2d7bd800660805b3d00038482f648326001080811c9b00067084b0080006b022190808a1a12ec001cbe5b1c00020836ca7000460803a08014990013d4801808001010556ec801e0323400044080010703e9688066752aa400e8053fdc000e055300004610b8c40020d462dc0012080be7f0012b08034080074f6acea8803c,
  0x4068bc001c08593d700003c800c1c7db40048080631d00a47c807e084c421000078805c0b6b6004260264f401f0080007108001990427d5002c153dc400580800c730054b4803208023bf00425880160817ba30008c48068b502a400360e37e000103d9a400078d2417000a2308f7c003625ed2000360804faf000624801e01f63800061064940078881304006c0fc63c006275cce0000c0805341019af88030144e48000c2856b00034886c08005608004ff00698c80de080139d1f3480810c080d217004b78808a08001fd4f58f4816e5aac3801f8101b3802c008008dd06d378812c0800773160af0804c0c3378000208a8f3100006480760a5e58005429da800026083504002215dd70004e084364f00042c806008263b900051c80381b2af400180800a9900d3dc809a08099f100d74080020800bfb793db48036,
  0x8015250915d0805808000c110d6a0801e080a9850034bc8012080098f002640807a0801357073c6c800408000711492d480b4080033d015f6c808c084e4f700021480a608006fd0106f883b00809da9000bc881720801d9500609c800e456518005ad890f400040801a2f01ffbc805a197dd800780555d8003c2541c0007401b5480036047f5c001002a1a40096080815f0008a081040800be101c568805203f5ac000e0270e8000a23822400440800e270a233480460dca70008001a27000120811cff0001c4808802946c00120490f80062093fd7d000014809008015171fb91c80a008d4591000084801a052300009008123410000e08058052b9000780bcf400062083512b00017c82bc0801543043cec820609816800ba0805fa10178848010080131906e42480840803dbb002fdc8002046d1800ba093de1b000014801e02ece800520310d400c8,
  0x8035170747e48054392d0c04e808311f900005c827c02c18c0016080015d080023b016b0100240242b800660800e71003e1c80bc081215700043480400801b910013bc8006080199900b89880b60317a4000c9cedc400280822aed0001148038051ebc004c17d9cc003858af5c004e0804b250004008024cc2ee80054080043f013c10803c037a48004073720800a80281b8003608005e700fa44821207c5f8028e01df3c0112759228000c09b2e000a41aca68004808002d701aba88004506100003808018070027b0805a0805e85021fd48294080076d026a3480be08405590000788030c5c6b800721cda6c001a410a40006008037a301df0080040800175080017f0722590096bcdbdc00480b5194003e0d8ec0008aadc17c000a5a430800a256595c00143555f402c49efc8c00160556f80014,
  0x8003710790b081b20807beb015974801608139c9000ba0800e130c84000c08009f7c48bb48034080074f014afc803e0807bd3001598800415bac001e65bdafc016e080001308000ad17d3d901bc0805c330094e080e6082f12b0000ac803a71b3e0004205eaf400d40816c490002e4804e0806f1f018cc880040800065080028705ee910048080df69001980804adb37ac00220f63480060c8bb48000e072fa400120802e0300c3c8814209975c03441705f400243b2fac004e0b1b061000008802a0262e400280673d4005013b8440054258af400660800061721000803c08002a5124828804602edc4017c080058100463c80721b532001140800b5d022858803606dba4004e08012b304f690804c01bd38003c0800ceb0275a08048627a5000680800665010e80806a08080ad000a8c80360801e4d0107408026a66bc4002808019c708ec8c80780806539002784800c,
  0x811c3f000a3880360a8822f00000c8020081f84900094c80540801a7d0046c4801008001f3392cf4800e03d258003c050860004c0801ead0e4e58807808020c30979c8802a080509300410480840801bd70018b4806008001375783ac80da0800a130932f8801804f1080070080006b05c9288332034fb4029a08109d50000e08004080035f008448804836b418008ab7d3bc021c0803aa50004a4809c121c1400502a8b6c001e08a2aa50000b8802402716000040800a930064f8803c0814e5d001260801e0801565015f248002080aec50008208018081653d0011f080120803c7100cf748030639ebc00a0146d24007202a94800380e5538002a03137c047a08058df005dd0804025b510007e08523310002ac800e0848f050000f8804c0802f7d004fe0803808094e100107080cc9e2568008e080084105efec80360800aab00207080421973dc007802d03c004a080201d01fda8816c,
  0x81853b001e3c80120800b9b3d197080380306e0013c0612d8008608a6f6f00005c82b8080c3bf000dac80ae036d90002216c26c02d2080007f08001cf09e4f90030aaf31800223fd044001e1dcda8002408003ad00540080180800427ce4150807408bee410000388036080ec1b0005fc803a080202705ad98803e763b2c007008001b75b374c80b4080048144d2dc8038020bac00400936f81000024804408010bb0e0854804c0800aed013fa4802a0800f170b1c60804a080021d0131d481ae1655700044080e71f00137882261d00ac023c85a33c01201162ac02a001e344002e0800dfd1a5d88800e7f16cc0012322b28000a6a559400425dcb1000022c06b4004808810130000c480a623a3900048499f80001e0800a6300198c803c08009ef923934806608004552f9d0080920d5b5c0040080011b02a90c808cad4f5c006c0291940022,
  0x80002508004a306e87d000a0803acd027c00804870aaf0006e080a10500057481540800b111f709484c4080116f0198dc800417610c002056ca340094876ad400e6080812f0034d88046029c4c00240800c6d00591c80ce080034701286880040800eb90011708038263a40000a065004000226e948001e0464d4000a0d5fa800060800e5d20fa84802404353c006c0a830c00300265d4005c30158c0012080005308000bf04e9d100c616a71400b40802d3b003074811809c894010e0800035068f7080a408070570004288064080531501d3a0800c08027b90c8b08809610e7ec01b608003d700405082f6080045d005974801203cce000600615a000c608016a9003734800c04a65c000608002a10072b080b209080400660c8dc0000e0800a81306bec824408003d102322c806208006d9002498802e48e6640006080ea71000ab0801a0ba4b40064,
  0x1745580072cf98f400124a17e00078080006708000ad098cd10014080c49d000808800a41c574001206405000ccd9ebb800060ff65400180801709269e5c8054080c41f00093c8014080052901e8bc802201b3d8002a0890be900006c801a081ef170000a08012460d1400ca080035f2430d8801e08087470001a4808406da340024080048100d44c82c079bab404ba920e38002a0804ed7004764801808002e31f42ec80140800eb104444c805a080ca2500275880160800af3005c1c804808001672cc124801a5d49e800160806ae1015b1c801202d58800060800017080004f1190c5004a067a18005a335d0400484af204002204f86000b4080e339006fa88042184ee4016a0528e0002a080016f025154801e08003590197508010080031302715080328036bc000408002c505405480142bd36c002803714c00960800371080041b006121010201a6c40104,
  0x80005309749c800a08548ed0000308020080028300a0f084440822e650000e880b203bde400120807ced0052e08024a484280018080d6e100565880180801f0100a1e8806630ae0c003c080c0f1008d6c80628771300012080071f02f7c4800cbd140c007e08527c30000e8809608011ab000e6c803c08001c908009f70080e500480815589000154826e02407800140d5bc0001e063d64003a2c2ef000180802969017fa0801208014590039cc80e648491000640800a6f042678800c15d7d000120bf3940048080046902dccc801a080440b007f5880b8080ed37001398805698b28c0004082413900087c8012080051500cf60800c05a408001479b220016808002bd00aa3084865200340016356598001e080254b0dfb6c81140800fd9027984809e04b54800ae6c40fc000c7b233c00b208005cb00eb2080200943a000a859cdd00012c8d2140082,
  0x8107fb000110802407458800423aa3cc01080d335400f40802beb0035948002080431f01f0b8801601d3ac002047026c0054080eb39000a1c804c120bf4008c0800f5b00214c809a0803995006e1080cc04b3d80026080157f028ce4803408201fd0001bc806008001fd011a848054080116f2f8d1c847408008693259d4802a0801df503f72083020803bff0007f4802208019b50287288002080096b0434cc803408000970a6d34804205b698000e08009e300714480123f66c800780901a47000028803008015290c03088010268938003608093b50018fc803e0822681000730802a0802fcf012cd480481422ac0006220e2001186ff45000780800059080026b041641004e08061570018cc80020b0ea00064080060d219cd88066080025106d20c80c0082a3fd00054c827e08014cb234110806a27de3c0038048644005e0800f4f09cc30801a092091d0000348082080038b21a4e8801e3a96bc002c,
  0x24bf1c010e14b9c8010e080028d01b7748158080387d037004843e4478c0017208015b501863c80722f7a68002c024ee00082784b0c0036081a3530018308032113da4001e08003c7004e50801e08020ed00237480100d092c00060800b1514878880386ee0d8003c0800095080035f0350c1001206fcc4004208002650e876881c0064f08003c2c316000140812ec50026f8800668bfc4000408024fb00e58c807a03371000407d847001b24e45ec00761000013150ea0860e08032f90025e48040085fedb00006c8018bd91bc006622ada80008080007f0896a88004080176301e27080325f0c2400060804e9b009d008010306660003616b3b4003202263000289300c00014080403f003e48801003c37800864c8aac000609f020004008002dd004da0808c080536302ef28801e08b9abf00001c8004080246b00372c801a,
  0xb23d0012c0816325000278874e04ffd40012d81ab8003808014b704f9a8800c08003050798b080040800427003be8800e0abb2400640801db300ea548020672ab4005e0801e950014b8807e13be4c000e074ed0005808021f104f620803008011c50012c080cc0549a8000603d55400200c68fc003c08026d5003014801c5fb2fc00022acfc8001c0818fad0000f0801408749c50000288036050a1c001808000bf0158148538624b6403ec5e705c00fa027f90001e9ead8c003e0803b5904508880220396b4001208000f1297ff080240f78d800200c465800660f2aa4000601d5900010080060705865080300806fd300045080260801949006bbc801e198bd8001608017e10025a480140f079c005208015c500333080e403ca680056611044000608007d30031d0802434ca38005a080203300602c8028,
  0x80051705fcbc818a0803b23007ce08102080226312ccb4800c02f61c002c5d67b400520312180002085feaf000074808a0801cb700ebf0802a023684000c4adbec000a0801639001f508054081dc21001098800642ca1400620fbc08002408008dd3bf2f08046080326f000bdc804a0d7c50003a0fae2400020d6e58007e0800a75021284804208008ad00a44880b8130db80758080069d04059880041cbb10003e0801b59204c1c802808682c00260800b7b0040e8803a81e19c000c080107311b20c80420af8d80038080404502462880460801f490d9fec80b0088038f00008c803a1a539800022fd60400a808070390101548024084244005a0800abd81ae88801c08016eb001dd08006153594005c0b70ac0018080010f03ea34803608020ab001b70806a081a11d00009c8012071f28000208009d90025c480542ab054001608049e10029408068,
  0x6954c0188085c2310000d4804e081f6ab0000e0808e089d84005008007cd0087ac80041d760c0018081dd59000a7480320800a811b2e58801601a994001e080138119986080180801b47023fd08072080279b02283c801402cc740052664c800008055a300046082e1b90001d4808002478400f408003ad007434808608000a30efff080c0128ef00582080169f00157c823a06fd88005290b844007a080091d008c60806a0835c770007bc801e0802983025e90800e08110f50015d4802808005ad01aeec8006080cf6d000168809e087a0e70000c4800a02e0c80038080007105b61880401d2278000c0802735016080804a0809287000a0c8012153b68002e0800859025ac48036080009d6a8000800c0803eef01513880780390480008c975c8000c080012501a6f08010080096b0028508030b479b0000e0800dc772d5a48016040f980036080152b00188481e602b530048e,
  0x8001c1d06b54803e080112d0035c0802835ccd000fc08000e501f0f881820236b400060800d870e762880184122f80054028bb00028acc8c000c6a6c50c00080815faf000134803c080178d02cd5c805208003f5098f5880363c2004007e0800029080032b2b52a101ee0844de900003480640cff3c016888761c001a082a7ff000118827a08006f77b45cc80621ac440004207985c00428ee1e800580830ebd0000a880380830e41000268805e025c4400f00801ac90013bc803e08006bb052d80803a08006b912fd44806608007bb00aa4081823942d4004e080a65d000b20800cd5b768004824e368004c05736000540c310800480c51a8006e01d5840018080002f05566c806655ab9000641263a800440a67000168397450000a08000430800269086d55007805bd94001e086316d0000308092081a9f90002a4833008279050007e48250,
  0x80dcdf00023080520800119023a54c0603add3c003808005153a4264803a0800bf50023888020019b5800fa057cb4014608315cb0001b883fc02ae90003612020c00a608007374f6cf88200080007f3051f8802e080040f00e79c804208b5339000018800630bb8c000e0800b51007ed0804e5dc7fc000c08095b90008748022063408001408075a70087108046082b2f70000cc803c027b7c0042124b780042bd252c004a03739000820fc36c00c20800db706de08816c08060bb00dfb080c629f25c00a408174e5000844803a08003cb0046088050080092b2ac90881b008020c3000c98821c0802ea50015d081000804f070004b08030080abd70007b0801e05bc44001e041598005c08000b30578008096080193104ca2c80ca0801db702fdc08044b5f388006408001eb059970804a080050b44326c82040804ed1000d34801c0670440060080017b0121a4804a081595b0001288046,
  0x800685010c688018080f3d100112880d208008db001b84800605fa4800420c1614002c36f2d400182e987c0012021278002a0806ac1002c84801c0800167271cbc80a410547c000408c3a330000548038b1e344007608086ef0006f080420b15ac000c26997c008c0262dc00220558a800540822e3b000090800604830c0008088404f00007c800a0c0c0000420606cc001a088618002e25829400c016c5fc0020b4b24c0010080017f08005ab014ba5003608003297f2de080e008032f300436080480811baf000190834608006d901838483200800d3f022a8480ea0801517061450808e0ec994005a0703e0006c0810c6900523880500806f2f000458804e08010af4d7cf4810601c440002008008ef0326808040a37d00006008026f508d84080084bfe30001224ef14003408023630e226c805008003b3126974802802efbc0062,
  0x5dd9a8001008021b301ced880ea08364c00440f8084006601a1400048081ded3001690801cace738024e7f9c94002e08002e300eb80802c08001bb66f1b881de1c68e40048080144d00b8d4800808005290123f480222c920801e808033cb008d888048212188003a0980f4900000c80a2080023b012a5080e008008db018ef080cc080341903696880341d6fd0010408026ad06f5c8806c08018d7002ff080a608022f7004e24805a08005f30086d080144f03e80016080139d01bbac803c08001eb08008ad00a5b500268eb0b8005e08001b126409c8092c87c980064085eff7000150800208005032c8c9c808a2acba800420a6bac00d608005d10071888060a0b58802060845f310000ec834e08041210003a0829401f6880004080015100f9f0803008009ef1e9c90803603a77c0054080007f0a9be48060819834001a08007db0132b8800408005275d54c0803c054d380018,
  0x8051a30003c88006042f2c01302dbf1c001a08004c708004fd006ec9002808b5295000078801408005c903737080cc0805bb101505880180816f390002388078049678012602761c015a3f1728005a08001a31063a480b065c44c012608012b9001e0881ce08013c33865948012498c0800ba4740a400069166a8009416f290001e0b6a0c002a08481670001e0803c080179b0a4538801e081829300029480141a0e64000a26aed00108364ce0004e080250100bae4800c0800da300885c80607ff47c004a05fdf801804d5c48039008274a5000118801ed776d4008e0caaa000600296a0000c021048005a0800443d9560c803c0801183061134805a0810f750025f8803634babc017008709870000f480421a2f280010080026511c41880540803f3b0282908060080775d0003f0804a3fabac013691fb30002a5f4e34007a,
  0x5b4040032080327b00f998800c08eea83000040801c08004eb2743f8801a0804c73006314801612c7f8000807ee480064080003d24b6d0803c08017b9000978807812c37800b00801273077db8834808000fb0ae59882520d211c00400831e6d000144800c02568c000608028130683d0803c0801f490010688014080130700131080301012d000ba02fac4006a01f2480012235fec00ec61ac8400241b9d2400340802af1001b0c805c6327ec00462ca468003c0800259011100801e051b0400620802a8305c00081781703d000500801d2314bf70808e08013af00f294819e8b00980114080004f03f5708360924930001a08003f10038cc8054080035b0264dc801e0b7508000408693d7000210800202586400220909ae9000018802458bd8000080969771000010802e08010f14aef74806cd1b31400fc0c8fc400f0080016108002a104218d006e,
  0x800b510629a8805e082f5bb0000cc81b608004e1073860800808001c908002cf007f3100480f0700002e6838a400540453cc00920803af300b2a8809c0805bc9000da08130080009557b64080c80801115003490800a08006df242dfc80900242f40048080f269005cac80b001d27c00b4080aed10036c48138034ba4009608039bb003748804e5eb6f40172185ad8000e92662c0012081836d0005f8801e08080ab0105ec807608007cd0230a08078080e7cd00357080ea080092b03d764801e08011a10011a0806c080a11b0004f880d80808495009bb881b839428800a05cdd3802b8092bb810000188014100002b10e290807608016450a76f48024080044310e63c80e00800fef0012bc804808001e704165c804208050e3002198804e0806dcf00088c8040603a5c001e080025f0868b080443ca98800221d9844004e080123101bca88014080058f00e1e08096081039f0002ec81245bb7d40182081cde70013888016,
  0x803037001ca080060801c450251748064385cec008a359298015c080141b037c8080140907b37000028802208008dd002e5c80140800fa3001444803638fa8000364d46c400300804f6700583480123d30f0002e15ef3400120804eaf0058b0808a0801d23003c3c8018080266f02cae48056080069d0dc1e0806608077a7009c4480523617700008080060d003860801210001b10b22dc801209c0c9d000008804cb9b5c00054080006d080011b027ac9001808002870398e880060800a3d1f233c8038081150100031c80b406f7e4002e080037308003d101dbc90026a4014c002a085b8800e4080316d05aac080b408083b900059881c2d1cb64004c103fbc01709335fc011e79db20025abbebe402740801b6b02649c80e0057e74003a0804ea1016ad0804e08043f10032f4802cdafe24001c0804d5103e814800e0823e57000248803001f9e8001606f6fc00124545a80008,
  0x802e7f00867480580800139018d5c800608034f10879f080500657100078200f00005e0815fa7001104802a08002f935bdd0803e0f73cc0046c67368042691e564046e080039708007b50054c100180d68f000440806e2900a208805e0801c8100a65c80067407c0000e12f7ac00183c60ac00420205700030118c10006008088850010f08036080191b1a7a4c80d0080510d0148d4801e01d53800262492540006080e831000790801ea3775c0024080a6e70018ec80360a07c00046089cb6300009c804a6c51a000700da3400026080050b020d2c802e0e8068002609a1d400160391e000380b4eb0003a07970400320800c1103fce88006117c5c00c47fa88c00980253f40604080d7fb00404480bc080045507583c800408004631adc848006080031338f40080780334500020080091d001bb0809c08015d7259898803c,
  0xddae000ea0802345000c1486280804ecd001734801e08011e746e9c0800e08019b5008c6c8012080085355ee00801c0801d530174a8800201da2c00c61e57f8000a09a254005453049c006087aa64006cd8c054000e03eba8007e02ce24007251c838001e080161b001e4c8010080578901ccbc8096a912e0005c20e97800ac02ac3001280ea20001080911839000010804808006cd11c4e0809a08021dd0334d4801e10b57001dc05514805401355a80006041144004008010c1000d748006080052902b8608036080c5fb000414800c0dc014000e33e680001832f1500028080521b025200802c080e40b003808801008006f126f8f8800c8e977000080553a0007039828000180841d730001b0803608000470df254800c08082610005dc802a2139d8009e542f2c0004197a9c001408012af004d848060,
  0x80841300ba0c800cccc5f40014b225b4002a3eacc803960896bc3000104800408034ff00282c803c080226713a34c80305d42fc00087c982c007c080102b05e644802408000e908002590aac95003608011d7000f60810e1a049c000ecfcfc8004c08007790921f0852208005290056ac803206c338001608001bb024c0c800c0814b0f003204801a425a70002a08899a7000064801672f750005a080365301c3bc803202718800460ab8040012080001708003972eb829000c0802ba506df5080025d2b4c00760800c110037e0805033dac00028083664f0003f0800c080067f1cbcd880ba5bf11c003c17721c00080492a4000a080055703f25880a408037c9009b80801c080177b004218803208007f700457480360608480040761658003e080161902059480580f19d400d2af0c98003cd88250007e30f39c00620800347159c708024092fc80084,
  0x8018d1014bc8801e026ab4006e080032b007a5080fa08001fd039c8482c4029d9c0050080071f1fa9b480d2073ff0005201b54c001a0800a97047818806004bc8802f20804e8b026ae480de08004450038b8810e0250440134080914500ee54802a2f7e2000220ad3c4000808172b7000b44803c28016c000a08004c1042f00800c045c78001a0800119080015d049355001801f10c003c20183c00dc08008db00825c80503c0694012a08016690198608138029f7000ae0800611041784802c5f5084001c02fc4c0002aa5100004e197ef400480e71f40024080cd1f0004ac80c008597b500006485f408000a708002770291ed0040c314ac0072236ac00050080588d004a20804c02dfd800568b868c00100800a970473c4800c01ec24002601bd28000a08020770626c4803e0808e690039e8802a052034001c081330f0002048060,
  0x8044fb00082880060972af900000c806e0800827004df0807604d28c0008080265300440c807008014b10b657480800800d130018748012054e5000969dd2b4007208087590124408010080d28300282080483f903000260813bdf0004b4802e080074f0121f8801a080017b4c430c80b8021e4c004e051af8004e152b74002608047890004c08046843aa4003803f4ac001809d214000c84434c00160804b2501f23080921a07a40016080bde3002d008054147c48005a0851887000084814403e4fc049e0800c8900b5e08282af1a9c00200806869011b4c8090019f540024080518900073c806c08018670071a4803c099ddc0034080033700df7480620807633006008803a2c516400aa080336700343080280800ec302ac60808c097d611000028800c08003df138910800a04497c0050080f01d001bec8058080166d003174808608000b308004a901d901000a080058f67176c8012,
  0x18a6c400c4080092f031ee4800c2ae874004e0803383000e58800c08000c1487dd082f00800fd30018d0840c,
]

theorem S0 : RSFrame.seg 52065040000000 52065040997702 0x410400000110500114000114100000414410014410104104041041150015051055515411555455041445551451451454450511055151451451450510554450450550551455454551451415511411555541141451054454551411410051445451555551450451551454454451541551515451455515401441450451551411411550451555411455454455545551455554445455551455551454555111451445445541551515555455555550450554411455451555555410554550555451455455551515555455441551555550454555511455555455551551515555451555410511555055155451551455450554550555455455555451555555451455451555551451455541455554455551551455555455411511551555455555455551554555455551555455555555555555555555555551555555555555515555455555551555551555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065039991808 0x0 D0 7553 = true := by decide +kernel

theorem F : RSFrame.finOK 52065040000000 52065041000000 52065040997702 0x410400000110500114000114100000414410014410104104041041150015051055515411555455041445551451451454450511055151451451450510554450450550551455454551451415511411555541141451054454551411410051445451555551450451551454454451541551515451455515401441450451551411411550451555411455454455545551455554445455551455551454555111451445445541551515555455555550450554411455451555555410554550555451455455551515555455441551555550454555511455555455551551515555451555410511555055155451551455450554550555455455555451555555451455451555551451455541455554455551551455555455411511551555455555455551554555455551555455555555555555555555555551555555555555515555455555551555551555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065040 * 1000000 ≤ n → n < 52065041 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065040000000 52065039991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065040 <= b) (hhi : b < 52065041) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065040 52065041 RSData.cov b hb hlo hhi
