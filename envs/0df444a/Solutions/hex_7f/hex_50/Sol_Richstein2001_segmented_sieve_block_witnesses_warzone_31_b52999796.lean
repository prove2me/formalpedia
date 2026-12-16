-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999796
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:59:16.011596+00:00
-- url     : https://prove2.me/submissions/fae97cfb-ea20-4d88-8d0d-758524f0f8f9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999796. Every even n in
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
  0x804bb5017d7c80340a008f100000c803e08006c5007de0801808005cf005ef0802a08b052500008c80220618d8003608001b708002c5009e95000e042a10000ad119fc00d40800161080025f06e18d001c0802ccb033444802a080013900d0c8804e025d4c002408066b90206f48024432b94005408038e30149f480b408003b302559c805a206bc800740800287080055d00973100c408001e72c0bc885fa08042730003fc82ee08012cd00b0b8803008018a707a0b880323b81ec0010060ad4004404d744000c08010bb13e76c80240918ac003c080dfc3006f04802ab249c0002a05b55c003004c96c00a008015b5028fa480080801c450007e48018092924002402da3c0096080058f21405880300805cc30023988004080268109ddd08012041d84002a08033d3001e18807aa1d1cc00580801241000d2c8012080149905e470802a08097cd00084c806203027800ca080127d002c7c803c08061e100be44962a,
  0x8012734673308004080075700a278803811a368002a0836e8100062c800c080247d000c5c80420af371300000880220800241ab1f748026264e180048080048b36ec98801c080001708000430aff51005408001f70081488038080e9690007a8806609128b300002c808ab07c2800c6080077301b71c80a6103a4000500d0b20019608000c1080010d02d12d002a080119b0037e0801208008e1046e9c801e080020b01c5c080b608ec43b0000448024082644d0005748180acbdc4012c16c6840172080329907941081e808014cb054380801233349400280802291001c1480180606b4006089124c009c080444b0012cc803603c3a800ea0800c950594b480200800199083aec800a0807aed0015f080500490d0000a74a864006002d8ac0002073b9800528c0ebc00da0814665000b8080a0080007f080013d151141046a08039dd014194817a08076630002f8803c26c5000180ade000006408044d7002448801a,
  0x302d0002c0e5c48002e080f7a500015c802c530af40084b6f9e4028821bd7400de03835000be0307ec0012080422900939080380a4260017208042cb05547c80328597080054080550d00223080300c3230000407810800540800a6f6ad160818c5cbc9800b0080811d0013d8801c0804c6100a11080240800059058f38804e79d5d4002608007090c6340805203fa2c00120824ff100007880ea271f5c010a0c3eb0016208011f500dd6c8186bb6640006c0800199037658801045a5a800c8129c58015008122270005f8846608000e9080029500fce5001408003050263cc8028080011501d394800c08012290077048006080029300c570802c08026d5000bf8801c08022e1024360802a082b9090001bc804408000d302298480221be580004e083bf7b00027c800803550c001608000e523e1e881380800f5b0069d8833c0465c00030080276b03e3a08008,
  0x2aad80028080c457006be8805c188b3000780800bb70453408030847d20001608047390136ec8008d263a400645ece0c001e0803aa500ada0804445dcd8004e53bc34003c0803923002c1480600800b2300178c81124cdca0005c080202703ed2880180801cb50ae518802e4906ec001208001070511c880020840d29000154801608008e10d8af8809c08346030006f0806e0cd124013070a1cc02180827ac30001348042080138118f860805a0800071a45414802804d40c0006421e90001208019a308e26c802c3c1a6c001e080014b03df288514080157d23c61080086d82600040080092b0971a080180806f0d0008108020080d69d0066d0803c03374800346fdad00132080180709ccb4802408001b70292148042080161505bc20817cb395e801ea08007cd20aef48008080883d000afc802e2c43a8008a080044500342c801419cbdc0016080051bb82e408018,
  0x2b2cc0026080131926a280806a08754c005a080b303002778805c080011b08004cf013241003605bc9c000608009a3086ee8805a8e6e1c003a080841100036080380800a9309eff081020c6efc000a0334f80030080107900160880180801c2d003b588038080cdf1000398810e035b4c069a080012584feb8802c080081545881080240812d870000c8800409d320001a0800e3b008a5c8004080007f01d3648030ba666c0006335268015808004c1029948804604d46c010408041590013b4807e082282f00102880880756d8001405ec00005808006bb04797080140800b471116e8806c31e2f000280800277009600801edc152c0044284cbc0004081193f002124809208000a701ca90805235d5f4003208001c9008ea8804004e018006e0804b49016dd48096080078d1ba88080a0028bc001aa086d5c700003c85be0800061080006d2552110020080011b020a50802e081b8db001cbc800e,
  0x80351d0044ec83e80a188c00aa0800f0720fe60824c0800af3006cb880de080334100055480d8080753b0011bc801608029030007b080600800d69002eb08020080004f03877080520745d4000608468b300018080540807267000f488014b3d11001c81c57600084080018500efd8801c11f0a000a2188db40030098514002a080337f011418802a2b665c002402163c0060085c5250000cc804208001fd02776880688b9ac8004c08000b30ca260805a01d7cc017c0800a63024644805240abb0001a09ab4400180808321006fdc803c08886070001348154783fe402b80802cb3065e74800201b4b80018025df800280802773005ec88014080031d0265f0800a111c6c0068080a5e900523c801608000e90cf4e082ba080b57900226480180800329006224807605faf001ec08242ef0000a881fa0b194c002a089cb000160a8acc500000c80d40812a990006648028,
  0x80377f00364880427c49c40018080156700af5c803c309eac003005ee0c006608001df00e8b0804808193bd00018080cc08565a300004880380800f4f0ab08881a86318d800540803acd00b58080480801253003e10824808000bf080042704202101240ec2980032171cf4003402c3dc009c055ac4002a08006df0201c0805c081f83b0010a880160800a990063fc802608073f3000ef0800c0802e390279b8801c080035f071dc0801e1d49240038026e7c012611655801c8080130700708880f62a5524005e08002cf1191f08338080c115001120808e08004810034d4803008000834bf8dc801a089b100064080122901c3f881a0080d343001508803608005db022bf480042cb7ac005a01c140007e08000c704260c805a080021d0a55d080021e1784007808001cf00841c80160800f6b000ed0802001e670001c080c911004cf880060803b0301b4ec801a08005a7226718802208d7740038,
  0x3b81c00227b67b0004e08021d700dadc808c08a7d4900001c810008019310051e481800d42a404e808018ad004dd4800408007b500b2a48066080067965299880502a4cd8001e02dfec001e08000ad08000f1072141009a01f85400020f665800048145000044080079f007748809622eca400a608001f31c800080380800eed00acf0802e9fda94003212cf50006613c7bc006433d4f400200815205003044802e080007f027f608002082a4d3000484800c08090e90003ec807608011a70036a8823c51ece0017acbe16c03c621ad60027c15c32800286b8548004e08024dd005004801208072c7000438801802f778000e7d650c002808014bd1bdb0c805a645af8000c02d870001408d41b9000028800c03fe900016080148d00651c800608024d701d088817c6a52c0005a040754004008006cd008604800e079e700004,
  0x8297e50000e0813e10912c006c0845c0d0003bc802e080045d08005d50083710014a4096802da14d21c0152084814f000130810069fe7000028d91540022080098900eec8808c03047000882659800134953c08001e0a064c00c408338b9000804801a032960003a05684400180803e8702742c81a408015bb0405e48002cd70500012040b7c0028080ffd90008c4806608010870062d080860246a4008208fee0032a08544c01dc080032b0800649004ef5003a4de7a00030b25c00008608030e501aac4809608003597b4c18801e0802b33000cc4807e0800c5f158290804639851401522982a00060c32e6000120b710c00160808fe10003f0802c08142a90000e8803408024b50237308078080004f04db2080620fe7ac005208006c5030c78803e1f081c004c08006f100dbb4800208002650dfde08018067d300064d7e2d8001a,
  0x4b91d403d4447bb400060ef2b8008a0804bf10350a48036080062f0480c8800c057b00001c24b748005607d224002a08177610001b880400801369023b38804a0801f9d0818cc802203a1d00008080b1e5000fa080a80800d1300ce3080162a2b1400300806859000ffc812208049b5000340806a08016752c3a9c807260dea8003c0800c250813f0805c3ab998001c08018fd0085e0800e3ca18400300a04ec002a08003ad043870805a69c074000608001b10293908088080292306af8080c6080345500240c81f208000c108000e91162510090080130700501083e44bdea800f011f238006e08006fb0051a4803608000ef054700807c080103f00109880540825ec50008a08044080074b007a08803c08013af00cda08070405a80003e080018d08003c702f5f5006a080009d03831080200801c2d00151080420800bb900946c800608023030322a080300800a6f176900806008e52d900004080400801af30b84408050,
  0x469a400420c09c0006e836d1c00244ddc440004080258100096c80420800295099390800c08003d71408c880480aaf5800540800af12b0ec08218080018d0367d0835808027c10c8460813a08004630e584c80f6080d53700050082bc08013d900dae88008469688004008027ef000c78800c0800509010f20802408000b503c8e880140800c4100aaf080120811041000d64800cc32b0c000a08032a7009f60800e3a289c0096083779300053880040800f07001a10802a48644400fc080035f0b0d8480080800035117754809a3d32c00230080041b8cb5a080f60a40ec008ad25b6000ac0801e950044e8826a0870a4500009c801a7359800100080199300168081ec08007eb229b78803e338be4001215c6c8003c8833100028cf204000500819cc90000e0809c08003371180e880168cb6bc002c2b120c001c0800c890015b4805a091b78300001880563ec2c40100,
  0x145fb4001c212cc4007a08009c70095d880c60b95940186082990300007081500802a6b0082d0803a08045d901878c8002cc3ae800f48a7cb001d608006c5004e94804601ebe8005c08408000040801a2f002748801283aabc00de080326b0670c8809608505f90002f48026b600200030b228c0003c21ae5800580554e800cc080017b08002ef01ad0100500800b57029ba0808401ef9804aa0801feb0b6734807e1455b80004924300007a14189c00583c9ffc000c041f6400540801a210a3fbc801a0809d0100138881d80800dd56f6f48802008ee58001e86792c003a5676a8004449bc40007808099cb00073080280800fb501fe00812e4871ec004808010af16e2e4804208abbb30000508046080064d009b64805a08003a1013830800c080009d201e2880060229a4003cda6f04002c0800ef900304c802e618c00001e,
  0x800b99008668800a44924400681e7b7400240a80140022081c78005a0801ecb01c4f4802c0801db30009348010083b88b0000548006091a10001a12a304002201abc80006133ddc0048082187b00009c806c080125f26ff3481b20800907001dc08018080136902c6b080cc08007c30040e880f652792c05e2080064163eab8802e080028d8203d4800803e5cc00280800f7f006ec4804208005cf1b085880cc08060df00027080060800c910072548014068fa400220800e592d4f0880180bb488004425c9c000360562dc003a08000e5080011b06546100389c2f5000d808002e300a1c08004089dc310000a8803c08c7c0001a09b5f400d03f82ec00202d9334000a0804111000498804401dc3000b408001a306b03883401d1d380036b1b04c000c0803ba5018d44803e083097d000098801c8fccd000aa080868700058c80160800fe90074d0809e,
  0x8028810008dc8140080c349000ca480600801c9901daec8082103d580152080010101a4ec821468e2b4002a083655d00028880320800d2d44c9bc80160801a05000a688014080078b005110800408004b102890880362b800c0060080867500240c80a208004eb00d278821209b3d401da080143b000b60800a08002dd024d148026084bcef000040800a1ef7ec003208001a500fb08801008003b3090fa8801a0800cc7022d1480ee771d68003004cf68000239f32c006402bcec012001af7c00020803d19001348804203709c00642c4c5400542f65bc0014222e0c00960800c8304ada0800a080883700105c802408007c3004be4806e071d38028e03072404087eef9c01a83fe214003c15873c000e07af78006a0456fc007215cf6000200800b6f03986080461917240054ae276c000608911e3000060800808015c5003590800c,
  0x1e60b4005a08009fd034db8839008001fd2afa0880181722d8001202109c001a08069970007f08006593714009c082ccbf00017c8012080110b031898804c2b7790006e0ac42400422230d0003a090b4c001e080033d19566080480211b0004a795c7c01f0080134f0030848288080268f000d14803608076000020ab0640018aa92dc000c09dbf21000014809a0800409013020804a9f0004007e082ecbd0004d080060800a9f00391c80ea08019490099d081b4b5add8012e081a3570004dc801e054cb0000a0801fb5003ec48020080dcb50008a4802e08002cf28c08080300287a00078162690003e082116d00017c8112080092f070fb080f88d07600172209bec01340800b2306c19c8016021c180050159fb8003c080051b7aa290802e08127bd00426c803608000a708000c103ca3900202b68c800240800a217001c0808e0800185081a44800c,
  0x3411c002002c2cc005208030fd0173d0801e483d44003e0a7d42d00000880e4c2bd900046c0971400f80807e9100026c80e4080040f23ef34803c08256e700049486c6080246b0014f8802408196f3000ca08004c43c9800061fa55c00060802f8301794080240800191080028d02a379001408019b104c0908046083d73500003c803c08010c900d50c80020800f4d003088801c080103918b370805008039af00325080b808001151ad1808054080245f0157688024d71e70000602df3c0048080215f0f9f5480060808261001038818208028c1006f34809409d364b00000c80242a3d8c003208012311837d080d82b4960000a081ca47000d448054080032b5fd9b4800c022c2c00540834e8f00024c802c03a294005e08721000c83ed340037c08023330078a880727688ac001842ab54003e076838001e080108700208c801c080050b2b61f4801a7df110001808001cf8b1de0806a,
  0x80082941717480120803bad0165a880180823a43000558803008137c3000198800cd2fc0000fe080265300070c802802765400e01a551c00d0140dfc0144080005305fc0480c204646800480802a550a11f8801807dcc8001208f87f700001c849008004bd14d9e4800c038ba400241d1594001403ca4c000a08172790001f88020080017508001d30c131900520dad9c0002099dc0001e0800c830b767c8004372564003e0805a29000a00803c08049730040d880703461e8003c043ef000300800c734ad7b080e008017090a219083ac01b9d80056080064d066364805ed6c230003c08000e35d4cc88030080092b00f4f880320efcbc003008117d1002684801c05d0cc001e080021d07bb4080020f49840034b6daec00060800943007ed88014b6e5a00048080de19005050808a0547ac002a08176b3000938802207f14c004426d56c00c4,
  0x805e27024390801a0800f0b1745cc80400407dc018808005d525cdbc81020a84e8d000008870e083df150002cc800a2d952800380742e8000a0b618400480a9e1a700000c800c08112250004a4806c23f844006ea2eff8004c177900002c9d2c5800480802ce1001fd8803611690c00220800a7b012d088012829d94000c2d1434005a0bf9b8002a6037ec0080082e0390002d48016080038f004cc88060039288007202562c00060800419013c688036086724002c0cc87af000004802e5a0948004e89ca0c0008ad10ec003008001c9059a448016081ce9d0004b080080800287c0ff2080180d33d000820800d790041c4803008004b1003444804a080085f003748808207cd7c00e0086adc002a08000a7025120805811dab0035602e7b40118059ff4000808000c708004ff015acd008a080003508002a5058db100ac08010930b1a088066,
  0x43d05c002804d6c4008a08001c10525788038087da8006406a2f0032633d864016217bac000340e80f8002c080015b080016700ab81001208151ed000784806c081b9f70002bc8076059e38002a080020900be8c80c807745c001c081bb95000d44802058f00c00189c4aec0010062c64002a08039910559f8804e02f1fc00e40808f45008b1480e008232c70002ec80820800b2900261080561e7d2400de08004bd0033688004080001f0a2900801808106af001e3083a8080141b0bc880846408b3780004080034711d0308014080862f001078801e08007d3377e9c80b20802821063588802c0803119001af0805802e9e0006c0800a6100acf8801e0801d41001f2c8012080091d0025c88068080062b703b38801c08322d90005a0803e1808a4004e080011b0812688058a1941800360834dfb00087c8002525308001e1936e4003c085c07500007480122eb8900010,
  0x67500053c0250280042080094316360c803408091f90058d4803e080016f0102e0809428e4980032080a1ab0024a480840801bbf00e06c80120fa528000434d6a000804da0a0001008088ed00084080480491100026c774740010080136730c144804e029a4800780800d871d56f88014021950003a08007c91ee57480eab6bff800c805be38009a05666401e215964000120801bef002c8c803c2200640042193ea001b427c8880338534ab800ba08001e702cf2480f0346714000408000ad066dec801833b1b4000c03c654006e0480080016024d8c007aaa8b9800c4080055d1919a0800e0804465002024801008b41d30000b4800808ae540022960210003808c48d90000208052110c4c0186080004308000714292d1408008000ef2e727080dc08001eb13294880ae0447cc00322c15980246,
  0x80062b12d120821c25d22800e403e02000460800119016764806c18de54005a12595800320806a4b0080fc807c4109dc003802a0440058271824000e04f8b0003401bb5800800d6aa800120854e7b000064801208309a9000080805253b16400320800397011878804e080038b080065500862d00160804a5d0020d0802001d450004e7ea784001e080340101b6988070c9b118007e080a74d00024c833604a1f0033c08003a902f088805408027370014d080080800b47036ce0801608021350ef4e4800608002930176e8800c080144500b8b0805408abb2300001880140b5a00009a0af2cc006824b12c001009dc20300000c8002050c0800cc080207d05bfc080ee0809a5700d4f4813e080007182534880080801e95006de8800c032140003c0800d8111b4f8801258d6a40018299f0c00120803bb9000910803001c0f0002a5e4f0c008e,
  0x8011a5031e44802a08051470005c0804220461c004002355c0068a81c340046080201d016f20801a080076d014e84c022080039707252880660b4fb400020801ac901f358804808516cd0000f88036288b54002408155e30013fc800608008db0022d8804808095e9001258804c05b7a0002008000ef027a60803a0805dd7011964806e0843f070000708028038940010a0802e3f001834819008025f70131c483da0db53802440800acf00285080f01a31f0004e1ff71c002c08004c101dcec804e0c2060001208004eb08005fb004965000a01fc080038637f88003a0827b45000bc4803e0399f8000608029d50188e4802a0804109000f68801c0c5a3000200af07000a8093620007c09e07bd000018808a0d68cc003808166af0022f4802403ecb4047e0811aa10003608074070fa800305cc9380004047cd00026080175d014014805e5408e80014,
  0x8d73cb00005c800a77b3f8001408008330622408030069ce00024277fa8004c197100003608001bb0c7aac802abd5c40007808001c937875080020803bcb004684801020f9ac0018080da77001a4c80020abb78002e08298f700012c80780800067080006d047a550012086c5f50000a88020388948001e080486d0030d48112091908001a3e074c00589817ec007806225c001e08052db0009a8800c0800a6f07d64080c008001258b8240807e01e1ec000e10f8c800d00805da3004998867208039a705cae481bc0803ed70013148054080040770dacc80020800d21049480805808014a1000ed0803e080e095000104800408000b35aaa9480380800f5904306c802a0904a490000388012083844f000794805a0907dbb000050803a21c8f40002a19f78001226d3a400420344f0001c081f7e9000dc880600802ec1001d28800c08085f900f780805008000ad100220805808ee0a3000030800e,
  0x8096a9000294804809c4be700000c801a24eba800422675a40012080bf0002e080079d00cbc48084080097116d76c806218a4780004080010788d9a082641f7358004e08006850b0b74803e08021f10383c0801202785400120801aa7052c88800c08000c501bbe080e408038e1012368804e0275a4002e0807e6b0152a082120c41fc006a08058b50045d88332291574001008006cd15bf4c80381dbf3c002a08006470093e0804c01a148000609a824000e080006503be608006086541100011c801805861c005208000d304c2c0801e100002b5dde3c80144b4844005a21fc28003a0d9284007a08044bd0058c0801e08000e502803c805a02cdd0003a080279507e99c800c02c6dc00301a7b3400fc475dc40134d84db407860a04dff00000880b8025bd8007a23b43c00400593f4002c06a664004008014cb08a6548020,
  0x9210f9000024806c4b614400360b2c98007401d560003a0a6034700000c800e0851f350000b080c4080051b0d0e788018080103f004938808008003e5207e48814e08011a5007614801a0801b471a82b880360823053001214801c0828aa70002dc80140801b83021164805a0805fbd0055a885ec08002e331a4f0805a01cf2c00421d10d800a408061c700c73080b808000430510c0801e0804bf70367148012063ba000080813895000310802a0801d9f004574803c08006070187f481c0082c0a70005f4800e8fb5f800340800cb5867d80801a080248500b46480580800c6d001b0c800e082303b000080802a08078bf001ec48024080010709d60c8034021ce401103c1bac031608b411b000030822e08030a30037a481e80802c23003ee4801e0842bc5000208800a080023b0262148008080102b001264802e080109104edc88056464c2c0028080061117b0ec80300801f490242048108080296f00207c80020816e73000b48808a080139f000c5c8184,
  0x24d9800200800f25003668805e3e6a24007e0808d5f013b3080320aa7c40046080038f08005bf008a01002408007cf01f24880180802719063b5880a41b8a400034297b88005c08037a300dd6080ee080000d1d3e2c8062080015d025d8081d2083f7ab0002dc82700c3e1c01e0080006b08000c12599bd0066079950009808000950239c0802808001bb0226b0818c03b5c80020081a7f5000668805415011000124a00bc00100805f47008d24804208006fb0120d8804a080328d093e0c800c08006d301214c805a08019fd001f188054271520001c0880f450000d8803c08000e50141f0805ca6667800a62bd34c004a08010f1469e58804cd1ed4001580f1d50012c08360770001d880f00800dcd0798e883be9a8f2401740800a6f001e848014073f240006221b4000300255e0001008000ad032c4080063ff96c0012080e3d1000210808c166f2800cc15dea0000a,
  0x8004cd06499080100414f00024080f8c9004308802a17a7d400020803215070b50800603d3240034144e7c0042080269f0036188048083639d000078804808020ed10078881380800a67040368803208041930017248004080835700045c808c083602b0000ac806608005bf0089f880dc153240006c080025f05efc880840800821001c20837810b630016259e9a400620810bb30001188012ab7d8c0060214a8400400801c1302e25480564512c80010080008b080016f045859002603b69c00160802947017ac0800c0b2a580050079af8004e0800e5700e9fc81560804801002cc0801c082124d0007f880480805135014238800c0370e0006e0806b0500045480a831f5ac03120805e49002f5082461ac2640096045ad800527c6044008008006a332530c8072d30330006409aba800180801bd915ffd88050080a5df00d10880e804c8d800b4080503f002d00800c,
  0xe44b0006208069bb00fcc4808418bd44000a08002410549f0809e08011f502ac7c801c043bfc00a80e043c01b80638140240080009706e87c802e176a600474d4dd98008cce086000300c688000600800641057d40801006c2a0006c080092f0078d880022b253c000401c1040018080006b34599c807213d5980020080bbb1008758800408026f50116a0805c049958003a2e9ac400385fb114000608827db0000288046089b95700003c802c03584c00043b7abc001a080084100564880240805437001db0801e0812ec5003d04801e080ab05001fb88688080551b001038803c081b92b00009080066e4ef400022b3040005e09e18400140845f4f00007c80880800281084594807a02a758009c080150b03536080100800a212ece00801a339e24006c080259f007e1480be361d28008c080033508006d3009b210108158ad00060,
  0x80d34b0002ec80160800301009bb88024080c39d001d10805078b27000ca084dab90000cc80060857c8b000030806007bb7003980800527004ac0802e10000353ec5748020080860900127c800a0976b001040800a2100212880767c167c004e8d3180005a080103f00294c802c08630c002e081c289000768801808008ef0089e88008031ee800668430d40168084c04b00019c82a4243564005c0802bf90b56e4805e03bb800030bebf6000080804955001810801809bc43d000020806a7d1234001e21543000960800e0907cc2c81ca080be07000130829801f7a0015608a564004a0801b73182ce0800608008db003814803022bcec001c0804f8500a10480020800d3d006548802a0812d73002f248010080014b00f74480080491cc00344d781c0026322cc0004608050ef00966c801a080016f06ac0080100e42a000a40a59e80036080138b0067dc802e,
  0x80008901ce60802008277670007608096091c24016203a67001c241ff740006080042d07e32080120802e9d002dd4801c0805e07005a3c80120809c49000660805a026c34002a08000fb013c688048c4594801c41cae00007e06fa54049c10c9bc0036172860002c08031c70021c8800414d300013808004b10057f080141f298800f40800b7b00408080061acf1c00560802ac500089880be01dd6c0018081dc2100095480185962d40036080085d0196808026084b84000a08003fb325e60802c2a8b4800723c433c0096033008009a0a4c4c00da088c7002160800949d12cf4808a08054d1006f5080640b91d8004e3418a400aa08a1ee500002882e208000ef230a5c80de0800c89009b788136080136700be148012330eb800180815c8b0002b8803e027fac00302ee314001c2fcc04005c13410400b4,
  0x8af0b500003480242416dc00f61ca1380064088b3000500800139080017b050691019c080023951c528802408003b91a5d708092084b7e700004c80f0201364010278eba8024040ef0800520818c890002948008080305b089a7480a6083c5c900055880360800f5301c194800c080146b0bcc6480de080061709514880080802b27048e18802a0800ed100191c80460267d800a80ee45800120ac8e4002a208f50003e0802605070f4c80429f5630002e0800a3d008c34804a0800a570137c0808408052970023c8807608000df024bf4820008017f3003a0c80700cc264008412494401f837f3ec01b0080281f000654803216d7d0001208011a535f38c800628388001020827eef00073c8078080586f0015dc802a0800f4d0014d8814e0800fa3102cfc802a3dd9e800184f0a28000608008cb4eef1c80140c9f2c0072b28700005e080e7d70001ec80320692e00040,
  0x80008908000b3876ea100120801a7b00491480d2080c06d000a6880323a94b40028088974001a080594502b1f0804208007c905fe4c807823e90c0262080055d09751881520801fe705d07c8106080033d01ace882e208033f102a48c806e5ee998000616468c000608a2755000050803652bde40088080178d001af480022704f0000c0a8178004c0800a7f2a3d20804e07b4ec003208013ed1053a0800608003fb0452b4801202e910008841b9e0009c964d8800fe24491c002208013eb0a7fe8805008003350200c8826a0236a4008e356ec8004208007cf00257480020800c5b046190800c08018d9006cf8803467731001c215584402ea08057ef000398803a08007130027fc80380e67d4002e08011ab0019c8802014a308004c0802bcd0052e0805a0800bfb018e94802c1bdaec006c08045f70325dc8082080006d03e238802a04cc2c00ce08345f5000218801e,
  0x8a54a5000070801808003370096408078080079f0cd7b08010080187d028890801408072cb0002188010080011902a738806618f804013202da98003c1925400024919668006206a12c001c08000a714526c80e6084de5100005082880804c6700d360802e9d6e9c004408002330674b4801e08000f101688080640800bcf18289880da080029338188c817205e92001b21dc5e40024080194901753480400ff3b4001806fc9c00140802203049364800608003970a33d0801008009eb027c9080900fde9000629d2c4400e2bd95b801260aed5c0038080640300041c806a080001728927880440800175080029500ad31002408004ff9ecf4880040800db7003120803808005570044f080100851a1b000030806208000c1080051b015b8d005a08001eb015e0881ae87d11c029059069c00fc08086c50010cc809a0800b8975d0b0818c080034701f338800220861c000608013190024e8802202f9ac0012,
  0x21a044006296d1c8000a4e486c001e08009fd1558988026080501b00a2448018080021d03181480d8ccd594035e044c10000607bc6c00cc860a6c0006080db8500342080060956a43000024802608e490b000038800c0807baf0004f083640800f3101b9d880240800d2d059820803608277ed000a4480260803ebf046118801c037890020408071590002e8800e08043c700380c800605c900001c8b7598006e080026901b95c8010080083300b8a4802a08110c500052880260800647002584803c3c3e5c00420803e1100c47080120807f3100353c80a808005bf6016ac80de08028bd000b00808e0e97fc00420ba360005008018e500c4408310727aa0017008000a704b5c0801cba6dc8008ac39e040330080701f000d8c804a0aaf8000ae0f983c0012080003b0bae00808a085aa8b000284803408002f90095c4800208003a108004a300fb81002e1b17ac000e08003a900cf88800c,
  0x15684000c8267830005e08ce87f00002480f2079c7002ca0caad401d201e25800360801343009d14801408004930d73b4800610b968003408a28110000308012088440f00003c804e5a8df0008c080d2b3000158809a08004cf0b1c6c812010ed5c00e008002ab080048100bbfd0028080078b00410480500827725000f44800402d054003e080006d08004ff05cad100123c8f14003647e0c0001c08ab8800080800ab50beec88136080047f5928b4848c0a70ac00660801d69002ce8804204ee1c0080080201d064c648048080001d07c18c800c080006d032fe480520800133080014b040969006c08481f3000180801a367814001e080673f000590806643248400be080065b097068802a08006df37106480420806ca10005d08032080052915e78c81d8080202d001374800e0b5dc0028818c3d0003c0a09ed5000008801608000f108001cf0281ad00b008001b104009c80b4080280d04dd8c8028512a0c0054,
  0x8000d30894e080649cc40800540bb6b0001201da0c003e080b17f003670803a05e9bc0096080735b0033308164080d103002498800601cd8400720800a1f001e68808203c9b400320802e030088d080040804f670068b880200803c110054c8804e0800eb7001b74802ea224f000ae0a4c9400920801867000950805e0815ce5001d7c8030080002f1d5fec805004ba3c00487b092c002a05315000720803a2702cb9c80b8080048b141924805c080023b096314801e02aec800040541e000c201e0740078cda07400d001cc1400864f5e00006c03444802e608043f1001c8c81aa080050b04c518805c24a0f000d83654e0002a37ee5c01060800049080007128f5c1003c0804ec1008a18800608000a70367ec807e0801a870faec0809201cd540130083934d00005480c20800287078e48801e17c4a4000a0801a35167b98807410000c70c4a8080a0,
  0x80010d080028108c659005ab509ec000e05af68004605c214002008325db000494804608e0db500003080cc4f1b080072080076d00a2fc8026080421f000ed8804e080468b0048c480100806f1f00051c80120944d6d0000188128080a5350028b880404a773800300801525003408800e053b040060081c40f00026c807c08013490112a4806206b680044a05a42400280914f6500003c80d41ab49c030c0804c07006a848046080399503c7b0800c131ef8001a08020ff06593c801608003350800757005809003004f128004a06d03c007c0821c47000a2c803803b6cc00460801a4d0b72d0805426cda8001a04305400067c5808001808124450002d8801c1f6860001e268d94006606e6e8001808023c5010758801a237c94001ecb20e80004080063d004e30807808003ad410d0080480800ad9008d9080540316f805f408000a70191a0801a08017a5058bd48006,
  0x803bd70011fc80ca08002a101e2d08054080082119a5388050080029342c128807e078e240004081fa470000848056183508002816e1f800c60800c110052148024080159b0f76a480120801981060b1080241e2298008c0665b0001636809402c6080092300b018809a0800fbb468cfc82880253a400800802e2509d3b4801c08008db001f748018080061700426c8002035b48001008b1f7900007880f204ccb400c0080c65500029c80600802cb704badc812605c8d800cc0273e00066d258ac00b208172a9000270803208248cf001184802e2042d000060802c3500efc48012a3170000ea0800da300180c81340c17b40016083af0d0002b881c408004a30853f0834c0808df500076880c20800ab5031b94800c08080e100040c80100801e2b002634801208000fb036f48800c30d68000e6080035bb2d4dc809608020ed0419388184731e80007e777f24002608013bb0986188010,
  0x1cc37403f6080049d005d18802408000e31e48f0821806842000ae41254c002e08005f3041d488020080062f00bd58802a080b43d000c14801c080139f0327fc802a14f71800081615b800120815f5300033480a80815bd10011a480602301dc0010080164500dc14806e0ffde800040800655016b00804408043070025888058166818004e082e66f000054819a08006f70035a8829e0800859004a0480e008015c500506c801e08118b5001840801edd7074029e08019790009a8825a0820ac7001624800a0800ffb0a8a80801204206c004e0d1c40003603173400140e9c9c00180800bcb26971c808e080e1f7002760802c0276e8000408000a3082080801844e2f000f00803e810010b080ec0804d2f0181d8825e0803d79000c74806a08009f5084468800e080bacb0066ec808a69c808002a04a594007e0808fb9002788803c05e5b000c66a86f4022c0382bc00a4,
  0x53dee400060416f800480802051002f08803c02a260001c08019ab00271880fc080003d0fa7d0810802ade00104046c18003c0387e000e212e4cc030c080249b0841d480a2b5014000142465d800240800fd9370330800c0807705002918806c045d60000a0320ac003208959e9000058802a080031d0146cc80f0d4284400120ce510001808036b901ace0800c083d9490005988022080235909bed4802c02af6400120803979027c6880365cfb6400dc0abb34000e080c9af000298801e08006b909b044801008108c70002f480140636f4003002794c01f009cee5f00000c819208000e52e31a0800e47069c005401ee44007e081d6f90000e0801808000a30587908066080051b00517c80ca0800c5f0123308024021ac800a4927c800058094110002c08019cf0010788010080028313ff38805c39c5200006080a1530001848088,
  0x80550703111c805a0806df70029a080020800469009fc48040052d4c012208049d30007e883d008011a702a4688066080027702ae4c80202745a4006c080008b036034801007f3a4001402a13c0046086c9bf000180800e1b703c001604a77800780364c8004a6425fc002481f88c00721bf688012408002abca1340802a0800139055674805a08047b10024d8805c08058df004a80807208278c0040080079f01fcec806208001615062e880280800f4f0173b8804a08076b70049f4802808003d10a0a3480720803f410294c0800e052eac005208034bb007380804a0b8659300000480600800e8f2c6ecc81360824f850000c081980801faf065d9081d608000f1013c3483ca01e9f000300802d6101a6d0803c623ec8002608e91c0064083d4ed0005ac804801a5a4000e080049308a0b880307910380012080116f050b7c802aa779a000340ceef8003c08068c50039008026,
  0x8027ef00067080240b1162900000880221ceb4c0030080ea190050dc801e228a0800ae0806251020fac82060a3e40011a4ab75c002e08020b9001770802c094ce800180805fc501ac18802231889400b408011f5000dec8200077e9c0004080082703945c80200297d4000c7600e4011849eec40042080028300a4b8803e0800397da1de48028080065b050604800c08035a1017ed48152080029301982080a00800c07046e60813422ded800700801003492ac8813808019fd012948802608006a33094048076516090004208056f300b484813204a53800862e3a84006a08001df0268688068081f58500015880182143b801e647a494000408002f907572c800c0802bcd09108c805c0646dc003c0915d40058080050b002c4c800e29468000b80803841001050806e0525dc005a08211e100088082ca0f4a84001601a9400018c982b0001e,
  0x342d8017606484c012608102fd004d6080040800fd100415880241355d0005002ddd000b45220e8023e0801241038c4c811a08020ef025a888018084df8009c044eb000ce01f8c4000c2a814c003a0800035080005309f589001e0800a97007314800e0800925504130801208020c3055544804c0800871019c8c80142d5a4c004008003a107ad0c801e081799b0003f08092066154005e64161000d2aaeeb4002001ea340012087a3db0000b88034080089b0504008132080008308000ad02ad150230080148d00152c80be080002b0738c0846882c2f000b0080082700229080180800b3f0aca20805a08140210001fc80340811507001a04802008018b3002adc801e1b5f9801ae080eea300024c801a06ea38000408005814006b0804805dba0000e088fdc005a0802e37002470800408179b90001f8807a057f4c000a01aac0002601ba64002a2f73200468,
  0x7ceed000c8081292f000c808048026d700010093f393000030806802d20000160d3524042201d2d000c008040db00cb50811e070b84002a449880006209af53d00001480160800dd57b6b108024080a14100cd9880480541c800206d29680024080089f317290803408001b7014b688068165c580042080a37b00024480040801ee3004b9c80320715a8005e083b63b0000cc82c60612400004080a135006df880240802d4900a7108068080232f0068e0800a022464001408b871b000044801e02dd78000a08004491f04c480c808002a54c975481aa03bf50004c085f477000138801408011a700899082ee0810d810002fc803a1166a00038080025118aed080107998f0002625069c010c77b53c0036200f40005659f9d400720800985092170807e0827dab000104805208005ad00309080060b9d54002a066d5001d608101bf00143c8136,
  0xb5e040012c080095f039a888216184dbc000493ef94009c0800119014184802c08006df012f14802e01ab98000e09a7e4003009fd9400340801999001dac8012cc63c00072080cde50004bc800608005e72942d0803044c8b00006b3f1e400320800097080022317da01003008012c1010c6082227ad4dc01080801381000efc80d208005150696c880280397f800660805873015eac801208002a5080036d02ce39000c080011901cd708032085d4400044b73a4002a080477d00267080324a590c03ea0800c11015c38800608003fb024bec8004080170f0252e48030081333d00111c812c080f21d000d5c806e081003f00505080a808006ad246d608016028e2400300d7a54003208137470000d080162f82e40066080003d1fb2e8802a08180bb000114801208005b32d3000803c62386800844f0c800152080673701862c803408004c1016be4802c0809a570010e480880801fb5010d34807e,
  0x11a580057a080044f75f1748050080036d02bcfc8052531198003c0838083000390801eb1e6f4001a01b620001621bdfc003005e4ac000e098e88000a0a7d21300000c804e0800ffb00100880320478640030080a65d002594809a40c830004208008db00f21c808608027c503b78080303a4c200184080030557a0088002181e8c00420802807000dd080460800061080013907cbe5000e080033d0c3da8826a081551b00010483900800745141d7c80b2219210024e08013ed001bbc8012051f10001815cee0001c080bdb3001f6880140800509002e40800a08006cd01a25c802a080059917d7c880060800d0300d0bc800c0801727000dd4805467a394000893689c006008123eb002a74805ec08880002ad344540030087429f000024803c3252fc000808eb4d1000064808e08000fb02b00880980803dcf006e18816e082d6b500017c814808012d1005a8480d43fa1740252,
  0xaed7f8005e07d7b400060c777000200805fe700b1d0801801a9800064080e90f003378801417ee70001c050dd80002d7557c003c08001eb351604800415eae4000e6d8e48000c20ce60004208000a7d4c0ec8018091eb3b000044805a39abb800240881300018294440003c080011b019918804623a9e400260801d39046f3080ba08046cf00109482bc6ee29c00fe162c88023208001cf00fcfc80a40ce72c03661d725000060800059080023906b8fd00240800c950137cc801208030cb0036f88052081a5a5001be480362264b8001e03ae0c004a080f2b1003fb88064080867d00ff90802a31590c0012042408001801b588000819205800760801ea105b95c802a0a0de8006e06f5cc010608457d9000150803e0805e310012a4816608039bf001308807408001df6d71a08016080afab0005dc8066080035f00eec88134,
  0x9720c000c15f114002663e2f0002208352570004d4803807d7bc001608005cf0053d0802a081036d001e0c800e08010c1000f20802e0ecf34005001b434011208218ed00054080b637175c042c080076100296c8286088220100003080bc08234f5000328804e0803f7d0054ec80be4e49e00012080fe7b000774800208018d70068d8803605d04c000a05cd18008a044db4000c82aa9c0030080065b00b634804e08002ef080069d006db1003e61863400100804a6b028a34803608009e32bec78802408053230159c080a208008f90248c480140a0fb4002a4b2d800046094c440020080cca700016c815c8e322c01de7d67c00012080151f00c5ac8038d588e4002831056c031408000fb09557c806694b86800309f555801180800a3d2b4ef880e4080d4b1000e10808a02fc7c00243a719c00aa0800fe9007d20804603147c000e,
  0x80353b00db2c81f81c3dfc000a080092fc1f5908038083e8390003a0800a0805efd00aa348072080329f0015a8802001db78001c08003f5008fd0800c0800e951a05688078061c3800205c286800482ece88002808033d30055f8804403ae4000120962197000014801c080094304b114801e194ef800ea6ae93c000c01a1240024489cfc003e036d28006602cf3c0040080157d07d01c80240800481005364c10a08017e1013b5083fc080055d00a7a880481eec48019649674c002a0801c8b00aed8806202b36400c402a624004208040a9034b4880440802681003e5080460800455014784803c06b19c007a08001f300c6e8800421bcd000f60800aed25acc4800208002810178008198080156b00857080b215153c0002080399b01e848806408000470800053045ba1003c04d8c800140800025ceae00802a08b77a3000074801008ef6ed000024808608101810008808076,
  0x766b8002e03534c002c0803bc300070c8006875a08002e082af59000834806208004430b4e4880ba43985c0028023dcc002608008cb001c18804602052c001e080067f040a408042791b2c0006080016108004c100c271001810bd80007e14a2ac007402c36c0850070ac4000ccc81fc0036024b88001a0803a13001b1c801c080654b003d7480327fec280016080128f0d1c04805c05c924007e08104b30000f8802808002ab0074e880480e82d8000c5f90d0000c190f38000e27967c000a03c97800060803c430074ac8024b3b9ec001e08054c5007ff8802c08009591169208010927480003e20a9940024080fe1d002d1c802408056d501a94480a0064dc40026081044500519880769a077c00789a4a0c000c080ee670001ec805a0806485000e40806e0800199008d5c80ac083601100009c824c7b1f8c04d0,
  0x122d3c00140801159391814804208000b5018db8800606c94401360800233006900804408059b302c5a8808e12f354000203164800280800943006d9880980808bd5000b0880240803b710005f08022429e04003042a0bc00a230c2e800380800139080067f00e1290174080682d00107081789bf5e00168080319f09af50814c080031d341728819c04014002ae056f0c001e080084100261880220800101080025f0185050008080033b03faac800a0800083050640808a07653c002a779b38000808059db01a2b880060869f590000448028080112d0059f4802c089611b000074802e0800bcb0021a8806e08004cd00418480220d69f800243f5550002c080161b18fd8880403d5198005c0818b4d000440826a1aa884057009555401da080c8db008a88801605204400141a6fe400460a67e8002a09687c001216c3800012086336d0000248024080a543007f8c800e,
  0x30a1400326e1e48003a8c12ac0044080b01b000b848072080206900158881840800d8d0100e0801208004eb031014805c080025f03cab4805e3dff38006802597800040801df5008e50803008002f50ba090800e0804eaf03b1ac801c3853d4008c626e4c019608059bd01b8e882460801ad50010a4815c0803b5f00d55482789f644c00180bdd34002e08000ef138198801408001df015b3080703218d00006805554006ebc4d58001e08180af00041c8006080010d08001a50199c1000408015652779988096081598f0006b480500800269510e5c805e326190001e0801f750486cc80780a4fddf00000c800804e994002808008ef25326c8194080ec4d0003ec803608025270e8c708022080047f070cd480140801253003b8480ba045670007c054dc8003e2cea2c004e543e2001b415b29801b0c16d5800d408fa8fb00001080de1de9ac017201f3500036,
  0x809f950001e080a899d350004a14ad64002408034e10311a480660e42c80016039264001a070568004808007d3011be880480800e7d002b88801e08121e100016480600811a4f00346480480819e0d00247c800a58d0b8001e05e3bc0002ddcf7800280868fe90000a8807a08016450048d480a8a6b7cc0142966ab0018201a914004608009350032a080aa72831400fa0802beb000ac8802c0800b5d03088081200223c000880836d9d000210819e2eeb4c01400c96dcf0000048096184028002a0828219000124801e08028bd04458880460801ead03f1a48006080e4170001e0804e0800fd30014ac800c06ffcc001e0933f00012210c8400b0082557900031c8064080010f03561c802c05b6f400900718dc01b60800c6d006400821a3693b4019adcfe9800161262f40026080294701f060805a442dcc002a0201e80016,
  0x8007f766fa8880ee0801efd024edc803608212d50009c0802c6c2098000c084d59100005080120bc44c00100807beb00cbf4804a0df268000a0800d0f00159c800208000a72f4d6080540803d330021b880186ce7e8009a0c2d840066283788042270b72400fc080d69d002264803a0801ea10498a8805ac8dc9c0026080325d0004d8802808000111c4328801ea7f88c000808060ad00221c8024a2179c00462700a80036080074f007cbc804202eff800b438b4d00042080017500eb148336080e33b000120803c038778002625d17c0096a477700004087b3290000488054a9f080002a0599ac00020800bb7025138806001bc58005408002390b3e4080ac0832f51000648857608005951feb1c800802f774000c0804c7f00172c801211fcb0001e080057708005ab003b25003c3e5724007c0806fb5009f6c803838854c003a0800dcd024f6080c0,
  0x8003a1099d48805e226d640006080142f003bd08006080177b002874801ec8653800600208c8003c08003470c61b0803c084a1dd000078806206e80400100807835000cfc801a03b420007806545000d0080f8b30007b081ec080032b0721c88458080071f012c88805220511c000e0800a57001e9880ac8126d0001408001b73fcc08800408008f5004f8080da38c6a4001c080028d0997148012080077905883080980800f470049c08070080046327ea60801444822800a0244ba800560da5040010b0f0ac00065e05600066080800f00cb64802004b41c00720800a7f1dc57080100898b0006e0823be7000a7c80240800da30097548070080101f4f100481ac043f940136301218037a85406c01a22b995000060800e750117fc80680805f7b02558c809c07418c00280801aab05da2c80a40cc9f0700000480160804739013128800c08026b303f960808c,
  0x8054c501d414802a7c9598004008000bf08000c56c46c90008158d88002a0806ac1009c14802e080043f00aa2880142e6d50004808003970100c0814224d98c00060801e2504d490820c080011908001910164a9042c082694d0001c08030080156701a0e0802817e710008408020c30056588012053fac002a0806b5f002610802608002bd08002ef01a3ed00120803835000620801e369094002e72025800260319b400700804faf0004a48012034ed80074080e97b00053080640800593015be880a2080033b070a1c806c1610c400420f4ae8001a08007eb0156bc80820801c4500483080360f143401580c268cb000004806a0801fe10063c0871c046f1800060800f4d00d03480040801079001adc804a0801f0d0a2ce08034080103f0d11788020080788300161880642a129000b60805dd30009dc80100800f0d0016bc8036080240b000eb88008082959900024880340800cf70a92008008424090002a0802ba30070548072,
  0x3e9058001a080006b08000e30ef5fd00420808e150002f080780802669001480802408045af0004d880c608016130bdf3480040e31e4001408049e1000394800a080305b00154880444033a0005e0808a3500044480d808000ad5d1ac480c8080061101912c80be080055d003318800c67d19000600686d0009208004ff0084ec81c00e283c02725b91f800a20806fa30023b48046080006b17194880e608043f1042734804e8b37f0004802404000164cc7c4003e0802c0f0188688252054eb4008e0800679018768806c04aa0000f60804c61001cec80626b76b000060801b410c80d48016080275501f4288002080004708acc4801608044a500178880241c3fe0002c649b5800400801607083958810a051ebc02f80802a4f02bb3c8092080017f17fde0807008007cd02cdc080080800089114950806c4aee98000a0640bc00360803c65033078806c080060d009d8080e408004811bffd881d6,
  0x38654c00340803c4f01388480180800745004ecc8038080079d397154801c080003d080009d03fd8d004e08003a924a068810e0a116c0002080521900186882a4080046932fd00800e080127d001024801616c818000e040714002a158df8003c08077c500b8108028080006d08001d3023281002c080079f0632f8804e0b26ac003a0805f5d0009d880f20b1dfc05bc01ba44000e82a420001e085422d00022c802825ee7c001a08000351414a0801c08037ab04dce8800607dcc400a40bbb4c000c0893f7f00008c8018080141b00296c800a080013d01ad1880083b5b08000a081333900042c801208004a3011a30803c1989a8005037a848001c08023f90007e0807e080042d091a04801209bf40001a5484bc005e098eb001b07828b002cc08c82bb0000288226888a7402060800199123500803408246cd000078800e03142c00a00800293061c44804e08000c5021360803c,
  0x5a6300006084566b00027c818e0807dbf000dd88048080544100e7f8804008003f12a04f88066326a5400c83785d40046022dd000443665a80036bd6c74002a0801ec5006ea8856442832000100801df9007440803634bc540062094c300016080345500072c8006080704f000528805a085f52500003c80c62cb09801581a77d8002e0801307000f0c804a68aae800460768e400260801b3b01ac2080f40822c8500046880427bc834000c08002bd08002cf00e79d00666fa8f00056c41fe400342643fc0020c1bea4001e10634000540803e2f043f88800a09b19c0002080443f02828080480804d5100283081200c7150059a09e77c02ec072f0c0062080a91b000820803a80268c002a088877d000078800c0801a8900090080260804d8300161c8018066664008808019ab00e1b4804a368420003a05496c0014,
  0x742000270080269b0009e081d202166c00080cf73c00586646bc000c03ddac0006080025f9992588018634e780042082df0b0002c48068bb3dcc001c0854a4b0000b4807a08025ab002e58802e0796a4004a0c34b800a0080a12f000c4880c80809e17001c2881b62722fc005202d6a8000673da9c00661c32c0008c01a2e80052086c18b0000cc809c0809c67001d34802a02032800aa0822021000adc800a08055b10004b0800c08000a311da388020080003b15c898832496605000f40330d800140681e0002801e150006e0224140034080015102483480061377c000d41d7cb8000a08001a51fc884802a0808b5d013c508042080078b011364800e027170013603b64c004a08010a3000e50802a0802479000ab4800c08001c105b24c80b20803b450030c0801e080fe0900065480440801e8f03aabc80060805f330156108130,
  0x80aa5700756080627b73040052318b580012067b6c0002080083301015080120803b5f000c7c807e081177d0004308042080582d00146c801267e998005a080d537005e3480100800269271554801808000f103e67c80200800f4f3efb1c80760375d8003e02a44c00282722a40036080007108000b544b4a1000c080006d08008cb0252d900fe08031d50009dc8120080035f019cf4824c08006bb02380c80701d80d4000c0800727176e8c803602f430009808010e70150e082be225e8c03180800ed5001abc804c086ed4000808280e70002a4801601bc60008c0801fe101a4c8801c1caf1000140afdd8004608016a9000c0c806608003ad02b1108012080f88100462c808c153dc400a6087fe19000048801809ffd2d00001880ec08693cb0000808144085628013c0809581000d808008026e90001c080129700a758802a080b56900767480200802afb00a1e4800a0235b0009c7f4478002c,
  0x88f18005e08465bf00039c8042080017f0314e88018080485b0030d880181bc318000c0800089036f60806208037750014e4805e1612e000b00808c53002c8082aa0808bd5001f2c839808000590800167035bc5000475d434005006685c0022113490001a2618a4000a0804a0303cc18808008c475f000088801602f9ac00d201ab9800120800fd101e51c804e759b5800141e7490007202d32c014a1b3e780018046f4800040800287011820802415bda800ba08053db00075c802608000ef01edb880105eda18009c0800a6f04a40080540758e8005a0800a99071c048002080003507c2e0805a08001d3080024100959d00ee32aab0000c0a6d880008518ac8004608037f706252c8002080188f000b1880760360e4000cc6afd4002c08008690065ec801008000f1295b6c87da08048b9002aa880e01ceab8003a01b654000c30d92c001e,
  0x800551051eb0803a22cd94000c362124005a302fd0000e0807e2900058480640801fe1002ed4801a0800fd1059878818a29e4ac0014080026904d3e4807002db7c006e08175f90000a080344d5548006e08008e10174d481860d82500288086b89700014081384675f000101000af1004a70815008448690002108014808c58001008000ad0800101683c89000c08489df00009080480b532000060800f25004a4c8102080004f080066506dc510164061e98024c080366b03e3b08006041b3c000a09cb10004808000c7093a80803601e3e4000e08001fd0205d88010ab77e80030080151f008388804206369c0036070d58005a0fe3dc008408008590d881c80383e8924008a238238016e0f57640028c7a874002c080263b001f0c802208004bd00c1808008982e70002808036bb00096080a20591e4000c08738830001148024040e0c0032,
  0x9d7904002c080029301b46c83181295b401da0800bfb009a3080108f3df000060815d6900030c804e080032b013ba8801a080f455002e1c82940800e71003b2c80881ee934001206b958003c5930a0005409744d9000018800602c3ac00180800067080006d0c04bd0032522a58001249b4ac005e08004cd02254880186e722800ea28476c00425fc5b000240802c41008088803c08024d90a3d10801209140400240800b15730344807226bfe0001a08586c1000074805a081de870003588034080019103ec108066035d6c001408027af005b34855808393c0210298054000407a1cc0038081c05d00073c8028088f8eb000084800e080ee810002c880945d8040004e94af64005a097350002a08000fb08001b10a08fd0036080215b003270804e049f74002a080018557e640803808000d3039710806c227f9801420807163009894806e08005d11a7f988054,
  0x80147101e62c8004080d315001a648018810aa4009008001cd09837c808c3312dc020402891c007c4491b40074088bdcf00002c80344c0374000208013af0035f080640e05c8003008003d1a6bbe88090080009716d14881800800949001cc880f6080081504965c80fe08000e904fea081e403265800140812c6b0001d080a2cef3b4006c0849b5900004c801239193000340816471000288808408018e5004e0080b0080d2a70033e08142095afeb00002481746ae5f40006080fe0500016880667f2e6400240802fcf078d8c805654302800f610156c002a08015c5000a48806408000710800347070021024208018370126ec802a08044ab010138802a08075eb00a1bc8042080008b08cb90800409a57c90000188018081ab4f0000d8801e162a8c002408040bd04e1a480145228a4005403647c0036080db55006ed880f6080472f006ddc801602e86000180c44d0003808016f70dac00812a,
  0x8033410050d880300b4ec800d83a7978011e68418c076a083edc10000588010080093525f608800e08017b307e8fc80520800c311d58d8802401d100005a04dc4c0008366cac00040817e33001ecc8044080214f0026d4800c0cef8400163d39f80042080002b0553d48062927260000c080000b5a7828c03c01e4100022080215900332480680810f75000b8480040805c8700294c807a45d480006408003ad0164e88026060ed40100c3cd44006e03c010007808001c97f57a080d64339d4007a080903700040082f40370280156080085d02872482e201f1f800280800281080028700eda900ea02b88400240249b40018080d7a10009cc807e14e0b0002c0800ad900521880060800107040664807659b740007e20a56400080da03c004605ff58000c080bc4100057080a8d2234000420555cc006e614c600066,
  0x3b719c001208002a10800329010b81008e0806c65001764804808004094483a480060807901000d988048100001f0e3ad8801204ca04006e08006fb003bd8806414a690001e08008db01296c801208000672ef650802a080e07b001eb4802c0803fad00560c80f4080276b01266c802a082b44700025880020b254c00302c5984003608018c71beb88803c0803979003aa080061f3484005a080aba7000be080044dec68008a112f2c001208000e31393e0803603fe3400424b843006600805cd700033082280770a000380800089667330803a08f8f5d00005481a4080be7f006fe4802a08000131339e0802a0838767000054800c218904000e0207680046080a22f00027c800679ca400024085a353000168803e0801d3f1a48cc800c062f4400120d1cc0002a1c7aec0006089f6310000a0801e0800313d327dc8064080684b00f99c80084cfdcc00040de5dc00020800fad104bc0803c,
  0x30e154058208539650001f8800e0803ae5045db48036044c80001c081d2ff001608800202435c003063653c0028024d74005a2102a0003c042a68003c0801cf314019080680d762000040addd800200802c09024478801c0b7d20001e1c9be4003c080568f0043d4800e2685d000100c6f3000e00800f53005bd080a80c21a0001e080049d08005cf00411500dc0814035000a14811a01e58803a804f578011a082a30100021c81b008043e7007fd4809290ac30000c08000e308002dd030bd9000a080040709692480320774200018ac9f700012944ac4003a05cd7800360321e401c2071448004a064b740024084a4410000d4800a0eafa800600802da10524b8806233f9c4002a080c2b30022608048080021d03e510817227fb1c0006080317300282080484d643000202004d0015603e89404e0,
  0x83a7170006d0801808003a95a46c0800a080510d036ad480660a28a00072080060d06c60c805a255b58016e080024b00ec04801e119c70002a241b9c001e080044905c9a0802601c0ac034c0800b1525da9c82700800bcf06e5ec80060c9c3000120830dc00141cf9cc001c42d77c000261a458000601ebb400220566e8003c08001df015d808056631d2c00240a162c00120894b1300008881144d17c003a8080959f000530803a0ccc9c001e0251400038080146f001d50806404ecd8000e0800337ab259c8010080159b0dd064801808005f308436c800205b4f8010c08002bd07ed8081d4699b280014080215900aff08016169a34005a08004450036308038083413b0005208024081a809000248802408023a7080570803a0800e71229ecc801a01f9b8002208085fd00060c80ba701730002608862af00011c824067d1dc004c,
  0x8033ad000ed880400800a1300a7b880443b5b10001208000c7017e6c801210cc48014208001e724327c80bc66868400720be058000c080243d00097080042b657800380d60a8002875d3c800140923a2d000020803a081268b000f84801ece6d3001400805fa10017b0807e0800595004ba4807c082270b000d2c829602f0f0013003cf900096c4ec0c014a08031db002370801e2618ac002c0800b65039d0c802801b9e400b6040660000a080025f040b6c800808014453b1cec802408034bb00112c80523961b00020042b50007e0800c5f132e2480245cc6fc04a20806ae700061880140801537000e60800c081d72f000088801604062c006e07f6400058080038f0453f0806248aa6c003016dd64007e54ca70016e080004903c424815c15e6d400063677b000a0033f30001e09731400080800be900194c802a,
  0x87c72d000088801e03d7bc003603b12000648ec4b8025a10d2640072080169f006580800c27e408003608001cf009e3c80f6080098f0527b080cc02165800b40804549010e1080060239ec00284a3b5c00c8834eec017a080f48b003310807c08079c9000af8806208ebd4003408001f7040824808a0aefd8001e080a76f005424804a083b4eb000158802e08000e908001390210fd00300800aab01f08c803c0801d95000a5c801809be41d00000c805ac0a6b0002a08004eb009f0c8006080af6d0004b080ae0803e2900393c805494995c0098080f66700071c81c60803631043a1080604b2490002a081495900045c806e0801c2702150081540803f4104e85880320801f0f00293c808a0829fe1000aa080a00de120001815f0300068091b50b00002080b40a35b01000008801608a8d7500003c80440800dc902aadc80240803d9d0004e480b42ac67402d4062f1c00480308040122,
  0x3ba000054080332b011928806c0e178000bc01b3b800460804bbb00840c801e080548f000540808c080ec21006f5880280593280002086f9c000a08004eb4bec40817c4f5e4800a2080927d000ea4801c08007cf00486c80140801feb01d114803a080040f0faef0802a08000970ae9fc8014080006503244c801c3689940032275078004c03ea00000e08011a50015348078080022301ae9c80700fab540020275e9c00700802f8300b664803839047c00520800c31127da0803c01b5e8074a7f9584003c6d2b64002c01e694001e08024cd003ed88006080ffa70001c480222cad38003ccc3f000020080403f003140805a04868c00421583a8004ec6254c0016156e40008008006fd65014080420850f1b000094806408128bf0010bc800e0803d1905411880180802f090159388094028500001e080043fc33f0c807a90be900024,
  0xa3f764001812990c00260807895012b488190080246b01b708803808000610800115159569000408051470021608032082bf6700022c80120804bb3001f18800a080149921107480123e1420001a0804723000e54800a08041210406988164082ddaf000370809a18a5b401e8080b8190032a4858c94a58c006008038a700a554800e0aa3c8000c098540002e03bed40062081f3810002e08060081a24500022080100800445638940805c080044900a67880de1e185c000407aacc000c0802be700882c8018082e5e900008480303008c40026081325b00073080580814137000660801a0d955c0006075760009a13d43c00740800e090058348004082c3bf00059480728f677800de7a24ac01340800f25018544801008066950024fc84e2164b7000180800101019ba0803408006f10026e8801e087dd40050020314003c080137b10ad74808228c620000205a4fc002e,
  0x80895100075082760da3dc0002040d80032e2d912c000601e708000c080a83b0003008024aef378002c080486d00206080060800493033fd480060810e470028888030312e080042080068504cfe480040c1554005a080307d0879488002080147521ab44801c08001cd1d7024800808023e30041b48018725084002e5a681000263427c4002e0801741001f98805004a70800420ccefc003c080217d003d7c807808077ad002cec814aa35a48000cd9e530003c02f3f8012a0801d5304e4bc8110080146f001f4c80280537cc002a33c060001a086b80d0000dc80400800a8104e144835c0800eb915397c828614f4d8002c86fb7000a608007730bcfac80207545ac001c080612d004b3c803e0800c110039708010080106901e270802a08010fd0047f4803215e61800de0c3b3c00305711ec00b80800049080024107ff8d006e080028d00d310802e,
  0x1bcc580034dcf050000c0c238800140832d000b208086cf009ccc80360800971a8b040802408001912e25e8803008002ab00feb880060910bb7000024804a08298f700083880220d53fc004430820c0030b50c9c00340c62dc007208000979ed0008014114fc800040644d00014076928003428a64000200801993003d00802e0c5a9c00960802ccb000a9880182ae71800da01ab940004080591700a32c81b608041bf03dda085e4054ad8005a083c9eb00017c800c0802807016a24810e1f1830000c0801a51194798807208009ad00577c8010081273900069c807408000a308000bf0791e50012080028d006008805a080a427000454804c0dfa9400240800b153252e4803c08000470be3d480140715ac00160230b8003c08000bf02b650800208124cf00100c800a080698900934880720857df900005480024cd470000a08002570148d4805a08020ef138dc8851c,
  0xc730c001038accc002408001a53add2480486871d400f60958e000b0080011b101c808046080222b00123c8104080db43000fc48064083a2bb00039c8018080a715000264800208023950007d080be0e8e54002a08000c7014760803008176f50003c0803cbda1280122080127103954480ae0803b890016e880cc080008b0b339080ae0851e9f00010c82d00800b290014fc83ea089e3a100004080300802605006ee0803a05067c002c080430f00086c8054080406702f17c800a08005110272e88002080348100283c80644469ac000c08070e5002a3c801e08008dd0e86f8803e0807e3501091c804208033a1001c488004080051b0036f0805408002770075d88020087930f000028801c01f4700006040b9c001e0814227000108800e213f440070045894000c0801e0b01461c801e0800199152c5883f80800b930f55b884c80800d01018298803407b4b0000e01a33c000a08008ef24312080060806641015b64800e,
  0x80f9a3001470806808002a1005ec0801618776400ba020ee00002080748d009454800a08076f100574880800823ced0003e88066169cf400940800c6d91512c805408064150008dc808c0813c790007fc81b6080027705f19881500805f57003d8880e20807019002dcc804e0913c8001ace8b1c002e08343790003788008021b18002a0827d6100014c80780848cc003a655230013e173a5400440de5a40036080370100e320815c08039fb0268b881e4152b20014008110c5000260801c0826a35000a38801a09b90c000a080267b0a70a0803c0800d4f00ac98800c1ade7000ae08001df02d9fc801a9b870000dc02b368005c080ecc900359080a808032770053c08264080062b0261f8808a02a7c400120800bc356aec0800a080563300e214806808001a302adf48402080b947000248805408019cf003b30801c08c0f6b000078803208020ed0075bc807c08be0b1000024801808000e9080011b04395d0014,
  0x1597f0001827da60007e080132d00e9a4809a080892d0019b0802618fd9400481a6b54001e0804c2d00404880600d0ec800700800e09125fe880c067e1380044080028d054d3080640804ac30009d881164b898c02bc0800151045e7c82c0080c1810001b480283847a400500800ffb0f86e480940800445010fa480260800029080010d10d1e1001011928000260800bcb1b977c80100267e40002080539901e190800408086a5001728801a43bdcc001c08003df08004ff0056dd00068c58900014080e8db00194880422e6b5c000402823c001e080b5730008a08014080a1530002c882b808c3cef00002881740800097208ca083a808000e306821082bc12e0b8000608001cd0f2004804201baf8004808b3c800120800161080050b026305001210215000381e0f80001208365590000c4804622ce90003808002dd08a86080105f28c0000e0813523003d348004273b040006,
  0x801f8503ba38800a0804f2d000bf4800c0800a6f03675c801a0866727000058807008019a917ad68801e08687c10000b481d603dbd0020899a7a0009e0409dc00a208000a76dc220801608002cf009c3c8012080a6f1002fd080080803d1b00298080060500cc00760934d0100001881ac171970002a08b84d7000094818411691c003e06cff8008e0800083080025904ca3500ec0802b550a687480360822da5000178800a0d9c8c006808009eb01c814804608006c501daa8802c08001fd2358d0804c080e0e30002b8820a080786d00585c841408000bf0f82bc8014021f74009ccb31940016048270002008004631a34d0802208010e7000e34800e08009ef005bf080480800ed500376080ee08d0e40128b940d400ac489f540084092de40050089d4e700004c801e0800cfb004558801005503800021a51bc0018080049301c60480a81b97c4001c11736c000e05d4c00018,
  0x99d23d00001c80360842683000338827c080694f0109d083b44078e800ee03fad40026160a600040080fae70040e0802a03f60c0024d521cc00300d3cbc0068be3964004e0805b25000a288022c4c3d4003c080753b0094a4800e24e3e0000408005ab86e6f880300800e17001ba880680800a8b00a7d880360347e4004c209f340026083ff1d000058804209525f900002c80fa0808341004320802a08402dd00003c800e0803edb002590800a08002230800305026a9d00080802f750006ac800a080015d00fc488062d69a5c00580c85740138080486d00099c82820800517003ff0861422f5080022080179b02868c8020d6193c001828009400540f4924002e08004cf0052b080203a4f300018a013c0005a0806db1003d84802208013c3012dc88014134320001608076330029f4802a693f60000208020b10188fc8006080a723002f3080120800cbb1c11c4802a,
  0x771dbc0060080010f235d34812208009777958d881e0095424d0000288040080033b009dc8816e6006e4039208002a147c168800a45d17c00303744540032080a04f0016f08012093c74000a08013910484688014080035b07eb30807c080010d163ea8802c08000e55d320080a016674001580878bfb000110805a01f4ec00460800fd10015f08026080062b6cefe4807c080cf9b000d148062a82368001c2200b0003c080007108000f10219a90246a3457400262a88c000660802dc70006bc8048c787b40204081d69900058c827a13e6780054080c019008dc0800c08000c51cd478803e080259f00124c8046621de0004e08002811eaadc809e5ef5980024080028305e300808808903e30000f0802a08001f71088ac8014080754d00023c801001e354002008015f719f424802808006c5066f6c8012028260003201c2bc016c080001f088c44813e08008a575f0a880020802fed0013848048,
  0x703c5c0038081b5ef000e8480040832dd1000054804804e534000c08010bb18894c8056029750005e1c631400d408005f301460c804204fd08000a081a953000384804e0801cf317b6f88018080cab500064880aa082af2f0007dc8046080003d8bfae88098080804b0001d882fe2a759c00181887b40044081d7730007c480100803a2703fbac8074085d8ab00013c8040080ebfd0016a480060861cdf000030800803f6200028080025f00e190809c0800be9001458800c084a8000302c7a2000240800fa70027a880f00807ef700ece8825e0801471033a2c805408f1e4000808271010001848010b74c2c000208000830b8420800c080677900096880600e70f80028080101f2764688020089558008408000c1080024b04c2b1004e08002f52fcc5480180801fd30a140480b85f17a4001e0460380092044bac006a2311800036084328b0003cc808c0800cfb006f34803008067e50151c480e8,
  0x8969c4004a72b3b0000c08012df004448805a1ce8b40102080197900fca08016086457700003c800c0825fa5000b648074173a4c02f40800f3100218c83a60800977002b80801a09d69400220801945000eb8800c630e700026080e9ef002434801009a4d0300000c804202a300001e08273af0001a480540800e350019ec800608003cb030750804ebf148c003c19860c000608032d10029d0807808007b500ba008026080020b080023902aa65003a080201d010a4081387f6410000c0806aa30082f8801a317cfc003a2f5b30000c08608800aa080028756c32c8072046e4000241c03b8004808198eb00035880ac04f890003208039b30343f4806c080026508004a3006165028808038dd010a54843814506400162733a8004e081c1cf00012c8008b77844001008020ef005f7c80440821ce500022c80fa08152e10016208174080444b02f8f8800808007794dcdb8801c0800407152f70808a,
  0x800e590368948014a3d734001e1c9fd000282392e00020097a4c7000020806a085cc8900005480ce080240b0045508012080ac5700820c800c164d04001c1d466c0426080063d6bb590804a0804fff0020b48036081f10900029080b40803b590004788006080771b0038b4801e0820af500124080060808ed300061c8054080af0900371c807009090c009e0800c07018f7080360803161000c7c83ac080629b000f6c802011d8bc001e02bc90009a0800d3d16d6ac8006080010d3b0af08024080134f21f9a88096080008906c084800807022c004608040b10028208050a177c0000a2317a4003608000c708f6408042187b0c003e08194db0006408012080035b059f5480284136dc00020719a80054080496d006260810008000a307242080da08008bd43cec4802a03e55802c8129318001a08a896d00001c802e080f6ad000b88801e0a05aa100000c80240800e3b04c2fc80020808acb00ce308016,
  0x8000531184d08038080016f0828a0809a080096b5895b480c0963f3c0014310ef4002436eaac006408004a9003e9480a2080133709e730803e04c84408be0aa008002ec0056400422a733800ce080044515dfc4800a34366800080440a800186783c8001c08001c12b8270806c08003cb0eb158801808110c300361880200800acf001e88801e082ecb7000614800a0808c0b00670880060adb74000808007ed02d73c8010080016108002e700f3e500181a8554003c029eec001a080004308000710cb541000a0800827bd59048026080033d0205a0801c08240a1000078800c080384706219080060805c770040bc8072081aa53000ea080780800859003c90806e0808bd50008ec80a208099cd001210835808007c934a760801808009070108308030080048b00c6f0800c859338027c05604003064742ac005a0822d77000180802608015650f6e0c80469a8948001a08044650023d4802a5a21200046,
  0x800ae706c81c801a4e0340007c01dc5802182472c801ae3e628c017a37cf980096083bd1f000204804a040138003a08000530800065042aa5001e0323e8002c047b00001e63bf2400d8026714000a080098903cf0080a208000e508002cf059f7d000208030bf008d388012080b2bd00023c819608d945f00004880e008015f70021c880580800dff006018801e0800101080038b04ecb500120832b030000d8800e020bdc006a08037010005b88092080561700043480e404f24c004e21836000720806d73000a2480f609d670041a08047fb0006f4817a0802033001eb880106c0ca8000635a0fc000810e6ac0064080010708001b102a2f5000208026810191e0801608024cb002994803c08002092e0ddc8080080015b070c4c80b20800f530194b8801e080068301c08c80140800a9f00b18c8040080300d05796c800204775000040805fbd00ed78805c0eb910000a0801d3f078c6c802a090bdb5000018803c,
  0x80ce47000c3c800603b56800080803143001258801639030c00060b36a00020027c20003a17a354005c08004bd003cac801035e614007e0800a612450888090029d48001a09385fb00001c805e06ab7800ea0b6034005a139bc0008a05490c00a8080228500b304809608001a508002390304b100742e8868002e26307c013e23169002540801ba700897880065858a4032e1d03a003960812d0d0000e4801a842c00001641bb6c000e08063eb01a2888006081895f00024480520800d13008e9880260de3dc00126fd598005207a88c00140839e650001548004080ac1b0004a4806213db00003008065ff003160803a0805a4006e08234c10008b0807e08009e30aa4bc8028028a04004208007cd0e4480807808001af5d75f080bc08015170feeb881004ba548000e0805789000364807c08008dd00216c800208008413800008046,
  0x8001c9560c30800a77a144000e08070ab0142608016080d69d003c3c80268aed380034080004708000fb153d81005408007d3007278805608001f3075224800c1df91400780800be100159481fc6368ac000808044db000e2c81e4080a0f300066c82b20404d002940c5b0800f60a023c002a05d7c8004a01ae0c00424468300016080156b038904801a0801d9f01619080160800c250b985c80020c18a0000c08003e51b78c8800608366a300026c801e029680005e0813195000174800815487400160800175023e08805408002930622e0803e0805071039cec801208054130040c08010a933e0014608007c97808d4828e5607b801c80801fa5066f0881443456a000f608005c900616c820a080348b0199a0806608003130231dc800463291c002a082c20d000078801804edf8000608000b519b234803c29115c001221b9a000720801b41000e7c801a08043ed002098800a,
  0x8001cf093c24820a4046e800f8027da8025608003fb02df6c80a42024b4003c16465c00d20800283010058803008400f70002f880be080045d01451480020800713982ca8803a149754001424de5c0054081070b0000f4800a08018f512c5408008678eb000ac0800101552e88805603e7c40288080044f4bd95480a6083a93d0003908018080048104afa0803606c6fc000208035a1001570801808072d701c18080067a9b54009c08002bd020ef480b2080003508005bf095fe900b47d53500066080040f132c0c83a40800e27002a1480e808016390781748024b45dfc0012b10ba000422421e4000e067b800046080189b0100d4802035c5b4004e080067f00243883349fced000a40524a80012080051b120df4804008084ef005cac805408084af005d9c800e0815da9000100803008019b5002260805e0b5e24003008ac31b00006c80420808225009f008020081ed970010408018,
  0x8005e7133890802c0809b170079e880580800b032004188008d8536800100800d2d01e138803886a088001601bdd4001e080a2b30002408084080023900ad5880e00800a8b006da880602a2c38007e6aec94000442612c00420801cb50624308018057600002c5b46a801c608013430136ec858403995c01c2972730004603a3d40074080f503003d54805a080b7910010188004080131901f26080060800dcd39cf9c800c5586e400260809815000190800a08012532fa4a480260c92900004335e68003c08008ad00273080120800d13004a4c80c808355d300008c818a0ce8c8004e0a37c0500000c8012080040908005d50037c900140800e0900442080903ee4c000120a871c001c08005b30125ac806208012731b812080c003ff2000580803d3f0038708126080b2150017f4803e9e24a800b2034be40002086a18100004080367ce3ec006496b12400c0,
  0x8001b100c524804608047cb024bb8802c3489d0006601c3f40048082a72b00005c80162784a8009e636524013e08015b5010130825008093730001b0813e0266c4012208032a7005410803a081278500411c80320800bdd28f05880041804b0008c080e915005d3880160994bd300002480080805aef00a3e480e80abd2b700000c8038196b1c00d003437400060887d0017c6d27a800ee0800107080013d160555008c0807eb90018bc812c08007cd010a3c8102080c0b5000938818a080b7d3000b9480b03a2424003608006cd00324880040ddd0000660800347009024804e0aa148001a07e854002e75fbe8002c01d750003a02e9bc00480801d710011dc80b402ca3c00b00800883008b4c81a20808a35000360805a053c9400560807d8f001640800a09eff4016403172c02624dac60008a0800269313f14800608022e500af8080087cbfb00010,
  0x8005518f4d80803e080109d07f774811a3206300396080e6e9001bbc8016182b380024080003d08004b1090f31005424f288001408001d30138208012080149f1a1e2c80785823ac00460801475029f408036164e2c00aa09cb00003a08011d11abee480120241f80014024f40007c08015cd00bef880420d85f4008408004a9072714826c0805c4b0004f4806c4310fc00041284840096080708d000c188036283b84000c0800ed1017b74801e080146f0037c880180a3938009e08000d30133ac805a0800cb97dd12880060d660c00160800709973740800e08028bb00614c8060999fbc016008005e700cd4483a4080037702c044801ca78c2c00960801a51000df88026080038b005b04800a08000b50177788032080021d134ee48018080b5790027d4802489fe7c00220808759001638806c0804a5d00156080320809af7002644801c0917ec900003c802008041bd0013cc8136090338d0000188002,
  0x891e6000a830047004120805441029fdc81bc33911401380800fb300774c802a08030d7004770803e1c27840010a407cc0108080293f00744c80b408000bf284c1c8008080efb30006bc802408611770001e480060d1278002408053fb029db0801e080e2f3001acc801e09fcb8003408007c3006930809c2020c80014150670002808022630164a0800208000350449e4803408304390001d4813408054e901084c8058080028300ed84803e0802e25009560800c15ac1800240805047003b00802a08019491b5bfc81481d262c015803704c00340800ce50121bc80269b9188025e76198c016e080ba6100016083000801d7d002920805810eff0002a08002e33e6394801a0801e0b0139d880340805f5700ca8080680802c8103c6d0811e12aee400120801aff1f4250801e06227400604b2c34003c0802e01002fac80182ed94c003e08004fd0165d080280800851056d608030,
  0x806e030059b8805020bce8002808fad8000c3fd95000300e87d0000208005ab047e64804608011830010e080260800191041c9c802a08022870051408018d616300006090735f0000148030093614002e2dadb80186600dd4004a083f1d9000358809008000b51144888732089a7c003a01bed0001e08000ef3028ec8042080067f04eff0801441ccc8011e6a44e4000e074ff00016221514004e0800fb5001308800e0802b3d02899480120800989832ef8805a08009d95fe31c8004023a9c004a01e6c8001008002c557ef2880080821e830008f8801009e38f3000018806008003f17bdea8801246ea4400620801d99152de0807008132b50000c0803008041090014a08026080901700f91c800406378c0002080b8130018688010b5f7e80084080038b1fd22080060d2264002a08002830096008036085dc4003c080536301149c809e04a7a000c0,
  0x800025121440802008002a59ef20080340800f0d08dc18800c067080008c0809dc3002098802e0812f400a4998d7c00d6080b05100c4f881fa08006a1003574803c0820dbf00135480400801231002334805c084a94001208392a5000170821413891800a408a1287000020837e08092cb007b1c803408261a70000b48012080061117b368800618f29400740801a89043634801c58d6f40084029ff4002c080075100bd1c802e74f130002608007cd975c2c80841abef4001c08001b700f3e48018080013708002e705b92d001e7d5908001e14baac001444df440010080038f022ecc818c0800419215c34832608005c9005870800408b623f000018809e080250100097c804277226800e803487800120808351003abc80360800e270014e88020688a68001c26a5d000240800493003b5880240917a000180820897000930808c08003fd0bde38800a080064900cda480920805f990003e08004,
  0x24c9b4000e0800a850225d08024099418007808d028004c080003b3a85408446080f76300086c824017398c012408024df00564c802a083a31b0000a8804a08066730003bc805ec9ed780062080004f080022d04789d0058080fb17000174801402aeec000651b6e000b408017c9012da880fa43e354002c081b4a50000c4802a990f98003402d6f000140808a4f001cd88012080038f064dfc800ad4c01000320800bcf3ceaec800a027588009008000a708003df06928900a408017ff000bf080cc0803f3b000a488070083419f0001f8803622ec84002a1a4ca80054080076d21e6d080e401dec80008d2e2b8071408012bf061ab0801273477c00160802b6d000fc080147c0be8002e08007614b1d6480180269c40014167be400240828cf700074c805408044a5000ff48082327a5000b0656090000608009a929bc3c800408103f9001d34800c2223240012,
  0x311800024081a9510020388096080018d1553d480f40802441002b4482540909ec00220802b6f0033a880120b50a4000e0bad480010d24d58008a0802a1303d05c80b4538d7c016408003050058c48238cb28cc007e08032e9002bf880365e395c00800800427005e9c80700cfaec0026080229f068470801e081a75b0001f4802a11ff00002a91bbfc002804a364000808037df00b4ac803408f9dc008cba3ea400300800b1b04c0dc800a16e438002442585000241b4d2801500802335006798811622c75400e8ca90a400b6212d4000dc0800a3d1037888008080004708000a70e2569007c1fdd000078080395b0492908042089dc6d00003c814008068ed000fdc80fc106c0c00a64588f801ec0801c73152610809602628c003e080011502bf18801246c60c00160816d8d0005e8802a45a944000edc8508002e,
  0x1b2e800bc08008ef01c66080b4020c38001e08006a131f8bc80fc01ac4400b408b3ac013c2165040194022d3c0048072b7400460802e9300486080b408012b319ab388024080011b0800199032eb10008231ee00042080de410007c4807608001cd08005ad00b01102062e6f1c000a104cd000d2080033700af14802a080d76b0001c8811408032990779d080cc080451300850881383e25a800680808ac7006788801008006a1007ae880aa0800a7f003514800a08025b106669080502b289000040800e8f1f5048804a0802cb306fafc8012080028311f7b0803008283630000b080420801e3d1a8f34826a0802c35002798801e02dbfc00889d9314007425f57c004e0800d81032a8880d8083128f0006f880360802ff9003d2480346249b40050c0167c00763d6038009c080181d0017a0800c807708001e08a534007a080e71f0012b880ba0807c69002a8c80646ac014000e,
  0xa354800a40820885000100805a08242e9000164812c8a6f3401540800209069d74825e08000590800071163f5100cc08003d70519a880380801f99014ca8807808017bf009bc880040803e4100207080300801e4f11289080500806401000dd080160211d400080bbdbc001208012c1289ab0805a37e1dc001c0d4de4002c0803fbf000f7481540801aff00242480560f92780070096e88013424dcf000a20800b99094bc480be08350870000f0820c1dbec8021c08c0547000040802203398400c237fb98012c0800bcf327d60806a080522700165c802a7676b8004e080032b004f44801a03f698000a887ba400b008017f5086efc805808326b70001bc8038080267b002b1c81d418648400284857b4005a02c6580006219cfc00360804a8702f5b0806208002a50726dc80e81971b4004e02cc40001e08002930a0104801e0801a69001ab8806608116ad000e0480d2,
  0x8004cf08007cf003f490428b573f8003a074d6c00027b9790003a0800ffd1b3f54806e0801df50393408058080f2ed00267081ce080ba5300b51480b0627ebc00820805ddd0083d0802c05fae8004e1b6aac001e019fa00058039510003e18a81c00580800281101d84800208001af0bfe0080583fe9700132025cd400060463200026a16b64009a0801f6707afa0802601ef14001c0803ab7018c8480b64b181003100814f5d000ed080860801eef00091c802e5e3c680038425f68001c0381c00006b69ed400140456a4001e08000710305f080300800a57004730806608020ff0d877c803a08553000ba0411e4004808005270bb6d484c208002770316f880140e5a800004332238006090f888000c0800029148b60802c0803fcd001c888024179800000c0803d3f0011188030b158280048c744880058,
  0x1622b80002080457d003a1c803a11d9600008138a700010080037701ccb0802c033b98002e081f7f3000534804e08001fd045120807a0629fc034225ce08001808001bb8084a8822e0800e2100d994807079d3ac0012625db800081dae3800040801b6500b280808a08037a30048e480a803b6ac0032080b32700aef8801608002c50d76f480540ffb64003808004091b8564803a080222b002100815e1f8fbc00ac080260b0f5334800c0942f9100000c806019211401460329a800d2080357d00280c805e4d374803bc5e29b0005808000df080092301410100200548c0003614b9fc000c08056890002e4800402427c000e08000e508001cf0317a9003470bb1000140a6b5801122a6894002408022ed05337c80501054dc00040808e2501076480ae2d95b801d6055d540052a1a978001208003a103a8e4804a97ff30001c,
  0x8024f704397c80360ac36000363a682c004008084f70116f4806208010c9005050804e63bdec0036080189b007ef880eebc86bc004e01c83001320e7174021c080143b0072e48326b64928001ca52d30002008031db008ed080182d6260001841da90006008000f10800199062bd100580802cff0afa40804408b0d80070080024b0062b880da3d1e7c00d6080002921c0d880720807cdb000b948032080051b007870801e199f7c0016c716b8008a0802965009f3c806808499400e2865860003e0a391c00cc04c0e400942bdbec00da08233dd000230803a051e94008cc9e0cc01baa767f0003c08001b7036c1880d208231b50001a4816a080f01700074080e210014c00201af57c002a08002f90325b8810c08000f108001bb0a9dd1003e14e7fc007008001610a88c480780809f61000204801257f5a000b008003d100c1008034,
  0x1b7870006c08982800c00a9f580436080085dd4628c83e6aaf900002801b4b0005c08005cf0303b88028080067f006f18800e0b8aa4001c5158d4001e080560f0004c8800269851c00040807f430001ec803e08007098059d08070032bb000c0080016146d37080ce0800acf0e485480183a5d6c001008023290463d4802008020e700568c80840843735000044805a071c08000a3252cc0054393c84009c4ac28c010a080116f1a02c083e208013d50036cc800e0800067080006d11c8a10394022a580030080545f007218804408033fd000d70800a08002a500c2c4800c0800c7304a5a4804e0800035073398805c080246b086ad0801c0ba1f8000c080005308001990889810014c65b4800580800a7500d548803e12e3a4004c080052f0039cc8032121a90003603425c002405374c002a08008bd4521588036080253d0007ac80a8080d9790003f4802a080023b06b8b88006,
  0x80059502259c8020080083f03353c8034080176301b75c80560800bb702f530801802572000c60802b3107166c800a0fe640001215efdc006c08ae7190000248032086bea30001a0800a7ade64002a01d538003607053c001e147e10001a080b647000974808e131d000084084e37900004880d803775802e80800ffd021ac8802c100001f286b20800c080474d01d768800a1aecbc001408003b300913c806c1868240060035cd404848e0134019423f6fc008a0802ec101681080106faa70000c0810f1b000348803069bbc8002a080122321537c803e67ef28002808053f500a63880060802b3f0035c4801e0800d55519bd0803e08002ab0eafec802a0e19200012040d6c000a173ec8006c0800e5d007dd0801402f81800b8080080f07f458805017219800a20d64ec0010080135700648c802a0275a0008a02d7bc003e,
  0x80025902ac94801e0811aaf004430801c7b64c80002081a11f0006348030196eac001e175358001e38c17c009c15c3dc001e06df28009c0805c51000df0804603e3f400600805273000654804e07db9802b20802ee70009e485240c223400422defd8004e080043f052aec8054080644f00fe6c800a080069d1c8780806c08004c7018858803e12b5fc00240310ac003c086fa3f00012480400800611004644803e039fb0001c04c5a8002409ce10000e188924001e08013f9002368804c020a00001a06824c006a02f238005c2f4940007628000030800097dd81dd00120a2ab000900468f000c008000bf080020b01eed1005408009e3013278823617971c01fe080057711ba80802e08029ab01f374840808001cd0800355010b0d001a2b6760003c087c68000a0a5ca8100000c80320802ba9004450800611c4f400820c3ba0007e,
  0x80064d003b7480364227b0004008000df7823108038080654b006bc080c4080147100787881fe199e84012e10e9a000823d05b4054e08000a30166c0801808362650000d0800408108430026b880060702cc0096080008b2baeb08056080009d08001016fa8ed006c02f4c4000a08006cd01c698801e8482ec002a030e58002008016d90010a8804e2ee3ac001807c78c00460801f4911b77080f60363e400020931309000020802808003e506a110801208099fb004e0c8002081c42d00144880d8081fe3b0001788084730c3000540d9ec80054727ca0000c08000710800233034f590028080007f03e8c882640802d1d00fe70833008000e5051f30823408000f12f3e688008080341b000d4880460803ec9052e54805c0809b4500e84c8012680510004608005cf03771c80261d3708005e0801c4f00084c80082d2d64001e04bb90000c0805f33017498802a082bff30003c480120801183029e40802a,
  0x802e19002634812c080a0b700837c8018080074b0023c4805608742210001b88016080279b0090e4814c092990d000034809408039ef00969c80f01b9ce400260808dd9003b6080640658380072444654001a0800647327bc080220804dfb001794804a3b1f9800180800eef50f0d88070080059f03565880960c5cac039608000bf84000080080801acf0668f08018080012500f34080601cb1000022081ea450001bc803203912800240801a110256708036449104056a080b0e10075d0801c087ee8001808001f7dc612880260800cfb017e94804608019ed0509108030080003b9d13708032d4096c00226f0858002a45d9bc001a080001f0af0008022070adc008a0d05a8001a1ede34009a08011f53d4940802a080006b3f066c802c085bac00342940b4000e08002cf005b70800463e088002a02ad8c000820bb34006005e3640018080121d01b2d4800c,
  0x70a88000608009355178548030087a1e5000024807a08fb8800308aeac8000c080146f0151d080340800c2510ee58822403854002ec080061f00e9b8807a08005f3a88b6c800a0261600054080149907a80880060801a7b021ad4807803267c0036041fd0000808070ff0007c0814a99ae3402227db438001608559eb00030c8030085c56f00006c800208008ad002f08801801afc8003a096f7b900000c806608029230089b880320803c1100464c8082b03e8000060809dc30006cc803c08000a71e1dc4803e026a80000c08007cd7565d8804209192a3000014822625d2f8003c08021af00672084823a8584003c080044500349c80300e5a6c006a0800e570067b08002426a94000c0e24a40046080003d08000430f89890006945edc00904d7d2c0008276d84001608029690276608030080006d5028008062080170f23ba74802a08ab6110000288022a8f18c009c,
  0xb08dd000680917e000960800b4701d6a4842c05c1f4003a080002f1eff788078080098900e8f8800c0397e0001205c094002c01ff3c000a08006a36d42b080c8080b00001c0680b80042090f2b9000054801e5b7478000e4a13740066af4b60000a05fcdc008601d200002a08003cb139bec806c124c840022080004708004a90324f1000608c2a4000c0818d310007bc806608d0bad00006080840800fb50068e881da080146b006924803e081ad890016588012080042d005f5c80280800cfb00177c80968c9958028a01fb34030c5320cc006471a204005c0802c17001414800c0804b65001a8c804c6ed05400200808405001d7480340801951017e148012ae5a60006e8862ec00a80787240040d5c72c00382112dc002208007ed3d25408008517930001e080166d03767c8004052cbc003208003470133b880a0,
  0x83fa6900007c814a0800239007568805e0811a4d000c24800c080285d00ee2c809e8352c8001208003f5004b8c808208001c108005b30099c100b65be70403b4484c3400340b67cc002a7f1df000360800e75132dbc801424f5fc000c084147d0002e480160c781800b60ec3a4003008051a1008b94803016ad64000a156fa8000c081ebcb00120080a808009a902283082e2080cef5003b64800c01c8540020081cc7b0018448012387c50002a08041b7001ea4800a0800eed005088815c10001eb01c4d080ea3153fc03f00810051002a0c80022e659800762e6e840024c898a40032080038b008000802e54a1f40006080224f00bfb880b63f2fec0042027938002821a4e8002002a968001808011f5012b48809cabc9d003180800595008a8080600800b51001640804001bb400002080055d104ddc8030085eea900019c803c6409cc003a,
  0x81040900123482820800b650292a080de080057701a6148010063984000802cb0c000a0800647006c60802408001b1824b3880120805117004374807aa8b440003a08296db00015c802408020c300149480ba26e890004a0b7f94b00000480160800595b840708048080002b080010d0e3641003e080096b091a4480040d4154007e23cf4000320800059029c14805412b7bc003402b5fc01701011a402e60801cb700a6e080360841adf00009c80507439bc001e0802c390643a88088080546d02aaf8803c0800b930168f080300268500038870b00001808005150526f0800c080031d18a808803c460b40013629a144033808000fb080010716753d001008007790037148032080008997ac2080340271f800500824c4f0000e8802e080d4e30024e480cc080050900417c803eb1f8d80022083b3b900057c80980aaa8c002a1032a000660f38140036435b38021408001b18a624080da,
  0x9b2080000c025cc8007e095beb700000c800608000df5b5960804e13a79c003041b4dc009e0437f8012c08019fd011570806008f77001d408056d500252880be0800b890fe24482a8081fa33000d2480062d017000160802069007314801e0651a8000c08003d7ba31b0802408008db28b9a8803604065c003208062d5001958800608071150066ac800608001bb00d1e081c0080008902112080da083722500044c80dc080006108001bb044cdd00a808000830302c480022694e0000c1e6448005208012bf000bdc807e01dad801da5bd3ac00aa080543b0011e0809c7eb0f800721f7ccc002e085396b000078800e08006a301cabc802e1c1d300008080fa130005e0801e02ca04003406f50401404c59dc01a208023e300622881620801247019284800c08010251c9584800e0afa80007008004e101cb6080683c5650004622e84c00ce0801e8900075881c2,
  0x805dad00045c81820807883003e80801c278298000e0800a2124053c806a080006d080007113b6d900060803ec50091d4802601c000007008000ef05bb6081c278273c00e0796ad400520d513800360801241451284800e593b10011808012d105f88080fc01a568024cb6ebf0000e3702a4001e04d88800280801f9d000af880063f67740002040a3800d008023ad00079880920801bef192254800a08006ad9860a0809685f02c0062081aaf1000bf0800acba5c4006e242c80017e0806085005844800e75b9d800061dedbc0022311a1800744ee870002401cfe802ee2e5b6c008e080074507ddf0807a060a9401d212a368003e297a6c00c6080003d08000650a8d91001c0800cb300fa08806e034754001012da64004a0808bf70138e8802a08016eb1507ac821a080006508001df0633010024080dcd50007c880444e6f700058,
  0x80046301df48804c0801b9d013d40804208017b90089c4811403f96c002a01a1c002541070680016cf365402e43106b400580571ec04080e0c7c001208005170033c0802c080044941630880347f8480007e080042d32e77c80144f183400124cef08001802d268004e07a9a400220800713015378800608000a702e4dc802c08099e50005cc80120808f23002420807e060d04008e1f2318005404ec60001401a1e800304d7b6800240800be10559f080ba08025e1000e6c822c092ef7d00003c8044084510900003481d80800a3d0019148008059e640066b93890002a080062b043f5480fa0d5be8000208000e508004a9048b2d0022291d2000380803551000c1082100809031000ef0811e0865bc00920800a9f608570801c0417780030080004f064ed8806cd44e40004a08010a5037b1c8048150a0c00ee0800e75033b4080de,
  0x8002e702094c809202d8f802160804aed007ed483dc1d6e7400360801387013f6880360843e670003e4801a0817d0b000428800a080e8930001148006080102b0241f880080e5798000408125c900054080660931d8300000c80f0080049300759c8074080006103d9b480049f822c002c85ebe40046080048b0780c08036c6099c001208106070000f0800804cbe00048083ef000227a397c00361de56000180800a1f02c610803c0809e0b00379880260abe3c016802a38c02ee5242c002fa0c693730000048094034ddc004e1086180036080c145000edc80d408014e7000d7c80b80846f3d0000548006080015b90b2c880320959bad00001c8198080d5ef000184800a08007d300303080060800a6f00435c800c0801a23000ce48044029024002e08194c30000d880420800f1709b8d4803602206800380800a57009448803612772c0004080299b0010bc800c07e75c0002,
  0x807cf700151486cc11b61c010e4a7c50001623eadc003808016af002e54804e081316f0011388016b0a2ac00ae080f7bd000b1080921c387400300562f40006029920007c031ea8000c53fbb000080802d490a97c08004a20c1800120801ddb000ec4800c027da4000208054fd0008f8805e0275dc00a20804bdd000438805a895a940026116e2800900905f800ac08538001b6080161b159aec80480801d7b003d7486de218868006208014e300373c80480802ea306dfac800c08011270185b4807c0a158d900000c8002265de00070b3c58000380565300060658030001203b56c000c0a82bc002e080041b005a78800c080d1e30006608026162d6c0028080775d00137480027e28000178080c51b007050801416e54800167fa5bc00687a525c00240803599012854824c08015910016248040,
  0x8229e10001ac80462f7e4000620cc934000c6a26140048086df2700003480180327a4002808abfc100005480740c3aac00240800e8f0161fc8048080179b167f5c80582d7d640014926fe4001e0801edd0014008028083754d0000f080840800c0b03628880a20800cf100165c800e023b58001e080288108eb4c804008008f568547c805a0835e09000048801417081002e2080446500071c824c0800dc703f9f4838a611a4000240800095080030107f199003408003fb5c54d0802a08002bd00c92480f804cf240006080146b0359c08024080151f0176c8807e0bf9b4001603a8f000300800859001d1080120904d23000054800c080a52b000bf4802c0800971013d14801008002931afa54808a080123100295880060806b41000d8c800608023ef051f90803608000e308000fb40146d002c0e35cc00280800209073044803c0683dc0006080195b001bd88024d8cb10001e080025f03177c814a08059e9003de0803e,
  0x3796980006080035f006b1c802004ee2c000a08009ef0190388044028fa0004e240364000a02871000200801d7b000b90800a08011c30ee674801e08060cd0050a0802a0800d4f00219c800c19b72c001a1a4280005a080086902560c80368e3f60006c080092b00eaf88064081333d0024c0802044a88000420bc4bc004608023b100b1308090080006704851080182165a0004a08f787700004c84d81aa77402003b1194003003d04c0012023528001602250c00f608379090000c0811008111e5001d608048aa3050006a1849d40038080044f08005b3004175004c080357d052ddc801e08001a5032a78800c08002576a0b60804408009f504b578800a080088300873c800e0872311000068800a08088ed00465c800e034298004618c24c003814c794003a501e5800080800ddb17b4488136096384052208015bb012d9882765ddd7c0008,
  0x82e1ef00018c801e0335280024067e6000240835f050000a8804408001eb95cb90806604f454001209071ef000020802408018b301ad688006098d74002e08003cb026d90802c045b3800100800115150f18801402549000160800611021d148038093da6b00001c825e081a5f700014880d86ba3c8004001cf3800383f66c8000a081e3130001a48080080376100235c850278690000501857e0000c24e1f80028138138002008006f712a5b880960807a9f00023c806008007450133e480120ce8b800289a564800480800a2103d42880369ad15400246921840096080058100ccd8800e0fcc340058081656b0016ec8006080202d011130802a065acc000e09a5e3d000020803a032f0400300800083386b5c800824c83c0028080015b0c47f480181cbf3c002409e06402ea080c4f1002020819608000a704518c81700801e890008a48466,
  0x3ce0000be0800bdd0098dc806e01d3480150080032948348880460800c730102fc802a08002f91ebc88807e0804b650013d4800c1809fc003026952c0066100003544bc68c012080090508b98c800e513a2800640815719000de0809c08143290013f88060080abd3007458801e08012b300d62c800804fb7c00480800fd10707fc81080ec0ec02fa03bb780094173b20001e080007108003350d614d00060808321000eb8800e4af014002a08001af0472e8800acaa36400120800337009570803c01f488014a08007c90058bc827608004ff00c7f882f01e05c8007c034e6000120fc204001e0800371080051b0054c1001a1cee5c00040340ec001205bc20000e03f04400120c0020000cb80e3800063bfb3c00ca08a5c9b00004880068bdd0c0038081fcd30013348028080058f0a41fc81b21514c801da083f0470002ec82c858617c00a8,
  0x1a3b6c00040827d390001bc80a208020330877b08042af5ce40018080062b0136d4810e089b80006e0823c590006d480940b3bec04261681b00050082f3ab0007908004057d38003208068ef00038c800a0801381075e1080840802195001608801408013d900122080900713c0000a5f7e64003652d1c000200800883892100800c080491f000998802a02ef6c003a08157970007e080b6080364f0007c48240080b8d5004984809001f8340040080122300545480b608001d3080032b042ec900042588a00068076c70002a0efe34003407b90c001a0800aed00232080400800e3b00dfe080300304800050080005308000f15c332100580800083039f90850a080ea2f0018fc80ae1bffc000929f8a7400a6c56190009c16ba98001e080020901be7c8026081a7af0000b080700249f0003c08000c71dbcf8801403f43000840825127000a58805a1f3534002a,
  0x38d8c00720b01409000008802408160c90024208120080783500202081ce0802209041ccc81b6080025109fd488016062db4006008000bf1bd17c802c080df33000a9480b208017c90b463083da093d840004080099b054aa48024080de9700045c801a032a38000a0bc604000e08012bf004b988022080373f005cc48030100065300a35c80ae080263f007ae8801e16473c001a01f7480036089dc4005e0810b89001ad080200800cfb0059b0800a84399c002c02fa3400120800a99002f20803a080664d0006cc801819a61c00e608009e300ab7082888b71200156020a2c00884b53340014080050b01deac805e0800185019ec080aa9c56a4007c08002b35af60c80c0080010d0486fc8110a229a401501e8ddc00040804f2500c2f480128cc508002c0897b770000b08238080014b0fb3408008080010104669080580f4e00001808095cf000bd08002037fc40018,
  0x85291500005480262132980004080136d04b8d08014bbf348004c08000bf07c290800209be89300001c801e0801795002c5080460805135017364804208007dbcda5e0802a0801229003354806208249c1000698808e08039cd004d1c8012060d080060036618002c052090000c08000e908000f10e07b9007c6ba7e000540803b5f0133c8800c3f58e0051c23eb48005c0b9c30006608089ef000cdc81360800377009ac880d2a7316c005604ec580034080040f0459c0803205f5dc003c1be48c001e04ad5800180805e270004b8800608001b70800277088c8500e80c5d8400200800cf70b803480240838c4100058c80181210e400960afbb6d000008800408001192e73d0809002019000080262000028080706300f69080020aab84006aabb868004a0802ab9030ca48048080468100146c801e080205f054c888004080061f004350802c080bfe3002fd880600809c670018088006,
  0x2eea580114080358d00e38081d8081dc6f0001b0811a0800a810028d480066f9c30000226941c0058080037300459c800e1ab0c000180801ca5006050800406076800aa08012cd2aa6dc80240802c41000f44866c08008cb004c2480100801c8b0012b4800608009775c08f8801408d9c030000408004186108002a08150f10007bc801e080047f1adfd8801808010f31fec48801a66e7340036080170f0010a8811437799000220801e2b0ae6cc8030080023901158c803801cb6400341490c4004a08010fd009c2080c60803acd002aec8336080b61b000478801008009e3584d78808408049d30468008014072f58003a080b9b7000c6c801404a59c007008018a70058bc8042ad48580024080052902cdf080189da2e0001e0800f7f00264c802a0801bbf069a50802c1686080072b40de403e2080952d001050803208038650009648088080bf93001494804215d4b8002405a2d00066,
  0x802f6f001a90803a080095f029ae4801a08019b500cbf880941912e001e25beea40006080048b004150806c0800d01481e3880e2080018d15c48c80ec0805df100134c803c02a74c000a080015d4906b0801e10280400307106ac00420976b000420800b1b6bc4fc81d0080065b4f6bd4802e080d93900087080e6077aec00760803d9d005a1880861567f40084080326302c174802e0801af3000ac8803008019150961c8801a093c64002e0801b55012408803c04c0e0004808077f9015b70812e0808b930080bc80ae08005a7648758830c08353d500010080d6080045d11957480124b89d0006c7f3d58005408001bb02e170802008019a907fe5080300c7570002e0cf9fc001407755402620801cb71034b880cc0800aed01eed0800c6119b8000630c654000e2401f0001c080299b042948805c08000c7492100805439d868002419c1b0004c08004a90248888068,
  0x8000d3067748806008009fd1bc39880220bb6a4003008027530bef14805c0615ac0078081345d002efc808a26987800e4310d2001962052fc00740800a6f8f30a4832a080157f0176d8801e08007550814fc80c608000ef1369308042080279d002cfc803c0800de7002f8c803c153214000408e8e9b00005480200bcdf400d20575300028488dc0000808003df013a3080dc96abd80024a413f000a4965c38001e0801d0916c874806408024d9006174800e07be18000c05f1100004080022d048f18818c080c623000450807e30a14c005007ca24000a084f4950001e080364f5b04004a08003fb63bf20812c104248005a0807dbd00030480067f4b2800dc0813429002b50804202493c00300ce30401440842f7d000234807e090e14300001881d079305803ea080319900119c800408023f304d5a480067766a0001e082166d00006c801a,
  0x829c0f00012c824e1a76b003000453b00132138d8402165447e00024b95d68001c2de5200030080035914be00800203ca0c00420351e800220cc06c007808011ef0b676c800601f788004805b3380054080033504a700804208000ad81cb9480800300bc0034bbe414002a1e2f4000120805db90021fc80260d85b00016394824000e081be990004e8804020e848002c081cb9b0000b080c60893c410000dc803a03b49000060803e630009fc8008080016108002bd02556500f6bf1ba806ee08001850e4b1c802414db0400b60382e8000a1458fc001e0800cf1084fa8800c08035710040508080064cd0004e08007375933ec803408001fd0cacec8050080cdfd00274c8082080aced005a7880cc20c6d0001e080f8b7005214801e08049df020e988044080ca690098f08010080005317b950800e080011b011a8c80881018ec000e,
  0x8003cb0061f8803621f6cc00260bbea00198080008938d0b080ae081a30f00192480d8080070904cc3481ec02b6dc00280310bc003234e7b8031808004eb01c26881de08056e7000fcc8012080089f035a48800837d018007208000df01510c8094080055d002b5c8002039ad8002e01d55c0036533b20000c08006df005a48803c16f2f0001808001cf222a20800208017410033f480960fd070000a08010f3015324845e9b572000a208016690011e4800408002cf206d848050081d36900025c803a0801105005940804401eb6800904dfa38001e0800107113aac800a299f8800180226f8005c059420000a0bd63c011a080007f145698802a080d56500051c801208003471736a08030080010701d4c0806e0812ed10015a480a2080fa25001a208028080170f2016908048080023900b4c080a80850aad000090804208003730718d480921616c800a808043bd0063588076,
  0x144b8800a82320980012080076d2656748098080df13001c3c801608006b9079a88803c0349500018083c599000420801812f030000808000c502daa080ee08021950038c48042076380001808c6301000030804208030a9010bcc80a80801ad500827484700c338c000605f1500004080010f08003df043b79001e08002830d977c800c029bbc002a08004fd0abc60805a0681fc000808005c902f8b48058031bfc000e0803ec300d9f0801604029c00064819f800681a6048000a080005308652c82ea056720003c063998002a08005a700ac0c8010080864d01419c804a6dbce003ca086facd00006c801208003a9021d68800e083042d00016c80a656004001380803a13013410804223d63c0066080084100a500801808001c10092d08068080004f04c0008006080047f01c45c8004080064104e27c80aa0801a2f006b9880ac080051508005290099c1003208029bf003dcc80480811ea300100c803a,
  0x800dc701f504805a080009d0877308016161c34000208003a10998c0801c0800a630c2148807e5b3fa400320255e8002802daf800680800097036818802e080059984366c809808002590980e4803c0800133080017f02310500b89bd594001a401d20016c552b5800ce1ac9e40064080024b0cd2e480204013b400060801e71003b688072085d0f10000ac800c08065110104248022020d1800b608006a10056cc802808000e306255c84a60808c39003250822808000b508001851aee41000a080040f09aaac800c080009708000d3848bbd008a080032b077400803c08024cb006e58801e1fe5ac00960800b6f002220800201b4fc0036924a7000460518f4001e037878004a08005cf01367c800a03c84000600800017080013927be814050080480700326080a00802a970109e0802c09d40d100000880de6871dc00100800b23049b24800c06303c001e080ece7000fa8807a0809d3d00ce9c80420800cb50599208004,
  0x8dd71700001c801c16d58c007a0851f00076c6bcf4009851166401fc080005911574c813a053398005e138dd40506082e04b0008808064080028342f828801205f90400ba081c6f70002a0800216f79c000a08041f9000438800e086464007c2db8bc001e077bf8001e0fbd0c001808003290055bc803809154dd000034800a0801e89010548800e053a740012086d8af00002880b206564c001a08014e300fc50806c080017b0803a8800a25e0fc003c0ec10c000c44da74003608102710006d8801eba4f2c001e0d1eb002660baac4001691ce78000ea4a104004c08001f7080055d0089dd00b4080aa4d0006b480621f40980058080179b0b0fb88020089c8450000e880160801ddb00294c809008072ef005bbc80fc08405fd0003fc816a6dc9700316036d8c00b41e051c00260250d0008a257f8c000c,
  0x805975000c7881e82359d8003c1fd92000b2080030500bcdc808402ed4c00506bb4e40244080075100210c821e081fd0001e080e64003408004bd05892c803808002c5182be4801caa67e4003608574c10001c880320804f87001dd48042082347100107080400260d000960805ea5000cb480240800241144d2c802c08006f119e9048082080023916476081dc0e3b5801cc08001c90742b0800208003e5036a24803008150df0000f4804c08013c302361c800631864800900dbcd8003c08000a7080024b05b711001e3c45b40014080036d03c8b4803c65c5f4000409f158b00000c80c00800443003bc4805447489402c008392090002b480540461d4008209896af000018803001ee88000c08019ed007e00806608023d500284480248c067c00fe0800a493cf290804208009eb0037b4802a0800ac18540d8801208a5c4d00008c802803d644004457120400420800e59514a98804e,
  0x6f17c012628bac00114080015d01a7c880040809e5f0056d08066080def5003f54801ecbe2180062c156d4003408008ef19ed74801e08009f7065e2080500801ecb004c008010080010d9b406080624956ac00ae03c0400076080014b01101c80f00d221c00c8080154900364c8166080038f029508808602770c00640800679002e5c80502587dc03120802afb00160080400802c3502c280800c15124800543c54c00020370780000a084107700003c80a40813a99000374813c9488c4006c080049382cfa4803876a13402103e839400ee0807c81000438828a0800d3d011a1c8012047cf0002e0802ea50588e48042080199301a130800c0800fd31e46f8801208001b700ee5c80446b48b4000a080082300751880324ab9b400360f07e80124062e20003209b53400040254dc009027eea4002608004930305488054148820001c,
  0x3c76402049798a401f65910780018080202d000828800e08240fd0000a4806414160c01ee08183bb0006088120026188004e129374000c080002b52d884809a0800e2f7a7a20801a033e8c0112088ab630000d8803c080045ddb6db08012080e28700150c81e608017ff093d20800c652db8000e04faa4009403a47c001a082d22f0001d0802a0bf6bc003a660498000603f4d4000e091a889000020810e08000e9015fec809a08075a7000390838c080012513b7a8807c080009507a340806808003a1007750800a0800cc7006c9c800c406bcc00b608018df005228806a03c24c0054080fc430001ec800c136a0400808c778400240b4cdc002208002a500dc98838c0800d550021208022080377500669c80622b4ae800480801369009148803a080032b00843c800608011a117bba8805008004b10058b88064080f661000ba08006086f15b00002480505771ec0234,
  0x262d3800402416f800720800b51001cec80380208e40016080008b080013306ce59004406fbf0002e08202390000cc80420800c735fb3b0806240258c002a087b46f0000288148b75c58016a02617400720200b002e2080141b0072bc807608028db006ae0803c2f6598036e0801915000ed480220800ce300a518800c089773f00003080720897a4d00006c806008026290008c48006080003d080004f0b040100360800a8b00e6ac8006080006dc2deb8804a0284e4004e08243e90009b880100800757005b988032079744008808474fb00009c80081db6dc001008016090213248014080aac9004f0c814a08026b3025c7880900802abb00b48883f433de90001801d760002008000b31a70208054090868001208074e70024ec800a09f780007a34e5bc001c080074f003c6c801408059f502b5dc803c08004b108004cf003e2500a8034b5c001603b838005a0816fff00081c80301a3cf4005c,
  0x28f78006c29bd8000960230cc001e060b78007e082c68f000a7c806059dcc4018a079ae8041a0811a2300249c81d4040e24009cb52954005a080025100f480804a08041f9001444802a89fd38002408005651cf07080840800ae53ed9f8802408002cf042b008024080179f047938800a08004cf00429c80a80803275012a44802a0800fd9001500802c08009778130e88036080030500f6dc807e080188500f34080360800a81420884805a08012b5011b60801e080263b0054dc80c4080b9cb0053dc804a0834f4f000058806a06de5400b606d5380130080065317587881860263dc01f20801073000fa880500800fef00bde880ee08054710008ac806219d25800964f9cc400de0801945001270804620c31c006208cc293000040800401b318006c043da00002080a3510007ac815408d58e900002480aa08009350035e0803a07e5f4000808018c10015c4803403cc6c000e,
  0xba100800b695ca6400280813c0100039c800609cde000200805761010ea0801808090230009d0802208017f300180c803c08002411784ac8032a803b0004c08198170002288104023a7000100802a8300159080200800dcd001430802e022d4c00360801c7300847880980842143000178803c08182000060802a2f01840c800c08e234008ec0d02000080800829274df0810208040bd0005148064080016116038c820c0803ba7005174801c1e1d1c00ba084c01b000240805c0812811000848803408018f50103e0855825f53000c008490e7000450802608028810061948034080786d0025a480020800acf023888801c04e1800006080748900b94c8006080127d004ba8803c08063170021f08050822bb00054081cfb50001788060081dc890006f88012091fc2d00001c802e01ba98002408000f104d160801481bea8004e52c1cc0006081227b0000d0802a08000ef05f35c805a2fded80078,
  0x1e5d9000140808d5f000ad880640801df503f900805601b1ac002a032c0004e465d378004406e930001008000290efa30803208004a98e02648018577e7c004c0431dc01dc9c925c0060b5dd1c00280dda54008c080006b289a2480f408016eb0040d48050080052919b0d480060804c73000370803408072170007688044738700008208029e90d5da4805010000133a40bc800408018850011c4804208000c53aad90800c083e66500040880380801f0f006d7880663d3b64006c863cfc01745cb994003601a5100172960c840006080b48b0005a0806c081205f000a68817c0800ddb016c70805ead856c0042021810000608001eb00a05c80620cda80000c080021d08002d70085b900108210b8002c1bb450004c087cf6300016880180807b2b000be880420800e750905c48188072c1c05ce4449d8000609b397f00000c800868a74c003a,
  0x80615b0047d08066080011906f66c800c2c6664005a08021350a6ff88050a56cb8001602172c000621eee0001805577000180800f2504cb00814a099bf5500000c805a1ddd6801040804db300499080ae0803eff0017b481c0146f7c002008179db001e94804e0800ce32d0668803408007090023d0806e08004fd0049948028080161909fd8c807a235990001e18a15c00100803bb9021264802c377a6400061cc370003c0805a7f000578803c0802b8d0689c0804608036e300d5fc802a0824b1b000360807808006a1002790830e647644031208008cb002ad08124aa2578001238edac00620512800018080006107615080e8872280001e08005ab5a0c24801a52e6d0004808184c3001480811855629000240bd0a80006a5ef1c00540d10640038109c540024080019182eb3c8030080a8550037fc8034053b74004e08001cd6b00b88024,
  0x3e99400120884e800080800a7f04a678801e0800b9b01c2648022081087d002fb880ae02e9a400ce08006170033208120333460024c08000b504ddc880460356c400d2080036d374178803c0800bf5150ae08008d34ab0001008074b1000e70803c1416180006080017b0800a7500981d0066080008302bce080122497bc003e0800097018f808046080704f005b5c801e42e74800380b8168017808001eb01f7b88216cadacc014002c05400460800b2d1b1da080240800c2f011a78800808435fb0001588066937ea4001003d3ec00321ae3480064462990004402acc8002e08ed4c001e080d69d00027080e62b590403a20800fb301d68080043316c800ae03df8c001408022ed00494c800a08001f70800599008b2100620cec0c000a08001c10576488026080005308000710411bd007cbbc1ac001aa9297000340511f8001408004a300fa008418,
  0x80094d076190803c093a780018085563f00003880480801a4d15801882200800ae703ff18804847f38800260803599008c44805208003a11f26d880780334c802e8080013d08001c90162a902480f9bd8000408001df080031d03d2010020081eb0b000d40804008035bd002640800e0802eb1002eac800c49bfbc0078054dcc0006062a700054af4978001808001a5080028100f0890022080143b0022a480060845491000228802008012af00e03880180800d1300b3f8832e080c433000144817c0ae4f4004c58f9ec001acd25a8001608007cd01164c8008080052700bbe48030128c44003c0801db301030c80460800d4f09f7f8801e0801ab9004af4802408c3cd700006c80e60801cb50ff0b88198471b18000608004270873ec801015207c006c026f7c005001f51c001201da1000188273c00036500a1c00ea02d100032a06bcd4001678738000060832b370000b48054,
  0x8257b1000140812a024f3c0110080109300206c801e24dab000040ecaa802040fac8003ea08136c70005c4800207ce28004618cf9c0014080e08f00545c80b20800a7f02f7f0800299d63c003a0800fa70231788002080568900217480060837e410001b880360810e1d0002d4801208000590ef5a8809c08024d7002b4080cc1d0ed80114084401d00008080a00800295080033b0060c100240800ec30013f8802619e884003408016392fdf0c801208000ef08001cf033d21027208034a5001a3c806643a5d0001c0801ad70408788036c46cd40012087011d00016880f80851887000038801e08c0b8d00007480d6080f8dd000210818e05ca44014a081a97b0003208094080024b3b45288050082eaa1000628804001aaa80024063630002a9a043400020802c0f03acd882080800449005fb8801202c8bc0020cecc2c00120bc660000408054190010c88042080045da004c4801208ba6a70000908050,
  0x4911cc0008b0009c00120807bb300b9c8803c08009eb088b80803c021638004808002c500894880121b79fc002a0800e3502d400801e08005271d8484811808141f50006b48008080118300e45c8058035f0400329eb430001e3d231c0016080003b0bfbf880a403194000c4085689f00007882de7f492400823c2538000603bb8c0002080004f08000833e70b900a0080392500079880b010a818045608079b7004414800a080010d00e658800c08009f7288570806e1ec8b40046080344500cdc8802a577c5c005a0800cb9067c8080803ae580000c0803a6d00155880100800419020298801808002a17531c8802a020424001a080038f03593080121b6d9c00404bc03c001e0802e9305e530806203c94c001605f04000060a7eec002c080064100556c808e307740018603b0040038080079d076fac801810a6d4013008135e50000e4807a,
  0x80adf900615880186af26800644bc4b000081298c000be080326b05c7848060080187d14ed34800c0254f4002a080016f0800277017a19010a97396c002e0801159021828804a01f35400103d740c008a08004250ed5a0804e08016cf000f3c835c23a53c00ae085e5000040c5538000e0800d0f004964800a080004708002d70b6e99002ab127b4008c0ec2b400b808003cb007884832609ed691000010806002d7d000943116580024748b600038136e100016b05dac008c082c20d00028480c608202930000a08012b92984002853a144000261820800127fb904002e08001bb811038801208003f10fe1fc800c54942c003c082306b00032480260809ce9009368812408015d7001260817c0800bb70021388010023a7800ea080006b022794801a08080d700028081ba081f8fd000bdc8318085c5c020463978c003008006ad01b1448024,
  0x88b0490000c88064080002908001a50b892100129521dc005c03751400ee08002e70403c88002054efc003aa5fd50000c080184d095e98800cae13800024d2550800ea081e5b7000144800202b5a005ee08073f30004848198045cf4011202e35000900801e6d000d50800e240544002e7ae3f8001ec41694003c4d2af4000c08006d304c0a4800c59ebe4002a08015490562e0803c10c3c8001a22964c00223a0cb0003c0815ccd001ae8806808003ad7da7b880820f64ec008405cf94002c0801ca511507c801e042b78000677110400a8080166f05fd74802a080029512a4a88154080446f000c3081520800139080048100ef150172083428900004881040800053292c6081e60800c07030ecc809c09adbc004608169a5001ef08152085b339000074800608d9a9f0000208010080299b0021c0806e063de4005808002a5006b4c8066081df80050,
  0x195ea002907c684000dc080c2530002e884c8240b2800320575d4004e03d388000a21ce4c007a08004cd01f070803408093a7000af880142fcc2000240800e6b01cb8880a0117c1800720800d1342021c808c0816e5b0010848108354824001008011a1025cbc80300abdb6900000c80080506cc000a615198002a0802ba3004d64800808001a509914c801c722dcc001a083e5d30000e88072080dccf00209c80400c962400c655048800f20805ba300291480940800ac104070480200800d810d0ec4804608c56fb000030803c0800c6d063be880380907e8058e3f127c037c080028105de34809208099bf000490802408172990000e8801c08242e90001b08008080006102bca08040024a20000e1adf4400aca1195400020809a91003a88800c4d11d000400234f000420858f190001ec80300806ef9001f5c801a0800493012f88800a080177b016f74803e,
  0x88609300002c8150080cf9b003b6c80e802565c0224081bcb30000ec81960803a4b04894880140ed050002808007f751378080120815f970005f48098080085f0026bc807e08049d30018b08016614b5c0006092c727000018805008053f3011c98802202f4e40062080143302d910804e0800125051b2480220e0eb000921c0954001621c1e0000e0801c19069f04805e080082101264880320800ef90e729c80dc08003370800407011b8d028a01bd5800360800c9d0d903480120802209005438801e080032900d304801808c3db700003480600e1604032e080157d1b9300809211867c002a0242f80010386fb8000c08001b7010ef080d208cd8400320800dc701c138804e0801f0104e7e4800a080d34b007a88808c1b0280000a080040901029c803c08006cd1c344c815e08137e70000f880040800185274350800c080fe5f000408800e0800c2fa1328480281ddd74007e01c65000742162680034,
  0x80403100d02c802a8e71000084080006d080010f4f3db9003c080a1a5000180800608007557aa0cc80020802bfd032b9080581488c0000635139c00a80810963004ddc80660818ccd0001f88012080020b02ed64803e09c2fc100000883a0c48b58001e0800685003144839016eec40026080002f080006bc7e351001c139278000e1e8d1401442230040042891670001008046450006908080d8ded000040667080012080694300d76480bc08e21c0048080079f05a80c801c0805d7900f42c802405c31c0030935a0c0038465a6c004608011630fd38080380803f0d0041b0800a0800d3f0080f4801e080022d08004eb00e041002605704c003008009ef47f93c80481c3c9400281b9f24009207bf1000ae08484a3000274810009bf56500000c80660801a8900f25880a2080ee090002dc801404a8c4006a0805cc30002e881f808017230172388014080e6e9001510804e0801f670118dc800c,
  0x6dcfe800282b8828008603ac9400160801c81003c30803815c3e0000c0800359036b68800608048470006c48024262e94000a0800fe906a6e08006026cdc001408125a10034e48028c03fb400202884b400160788100018132a8000329c95e4000a13ed080084080002f08003ad0c99010078080017b1eaf50805408150c10028088018080247f07d088801808002f9bb9b48803c08002a1005f7080a8080008308000ad033541007a0800269080060d005d650696080019103ec20810e0804c790056d480de1120d80082080632f004704800e067378000608216410001048034505be400661923a800120811225000f6c800c141654000e0800fa309a7b0802e214aac00603281c400722ed9d0008c027c280010033c48003e18596c000a01efd800300802abb00412880020363ac002e08004b110432880180be308003003de780012,
  0x80b2fd0003b080a80802e7f0006a0802a08001df06968c801c0242c400061e8448002c19187000ac080006706a278837441e49003ea03032c001e08000c79a3c6080720800cb98746c4805847b3d400240433440014162a64002a11d988001623ea64009cc9ae9c001ec928f8002a0f0294003e06761800dc05bce000ce08003fb8e372c80160832b93000078807804fb7800148da0400030c9a460002a080051b0237448058b60cf40024080064100c1ec80120802d4d004530800636f9b400740649ac00222e075801628bb60c0314080063d00ab2c810e1c0bb00324080048b08a6c88004036a20006e0800bb900c94c8052080551b002ee08020495fa000700270c000d8088590005a227964000e080092b0023c080101d466000260909ed7000044800401a1b4001a,
  0x63525400764b7b30002c05cbd800340da7300060080275500357080cc223cc800cc08376550005408054049608026408081430005d082cc0802ff50022d8809056c1f800100803c4300fbb88026179e240046c33ea0007e08000e3080019101f705005a198330000827eea000060ace94003c5003b4005a080300d041738800a080a939002844802a080267b000b40803e08007557d72e48010134c1c0090b3070c003008028df00102c811c08008bdd71fdc851a0ef08800c610aba4002a0800191103128804401e2b0000a080011916e71480324b3388008208abb7d00006c800e081e61100027880340803fcd002610809008500d1000030806e08779470000d48024083e0230004fc80240803299031a748028080078b0e75f4801208003c729f7308138742f2000200c81a0001c032a78005008000fb08001253f0459002a02624c008838b5fc001a,
  0x949a00004099026b000018802405cf1000a4426ed80142858ad4069007974c014422dba400ae0800295011a008026198e44002211ba10000e040c3c0066080183703c20880180a3e880042080391d0005b4801e08002831325688034100005916761080200803a5b00115080421f45b4001808a258700002c8018080980b00128c800408000f149218c8002081b1c3000200801e25b7f4001c08000350800049076e25001a0a7169300000880160312cc0014a6f70c005a08005771a9b908064082829700061881100801525032d3881d4a3ffc001663dc2840086081eb6b000ef88276468c9400420d3598021c080058f4a6e40813808017232c3cb0801808009f574d5e0801cb06388004808023f3009438801e080139d038fdc801e08023ef03a32080720803f3b00af448024be3ac4004e13ee2800320b18cc001c0e4264002a08006230ffe588026,
  0x7c5274000409dd940036960060002a080bd71007adc804408001c9098474801208001250f3160800409b3701000018803678b0ac0002082d0a90000c880284e7578002603fab4002a0802a65058048803c08018eb0116c08028640d7000680899c53000020802808008e90037b0801a080010d02989c8036080021d1a1e5080b808001bb08002590438c100e0037400009414890800ae080365300d35c800e083220f0003e0800c08003b3b2d2e88036080c8e3000f5c80e2080020b00bb0882760800043078474848606fa2000561170d4000614c828000c0a0f30000a0d647c0014080562f0007b4809c0802f29003b8c80824c87c8002c088df1f000080810c1f56a8008c3c8ed0005208001af09a17c8002589ec8001c0800223734f70802001f21000643a6f08000e082cc410000f4800608b41c100004080360e4f7400220459f0000286b5a40036,
  0x1b194001e8b9690001e08005c9019ebc801e2a128800a008005db00c5b880120801ca5000ec4808aa51200002c080058f01247883ac0800595217ef080e4362b080054086184f0000608026080586d0008cc804e02c21800ae02e54400960800ec3012f508030080c29f008dd0804c080817f000af8802c0809f430015a080460aac3a100000c8006080009d016db88002153e840096091450b000028804e19264c0096080c39d001970800608003c7006df480220800c770014408024080157f001908801a0800dfd429ba4801c08001cd01db2c801402d9d4002a024ef0001e0320b400463793080026080027707aa4c81269b99f0001e080a55b00154c806080833c006432db7c003c0800083026c348060093ead500000c8050080154900182c825208076c30001f0831677a0540156080003508000e50514c901522c0e4c01a80801fbb00195c80081283ec005a0802fb3002c608126,
  0x81afe30019b48012604120000c0800b47004ad8807c0800cb3006cf0804a3edd24000c0804bf1002ecc80120805f3b0002c08034080041b50b428803c3d1760014c080654b006d588498b2b1580054097ea1b00001080a80839e510000a081e00800a39036e20801c1a9f580014062f00002e074154003c08000250800565131a6d00062fbf20004819fa70008c05c068000c0803fd30003e0801c01a2c80048086a5cd0001f88012c74ed4002a0bd96000420349a4000c1cdafc0032080010708002650151a1021c0800f43008df8837808024b5018da880ac05a8a00026c792dc0012c162b00016080061100a08c80f8080019102bd6c803408001c1685fec805a08e968001e3d64f4003208004e15da0e880ee96b13c003c4c251c024606d218003e5f4f94002e08000bf0a7520808408077c5000f78808408164ad000210801a081d8910011cc8018,
  0xa4184030808e87c000a2fa1e00068080013708001f70798d10006080e63f00239c80bab0ce7000ae0c7f227000004807e08003cb004258801c0c2ac000a80800527008430802a77ac9c003209f518001c0804021003480804a30a504005e080006d3e6e50800e5fc59c004c080dcb5007eb4800e193720001c08038210605b88032,
]

theorem S0 : RSFrame.seg 52999796000000 52999796997862 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504514410011105415554501145504104154514555555445154555141114545544545154555055154100145155544155055145545445155505155515555145554145545545154555555555545155515555555145555555155545155545555555555555555555555554045555555555555545555555555555555554555555555555555555555555555555555145555555555555555555545555555555555555555555555555555555555555545555555155155555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999795991808 0x0 D0 7615 = true := by decide +kernel

theorem F : RSFrame.finOK 52999796000000 52999797000000 52999796997862 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504514410011105415554501145504104154514555555445154555141114545544545154555055154100145155544155055145545445155505155515555145554145545545154555555555545155515555555145555555155545155545555555555555555555555554045555555555555545555555555555555554555555555555555555555555555555555145555555555555555555545555555555555555555555555555555555555555545555555155155555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999796 * 1000000 ≤ n → n < 52999797 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999796000000 52999795991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999796 <= b) (hhi : b < 52999797) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999796 52999797 RSData.cov b hb hlo hhi
