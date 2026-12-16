-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999830
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:56.550083+00:00
-- url     : https://prove2.me/submissions/dc2d5517-12e0-4384-89e3-8e69d3083d8b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999830. Every even n in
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
  0x5babc0010091e2400480a2715f00000c804208005ad6a6e60801a2fd3c4002e0803a03009ab0800e08197b10007f4807e0913da9000028801805acb8007e0540c4000a4ff8a800d209eebc001208012310370b08014abbfc8005a080997d0039ec806a06b640006008003fd334c8080300f22e007f20802a9701e9e4803008000a7172c4480361dcc100036080341b00138c804808001010138e48030080092b00932480203d034c00120812dcf0002f08054031198002482a240001e081f6ab0002148048080094f064f648036091c8800120800a75006014802a0801a111e4390802818a5c0001e08016cf001d1c808608372970005f8800c080006b029fe080480d35d000480801c45006ac080460f3924000e080016f0915f8800c0803d8500de80801c6a2738005a08010e72bf89c8002080009701fe50804e03a66400340811be7000294801803ee8c1632,
  0x8003294aaa1c800a080090598941880b606851c0130c8769c005ada0f28001a0800e9b053e34803a0902a00084037818001e38c58c002c080327b0008a4800c0804aef0004c480ac083c46900006c81341079440118179544029407694400da4c6f6000f008003cb038a8081ae080059516c85481286d864400720800abdd25b7080520844aa30000b4800c08101c900066c80020a2790000408000c10ab3a880fe0647a4003498e5b40014080269f0077e48018083541f0005fc800a080079d006d68800e082110700037480106493a4000c59b2e40032c3596001f2082265b0009bc83580802c9f009714802c08047bf047e04800a08006cd019c2080660800419005c1c801e08c208007808017b90e64d8802002b058004c080144539dcb0839808db6e3000020800c080006dbe0c58804e072c4401240812931000294800e23e618003c080cfb5000a10801e,
  0x8001c902d534801201b168004208013ff0010ec80900a7a84004e02d708013e0f2ff4002008b6b3300001480fc024c14003a08001b1050910803c08000a301dcb880aa0ebc940066080619302247880480231c8001c0801867025770804406d9e80126080150b07cc64816c0800fa12d36b48060568df400260803661006bc88088032f58001a031e7c001c080284900fd448042080055d15c4388036c585e40228080a693000e6480d8080da050066e4837a076ef800ca08337a500006c801408008c300f9a48010080124702dbac8006480690006808000650b8400805e080597b00027c801a080025105d77080340bc688003e08005f300310c800608d620007205f2cc000c08004bd002f14802408042830058fc80ee080127903c90082d608016af00165c811c08043bd0087f4804823182400780801093035ee4801c08099cb00018c8018083a4f50000e4805c0336640030,
  0x80017f0584d080200808333013a90824c02285800120f055c00520809bf9009150803c08302e3000168800c0fa56000421a0a840096551d3000ba082ee1d0000fc80aa083214d000058805808009e301c2a88026081039f00017c80e80800c070068dc83303351cc01ee08121d5003820809c083899f0000e8802e08000971ce7bc809c080185526fb7480681d0d5c00c60eb8f800ac0347a0002c07bb680004080036d75318080a808006b9003930804e08000c545c4bc805c879ca40016082387b000090803e0808b0d000f4c803603ea6800340aabe0005c080ac4f00cbd8806c08005c901af9081bc082a38500054884ec0806c7d001580802408006f10087c88004080946d00027080120804f0700039c805a0804633020a18800808039eb060518801e080a80b004a748016080a765000ae08012080305b02259c800e081ee090000e0804c08002bd07d028802ac6b8ec00960801aff004098805608032090006ec8010,
  0x801eef00a0bc80508ed59c0004a3016400144dfb7c0016082dba7000168803e02dde40016812670001a0807d1b00053c80400814543000b4c80620a21b79000008802a13b3bc004e6bc6f8000cbe1cb000060807dbd00346c801c5c535c001e36bb50003e057ea4000a08007c9002760803005f940003e0801b2300c5bc800c080742d005204809608016ed00e500804c08497a70002e883f22e381404320800d030dbb2080dc04afb8002408000b309ab6080aa080cfc50038d48016080020b00d020801802b1700038080006b067c00802a095a14000c25bfc4006ad3cd40008c089aa7d0000288040049ed8001a0221140016093bf29000018804401bbc00022080075703228c80180929f8900000c80020b9bb800040a5fc0003802b390000a02d6cc0036080edd7000f9080240e48b8000e0806731012f94802e,
  0x80064d125b04802a0801693119690800a136764005a0800989009f48803608002e700cdec802408044ad00081c80ea0806fa3001260814608006ad0b6a7c833a11ec2001fe0800097038f04812e03e3a800240322c0007c08024d901d23880420800d3f00180c806608007e10045d880d41ad25000100816c45001110800c080001f1cb3a8806808033cb0082888094080029301d520800808005b30032f080a20804ad50314ec802825da2400665a31500086080016fc7fd2c80d2080015b011200802e1c22ac0012080011501e180800c0306a8002601e89c00100800a311656e4802c08032c9004ba4801208002a1008980802a0825f0700052c80ca0802807000858801a080661d00d8f480ac0800b8900453c802609d1c00190080138b0c53a085e808004bd007110800802cec0009008039bb002c20805e0804d1b00a20c801e1eca3800de0802359014514803e01e470004e08004ff28ba04801c080363500f2dc8024,
  0x808aa300c47c81ce0218f801fc0804ee9009060833609071d7000024803203803000160802e370018e4812008004271290fc802603536800280800a1fc0046880140800119012f20806c02a718002a0800fbb358f54800408009ef292344801409d064007c020a240038024e2c00820801ab1010c68802c122e0000400864973000180805c100000dbdd4088040838278001a0cccdb900000482d0080094d0082f48522222d9000720801b730138a48010081372900132c801808004b1cd93a4800608009d9010410805c080afcf001fb880280c18180068082941100014880360a4b24002e0868b000064241f400840800af10082bc8038080563300167c8052080d925000e88803c08004193088b0808c080de830001b8804690bfdc0054423834003008006a16bed7c804e18382800320834e9b000604800a0852f0003c08008bd0186788020289ca8001c0c7b00003e,
  0x8046b100510c80180ee31401d0028714011e080406d004bd881d0080051b008be8802e08ee6c002c098174003a0800097324510801e08004cd08005cf00693d007208289db00081080500233f0004c9cbd7800c0080201b05dac880b40800fb300237080440a01180040363a98008c081c8710001f0814a04a29c005a30f268002408030a3090a6080e408159130001288168080d265000d5881060805f630002948018188c640024080064109531c80c6cf66a803025c104402040802b99019e3480460800449010920c038083630006408000e5015e288012635afc003c08982c0024080010101545c80240929aa500003c802c0803aa500047c8022439b60000c05197800b610055c001656c4f0000608024fb00470480180365dc0042057030001208024f5030aa4803ec431f0005a040c7c00780800301120f5c801c1ed98c0020,
  0x83e28100045c800622017000a83feac00038080413b002830807e080027719723c811ebf86c800145bda1000ae150e4400a8080d09f0002b4807e08e318022039748800bc08012c12c6d7080120802b97046e7c8064081396900014480540801b410090cc83082fb4d400de0800281038ef081bc05be08000429a8700056081970f000b24801e2a6988000a10eb1c0024081e90d0000b48090085416d0002f48060083bfb300012c8008840554007e08002390443808024080092f0049488052056f1c00840801bef002e1480260800e21028940806c0536d8000a3a131c001208003b9044310804a080793f000bb481b0080e003002b7c802e08001910faaa0800e0802f7d005b4c807c080517100078c804208003c700a06880420801c730009248014081ccdb001c84802201bb88006c0800fd105c88080420802b6f013b9c80b60800137019ff08016080064902661c80480409740078,
  0x7126e000440803577006208806034c5980010080006b021e58800208013932f87a48088080091d001ecc80ae08005c91d461880121fb8dc00185a56c4006e0207f800421f0d24001c07e114019a18467801bc021370008208135f500381c85880800305046734802089bb740018082065d00014c80420804f0702c3f8800408003d101d2208074093abfd0000288004080044f50e53080060800959007d64801e4c06f8002c08055c9002570805808010fd0373e0806c276ac80008082cd8b000188802a08001b739bd7c800a08003f1080046900c211005c03c998004c074ac000aa0f895401ba08050b700ee98809830c7b800484c6a480054080005986b1b08078080111500a720828e04ce4402623dd1c0020608080410001cc801c2fde1c000c0800cbb1b40a4808a080049d0e98b0800602bbb40012771a200014080132d00e55880240e6470000a,
  0x8023c90382bc80620804d1b020ad08030080a6df00187081ba08004cf02b944801403a64c004e0807c69000f88802e080555b01026c80180804a57017904802c3185140042080ed79002a50813208022e10007ac810002952c0080d016cc003c199c6403ea12fca0002a01dc8c017a08278b900057880040802a97004530801808009a3002220801829ba10001e08060370019d4809802cf54001c56973c0002858268003c6f50b000cc0b13ba10000088024082f5430003d0800a1ead0400300800ab5011e44807803a0440048080835700072c804a0f416800522a9b1c00360819729000378815008005f370c038800c5b25a005d2d0f32400584fb384024c1e6b34000605c47800260800f5b03ed74801e080012545a5e08058081cfdf0004b08014080043fa440e880120dd264005a08cb10007e0462ac006008023c502a9a4800a,
  0x8007ed033ddc804e0800c8901c7c880220f2c1c00329edd300072080159b001f64805208163c70013388002192e3c007e0804061008378809a08007cf00246c801a3d9fc000400809409004a408008080010f0338b0803a0807e71000ef4803608000e51463d0800c08001b1c82bd8806e07217c00581bbba4006606c3600042c6b6dc015c080e65700026480f04cc26c00385fd3d40036051238005a0817a1300022c80e88cdc3c01ce08001cd03dae883f0080d523007788805c080006d0832f080162ab4cc0096080102504edc8809208f7e9b000014803a08000e3023040800201a6e4000412e52c004a0800a2100206080181cf09000160e403c007808080c900dfec800e08021c1048ba88078032eb800180b0cafd000008825608028ed000b04800208001a302cf08804602669400421852f800860803e0f0066f480c403c1d400060800ffd0024d88012,
  0x8499db000128800c2371c0001e08034010219bc8058369894001a08b56250000208042080007f033d9c805a1984580036080e0b900359c80780811eff00298c8010080007108002bd12ae6d0002256d48004217370400900800cc70021f480240c7d3a7000004802a08011d11147e8801608000e5012894802a08007514ac5c880328647fc005a080a673002a10832e1ed8b404e2080394100059080160882fc0080080071f15f17c8040028614005a0e7ab00026035bc4000c08483ad0002848012080a0f1000b68802204287c003c063cfc0014100d1400120896245000100808236ca5c00f0023bd4001208528d9000258806c05bda0001a08050ef000674806c242f24003a080201d15dce0806808032cf000fb08018068660006401dec8002a080052900c594834a340c7004a42abbd8001618c18c003c0801d7b153234806607c4280062,
  0x80005908001510834f1003e12a05401f6081ede10000a880060b393400121a7df8002a0546b4007a915ef001b008bf30013208010210a891c84aa9cd9b800cc0d874000524392fc0012080006708000c50d0a29003222c1b4000a3dad0000840800337b84ef88044077ff000040dbb88001a081d351000b8c802210adf0000c0801af313db38800808074e7000248804c08012370021f0801a06503c010208082090009f8801c0804bbb0003c080182167b000120800d1f00177c803c0c126c001204065000500800493062750803a080110b1a475c8006080082102db7080420770c4009608010a307f800804e0801d9500a914818002b71c0030080011501ca3480ea15c51005760806bef014124800804621c0022080016725755080fe0809bcb003e248016080022309b208805c982a90001c08001856c31088020650f0800060803929009724805a,
  0x848e74000e08018d900f35884000800bcba16b38802a08001b717262c800c0801a1117a774800c08ad4bf00008480080c69f4001e0a1545500000880a8026cc8003614733400f0af36dc000408006b92e62b480ce08090230016e88028046d880038a237a8001e086a740030301da4000c0800d8d02849c8078081b34f000104805408740c500002c802e080003504aa60803c02cda8002c080017b021df0804008012bf001650809c08013d90015d8806e05f3b4013004a43c027608008f5b6991085b80801139002dc0801e42053400501b56b4000c4f913c00120b3d17b000008802a05569c0024107bc4000c0800b7b050e94801208000bf0194b080660d63cc00161345c8007208045f700492c8002080016100d1b08048139720004c19d6b800200800277016148800a0821c0b00030c801e080023b061a58800808002a10352e88016083c4df0001a48096,
  0x800025080064d104bed001a04dd200046da8a4c004808004c7003714801e38dc180078080650b00b92880801133a8000c023500004008001fd00828080260b05e4002ad047a000e22aa29c00a4307d1400061439a8000a08003d1005c1c800c26346c00561a9f9000040804ec1000378806201a11c002203d620000e4817ec00b80f58a40218ba920c067699e2c800320f6c1c00300873dd700010480160800269013278800c0800aed034fb0801e0205740006085c2b70001688008077428007202578c002e251a7800147c0a90004808014e70053208022080016100cfcc81807ee3c4000c081417d00029480020800265214d80802a08001a526abd4805408007c9029404804001bad4012ed4be6801000671880396285054002071d07c000a0809f43000618804a0a72640010,
  0x432f0004452ffa80030dcec98007c080118d0390908038081e763000100809a08122d50026f48026080010706f6808082085029700012c809e26344000228c817c00020809b3500dee88018080ca7f000908803c034cd00048069dc0001c080b41700046880d40800b291c76e085ee1f4bac0016033d38002612d604004c28eef400e6082ffe30000f880f008005cf006cb8801c0801a03071c708012091966f00003c80d208000290e0538803e212f740012584a58002808011c5056ec8800c080085d02e14080b0080378d04ac608054047588002808a4621000018803cbf8e900008d43d20002a08010850013948096b17be00030b53d8000160801b6500296480420d1550005c0804783008228805408aa437000070807e12b95c0028080078b01a16c827808947810000c484423fc330003208008ef04a0bc8060085ce0700007c803621af600046,
  0xe06f800040fc060002a06282c001e080153d027150803ea1e394006c08001750740a4801c072744009c0efeec01a008033cb019514819836c58c00220853027000198802a0800a9301029c8036453e5800a201da9c000c0801bf7037a7c80b609d083d00001080b808000c1025c20803808164c3000950802e0800f0d011d3c80d20802e9307f53080d48e2578003421cea0008008003970a2e60800a0803a5b0170c480d8094b22b00000c807a08008270397d880e406bfe00034080022d02ce98800c080031300a260803201c8ac002a080644f000838801c080043f9aa07080300800b3f41e29080622d415c0022080a10b000c488062080b5e70093948166190b7800600802e03035fb8803c0800d0f0a3bc08410080183b0036e0818ab1dbfc003210000834c314880064431c40012ca1ca8001c08007cd021840805a01ef3c00b4080071f94578c8020150ecc000a,
  0x13be70000601bbac00080558640022083cd91000210812c081518d000288804808001250c8b08803608007cd003b34803c08032f901fe24802a07b1b000a408097cd001678803c0d3b1001900c84f0015201b374002e307d10005008001c100c7d08022640b9c0006080033d07d1c0803816b130005a080a7ed00146c825e08000c51a6c60814e1a837400320b5e2000120804be90003948024080024b0807ac800a080184300156080ae080535d00ad4c803c715a1c01460801a4d006a0080e80800167080017f0f75310002059fe40088072c3c02cc95e114000a080037100561080141e707800460802b33008c34802445798c00140800e1d003764800c0804b25014fe4800aa09e6002cc0d92e802681f216800142e7470002808000e30a47c080120829a8300009c80b6080132d00a1b08054795538000c50f870001e1e62fc0126,
  0x8a3a590000ac801c084a8c900038480362921b800540de84000860800eb9041054800ad097a0002a080065b07e80480364bfc6000240804bdf02aa988006080bd5f00792c8036a94fa0002c035128002202f574001208000a70682e0802cc3fdb8004601c224004a01cdf801f808002e302259881cc08001fd35e920815e080191b241f3480301c18e400be0808b070007f8808a19e57c00b00800de708485c816c08200ef00053480060800511707a9080a80e99a000800b482000d206901400280800e6b003174800e0800cfb11fb90801e08000c106884c80880800f3100120c805a198750000c05d1f8004408aa8450000508082080b76d00099c819ac71e88013e7a0b5401fe0af4c000a008000c5024d80810acad6ec0022026fb800500406d8000669bca40060080033b24cfd4805e08057010012008036089b03b0000248042,
  0x15a34c00700817aef0027b480aaa3f730009c080017f01695880280800aab5f1438800c080f3d1002df08054080007159227880ba337c8c010403938c01080801cf3115a5485e2061b9800462a6c3c00083249a400642173bc000c080045536eafc8012186a38002408159b30001b0800e31ef740046555138004a04903c008e08ac5b500001880b4081023700015080440800151080026b00bac90076085db210000b4802c08ee3400040ac68d300000c801e35f1c00006028d1c00380808d5b00391c805e0811f510001f880ae820cec006e9cf67000340802c4106100880260714dc000a0b85a80014080141b0957a0807e322c9400465df3d800600800251228fa8802608161a5000a4c815608008410190a082d00801f97053980821689da540120068a34001028a184000c080002914175c806c0642fc00c8080044f00ac0c8234,
  0x38b44000c4a349c003804f8d400660800427340828830404ae800228a9473000ae04548c00180800f471b471c80080800b2d0afdfc806c0679fc003689a830001c080006b07c12880300321d800420ddb7401040808293000e44800408000b3080042d0709bd026408006d90239c4810208036e9039708803c0804a23009ea0800e022cac0024035fbc0004080e23d003744800808011c30b5f7c803008058f900082c800a080009d080018d1fff5100200824faf00073080f046163000220805675015564820c3e14ac0246026db801b0425008010c080f871002fd080080800b11021aa0800c080015d151af8800a080041b4e0d2c802c06f5e4003a0800239006b88804401f5e000b208003d100447c80de080033700474080264d1f14008408039dd001c0c80b80b1bdc004434999c0064080017500e4b4804814a2ac00380807381000244806608001e70dd420804e,
  0x8133bd000770801c08000590800061061699015e080029500a154804608ff700026080085f00fac48006267d7800041b44700074074c6802ca036124018c0801b9d01015c80b229ef68006c14604000d209084fd00003c8078080070904185c803e48245000960801ea10019c4801602c7d8000804a108001c0829521000870802c69aef8003c0800aa93c20c08064b33358003c02f28001500851e150001e081dab56b2400180807de9004554801406a20400180d648c001c0804faf001194801e04cb30005408027c10695e881be0accc40054082d2f5000254811803d10401e81084e4025008572f5000054803828fdfc0012035e10000c087326100002880280802ce90a2a08804a080e807000874809a0e7c00002ad679dc000e027d10001808018c100d2e080a6080051700540c802c08005995302cc80460808153000bd0802a,
  0x80bd9d0001a4801201f3f8003e08007730351ec8012084229b000038802801b79800744d2bb0006a46b0cc000e080078b0042a08040080f637003360802a080280302d4ec804809059b5000024803ed5b780001e081c4a70000c4803c9a0474001c02391c001a080026b0063e0805e08047bf00d5b484a404e4bc0018080cac30001d480362f5d40003e08001c90946c480044594ec001a039c88004e0800445008c84804208222370005a881a8027228018c06dc800038084170003c0800f0d002648801208000e3124ab4802a1bd46000303f544000ba080055d00c64c800a08001bb08004cf00c7f9009e0379fc005815fedc0078087f3c012c08003f100837c80800e131401a8823a9400140813ecb000554802a0805eaf0066b88094080a1750010b0807ed7918400e6080078d00a4188018354db800c40800f4d205a7081aa3b2ecc0026,
  0x81a1e3000a68800c08002650093308050375730003608020290054a48006080535d000cf8800ab6f3dc002c08004d500827c8028089b140014080a699000dc4802808060730053f48044080b07b0003648250080092f17067c81b801a7c4036c02290c022e080107305595880180831ac5000068800ca22630007e080019902e7fc8004427adc005a08060ad00ebf88012080015d90b46c802a080069d098100803008013ed0c1920801208008c300567c807a6a02f8000a0205d4007e100006508ea88800207970c003c0c0bfc001608001f700df50800603156c000655d8c8001808000c50a0ff880b0080a3e500209880f4370a40002002f80000180802581002050800a0229ec001208682c300004880120fe22c0068106edc001208017c900bd8081c0080006503390083cca5a4b8038408031ed03cc608002c64534004208005fb00a528803c05fe60000a,
  0x1ea54c001208019db001960804608039830025148042254790003e080975d00125c804808022750c99ec8208032c0403f00800607713cac80140a26a8d00001480368ca34000120800e8f151acc808802e95c0038080044908f524803c0ff004001c080115f053d0c8026069320005a3334340012080009704596880700207d8005401efc0003208000ad01c4ec80362b85b0002808033ad03276080740802db5069ce880a8080069d63a6d8803c789f70001e08142610000d480caaed560002c0802c930009688006080e1010005fc802e08019cf072ba0803c0800053080015d097f69002c863cf00010080002b0f951080ae083f6c500057c801408042b5004db48054080080500cdc4817e09607803d2080179b00678c83f20801c4b007dc0801608006d3131424802a080009503e040801e0801c4f02dbc4800c04f38c002c0a162c009a08014cb0283e0801a0a1d0400060f3b20007c,
  0x365f00001008011a5001b6080500804e350004c0800a27ad04001a0ca0a80082080103f0332ac80a8080129706e25c801808003474622948048067d34001e0800251080045d0190f9001808003fb07e3a880560800067080015b02a495001e0e1490003c5bc0d8003a02c214019a080016f08002e705e0f1003a082dc1f0000b4801208013ff0049f8805c5a28a0028808020e700635080de0800851077c548120996c8c002208000a708000ad41a1b10024032aa8004a08048b900070480160800ce502bba8806e080296902aa24814e08000891aacf0803c0d3818000608003370b325c806c0982a91000024814c080b281000c8c81a803123c000c0a60a4000c08013072b1b5c806c08000a308001df1038e50014202d4400401da2dc00900800295039d2c808c080184d113a7c8016100000b4f0d58804a03e0cc00540814c4500021481f602f0d001800825c63000090802c0800e590015988004080162509267080742ba7b80042,
  0x9082d40012080018d317ad880300806467000bb8800e04fd2400b817d4d4001a0837337000148802e0801b5502c5ec81160800b6500214080ca456b7c027606e6400014083be450000c88022227154006e16b29800540eced0003608000b3039f2c81e0080281300073480e2083f2e30001208110178540006424b23800182bb9780086080074f057b24805e1000029080004f0a020101102b6d6000420c0e54000401aea400300a8e7c00fc0808eb10017dc8302080c46f003148803602c74c00a00800047080008b0b136d002008c67a3000014801208005cf002708807e080569b0026548042080010d1179e8800a0ce7fc003c10d7540050080cd6700049c821016aefc00160f7e9000300802a2500063080784ba620003e08079670144c4807602b2d8005408003fd01a850803e1ebbb40058082f01100005480ec379714012608047dd005e408420,
  0x88b0570000dc801608001a33384a8809823c9a800f40803c29038760802c08076c30022b880822848d400140c0bbe9000004817a08001071d7428828e4a1ea4027008354c000475146400620801505077ba0801c05b128004808000ad08002410174a9005c078a60003041ec40002808006bb026d90803208002f58f99a480403d2edc0032080c4910012f8800a08002ab0fa92c8042059b50000cccd518000208b2f5100002c805808000b51a97cc801e0815be1001818804e8b428c00723c3e8800b417a42000e602ec4c034608a6b0b000018808a216894001e0800bc300b83880620808ef7006d6c802e080a3a5001bd880322489a4000a080c0910004e0809e08132f700274481d2080e2f3007500823c1cb30800180acec80022047c7c00320800b990020508010080007105bf5080380801fe10852a0801235caec002408a71ef000034814e0800fa30029288006,
  0x205e4001c06891c000e2d0cb8000a09d7d9f00000c803808028030e59e480820800125080023310b42100e0080050b00ac608280080001f07656082c40807c73000ac880aa8bed040034080035f01158c8002080c4b7001328800a24b91c0018080492b00c3cc80200807ce5003dcc80c008002e308a92c806c25c4d400460645f00032080dfb700071c810ca01cc400fc080002508000611d568d002c10a36c00b4080610f0134a4800a08001eb01cde8802441a5a0004a08073df016444800457c2640006123b88000e51f21400400800d550369cc838645e33000420810ec50001f482e208044590017a881965b39bc00785ee8dc006e4963f0004008003df009210809808000ad08000b5563ba1000a01b51c007801bfe400020802d1f001c88806c08000650c1e808004081806b0007688132080069d1658dc801e079068001e095ed4000e08000a7029d80801e4ae9c40150,
  0x80095f00bdb4803c835854008608066c50224f8805ab4ca0400dc080006d0800095033b4d002a0801297036fa8801208052270080c4801e08016e1002688800218418c00360eba4800160810f73001d4c805a0801c8d18f948827616641c02c405db04010a08992b7000080804008003fd007e008302080006508003df0f33ad001030f8c400380800b570045ec80640837f4500012c800802a254000c08ecb1f0000148018080760f000aac805e08433fd0000908002729034004e08131990000d08022080064d0043d4806c071b74007208005cb066ff080081d8ba0006c0804f8702e6588156032d440226a1c67000f00ec5b00006328ca4003e06e9d8006c03a21000f60845839000074828008003714d43e482ac0c58d40006148680001403ea3800100801c130e85a8804a9378ec006023837c001808013af000e14803008002ef0120ec804c08242690001448020,
  0x8001073d4094803208164e700160080240813d0b00020880166d05e40024041f9400721516e000569a7314004008010e700f9cc801a0800067077f00803cb273f80084233980016c521268004e0801e7102d77483c601c38001ce08041cb002904800203d120001008054e9000840800608002a500554480082eb3c4008e08001cd020bf8800ec2634400420400a8001e02e08400240800a392f1a8480660800cb9001358800c4a3980006008021c7003ac080b4080069d075f0880e80801ab10f8b9883783530b80032a7ab5c000a240ae0002c049df8000418ef4000382030300012085adff00020c80100323f40024080ab11004ee480e0080142f003fa481c80a610c00360800e75014368819e0804efb00038c8028080023b1b5ab480a80964ec005008006bb26816c80ca0801a7d001098805c08000a30258408006ab4744001c,
  0x8019c71b08448072138b90004e080389900049c803ad7b20000560806b9f00277c800a08000a7023040801e08030d101182c809c08008f903393c80180e45c400960800119080018d01881100b008004810050f0817208002a58447ac82b40807fed000acc801e85a4b8001c0803e2304ffb0804808007bb01d1c08012030084004e7c9b0000186b2c50004808003a97f3bc0800899c4700156080083f1226fc80ba081bded000190803a081f64f00009c8096080e1e50003f08020080025900aeb0805e150984013a08551dd00010080b44e12280028047e38001808000432437f8808034604800820a4b8c000808002a512ac0c80161124e80018083b3590002288012081bdf7000084808a080036d05979082060802b3d01d50484a808002dd013d1c803e08005db0284c880460800bfb001f7480620800923021728802a1bd414000c14353c00ba467ff8003a0b280c01b008025e1042f548018,
  0x8414950000d48048059924004c2cdd140008a9516c005e6a2db000f208000fb08002e703b7ad00041a50d4011408005f300db8480443035440030080086907ca9c801c0981cc000c036c5400324b0dc000ca048b940020bb98340004087010f000114819208021b50021c08050080473500082080540520e800120807655001024801c080008b83070c814a9562f8000e0c026c00a813ccc4005a6d53e8019c0803d73000750801e08002b301bd4480540814db500039c817c0a07b4007e0d3af80210080038b00dd0880be09da04018e0805381000aa080400800d0189ad20800608014b100ce7c80120816c99000450801e1f185c00600801ca30941dc80120812afd000f9080089cd9c000960802ddf05367480be080091d002c88801832b00800c803ca58009c0802a8906e96080e40aad0800460800095070b5480f203cc58017a,
  0x80017b0137b88026216cd400102ac66c00080dd1d40016080521b005e80804408005fbd0d37880160800a9900bb7480080331cc0006080c1970026b0800408000f10cfb88801e6141fc004408077a700d9e480166d35d801dc63190000f6083028d0000ac8046ad9d480056cb0d04007008039eb001d348092b15ee801740802ee704cf9083f0080036d00c01080460800f952b1f1c8042080003d080009d52d401002408000df1235b8801e0801a03015b94800c31fa1c000208016e10009e0800a91bbac001808010af2efdac803e08017f30605e080de08031b1000704808808155fb000234800669d6c800560831e470002e4803c080d6c3004204800a085878d0000f0800c080362300277880088ffcc8003a8dd89c004208003fd024a508054ac5e8800aa080201100494c81ba096000001409f5d8000c080b327000bc081368be5c402282834c402de08b82410000888072,
  0x80383500f87c810a08072a30004c080de300c640048082bec00e8081d36b0000fc800e1ce658000ab172b4002a839fa0001e080b1a9000f3c8054075ad400540e634c003c08003012ec73480aa07f6a800fc080009508a61080e8080024108005cb012f0100020800e59003a4c8058080a2a900ecdc804e01bd5000a8080023b016920815e0800eed009e1480660800f950892d880460805c05004ca4803c0807beb0005dc80120333f0015805570003940800f29009bb8805c081ae03001220804e06685400be3ca068001840f9c8001a08010bb00ee1c8004029a3c00600897d0900009c8048081be7b0010a4802a033bb800500800d8103395880420cf194002acef18000a208004b101447c832815381c00800800af336cde480342d97a4003208004a30056e0803c4028380118081d7bb000438808c0876ba90000a08412b0175c003c084e5ad00006c804e,
  0x8016db0174dc808241ef80004844421004be1256cc00040802e070007a48018080022d06c4a4802a389748004e0ee4dc00122cf9e8006c5c57d000740687e8011e08032cb0006548282ae4ba80114100004922b300802c0801f75005fd880280801795004248803808221110002d8800c08004690041f080040800bcf065a4880560801ea10049ac80280800af101557c8044bcab3c0018080ada10075348012080997d002530801e141a54000c08018770028cc8048cf067400901893ac000a0800a67741c18841c08013f9115ee081480fdad000b6081c18700141480b80237cc000808005930505ac804c01b5dc000e080172305ca508016132abc001808039bb01e1d4801a0828a000d8c889d0000a080064d00693c8050067a5c01440518bc02f8041acc002c080092b053144803c11cfb4001608002d7044ef8807a1622d400a0,
  0x29712000c62ff3340060080422f01412480360db7980092083989900004c802208025cf004e00807e08038c5000ef48006080015189fdd880081831d8000c459dd000ba080025f01a374803408001e758f284801e080064d011ce880d8091bd8015002608803f008325ab0001c880080802ccb0271788012080037101d924800c08000350800047c31bbd000408013d900f5ac802679c5680060444fe800524a1c6c0048080142f01bf5480442206b4001208004eb46cf28814489da4000e4082f78001208028970049048006080416b004dd8801e080e8750003a4801e804e50005e149f1c0020148e1c002a080010d01ed00802e080e5cf002b74810a0327b000184b7ae0005209522c0062080116f00555880180800a4900e88880a602397c002c207014000c082588500029c8094080b6ef0003cc802a396330000808002dd1ad680800c4da2680072,
  0x3abd2c0002085f8e10000f880f00df5f8002408004bd28ac80802808043eb000c30803c0800fad346ea8800c0800287006120807a75148c00dc78138c001a080136d00f8c08046081981f000a8c808c0b372c000a08052db00520882760a0adc01b6b7f0f0002c4549d800840800c770596b080580800593005ee080200794e0002409e40800040652b0003606a8b40090080c133000b94814c086feed0000f480640801343000e94810808014710077ac81766ca678001e0997a7300001c802a525ae800041ca310002c193e6800060a1584005402e04c00480dc1fc002e2e01580122080451102d7e4837208405e9000070800c080082900ad3881440800517689a108034113208003008000e3022f08800208008dd009b8c804008013f90035dc804e08099cb000f48803c08051a7001350801410cc88002e08006ad829824802408003290585e481c2,
  0x83f7670004b08008060940000442f168005c0807eb900058080360801d71002f8c80fc08073610005b4805e274c20027c0800dbd0022388008a7fc68005408000b3018a9080a2765e74005a072fb8001c08000dfa6bd80816a08011c5001fc4800a0d051801ca0e18a401560801475000e9880d01b8238009e2a15d4001e0800e9b0c364080127468ac006402da4400d40801139074dc4806c588d840040a914fc001a08000f1080015d041021000a0800641011c94801e0801ad501bcf0805a080017b0aea1480744d86e402da0800cfb079c8081dc0802803000c58809a53ef140024d2128400dab5cd080022081f5c10009fc80120800089080010192c431000e08145030023cc801c0805d4701af34803e0803419000c20808a0e5534002808003b357b0c4807408016c30a5d2480de080f071000e38825008080e70009a880fc08000a308000c5052ec10014080094d00ebb8801226ad9c0064,
  0x4d982c00f20803f0d040d308018080046920d680801c03a8a80008080267b04b668804608000f168af9c8026080b3a50004a080660804d8d005e9c801c05c0f4001e08025e100a0e080020ecfcc004e08306cd00008080a2080052f0421e48070436074009e0817d73000aa0800408003e5008148803c29ffa000300252c0009c0885373000138801a08001af08002e7037b1d004608012bf25e6188080555b4800e4080014b08002c508ea81008a080484700541c80c0080074500e72c8604021084003c0800119612ccc800208063170244a8800c080010d08001e70cc491001201d494007e1885100018021b00003c089599b0000e8801c200000b3fbf10805408002570103f8800e08034690004f4804008001fd080037303c6b5000608000ef05df0080921a371c00c4088ebf50000b48138080018508001af063a5d00121e3840005008012b90015e080460863940084080285b04c47c8006044280021c08026c9003ca880a20805d790025bc805a,
  0x4c50780056080082708f6e48022992538000e02801c003008010a5005ce4805e080042d48705080680800a75006b608022a8bf9400c60800fd900d89080aa09366990000148034063504035a02bf2003ec022c28002208165650000e4800208005d10026c0808a1f2f8c00b41e06ec000a080044f011d308060046d10002c080045d1369e880701e3a9800e008068870010488010083748000c080308503dbc080120ca8b400541a5d1c004a05dd60005403de58004602cf1c003e0801bf70134b08006032cbc005a242e30004e08054a9007784811a1857e0002a1ef124007608001df00b9a0802c080078b037cb880fa30df5c019404ddc400040800e5d18acbc800c0872c4000e0800f6b003f10802808b34ad0000608018080090700441080c008007c30c28b080260804e8503ae5c80b403b144023803ec4c033c,
  0x80026b04f62c800e08001d305ae08800a01c3ec0002060d600016080e75500072c800c06860400080803d030063bc80161ef8a0013e0800dc900498c809e04f49805bc1b8850006816136000340807fed0004c8803c080008902100080080851ab1000110800a080ddbf00078c801a08afc9700005880280800347068bf88138080017f04ef48801824a2a800383cfa780012b0762c00a00801091000d8c8024080094d37470c814608000c105ba90804e4a73040010084af950000fc801e0800f07106ae880120360e4010408c7f9d00001c80120b61e8004608032f900daac806e0801e1700f32082be2f1fdc04b601eb08004008a907b0000a8807a975ea4000a080006508000a792d99100124a78f4001201a7480048104d78008a0801d21094fd4800e08006bb0036088004c535200048080cf7d0011d0801208047230339fc805444fa9c002a08021c7002bb080cc,
  0x8006df09ab38800c75c1f0005e080025f01dfdc800e339868005a085fb4000a02bd1000d228f86c008608071e100d7c0800a1f1c6400260eea200054187508004008112b10023e880a4057c5001200800dd30707b0844a851f1402bc073f2c002a0806b3901b3f080543d615800fe0800f17012e84805e2bd1f0009c080b37700022880422795f400144064b4001c08005c900acd4801a0802239011a208004080044f004ae8803808055e700dbf8806a5a87cc003028b3b4006c080037323c184800208009f5001d48800614a9ac001e0801e0b005770801608001df42b27480201a98e400f0081507900025c80f0080128f00514483de080e39f0021c8816608009e301091480d20815b570007f881b2081dd3d000094807808116db004d7480f40800de702bd94800608006dfa8bfd08012343f5c00260801147000dc080840801625090de88042097956d00002c8010,
  0x8003770800623004dc500b61fea88005aae10c400b20800ad905364082ead5cac40084080003d0c67dc80300800a7f2e4af48018092d47700001c8046080022300e3b8800c08b8ba9000030801a1dd01c005808229c004acff0b800340fe8b000067f7754004a2d9370006a037f1400185094e40038050384001805fb1c004208018430c41a880522ee8f4000c0805cbf0003e4807ebeacd000da084c0f300004c80540364b4003425b0e4012608000e9241740803e08dc89b00001481fc964bcc053408c46ed00003c80440802c170008bc808801d94c00142f8aa4001005dda40098c61e1c00160827449000198800e080501d0003a4802e080341300a650803804bdc00082433d340032080155f001928802808042dd03040880022f5e4c00b42163140012048b98000a01d40c000e0867280090,
  0x8019db0014e8801a0634b4000c080028d03b70480224fc128013a08009f50314bc80828c9f70011c5152d8020e08001af0655448018812b5c00240805a130089dc800c081208b0007bc80120800175730c3880540800b890136208044062bd800640803e410078f0815e08081c700314c80520800067a0e1b0808c080dbcd00023882c8080049d01f1e880260809517000cf48010080624b00024c807434a90c00240801541001aa480360801445038c00803a080010f020fc4809c3187140014087da6d00007480060e5ee000760202a40008080281f01705c800408007bb00284480620801a2d0112e8815418ff3001a0080034708003a90131b10024080c2d50009e8802226fb5c008605532800940804b4900663080860824a250009d4801008011a73f3f548030080124701431c800e09f7e8000c022c7000b4080075502427881120801727002d6c802c08040bd01f04c801e062a100010080099b008e508036,
  0x4f0d080082adba4c006c08000610800089068305003c0eb11c064a6d1ba000340800209081a3880d42eeb30000c08015cd00e7e88028080035565bde8806e0805761000434802e0805e57009e7080080fb02000101e7500000e04669c00a67373580038b6d208000a06f48c000c080df7300126c801a25e9680016080be790005dc802a0fc8b800500648b8002edc254c0032080147100873880420800b651e6934800402223c00920d00280012056c140292704130017c0800eed0cdca8801c0462c00024023628001e081bd5d00150c8006080d0e70002d0801e2b55ac00680254fc0498080123700364c8030144b840096029d28004c022110004408329e3000088801608005e7155c7c806e0807b770005c080041c0578001eccbc34003c087275100008480240870ee90000548006ac9ef0000c,
  0x57a4000dc0bb188006eba736400061a8120002e0806a2b001f2c80264fc7380034080009d08004d5018e71001808000f1a3f56085040800cbb004f9880b60edb0c00520823a2b00040880089f2c48001808b902f00003880640800061162cc0806c08155f30000d882120e1754000608033470015588048086c7b500002880180254f8003c0dad8000460d0eb400146336ec0040519d140002080071f6bc3f88036d7960c001e080eabb002ea080280587d000140802e2d0880d8804c080821f002c1080120a4ba4000c0a5474013402bf3c00060aaea005be08068ef00a78c800a080357100351080a8080165514010080320804771002bdc801208076b5019b6880702e83d8006c08017e102c4c0802a0821893000594801402459c002e080048b00d068801e08276010001bc800c16a88c004a08017270dc100807e30c8fc0018080f75500121c8006,
  0x20481000c208000530da12c800a0802eeb020cb8817c0802ae30a39c08028c26f10000e0801655101794802e2c0c58008008a148004808006791dc938802408003a908003e500622100308a55400022028554000235c218009a0800fd1005c0480667c70b800a20ea6840030100008909e3f480360fed48013e0847cab0001bc826c0800305005f0c835a01e820008e0f114c002a080f2bf0001b080ba08006c510674c809008011ab0254dc8018080666100276c807208006550062288024365a00000c0835743000078803208848c00300c8944001e5dd5f80034080004f68bc8080021d1214000644341000188cf24000d20b443c03b4080049d028b7c801608003f1045e88803c04383000380801a6b0111e0805e2244b4000806d9fc00dc080003b10910482a2023768000a08005f300384c800e080dcf9000fb8801e08032cf004ce48096,
  0x547e000c01646a0008c25ea780042081155500401c807c220cbc000c0809b95001b248012081ffc3001290806638e0ec00620800d0f015bc0806a020d8401be081e7690002b080360f9b5c009c171b74027008015110640c483ba08001a3077c48801622c62c003607a0a0005c0800bb7018f88804004b9a8006c161fd0006c0800049822648800e080038f00cd348022021b58000608d847b000024802c0ba9bc001028734c00120800ce301e5d0801a080026910a12c80100808867011ed4800805a2ec0010124e9c001405f93c007c08187b70002ac814c04177c00e4082296f00007c800c08080e700022c801c07a7cc0096080048b022410807818b4000006043b6c00360801da5001d28803005f98800360800c41020c04801e080055701cf80803608543590000fc81fe1b8ef80228080017b00df9880329beeac000a,
  0x434a8022208060bf0057448270024f64050aa233e000ba9a9804000c60d654003408000674bc324801e17feb000180806779000480803c08003c7367cf8800e08000971a986480460b0460003c0825b7d000108801212654c000208004450486408006080a6c100ca34802a5d8720005e85851c003c093d5a500000c8044080110500266c801c081843f0000b4807808032e9009984801208001a30fa51880144c31900022080499700962480aa3b261800dc04386000800800c9d00956080b85975d00080083d985000110804e080142f2ec8a480660800329542b88811a08671a700019c84324f88900144954068007608003df006b1c803008013ff020d6c8068081228d000b8c800a08006c55a7f98800c08013bb017a60807e080115f004bb4800c3883ec005a08001a506f768802ad7415c00080811a55004364802a0800971029a20806a0802419065a54806c02283c002a,
  0x19ec0004a7b5b3400f608000530800199162141027c0803379041d288078308a980004080141b01fa70801e08129d900051c805a0806e9500282080500816b170002c080040801505001908801208000250dbf24801e0800b99001338802c08000d3080020b092d81004208009d936383c8064080016f08002a503a495027003fb1c04f40e51cc00060806f1101376080040801a7b00391880440ad6b0000c0833605000058804601cb3c000205d4b8007e0804625002864803a01d928008c0803b030009a080fc08005510200f8800a0800137014f6480845310b4004205a0d8002a08422db00030c8002112570000a081396f00026480260f84d0001c0800ed50040988024080001f0a8bd0802c1881c80048073168004045d9c8003002a3a800080885fdf000028800c0800b031ffbe080c0080b069005c20802408021850ad278800c080039702690080124220d400b408000a3d99c84808a08345e30002e08024,
  0x8004a3029f20801e0805a1f001b8c80160273a800200800d3d0017688184080004f0800463041af1014c080013300cae8807009b93c100001880260801849003974800c0802665021614804c03f2dc00c02fbcbc06660800e870040b0804e0e3fdc002a01b300000250b484001208039fb000d4880180b4a48001e0800ed5012344800608088ed006860804e01e27400045e128c00020bb17800427b6a4c004008009f511b9d4805a05100000080800b1106299080349863280078080002b080015d055c390030bf098800ec054260002a0813ccd0005b4800c080044f03d21c807808046b1000bd4807816eadc001c02c4fc006e041500005808286e1000210805a0d100400cc409b0c02d80304e40052080017f03d230804481e36800040800a7b0211e0805408074fb0004088038044498008a0b374c000c0893e40036c243100118,
  0x824337000180803e1022bc0040a50c840014212984002a024a18000a0808843001be4802a080103f316f20801208018f5019b54800201f08800340800065080023908c971001208000b50242f4803e9a747000ba08133d900058c8040b4d884004208072b30077888044028b50000ca64ed8000a022ac400a88b81ec00d20801b4100855080480800859004ec0802a06312c001208020510d8f1880142b57a0003a15527400067924e000ae051cb400d408155b1000e24874408172d500134c8004080013700f90c801208e398000c06de900036080b43500bab4800c83168400660cf4800012080e1710003848030080d655001e6c801e08000e5080031d03f541000c0800dc9008e08801e080044f01395c808001be440016031ec0000e09fa84005a196b700082080611b00114c805a622f98001408013f32dc97080060774ac0012,
  0x8004930b7624802c0800abd28b86c80600800bcf05aa3c808a983ea80078979eb8002a08003d70676248030392a04002a6c11f0003c08006ad080097100287900360530740028174aec005a08002590070c882721ebcd400220800139080028d0680a1002c087cfc3000128807c0c3c900006069c9c00020815451000140803cc99578006c080217301cc708046080470f03957c80020808b5d0053208066051304002a088bc51000040804e0800529046f4c80580801f7501a7fc80080816a9f0005fc802410261400a61619d0009819486004260801a35008d74803a08000a72762a080ce07b07c0004080006b093b7c80442c51b400220801369001bf080e608270590004dc806a08001f701c2f0802a97cf2c0048080a111000c54815e08004092cb390819022fb300006080630d00fd5c80446ebe740016080108502265081ee1c400c00a80a2fc402f40812c47000bbc805e,
  0x5b7bd802700800cbb003418818608086090001ac80100800b230de06c805a08008dd021b88801808400f3000048816818dd88003c085e8f100006080129d4ae40024444f9c0014023d6400160dce60002c12f1280036080420700c644807815fd04002e1980300086080234501948c80ca08005cf2c1c3081ee0802e6f03e294822c0329c4006c08017f322b2c482ca08000bf11d15080143fc928004808007cf01a8a880463792e4010e0801855009630803808045bb000500803401cd88000c080036d015d80801a02fbac0048032a2c0046080eec9002c7080ce08f678100001c80180801085045ddc80940b16840080080026b00bb64805e8adf80008c082fccf0003388012080470500206c80826f1440005008027e300082082aa02cbd4014a9ec5f800f6080890b0025a4805608a22003e21e069c0006080d433000ab08054871db8002a,
  0x80028100ecd0818008003a903a5f080f65f550c0164080148d09f59c8174080977f0001b4819c5144ac00560801b7f07a170800a080059553253c80140804a7d0009c4803408066470004d4800602532000320803aa90015d4807208001c9029698811808003f50b0e68804408002e700d520802a081a5c30002a4806a0800503004db8808c08180bb000560813008000c50552c08104081dab300008880fc083f06d000040810c0802f7d0204d8815e080df01000cd480580802527000924801e8d018000d203b4fc02a2082465f00063880180210f80028080c59f0055f8800c080003d081600801413d788006c080032b005b00807c080266f000828800812e698007c0801bd703b70080aa5f81b4008205bf3800aa01abf4037e0801525003028811814d2e8002c182750004c08000ef010968801a13061c002e6f6648006c34b7b00024080059f008268802408075e50099c0800808004c1015ad0800c,
  0x4acc94005647188000102905e000540200e8001221f90c0042095eb000060830db50001148062515fc000640808bff003bb8806e3e64a4001008000fb172a34804237ecd80008080ee1900014880100800425543ca8800e0805b7900063480a65ca36001286290f0006c080018501c5f880780802fab05feb885da0408e4001803aa7c001805d36c003810ecdc00820817eaf001d4080540809517000fa88006080098fccb3c4804416d2340048bb88e4009a080020900c0c0802a08009230024cc8066030d2000ce0db11c00487a9be400040870a8300002480180800ac1055e8480182342ac01fe0800067080009d5c03d10044096de8005408021a1001420807e0801f9700094c806603f51800b40addb00048080029308003df01fba100460eedc4004208012d11a2c50806e07547c001c08110b100432c801457c91c00e2,
  0x803aeb05529880d8115838001864929801e4080286700639081880801e25007660805a1d842400040893d9d00006c808408021e909270c800c080204d009534805a4b50d0002008044ab02b8b0804e080551b008b04854608024cd00c48880d80806db10007e8807e0800455009aac802e05cee00012080774b009234800e08da19b000020800a08130c0038080060d00589c800c12893c000a08095810004b0802a080332500068480420800e7d002a1880066a6dc4001e08009071aebf080a86d5900000c020298000e083c2fb00037c80a0080003b073404807a080004f080006b08cc09000a080100f00cfe4801e17c7a80066080132707d03480b001f4ec02b608044db036bd0854808001df01ef20803605bf24000a086c899000060805008045ef0053008072ac0a9c002431b52400660900bb3000028800c080c30000a031374003003332400480800f530081848042143538001e,
  0x800a6f01f388803a08db04000608007c3345138801a0472340028088ccbf0000b4804a0800745004780805eb3e224002008000c108000df3d4e4d000a100002f3c357080aa2d0154001c0804205005784806e0858f81000248802a080042d009524802a08001af008ae08012bb8ba4021c082674f00008c8294080173300436c803a0804193001ff88024080359b05fca0801206c39c00260800151167bf0801c0801ca506034880ae0a9497300000c802a08003e50d8168801e38436c006082f884001478d62400220801675001e6080cc0801a6909241880d2047a8400ea080028300d9b0800608122c9000b3480240808ce90011c4804a0804dcf003aa880720801d75001a9c8006081814f00009880462e3ecc00540814d850002c480a2060f000044086f6eb00006880120a8214002a080b4c700380080a83e55d000d00800e1d00ac5080ba080143302cbec800e081c9c700058080780814ad3003310800a1299fc0032,
  0x80042504f1dc80500f968c0090080159704b1fc8036095a80500001080420803c97022f34807c02ef74003818447402380a6601100000c829027753404de232218004e08f8ec00120800a75017958801404e4d000360801b2f0066ac8022339600000e0813e31001264801e0a3b805000008803a08000130d52dc800e3b2768003660f9a40040080361101b9e48078079c14001a67f7a8000c0822ced000190800a214044005a080014b02cad880321ded540028080510b007bfc802a092e2000080802273057490801e54bf1400301626040052aa86b000022ade14004e080062f2f4770802808005d10032a0803612ec6400ba080004f08000710f2d0100023f6a84029e1bd440046a092ac4001608002a51e9b4080c603291c005c080055702848c80c647fab0001c080128f00c738801e0800e17041f648030080201100ba3c8002,
  0x419470002266818400140800ce505bd548046080006b080064d04f6090042a4b5b4005058e134057a8725e0011618a3e4005a02c38000b83f5df0002601dda4006084815c006a0801ba70e84d081340800301089338806a080660101b4bc801408018f5002944800409b104900000c80020cacc000280800c2f3050d08030660c90006e08022a300127c803c027ee4002a0c9e6800c4080006125a76081685f3bb0002a0800d13001944812c1ae0bc0008036844005e049a28004a0815c0d0003648048157fac002a080224f001f6080f07c694000a057240005c40cb5f80024091e66d000030802c080188501c078800c487c4000042cb458000603b6dc003608003770123c080f0945360003270e13400062314f00022024294002c081b469001a5c8066138ff8002a08e81c001c,
  0x1ec8d000560952b4000c249c44000a52ac88001e06d9d4004a1000493008ee88478065c28023008009eb00d8c8803c08000d30800239011e6101903cf0c0011a0807f39010824804ad956b8002808001671329a880120816e070018848008082777b0002bc801801cacc0010080177b00792c80622e652000840801039095948807c18c7e000083b8c9000a0080006b080079d02cd9100021d63bc0076083a9bb00036080562e23dc00160801db3051798801808000b5080022d0d8409006e093624700001c8046080035f26ac3081020800565c10b54857e138c500154080157f000fd881a03a145800360806e7701d78c80061311b0002408060e900930880704d542800140800a75006f8080b20800bcb2042ac801e0808e6900c4e0803e040c3c002a08003b901e4708082080051524af5c80060800b5700c30080120800aa90249e4801aa03ac800240800f6700f820805808766030000308020,
  0x21b4c002c0802065001e348024025e0400120a34e000b808015c500afb08032080609d001a6c81ba4653a800360801d7502c9f482ca2c965802f00808785002b88801c86fb80003e11ffcc00180810b8b00034c80346875040012206358002c08002235897508198081458b0001408022080021d00c12c80b0080124104bf14809a0858b4f0000488008cc23980064080ae9d001050800c0800665041418800e081b89f0007c48054069efc00600c9e4401d2241d1000080802ec3014840802ab621e400300380d400100800101080015b110fdd00140801505003524800408000e502a63c806608003d136903081c80b0d60035a08015b502b92c8234c6600c005a0815d25001710804413c83800164d09ac00020800b930015f8801c0803f6700552080266f6c4c004e0214480004080085f045cf0801408010f1012ed880961cd35c002408016d90016548022,
  0x505af4006625a16000c617f67c00020ade10001008088f30002d0805c1a01e801140398b000288f0c4000a40e168800fc10e980007c0800d85014d188020745478000408008270489c080440803a03000a58802a02284c00360801f97001b98801e04d4c4000c0800455230cbc803c08005ad03d61c80827d16a80050131ac8003c7bd81000780800371017de080720ae5cc01da0845a070000e8814e0800ae7003a8c82ba080044302fa5880b46f14900078080ec0b002c60820ac45de400580809b770001a4803629d5d0004408034570054e8801008007b5374658800e0c2d2c009c0cae9400520805f35003930804808109930005408012299154004e08014cb04b30080d208004bd015a74800c0800dc7004164803c0808d370001a480961856a000e4080021d0845b880a4081143d0003b0801077265000543f17e80012,
  0x59aab000661b452400d80453840090beda3c0020046bd400040bf5ec0014080322901d92c80106487bc0018411f0c001e0830c610007688090080037700f0a88006085f2d900008480140cf19c00ae025d98000a19aa24008c1770c4002e0800f6b05b260806808006fd0fd330802a05d7ac00a60801ae300cb7084ee62225c00dc08040b10048fc809e08224870000a080165416740030080012500d8cc804a080010d045f4080180800b23002db0804008225430002108024b825e8000e0837b8900007c800a08117ef0048d8806608056390033fc8038080082732b25c803408018f500ec94802a027de000309a4dc00008080006b0571708004089bffb0000188036080266f000a74825a080ff2b001108804808000c108001f3035849001c0800119038040802a08011ab104ea480320810363000e488024b236c0001608000a301953c81680800eb704a31c852816e5f40084,
  0x801db305ed20808e148764000e0810795001198807c08002099ca410814008082df00cef0818a0800ddb00519c806005eaf4000c1004dc005c2f350c01380800b89015dcc807208056b100581880280807a1b016278802a10368c0068aabe04000408006d3079e9c8020080ed79000154817e08054530237008402080293f006ef4800e0804a030355a08048080a1870003d080280803c5302400080ec47952800940801b25002700803c01f0c8000e084a68d0001348076080038b061080804416c958016c080002b08000a745c121004808124130039f0812c0d7298001202e32c00600816af90002f4802c021704000c39dcfc001e114c88007201e2b4000605e9b8004e080085f00485c80280800035080003b14e26d004e19113000b6080f69b00425c80780800af109cd7c803014f2e404e6080f91d004058824008000f11a08888046241134003c209f7c00020329200058,
  0x81b919000ac8805008582c70000c8802801cea800720800f29001a64804e58786800ba080006d0ad8ec801402863c0028081090300437480180800b9b00231c80060813267002520800e556c3c0046350aa80006b7fbac0014448564001808044d703f284803408122ad002dcc80b008037490212b4802206a8a800269a1b6c005216a62801bc080325d006ba080e61990cc002a0800209010540812008041ab000380805408e8e8034e0bedec01240814fab00012c80480833c010000cc80600363fc0002080738d006c208028080004f0b487080260805347000bb4805a02bc90000475c7c8006208001b1220b64801e04a03800461278fc008a0800463b9a048801408d080100008080280809ab7003db080d4a42388007c090f3002e406efd80166022404004e08001914fb9608012139104003208002590cd3d880280a43880014,
  0x80ff4d00052880180800f5b077898806e0b19d400946f1704001e0805abb00076880620807243009c0481c0083b9bd00018c800e080062f0701c8804e0dd1bc006c080aba70019fc8082c58e90003c24e59800d20a5b640390579e640170047b7c008469718400e808002f518564c802a080bd9d0002888032025edc0054055534003408089cf006aa480484df9c4002008009a99f17fc80300800d3d002834810002391c002c081f10f000ecc80301edad4004e2ca8f0003408000e308004a9018d090152084ebd700007480c40800eb101029c805610cd9000b408024f7032e88807804643802080807d3b00e718826c570fd00004168318000808000c508000df92aed9001c080008311fee080300809a2500018080923168c40022c34ba800180802c09008fb8806002e188003c083d55f000210829001db9000060845883000064801c08009050710dc802a,
  0x806983002dac801c3186b4003008090df000654800c0800c3100b8bc8014084c17d000044811e01b3900138080106922c86080180801a8900bf10809c03ce88006808064f7000ad8802e10a1e40110971054001008010930039b48002080b8670001b88036219164000a080134923a918806e08166db00038c801e080944f008810801e2d4b4c00286cc3b4001213eb40003e34f43c01fc080c1ff00078c81980b5b6c006e08010f32bb740808a0800959150e84807001b33c00082981cc0054455fd4005837bb1c02ca0800de5428c1080aa897f8c00640802b6f058344801a08001b1835900801c0c1938001408003550cff20801008003df01a5808026080800f0025ac8066029bb8018c0800b291ac6b08414081c91f00021880280800b6500652880a80399a80042113c7c0020080051b12fee48012b00660002212279c0002084e080010,
  0x808c53007a4880d208025cf07189c801008003fb05823c812208000352495f0808a0807c670046ac802a08fa8cd00002880163a6b0c002a9b23f80026084b707000134803c08001b702674480f609d947d00000880400800abd046db880060863ec9000114803c08006832be1a480600800083129d5c805414f724002ab174e8000c0800061046ec080ba3f85bc01be0d0550042c02615800240807357001bb08028080033b142e6080020edcec00b8080029300b4cc802608002cf006160801606171c009c06f2ac002a08000d343c968805a01bc84000c04f3ec0018023b5c000c080033700704480300803103025be480062f1828006c080b5bb000210805a0801ead00087c8048680dfc0036080092f09b3a0801450f3d800e80800e6b002c88806e080a27d00053c80820714a800da136c4c0106080024b5024b8806c0805e730045f080e0080341b0007f0805801ab80000e,
  0x16af28001a032df400a606a7b8010a08001f701903c813e0802d1f008f08800403486000560803835029c6c80820801c4f063e10803c8e7b3800182c85d800320801993107d14800a05b290000c02d4f8008a080366d01776c800c081095b0000fc800611b2000008083acf100007080ac0804d8d0142f880e00804ccd0058a8834e080051106a694802208010b10019688024080360705cdf0804e546894000c07bd2c0044080044301b67c805203bf10001e2226e4002a080075129e5c0800c080095500940880360801ad500255c804a0869349000038812a942c6c0072086d49500003080080802467000620800c0bf0a800580361080138082b4470000d880bc080006708001610273b10010080159b01d9d080fc080024104030881e2080130d003cd48132b6efd003940804fa9029808803808008bf0058488004089e5000140425a80028080009d022f98804e08002392ad2248002,
  0x809f890003488012080153d009c2480680481dc004c17f9c4000c17b164000201d5c0000cb7f4b8002808026b30007688036b569140066080001d07d8208030061a400092081097f003b4480d2030ab8009c08038d503ee408096082397100076c80460825bf5000078805a0aa58c00fe027ae8005a085c93f0002cc80b208000a708002d70276c100b408006df58f42880d80817ae9000a0880f00807cf7003c188156080452b027a74811a08013eb00a0f88006153bf4005c080122300184c8124080043f1c66bc811a114f480032056204005802760c010402aff40006025f00000c01cb88002802a738007aa411940012080004904da808034102b580074080563902705081500800e0904c190809c498f68052c0800a8500ea00805008033470180a080180807de90008f08010080017f06f87080061e6c84000e0804e9b0004e8801008033fd001e788048,
  0x80509f0154288004080590300d6808032080e5cf005a7c802e080004304e0c080026f14fc003008049970295cc800a021e58001208019c7000eac80200802f0b04996c803a080fbb70002108390080015d0ac7108062081bae7001e4480d870162c0076080019948d89080de08045770023c480809d3bec00ac078d2c006e7d1a00002228077c0020c86a2c002a08010a3565e98803c0800655002950801c0802a1d0007088008085bb8001015de78000609f54c00145ebfdc007c080b4c700581480e0080010f0631cc80f669fd90011eb214fc00da14f380001008204a7000720800e080018d3023cc809a080116f3c8850804e6f14f400d40265f4004e03f61000663339f405b299a700000a08003590a2b34800c1af7cc004e0800f314206a8800e6271ac00a008007eb01dba480247f1fac002a0800335139440801e024dbc004e,
  0x90a84b00001880740800b8918e66081721f0a7c01928ec398038008068c500293880520c114c017c75bffc003c80035400d60802bf3000df8801407c130003a6f16bc008a08035ef00ff7880440800d0f00ed208010080263b000840800e186fc4001008003fb010a3480140e78d4004e08536b7000040803008000835b63a080940a09f8000c0802c690005a081440800be9034038802c025fc0000a08011c30113c48200c3b28400e407190c00ca416e50021e0800751003c748226080011503265881e228673c00060a16f8003408009a30042f0804234eef4002c08002a10800989005d1d003a080009d08000c51d6dc10050141fe00040057960007808028bb00075080ae08000d3101e8c80925ef0f0000408000253cab78801a0808c890002ec803c08003596882148046161190005608267e5000f1481120838f050000608180080157d00cde080d20807baf00e334807a,
  0x17b03400062420c8006c0809151005ef080ac449028005a080392901b1bc80ae0a91e80104080044f0adae08138080006508002a5048531003a058644004a0889480058080050301d71880960805b19000ce4803ebb1e90002a1e988c00300801a2f00227c8016084a357000090806008000f10800175069e1104b82714c000fc060748003641077c001208005bf00479880c027a468004c055aa00018883530005008026d50007108004080e27500073880180802b27000a08803c08003137999e0800c08005c900f0a880c60800d1f03725480aa1850c8001602bc5c001208020fb000b288042081a35d00177c801e0800a61295cf8800c6efa000030047ee00018080d9d30012f080060234cc003e08032170006b880940800067080007133e94100b008000d308001750161e100cc0257a8001603a584000e08000b3041680801c0f2088000625881c0014080090506797c80a6,
  0x8067270017e0800408048790005b8801808583eb000108806ea585e400820800823048b888062084716100008c80540805c0f001634812a3b089800bc1d2bd000700800125097890800213f60c003c0800ae7001c6c802408000e301b0bc80661b5aa002400800be9136ea08046afaa24005c0445fc026a458f68002408043f100088080220802063009834805408010c906a9d480060801115001578802a5e27d40014080616f000e74802a080016700f2388010081db6f000138801e870c3c003608003f1009cf080300822a870000f08018106560002c07ff7800522db34c001e09b028002c08022390c4c10805a13a4ec008201e3a8003c080038f009d20801a13b62c00704166dc058a8060d80004112950002c080566b009a48804808001a301a2e88004080a8fd008b80801e03cb34000e08049030003288022080586d0161dc80240fdf8c0014,
  0x800c07001b9c8006087613b00004880240800943089a30803e0c3a5400106b7abc000c8ee57c00080ccaf400160802185022560805c0800a3901661880a008051c101bbb88020084f157000178800408043070022208048080302300177080260802be70005d4805a5d343000180800833041920802e658494002c1714dc0156154b8002a435428800e4c2a5d0038a080017f00a74c803c01d274001a080013300ff5080961c6484003608009c7005c38801003e8c8000202aa7c003408083ed00170480bc080235902d914800627155800820b52540042080cce5001080802c0800095057ce88028091df3b0000488048080392f016698803c1c8450000825a2c000400803ca7041c40806e0505fc00e4035f5c00a208013ff03ad48809658471c02ce34ef9000200800425080051700409102561b37bc007208093e500a5c0803c06a4b80014,
  0x80210d00b1f081740800c2f006978816a08033a100fd24800608231a300033880040800241029ac080de080ec51000804826c08054f701654c8100041e7400f808083cb01411c829ec66f00000250c38c000c19fafc00060803925013018800408002ab04101080304b7350004a08082b100082c802408004bd00724c801c085ff7100024c80020fe588000c08001331405c080ba4cfa44018a080038b02074881140f8910007a080254f02abd48078080067f27e00c803602dbc000240803b2102e3d8801e0800e21010d9c80048daddc0006080013306bc888030080008903895880480800b2963715880cc08077050028e080b0080159b00154080fa0800ae5214bfc82a2080a8970003088090080201d00e288801008eb5a9000018802c08000e9069cb080040800989001ea88044b780e00144080351701554883100800a998de9b8807e080480700402c803808004a90184fc80180800259871bc4800a253b78005608346c9000064801c,
  0x438b7c001e082eee50009d8802a1d5a6400800b33e40004371754004208000c50542b8802008002951d9ee88046050d540096080219500db90801a2047640048a3e10c008206dc6800260800f7f000ff480040238bc006208001910136f0803001b8300022081a00500009c806c154bcc003c189d2c02820800ed52dbfe8807e321d2c036625b150006e087f3400b4080009503a70c81005851d4006008004270c5544800c0800eb700b81480300800b5d06516c800e1a6528000a08001fd03abcc801259f3a00008080016107ae908072080564d02e91c80d2080031d0aa2b8806c931270001e082ff400ca0800335008fa080860f818c001e0fd988006003cef80060449558013808016af0026d8802408002510dcb20801008281f5000180802c080010d539428808208011a70c7a04800c5231f400a2087a023000138809c,
  0x804505007e8c80041fd1fc000e080580f00116080109cee80005a0802513002844807e5e6650002469ff78003c080058f59b41081b89fc9a0026a03985c00b40813c1b00128c800c08000ef119cfc8046080025102f940800e28519c00a0081b419000c3c801295d3c00008422ed00052080296f000f9c808a08005db0410288036390f840030080112d0254c4806c87b43c00ea08027e302a60080180303f0006615d344002a4d277000aa08011c30030a48016080214f156810803c12a068002402a210000e080064100908c800a081a281000fc0801a080050900d69c803a6d01b8002a0800329172104815e058408008a1f7ec402d60800da30058b8801c09b250048e3ce5540100029ea40024081827b00021c80862b6fa0005e0801fbb0013a4800e547d680028147048001a046c540022d57380004e,
  0x3cae6c0012080134f0015f08002337e04001208006a1178448806a2e6e0c00320842d2d000130832e01c1dc0198032a3c001e080399b016a58803e080049300b3d480160800f670672608152080429d00057480c4026acc00600824fcb000b1c8068081764b000d54811e08000c10800977013ed9003608005b353ac5480567575700012083584002e0801fb5001dd0801402ea48002a0924dc004808021a10019e4810c50742c00120802329005e08805c11431000700800fb500e250802608a8ba700008c800a380e50000e2fffec0012085893100007080309c6350000c575858009c080443b0059e080340800065098d78836e09cc4401ce08002ddc81b8082280927100094080aa470005288054080028300f660801203ce64001e2c9a000008080157d001bd080e4085fee10000e88090db4c88003008003f10052a8803a0cd23c000e117698002a,
  0x5751b0003c81d4d80004080a7b10026d08078060a2002b408010510021b8816c0800821003f60803209387af00001c800a08064010002e880840934e0000826b45000660801cf900cae4805802ce740050080007125ca548150030f7402ac2a3f740016081f5dd0000f0800c18d248002a05270400da0f04300048080373f0009a080060800e09007abc80226df590002416c1280026b023ac00240bd62170000048012080085d25385080280811c9b0006c080487243b0000608005ab02d99c80660ae528009c080096b0076e0802a0801e2b18cb1c802c9ce1bc02746f15cc00c812106c00940655a401b208087770076d0809c0803d6f001a18804e03052400700d0c8c005408057890002dc80c20800de70023b081e408001390800623011899009c08018e5145170800644f5440008366a1c001e0803ebf00c098803c1000017c19fc08016,
  0x800b3f00a71c8032801b0000ac08004cd11a9d8829c080035b05cd50800474ac78008c08095b1000e30804208000b5024e14803a081e661000468804806b05801929aef6c01e80806a6900049c80f4080010d1ba64480ea02cbf800de0800d3d001734800e081a66b000d408012d23c5c004803f5440036038aa000281b93f0003608d0adb000024800c08003df05d3b4808608001510800209077bc1001e080098f00a1ec800c08001bb009efc80280803565000dd4800e424a800028080118d048450801408fe8800125c229400be31f248017c2753f000fa08000f186612483e00823bc100012482f403c2e400040805c47000b3480066d614000720b6bec00ec08024cb000d848004499aac0036080004f08000e5212011001424efd8002808015bb002cb880609b7168002c0800053080035f06d401003407ad78000e097441f00001c800a08006410ab558800e0800e752a57dc801e,
  0xaa0e800380800af17252b8803008d578008208071630038c48020a11ae40022bc94000032080015b01284480400800e09001f748002082126b00011880a80803109002f78800c01b710000403f25800320802cff002d4480be080154105236880ea3924cc021806c62c00400802b3f041d5480602163b40006080041b013998808608e7a3f00002c801808487e100038c800c08000c701462c805a039c1000182153c0004c080056502afa881b8082db3900020884da0800313006a6c800a081917100009080a80802c2f000960802a080be8d0002c4801e15d410000808008690075808054787e080018080384100119880160b78f4006801ee14001203f338004c040a70002a7f308c005a0701e80032094ad400900801fb5000f5c800a081900900057080329df154000639ba20001c0800925003f78802a0851a2b00003c803c0854d130000b4803c,
  0x800047198000803608024c5008244800e08040210003b8808a02542c00722efd800010096d2000f0080028300bb8080027d7254004208038a700522880280813e31003678808c05e4f0010008005cb07569081ca4695f403520800301016d5881100803b53003ff880ea0ada44005408018f50012f48076080101f00b8b08096501a2c008c08009fd01e1cc801e080096b007f3080120806ae7000e148022080580300811880240d63e0003c0800f0d0343f88092ab9a04005e271e1800320c7ff400040380dc0056046db000360801d63000f94802a08007b5085990802e02ccf4011682efc8004605100c00247515540026080f499000868844808002e7015f7883920473b4000abb1100000c5291880030080134511f68880260703b4002208000b3080010d02f2c9004e0805d790005ac823ab53db80026226fdc00122e4ea80010,
  0x80016f45868c8036080055100551880a025567800840800295014c7082eeabfa8c002608004090bceb8801e980254000c0808d41000394801c7dbfd4000805aeec0244081c80b00111c80a20803a5b00a62082a80800e6b0014b080060802383012ba48088023e2c00080800f3136050c800c08000b5abe084803c0a37a4002e381198008a080032900d6a4803e0d5fe8000a07b6240086082904d0002d88010080144d0082c880124fb1bc001450d2bc001e080094f004520800c080085d001bf8802a0800445032e3480fa02e80000740805c890018b8807e06b69c01ae0800f290033c0826c08005e72fa3f8807201edcc0018083523d000694806a0800ae501d400800c08006a102aeb8803e08008690055cc8010080f0e30004a4807408055790118e4824008020290a59ec81180edf6c008a02bc20001a080044317bb04802808056d501923c806e042940003a08177b30000cc8066,
  0x80f859000528807808000291c0818806c08003fd003e70801437df38002a0801c4f00c97c8090080040900ab4480400800281080033501cfa50002142d5000040800f313b4dc8803608170bd00147c800c080809500945c80860800a39009a5880300a0d6802aa026a9c01d00e5e2c002a080013d01dab08508080198102f6a0803c080027732ad38801e080006b08000bf0b919d00146baab400360804a57000ba880120800a818bfb1480340805b3d003d148056420620001e12246400220826cbd000120803e0800f7f200174803c0301dc0018091fac0004080979300d2e480269dc808001c08000a708000b30226b100360201b4003e1b21e800280802cb700ac98803c080774b00264080c66b27dc001a10ee000016080696b00029480fc621294006e196d00017a080267b0de0bc804e0800db700c5f08022080210d003b7c80420800ec300bf58803806449800600803d03003638805a916dec0030,
  0x8000b508000c704b41d000a08106c7004ae880021a3f0c0006084ebff0003e8808e01bec4005c66e90c001e0801c8b000c38807e080097100240480460800f7f09c3608026080059900cfa4802e637f38000e04052c00040802911001f748024080adc30021cc800e08011830019d08060080e7530001f080240838b190001788022080254305808c800216d960002a02c00c00280a72d40038897d04000605f300005412f4e8003642167c002e0811d110024f080320d50040138080bc450002e4807278b45800cc085f4b30001c080ea080363b00229483ea080298f001a988424490b3000121eec340002558d58000a0a944cf00000c801a0f65e00058087f4330000908054080483d001c088006382b0c0042081b1810007688018036ca800481e29b8001808010251f3488801a026714002208028d902d5708054099b967000018800608007dbab042c8042,
  0x46ef0006e5a169c00060806421008248805a555824000c080df6900143c802208002a113f6688044080144d0105b0807e024574007c08003050185f48066084c2dd000030805a060f6c00540df7c4002c5cb4840088082192f00081c810e14d4b0000c08004c703856880205a09c8003404bed0004410cac8004e081103b000ba48018080018500b7dc80d20a36480022242c7c0150271c8c00c203fc7000c003e350001c044dd802c6071a7c018c8e57b40028080047f02dbac81ee081b42500074880042bad00003c0803b59023b388056080071302fc3c80640e1714005408000471b717c802006ccd4005a9b20e80006049e44000c0815ae7000d3c803a10000a33c18608054080045d007758805630a73c0040080116300258c809025a52c0138081556b00029484ec0802359007d6483961faaa8000e,
  0x3d4914001c082e3ff0008dc801a08164a70008b080700a4f10002cbf396800102104f80020080d74d00167880120802ee7037e4c804808031210032bc80160814be70003a8803c0802737014b20809226b84400340802ba50006fc801a0801645183f2081bc11390804c20245a400040800c73017f4c8092648a4802e88cbe68004c0caad00012080023900c3e4800e01ab70000a1900ec0006a0b6900024206d48003032e788001a08bbcdf00001c803408057230044ac804a04c708001c08009d9003c60803008001a51d22c08008077690001e0804ccd00dc0c8040c5148c00029adc500060080810d0016d0805e080071300351c80140800407044e0c809c080138b001e14807608054350018a8800c764c1000541e1c38011408037490468c080de0801f8500237c8098080260b002ad480820a44f0024e756b0c0450060d840022,
  0x3743b00030053c50004e354ebc0042673a30004c080012509d5a88014070df0040808000e3080010105a2e100100802b4b0bc1c080360808b0d0029ac807a553ae00004080019900dfc88036080a279001f44807e080025f0618308038081393f0001008010b401e0002a080b7290002f4805608b5673000020805208001cd6c35f4802c70e0d4003a085eb110001b0800808033a10082a08016dddb9400062affd8002a088533f00003c803c0a2684001208044db0003d8801a0801feb0043f4803002aaac0010080144d0057b4800c041c1c00120801ff3004a28802a0810ab70025bc80142d4664000a0800301824e98804e0804d830009cc80240e433c005408151bd000624801e01be10003808d31b300008080d0da8620004208002d7079ac4857c0fbeec031e081bce30013388048040db8001a080163d004a54807808002e708005cb00bbfd004020d4d400200469b4003c,
  0x800b8d07999c81b408002c5089ea480f00781a4012e080166f017ea08012080b5790010f48030dad5bc000408a62a3000084801208000b301833080445bea58009a0819ecd00060c801e08026cb016308803c09dc80001e4b0f840026085a5270002a8807008006a132b75880323824cc001c152034001e08000490800053173f4100bc08002c50167a88048080094d04f9e8829e12dbe400080a1e94009c0d79cc0006114dd8004608000bf68856c806e08cb4000540807a2700078882560800e7500bdfc82947f665c0170080031d156314801c080139d00390c809608000fb08002e7020e81002408011e7004c3880740800053143570803a0800ed1292c2c802c8bc35400840835851000044804c08271e70006cc800293b920001008005ab3936c0807a08a4fef000064824c0c20e330000048054b374fc001061c1f4008c08007271684e480060816a23001438806a08000a764178481c2080011b9b63108020,
  0x202900052081e640008080c1c3000824801c03681c000e080015d0170a880060dd8c4004813609c003a08000b5061d2880ea0822a75000414803208013270030808018080c635008030800a097b3c00aa080edc5004bb880040852ecb00006080623e9be40192080276b0018f8816089761801ee3fafdc00a001ec5400d80800107080013d0178bd024073d214001e023eb000504c7930002a08005d108dc94802a080977f0044d8801c08013ff345690801a06b2e400482fcf74003c9202fc002a087347d0001a080dc0800f170e3fe8809c034290008601eaac005808000e301217480d4080cf650008cc802808dccc00200800dff03d2ec803c0e364400cc1b12f400540809f61004564801618edd8002c805d8000540801b83001a78817e08238e10002dc808c02d43c025808018d1009874800a080003b96ed0080540807c93000228810a,
  0x8243b30000c080440da408002a080344508133481aa082b6850000b0801004d3d00008080051100c52080120800f29067e94800a01d718001408000e9080019902ad01008e03df44008a08024c50b13f081445977c8002c081244b0030108004700158000c05697000500800745167c30803ad1f2440020023314002e080000d08005db1ab26100a208001c9080045501662d012e08b7aaf000080802e0801169002a6c802a08007090061b084160ba2e40196080264b0100f8804e08012af0069848084083327d00006c800808011ef034b4c801608000bf020718801a0803a5101ee74801e0806037000578802808000b3080049d015b5900080802e850116c880404287a8000208e73c001008010f116c43480987a725c00c002002c00b8a3275c00c002d0b402a8080080517da54804e139b680004082bb7100057080981202600042080022d6cc2e48328080138727f08482280802573071f3480980803805077734801e,
  0x8053230184d8800a045174001e080096b002358802001c3780078122368001e63eaec003689cf20000408022210714188114023070001e08023e3005d3c812e08003d10100188082080205f018eac807a081a7af0005e08024038eb800105a7de800742db270054a0800b931288a480080800cbb063c8c802ed5ebb00024822b2800b04562a8019c04983000140552c800280800a61023c88800231d7bc00600800cb900481c80540827b45000994802808a70b90000548030cca11c0138080f7d30001bc803c13bccc001808008c3008f1c807401b3a400a00800c0700848480ea08005ada6d0e880e0081967b0004b880280800b038d6ca8803e1e373400460806b930141f08018080008b04b60080aa08caeb90000948484085808d00008480060598f8003608035b7068cac80080800b23120434802e0800e570599408050097e04500002080cc080033b1c30288064,
  0x801e2b00f57c800e418e98004808001a54dc0d8800a325dac002c0800e7504da5c80ba080222b001a688030284018000c061fd00004915378004208000674441d4804803afa403c808041f30178cc801870d9140006080a1e3005708802a08025f701fe5c80600825d81000214800a5e0bc0000617a74400380810ed90000dc804608004cf01330880364bcc5400c2a07c98005202b8cc007a63cf10002a08041b700c6ec804edae840004c01e228001a1c5f14010808ca01f00003481ec0803cf104291480700800493046a94801e080760f0049b080a20807a1b000ad4801473a98c00aecc8fd8004c0802881000750806008000e92539b0800808001f30884c0802a2e05a4008208007510316c88140080228502159883e8080089b06f79880fe08016d901328c802e08000b3080018501af41003c0d8c48000c08011390035108006080016708001cf02c1e50002080035904fba0800c,
  0x92064000c1b192c003808063ef01d3bc801e08027d101c3908094080721901a088800e02662c00a008064210011348056044cc0001e02cb84001e171238001808001b704be488064080307900969084f4634f4800a2080f96d000d94802a054df000222812ec00240809e53009f6c806e525338002403a2a0014408029e300348880ba0800a6f006b4480584b8f04005c080015d0334dc80461e537000120803a03003a74800240323800040800469235e00805608012af04103c80520804645003bd08056a5495400060256d8001c08008ef010740801e08008ad01311c8020069a54002208295c1000300816e0803491004b5480542417f401140803b5f0073d4839c080035b0082ec81b00806d7300dee4806808165c7000a94801808f37bd00001c802e0b9a60000e0833b4500023c802484e3a400362ebd7000a238368c006c0802f51027ab48010,
  0xc05f70002a08021c7004fec802a0286f8000808055b700c4b8802808a8b8002a08019c7000ef4802a08005d5003ba0801e63c60c001e08003fb00562880065d93b4003008013450045b4802c2f6474036c08078d9002974802a2830e8006408000fb067a70800c08009ef022d288002083c961000554806a080013300e100817c6d3d7801380801733031ac88010081b97f000d688024080876b0061b080062ae0f400aa080112d4123f081e00534d0000a0800ffd23d62480362b57b00018080391d0643e080727d3fc400ce08000e3429e20802e41681400800800137138fa4800c07021c003a081ee57000d38800c1b9060001a755ddc0034080060d0cdb0c82c4ae04d400a408008c3172bbc809a0800359008dc0804a08001af1f292c804e08003df005b9080584b17a0024008006413143a082ac0800095049ed880b60800593032a8c800c0805c470007fc800614a9c80022,
  0x80c383008e7c8012080035b00e740801603500400420562b0014646df24005452361c002a0800a1301db78805e084f933000174805a0800b2907dd1880cc0800e5d00d680803c05170800ba1098e40248199ec400eab38250000c08dda8002208024af08b56c800608023630196c880f60800cbb24d8e480e401e15c00140833a7f000634808803cffc004a1cbbf800460803bd100e64c815e58030001f659903400082a4e5c005408002812117bc801c08008bd00693c800e087edc30000888006024af400520802da10047e8804808033ad001398804201e744005a01f770003226a46c007c080033b00561c806002e2fc02244077c400c40801b4100195c801a08000e908971080900818073002a70801e080010781e11483480697cc003a08001cf00813080f00800fd30027308026080007f0bde8482ac6ae6d40018c66df40046,
  0x951df300000c808002312c046202e520012c328768002408195790001c080281863f0005a080292100188480688a54c4008808062d700ed84821c08029e300a85480029d71a0004e16b0ec001614bd880036028d04002423aec4005a08002bd029c70801e044fac000e0f1048007208312bb00007480520831a810002d080da777f5c005204738800260bb2efd00000482d604ebc0013e08001f3061bf4801c080121d06390c8048198ef40026b72f5000288d3060004e088ccf500006c811414339400920802b99082f28800a0802333011cc4800808c9f85000094801808027b906d414800a08004270048f08044080033518a808816867c9d8012c080c0d7003ca081ec2799e800de0800d2b00fbb4801898e3e40010080122b0019ec806c0804e2b039bdc80d80804133059ab4802a08061790010e081040800fbb010f18811208006fd017fdc8008,
  0x8de0a9000030801eaa51dc002a08009070052e0806e08032c900586c801c080368f0076ec80d202b0c80048ade0980036080493d000f5480546da3640038080058f0095fc800a08000ad6ee800801ab16614004e080052fbcf0f081b0080082300b690806a083e140020326f44000a095d78001e081d81f0000fc801a5c7278006408000470cdfb08018876240005a07aff4036833c1fc000404d67c0398082d5e9000224800608001c90434f880100807d09000348801e08308a1000384804e08013eb0a8d808024080a46300dc68810202c81400020363b000b4080188f001858801e0915740060080478304badc805a080045501ec58800c080007f0800617021401000a08005030230ac801e048390000c041ce800300800ec3615708803c08020b90009c0803c08d925f000018801e02738400120912a8004e0800d8100471c801808104cb000bac80143603ec0028,
  0x719974016e080262707dfc88018093158009a0d98240018080012513925480a80801ce119db74806e0bc8b8000c0800083080010d1114f100940802dc505c238801808013ff3594a880501eb57800460814129000144802c273b140018089b24001c0800b5700468c80b6025840011e080f17500150c8084080095f43f1ac806e080022347ebe08174047cf804200ef738004c1ebee0000e304fdc002895538c0066361cf80072080a9a300851481f402e8d400120af6b0d00000880300881f80016081ef6b00041480120800095080009d0e5a89004828f1580012d4d1a4002a5e7100006602438400360231a800ce03fe54002e0800119076a70802a01b0540030ab813c012c080b165004d9480a40802d1d06835480540be050f000004803c080056500e4dc820a0800e1d005168821c072b5001fe1ec1fc002a0806be10073c08028,
  0x80024b3515688006080038f176114815649a410000c495fb8001208003e5003e74807608002b3026868805a08910d900003c812e080e81b002188815c080006102684080760bbbe4001808049b500042c803c09762c00da0249c8003a0801c13057e1c801408017bf15e00c804c08009250454a480f0029574019a12e15004060800a574d156480b477e11c009c0800515603f24800e0cf09800540800d21647cc0800601f91c00180865c7700010c801808003371d255c80100800f0d15a5fc81b0080314b00585c80120803bf50009f0803802794000b4080215f0012c880400595c80006085c3c9000084801a080090701d218800a0866bc300003c809e190088000a0800f4f004aac805c1233c4000c01cedc00f638f048009a08fd02b00002480ba0800517b3ed108050256630002408001a500e378804c08002f908004b100de31005a08013431a6cc4800e08002dd01c400815c0804c610287388192,
  0x8000e338f130800c836a78001a0800d8d25d5fc800c0800133d220448046ce34c0003c0801cb700205880020c3d94007633d5d8003016ce18000ed9dcb4008a080062f005ca880642de88000322473f400ca0808d710006a880300803a87032e38803e02965400421c4a68000c2fa7100016080014b030c0c805002367400064e8a88005408005ab002d7080280f69c00008080080f2ac650805829ad80000c0800ab504a088823a13d01c01a4080075529ee2481d408158050023f4806e080045dcb1d88801e1a322400360800c31005080811408005ad013b8880f40800e71008010818608008210d3164802648fb4800900800b2d0018b880b21bb784005c0802a25001bec80400801fe700147c801e0800eb718e82080142a9538002408009890eae9080420801d1b0051a480040801d630110048014080018505985480600800de516dc4480dc0813b1d000ec4800e,
  0x80050301d13c8324081ee8900018c8026024b1800b23f8f04000242e9800052033b640062080bb430056c8801c46f6e000260828e430002fc806a080158f0048c080260e3f24004e08099c700c7d8810209e97400e820f72400c609f154b000018809246ecec006001a98c01bc08029ab003884801c080309500d47c807408d2bc003c080016100af6c805a08001a56eeff08082062d0c001a080199700153880460e0d3c0080080038b00961c8250080011509855c805002eb2c00364d8b20005201dfc40078780b7c000eb09dd0000635067400400aebac000801c60400e40800ce500feec808e088b69d0000308138054840004e08255a90000848026080181d06bf088004305b5000d2080bc830001ec8042588e280014080028748e180805408116dd0006f8805e0a029c0668080004708001a318916d008408015c1004754800a,
  0x80063d7565d48090028afc004c0800d85002f1c8134114604007c08024f7000ccc8020087d26100005c803611b8c8002431eec0014a08214ed0002d4816c08012d10078fc8002019ff0004008d030005a37a52c003c0803f650270e48128bda39402fa0800407004ee0801c0800233042c488048096382b00001880bc100004f05c8a0804e08000df080011502cd7500fa0f7d700104080316d067d3880601f2758000408032ad06024080200800b3f00140080fa08000df0577ec80182f901c000e6fea40004007a040000c08eb517000018800e08052130289fc805e0264f0008a08002e300ba54803c0800709d2459c808c08008bd02498c80280815ccd002f9480d2071d180012080023900f444816808029d7000ad482640802f09005244804e080009d08001157552e100920806521006e8480043dd904000212949000720800e9b04a05c800a08001013de7c8813a080242904c0c480d20833c3d0002208052,
  0x8c69a402ee032eb8000a2853cc00061414c80018720d68001a08417ef00008c804613fb78000c01b7500098088b741000040800a0800c41004a1c8060080009710980c80aa824678017a05d2ec0244080004f046ac4816a0394b800120805b4b00a81c80220801a111234e08008aac5300064080754d0015188170b19e1800be080065501380c80900802a6500072c805c18c404002e1160e8022a02afd4002e080bc1d0009d8800c0800067130d10801a08002bd00cbec80720801231002c48803c09fd600028333bd0008ac6c834004812774c00140538340034080729b00db6c800e274180002a080a5e9000974805e0204f002a8080585d0002e082920803037004d04804214b81800c009805800320816505002224801c09c4bc015808002efd52c8c8010085fadf00014480180800a7f0cc4bc80021351b80006,
  0x3bbdd000200801e2b083a108012090cc3300001c80120800aab006b08806c0803a7900077080040820831000c18805a080058f004b8480146e6704000a083e95d0003d880140803c3501517080608dde10007206b1640024052f340040028e0c000808227cf00008c8022752c10002630011c0100d9ebac00180807415006eac800208001c1071170805a5f371c0076080658f001fb0800c08009c726e93880121800011b0553c805a05e7a0005c082bffd000368805e1494b40296080180700190081c602b074002c51d96c000c083ece1000334810208003b9015b0081da08008cb029254835447b03400280800b570ae4748008080c6dd0011ec803493804c00060803ad50004b0804e080035501ae2c800c144a740012027d68000c0268e0003e0800ae700dde48016080d34b0015a8800602a6fc00181733f4007e0267000072100004389ae1c8014,
  0x803199014db080421c6934001608006792a1f80802608aafc0004080cf07004e6c80129d9b780026131ce40004634434003808000dfa2c254801c0804bad000324800608001bb009000800809b1d00034122d7801020815b770008f480e6d81658048a08001ebc1da6c810208001c95e42e080021508440006080006b08003a1045a11003a0441b402ca01b07800300fbb0800c008001fd007ae8802a3c699c002c3a4974000c3c3584005408008ef1f46748012080201b0a37d88006be6ea4001008074ab0015fc8050080142100385c803a7014d8002a081181f002acc801a1937f000ae0819acf00088c806010677400640800067027ccc802043e724004e080006d08003f1091e1101a201a12401ce8250f0002c0801e9503f038827a0800371018b0480146d43b402e60627f0004a08003cb0de02c800a08013d900136880540620a00018,
  0x336a80044cf6bc00096176f1400cc0af25c01b608004270800737004151015408002dd0802c884c401f22001f6080a06100804c802002d0d40028080033700879c8012080074f0296408042220c5c00322547c80004080061f0536d0806208006ad86aed4805e26c6d00006345774002c0a0c340054080251300cefc8018080204d00d60c800c9c92b40010080804100bff480145b02ac001c10acc4000e0800943022ea080700800fa10162008018476d300050080040709c250805408040870008c880ba0b377400100800b6f156114804208003df35241080980801c330055408312179d44000a0748c8050a0872edd00015c8072104c70004408000e90e6438803c080033d1849d0801608192a70003cc803e1a4f58002e08001c900c864805013e91c001c08001df061e6c80020800d3d0069508052080022d00c12c80600801885037cd4806e0804ce10003508060,
  0x81f49f0000cc828e3b55c0002408086210008288044080023bb410f080a2093cd05000034800608202370006e0804868f2f0006014b750004802774000760814ecf0001d4826c03700400a20800209008d6880900861b8006c080bc5d005d4080300800035080017b398e61005208001c900e4b4806c080300109f2f4805422aa840014292ae4001c080051714dbf48168080095900509480300c833400080803145005b9c80520802fa50795188086087c2c00180926f5f00001c800a845ef800380285b80006c1dc84003c09be021000014825207ef10011801e360007202f5a4004282957803f20866cef00005c807c0800455016524807a036998009611b354005208000c118b598808c08005150595c0800603a0f40046080020906733880501369b8002e0c3f84006008020ed000dd480480818d570000cc800cd4f7e40042080003514d0c0803c,
  0x80204d012d98800e0e6d74002a5439b8003a08cb8b1000024802012e7ec010e088611d0000288270080034702af8880d0080029508002ef0068e9002a8c35a4006e77f7580004071490003c08faa8005008004b1004018802e029eec006215801802640800a312e39f082b00893a1b0000308042044d0c002a0802983018498803261306400220801345005490801401e77800280802027005958800e1b91fc006408001c9040464c01e08004e1029aa8800c9c3240006c0804297000c78802a0801e4d13bb7c801ebb2d0800a2088e8c70000cc814c34f50400ae207320002a16b37c024630e9c0002e0801343000c9c803eb12128000a0848ebf000474802a0800a7b072780802a080138109a9ec809c0800cb306faa480de0804bcb000c4880ec0414a0004008008530790208042080074b3e9754800e13d140001c0800599d1c1a880960d11b40180,
  0x833dc30000a48006087410003a0802f6f012dec801a9762e80040085c56f000048800c0800f432193f0804a0fd33c005aa576b8019e0aaf84045a022fc8013801f8480018187548000ccdc620004a08004a901c7a4801e16a290002404c298002a0805d5501751c80120800277015950800c587458004c0a3560000c035778003e156ebc004e0801727001630804608002b3bea85c8032026c000004080d261001c08805608a2e23000064805a0800b23080f9880220800ddb00548480ce0a52a801b60802b270057dc807008001e70f191480d40b951c025602f5f8003e0816e430000ac81660800e1d6e901082a0080016f01c770801208000b5067c8c800c0800503008274805c5f929c009608002810b3230801208007d30030ec8024a2ee9c0010080bc3b00042c8044080d4ab007f0c806408e257900002480200817a3b00246480040800aa90465248042,
  0x801a23002a488050080edd9000238806008002570d1108809604c9240058080922f0002c4801ec5e8f0001a2385dc002a8772380292085fbc009c08099fb00273c802c081157f0008a4812c0c84a4002208002f5016ba8819a66a81c0094080181d0743c48318080668b0137c4801e080007f0245d080240ebb78002004b398001e08000fb0161fc80120800185013c4880220a12a40056080091d1cfe88800c08008150148c080340896fc5000018802a0801ead0009e480320810967000160802408000ad08001bb1000190012080be8d0001648034080010f311c1c805a0b9d480036080020b034fa480088b52e400c62985100144080a4c500033881c8080013908003d700b6090160080030135c86880aa080217d00182c842408004fd0bd06c8012080018500f61880145e2130007611739c0032080023b025c00805208640f10000b4807268b218004208071db00821480124bbf10001806eb200002,
  0x800b11010c7083ac0803c4f0007f8801405771000129c3194007c0811a4f001fd48006082ba8000ec9239c001c259554000e14e118003008033ad000f68807e0832ce30006bc80280800287025fec80d818d464007208002ab1d0208800e04e4f4011e02f9a000240810c81004848801428649000c6577d9c003a8f043000020a3dbc0048068744001c04ad24001e48a4e8002a080060d00278480081779d4001e081ec7f0004e880248fff0000720bb576f000004824a083778700028881e6080621d000dec818c08001df0747fc82ee080016f03b8f880c608002f900f60c805c05eb64001e08012df066ff8801e0801bf7084814803608004c11b07a0801e6dc8bc001caac03400084d3b54001207d588000c0e8b2000360804973005dec801e080089f013dd8802205ab64000e0804be30003888058080015b033d388030,
  0x808ddf0012e880fa20eeb4006209eab0001608000e907c68c80a4083209300069480285f0a6c008c13be14001e080045d013528802e0802c81002094801e0802f750032a08036749b74004e08003d700b8088026b707b4000a7f591801ee080040901a614803013d1f40052100002b08000b512604900081545080082080878f0055bc800c0800d8b00ed3c8006080004316e360808608000830417ec801c0805efd007fa4809806fcdc00229755280018ce2068002a02a78c005a08013f301adf080540cfe5804741544a001be08038470034248010085bb010000b4808082b4fc000c081ceb90001cc801232ba080096162824000408f63400c6080dded0002588032501dc400460800b037197d8800e0800329080032b00dd5d00221b65b8009c0e76c000e4aaf7d800140be3f000660658f40022080094f4047c080489786f00410,
  0x803dbb01285c8024347bfc001808167410000c480481b05bc001c0733ec0038080079d2279e4800408002c500b27480240800053080067f05a025004208000df028488802a0800fd30038ac8006080026b1838888024080074500471080141957b8001c080021d068cd0801e0800407016c44808472ee8c02ea32f528011808000c709ba78846201a5440002022360007e0995d0f0000148016181c3800020803acd03989c802e082bf1f000528800e182204001008002cf2263d4801208a69f3000048800e0800d1f001c7c800a080221b001a58803e077744002408035dd00053c8004131e2c002603d33000460800277311a9c8092296b00003608004c700d48c8046aa4d6800120c8dfc009808132ad0002d4804c06d67400c208003132474488118080d289000b88812208001f700766c801e086717b000038808a0800b51030d5484ec18a7cc00400a446c0006080b4c70004b08014,
  0x801421079cdc800c08007f7054254803408184eb0005c48012080207702544080aa265fac00e808027370ea48c800627d2f0001e09b82c009808007c90022c4803a039570021205051c046608017d500e7c0806e080085f009914805e0800b47400cc880480b29f800e40e5ad0007208086410004d480260801a210127a080580801cb7001ad0806e1e09dc001806f254002e080078b002da88086080178d18afe4801208bcef7000028806429f8b0007808010c107e360802a08005fb0047ac8006080003b03e7c0805c0edd78000c01b1d00006080da2900241c80041fcf2c000c428dcc008c080086900911c80180800bf509184480460800e2f0a7430807e0801bbf0079bc802c08d65c010820ad1c02740805aef027f9c812e88f53800fc3066b001c8080d8910008c080c60d303c011a0840199000280801c080020b007b788056080136d01c1548088036f240008,
  0x80049d0aaff0800c080069d002498802e084793500044480380804e35017e0c806408216ef00009c80320800133080014b090c81006c1af49800b208004b1006cfc8012080004f0434a0802a747e94005c219cdc00d8096e440088080637f01095c802c080017b026404802208034690022f8825e08159070000fc806e053c20012408003b90075a880cc0441c0004e081f80d0016ec80383a4dec00480800515002e7c811a097938900001080ac08001a31e10c8803808006bb05480880ca08045ef0083ac808008011630168648028080052f0323ac81ce0806b870200e8803e0821e83000c2c803608012790022c08024080026b048fb8801ed9012c0024080083f002d8c8058084278100008480a202508001d00801a231062a08028020c70000e769dec007008030ef006edc820cd1f47c00a808000a32dd16c80f6081f0a30005c0807008000b508002f503ab6101681cd6d0000208005091c4ad4802415247400be0800b3f00b5388032,
  0xc21fc01160825bfb000500806c5d5c680004081027d0004e08006080042d208efc800608001eb022098808005a80800100800257151368804a36b114003408001cf01a36480960800a9701524083f0b237a0000808028490005f0801834b9e0003c109e98006a080005308001b7108205007a0801b6b0785e08052051f9c005407e15c00b60801a2d033d88802808062ad00aa288020080285b004be880e411c330004e03d35401c61ccc6801e26b2f6c001e0c63e800041b41a0006e0806f53006db4802230360000067ad0cc003e0839a4b0002a8805412b570009c080613900bb5880fa0809f6d001eb480a40800b8d14438c8382080015d0471d8800c080006108000c70acec100302159a0001464b1d8008e0800397015b7c803808006470ab7ac80280800cc78b680c802c2e02ec0022028d4001fe08021d700261c820c081d4a30010fc80169b3a000038,
  0x911118008a1744a400325500f001ce08008efdc636c8048080df550079348060be27c4007608c41800a208005571d3724805a06cfc000128f35140056080a29500071080600802881083ef080460800d8d35a8f4803608032c90070c881acd8d76001680801aa7141bb081f208039fb00a9c481600801c2b050cc4803808011474bea64802208b145b0000488042080008b062d3c804208000830221d080065854440002080c42d000260801c0800d55073b1880180800b5704a5c8809c08001a5035e8080a80826eab000b108042080723b000aec810408003a9079684819608024a10fe268801808122e7004758800e080f6370000f4804608001c13320a080180383d0005601be5c002a080052f115f30800a0801c2d0400ec83860803941003ef080dc2e2c4800ec0800293011840820e38460c000e285ba80018080076d008378807e080d7d100158c802a5155b800528a978c00600800c77479a2481bc,
  0x8018d9034c44800e0800067080008b0ea0c9032a083514100031c820a0805ffb006310807801fae000220e9d3c006e453a400006080e94b00242c802808008f507c1dc825a08005d5b5fb70801e0818f6d0000ec80fa080010f0102008048062f100032adb594001c08521bd000054800c030a8c0006088331d0000f0806c08000df039228800c08019b5016440801e8e4acc00543a0884001e08008290244e08050084e00004003cd80002a080074f1fe384801440b85c03cc61f61c0096080023b01f9c080580e50b0004e08424bd00017480060eef3800500802b970129b88058080413b03c10880382598980366082de0500005c80be1094a0002008009710163a08016083fc4007e08005ad111be8802408034190344708018080013903ab00801a08006b9005dbc80220815c73001f9880180c45d80062613c94001c086214002a08001cf0254b880a4085f40001c,
  0x8001f300747c811a3b02c800ec16c070011e080164f027a1483a8081742f0000b4803e050dc8004e080243d0008fc800c080025977392480460357a8008a080366d07182c806e0804e4f008638801c034380005408066890007c880140800f4f2adc90804c050298001408024050007908018080015b08003df043dc100c6081d4130003d4803a23e5c000020a10a402281d099c00ee086b1c10000f0808c01dfd8000402cdf000d8080819d0003c080986de950001c03aae8002608039a7001bac800a0803c9700ba7881fe08000d30c4e0c80ec03338c0006bbbef8011808000bf08001910a8049030c0800551010950802c02283800280800907153c78800e321ed4003c08004cd0036d480287a20a400ae8550a800c6080017f39617480020802a8300ffb8807002a1f8001e082f35d00054c80264b5930001e12601c0012170cf0002208009ad018054803c,
  0x8007b50127a480063d5f180018083a4c50000488056080a793003d048256080002508000e35d58b1018008016cf187a108078102e40009633e2ec00081fc46c0018080047f01ef5c801004dea4009008009592593bc801a082a47f0000a0804e9404540006a3e6880006080510b000e7480160846b6b000300801a0807af5001e7c80a608000e508000e902028104e00801871190bc0806608008830cba3c800e0803f3b0004a8800662b294001e179270000a6b0c7c009e0818679000c40800c104828009a73bec4006e08014e703519880ae081653d0008cc804e334d20000408016190f5b98800e0809cd7009eec80340813129003804805c02028400300800989001874807205bf7800a61618a4000e17b4300078027ac0002402dc58003608a0bc0136080184902202080601a36a000205681600066085034100003480a64d8a28004a0803f5900046c813c,
  0xc90310005e08000d3080042503d85500ba080018d00b40080e02120c00094c027d8000208003e500608c804009ef64000206df10024404a268002c08001fd080058100a011005a0465d402ac080130d0254ec819008000fb0d25348006080283d000a0880800823d59000128802808b549f000048800810d998002ac77ee4005214e4a000420800b8900c8648068080204d00f41c817828c92c014a04a178004e675b64001a0840e01000158804e020204002e080a3c7000a80802c08084130019d8801e16ca6c00e809990c00aa08002cf45671882920800017cabbdc8012083655d00078080bc027a78013675549c001a080316700329880302595080070080a7e3002358804a0800b9b04ad34802a080008908000df3fdcc10018091930007c1493b801fa81508c014a0806c8f00029081661318a40078080899b0045fc80060805ae500dff880140826f4b0005e0802e,
  0xf339c002608011c301bd28803461f980002008003370c17c080180804847003d70801808161e70011e080060803bf5004db4806401b21c00023eaf08000c087610001e033dcc004e01a248001c0440a0003c08022750faba88014080799100704080541882e800c451afb000c8064880020e08320f300008480b026a5fc002a084e8ad0000d0802a080f763000464802e08001b702ee00816808055a900663080121169c4000e0802e5b028ab0802e23487c0038080319100fed480240800f5b22d92c803c071ee4006c080136900a694844e080035b092310802a46efe4007a0800af106b588801c04a310003830e600001630924c004a041740003a08004eb1cdd6c80300804e53001d4c803e080109d026f90808a08026cb004b648072329608013e080af270044cc802e067e60004808000590825f0802ac5ed3400d25614f80134,
  0x81e2ef000258802608004090084648006080c6b90003a0803a0800a3d0ed4bc800c282414003883836c005808269a10004bc84fa16360000820831b2b00008480060801edd0010508014a494e80042089567100001c815c4ae94c007e08000fb049990807e28fb4c01aa0247c000720801dd7001cb48012ad9df8001c080074b069f00803c080033b0093a88014085f42f0000a080be44e9a4002a080014b290d30801a1233a4001608036cd0676b0805408018b90277c8800e081574900287c80222710f8001208029110057e4806e0806aa30014c8800a080076d001eb4803c08000ad080015d042c0d002a0803cdd00088880c60804f75001914805408000b50800151015fb500360800595051558806008053ab001de8800e080004906f07481360849a650002a0828a1c8614004c08008db11109c800608002cf15ef28805a1c9404058e080161503c978802a08000834d622c8008080ecbf00115c804608013270025c88056b7ac340004,
  0x801105023a3c807208016331cf4b8801808f7ccd0000188042222c5400920800107add1d0808403e348000608002390071ec807208897610000688366080045505389c84080800acf010ae480040f3ce400380800f5300352c807e08035170328e8802203e304001e08004690734b8800608033f1017cdc802a080201101df588030351678000c081bd6f000630802408008a5003d988018080002b08004bd0e1379001e025bb40048080013d8acbdc80180800dc90021cc802a08013ed0016f880a4579c40001c2cc2080008093ae33000028804055bdc8000e080acd90060c48054081d527000f2c8048080017f4c7b1c8088021e94006208889070001308088184bc0004e58fa1c03900a17e403ce03314800ac08000a7354b70802c03a6a800240800d2b00721080b2badd34006610000110800097a1d9c1405001cca0003450dd08002608074dd0098bc807c08280d90000e4803202ef70004c,
  0x8008e9001db4805208003011a6c408080080316d003f4080160802149141024800608291a1000708808408011c30a2600801a0807577002a4c80100800a4903afec80320811117003628803c1ccc7000b24a5c14001408036d100089c808e08007270abfa8801808333370000488066080014b033c84801e08000f10708f0802aa77ffc0012080006d080013907bb89001203213c0050083c1c90006d4805e0822c370001388038080bfd50009b8820208004190800935004675001a081411f000170800a0800377084b0480147ff66c009a080003d08526081d60800e8f00c2bc801608068690040f8805a080111500126c807e0823cb1000ca880180800241031ae8846e10076400385410fc001c080bc4100057c8002326d200130045e40001a083330500038c8006065900007208aba91000044804266c088000a081387d0024cc800e0800cb500a798801c080008902db708032a58dac00060be1c000a008000e37e2280801a01cd440010,
  0x81c50d00141c801a054e1800360800191080074500d725009608066070006b080545b5a880012081dda70010f4800c0f677c004808002e717887c80100858cfd0000b4804e08446230000c08006080524300287480320a462c5000010802260a70400020eb98800361cb58400400811f7500080480ea08f6b80024103e00000e03baf401aa08057890008f085e01c96b00002032a5c0006065cc000dc08008bd0f09d8805c3ed1f0002e0800b7b0ed17480020805c8900145080120801d95000ee480d6072960007e086c5dd0001ec80020802da907b160805808e88dd000030803608003d704ba7480483015cc002c350d940018080746b0005cc803a0800251006e28803c080010103660080c007e780011463cb88003e080275300107c8046080187f069ff0806c65ff88011c0800fa101b8c0820408000fb16ae588046080009d03cb64805407a2d4036eb1cf8800a2,
  0x98c1b1000024808a080017f08001850e0b51001831f500001208025930009b4805670f9f0003608f070f000034804c67c6bc000208001d329f33881f6026c4c001e08003b303b70080a20d5dbc001a085e22b00002880540d28600574070ff80188cd1ac80012080591b000a3c800c37719400ba08000c1080029501c76900880806557003078800e67951400244b55f400040c1a7c000e080281b001960800c08039950054588024080056549a0c08004076428003c080016103eac080a408047cb0051088070080095902857880a80c72a8001e085884000c0fba5400840801f4b0f252c800837067c00b8089b44003602c4000042044574014a0803e09043f6880a835260800140846b850000b0800608000df080010712e6ed002a4c9a5006040802b33010518814408040f904a280807408004fd74b418802a036d0c000c080083f02feac803a08001e72d6228807e,
  0x80521b0253748006087d669000078807802b098000c0801fbb08de408044080156b013588802a53d7dc009c0799fc002808054e90002f48072547f0800420819e2300060c802a0277e0005a080223100df5c801808042e300059480060804f49015f90800e24deec006a080006d08001150954c1004408016e1000d2880160f8304021c403f4400260828f8001002d4080044080163300116080300801c4b14bb8081a408037c9009bc88126027e74001c08075970078e484d0074f9c008a080002508003732b0301003c01e38800a824e708003a080044900572480540800b1b1fd94c801223ff280002080022d009e3c80306f9a3c001c01e1d4002c42fb2c0082080247d073e008014031e88000a2dacec002a1268100006c0600c012686ccb800080807de900b81880ac023c700042503fac001408001b10145dc80e8080a55b0001748078,
  0x800199299e38802a0802da9001014801e1000013b22048803c8e581000743e99a803060802ccb000e8c80e4080ca070095ec800c11f5f4002a37ad38000a080468d007074808a080066500e3408026080055100463c800a08000976154e0801808000298ef830803801d24000520d15bc004e080000d1a1a80805a0295a400860e01400064059118005abb8dbc001208002ef0068a0807a08190400d0080797300027c81d6083988d00016080c0080169704582083de10873c007e01e938000a083802f000474803e0d39a8004e0800dab1d89f481b6043270001608020a100fc6c804e08093190003d880360804c610016d4802a111438003008096ef000228801e0800ceb89e38c806e0800fd100cf108064080ade70009a88002080163d22445c800a043b30002408002bd007b4880260800eb75c79ec80e8052f44037808000b30edccc8194083e515000164801c41db4c0054,
  0x20ecf0001c48c0a8000629d3cc000e0804e850008f0803a0800bfb0014dc802608cbf000dc080199300f1c88078080127100d3988086093f3400d8971c2c00040800cf70f1b0c879408007550a9924801e0438800006080166d00380c800c080037105828c805a08259870002a8800c080033d04f0d0803405947800240805f270243608002080f5b10031ac8094079eb4005a0ff000008c080047f471e68805e080078b032214803c046b3c001808010fd005fc480201dee940052948de0000683162400482a498c00720800da30095a080260801cc91ad5fc80480800dc702bd8c801c08f43c0006080007108000bf022e01003603903c0024080c9b50009b4809c080631d00150c803c056c6400180cdd1c0078043704003608000e906ec70807e2a5fac0236086fdcf000128837808002bd00546880820800b930027cc800608008cb004db8803c0320d0000c,
  0x8018c701c11480281535f400180802a1306fa4482d240b4d8031e06167c00c4080045d080075500492d001a98189000581954800048080eaad0002d0804e025d34013208032b7098f10800e4b9e8c001808001c94324dc801c08088210012fc803ca0ce54001401a73400182b7084001c0817e37000714801a02efd0001608190210000b4802a080338304fef0807808007cd0e5a40806208008c300788c808408a901900005c81566cb648042c081473d000cb08034080048100433880bc073850004624f30c01a6080076d02661881c808005a702cdf88004080a39f00042080606cf2a0003e025714002ebdb5380020079e28005801ce48001e08006a10484ec80246302ac000608002ef35ad68803c08006df03e2b0802a9555e4001e0ac380003008001cf645d20802608964610000c4802e08022f70a30088060338178000c24a3200098,
  0x237abc002c1786ac008808005ad057e04832a0da2c8013408005ab03149080f4080014b011b38804201b56400d28abee00344080024b022e8880180800ad9011cc8800c6f95f000700825955000090800c39f9a8006e0800aa9001c1c80300815aeb000b248024088832500001c8010080033502676c80780800445204c54801e0802353005f88808008005f304cf58801209f0ec007208ccc0004e0248d4000a87f150001e0805fd50248ac80080878455000154837c0843540062080132d09d0a8809a080279b02366480180804be500f8c48182254de00012dcd74c003c197c8c001c32fb2c005a02b6380014080044503101080706cc03000e62fb1b40124080068306f654801808000df08001b701be35001a4ea268001008353fb000078801418fd30002823a780001e08101ed0021fc8014896d2c002a1ae0d8003c2953300282,
  0x7cc58c004804eb14003a0802f5100072080aa0800e750039ac8396082737f000460820203c23400620838f330005f8803008050a1039b4880460e7dec000808005811377f4801603ea300096080030101881c801826ba7c00424283d0005008009250045b0802a42fe24004217d6c800041000017080009750abd1001a0485140072082707f0003f8802802c418005a080073716c5fc80301b35dc014a08007c3305e80803e08a40230000a480b408099310040fc808209484802640802429005610810e08120830002f483d2022d10001a6acd8c001e0801c2b001520803c271e68002408039a70015a08076080e00500035480980802795000b0c80ae05b80800662ad9240090080142f2e4ca4802e0801ce1001860802a04323c000c423a5c0008080628d000cec803408002651093ec800802cdd4003a0800c2f0034f8802c091532b000020800606827c00a0,
  0x84987f0003dc86e202bed8003831814800fc2472200030080b1070026c080160ede94003c0800c771080e480242047bc002026fb24004eb1b8d80046c7f6a400020803c0d005f78803a0801df500e4b480180803f67002f648020080f9cd000674804c9614dc00320808095004948801e0805d05002f4480400ff1ec00080802cdb05ed2c8016021ab0002c0821329000658800408b5337000030803002a5d00122795f2c00be080003b08000c125599104ce080050b01782c80e60897c8100002880180804723030cb8805808005ad00c528801a068b1c009670e448001003c408000602c13c002a3b70a8009e03c51400125f4208005e2d1f74004208011c3001758811c081c23b0000b080a00662d00038026e60002e458784000808005ab08fcec8102080003520a49080b204404c010a037f1800463760740044,
  0x8020ff00100c803c08182c001608001150800373017b5100448085e800ba01a34400a28489b0003a08032f9002c348002080003b6a42a8800a08015bb00e2a4800e1b4c280018080139f0019a880221c68840098046cdc007e0296f800a05af7f800187cf758000637d28c002c0800c7305789c804c0813faf00021c811608006b90c70f0806a0805a01000a5c805a080007f1288c8839851947800960803b11011084845a08ffbc3000018802c022840001008001bb0c85208018640a70001435c2b800120828667000e24800c08580c9000094802408068b100ef1480d80810217001094805a13bda000040800095080038b02eb79003802468800040800577004aa080240a4778000608059ed0023dc808483916c00020800e09032600803a0802b13001d34805008003b308476c801608002ef0051c080860801ca500120480040816ee30003cc803c0f60b4002ac81c6001ca,
  0x4f52c80132080077329ec6481c6a357f8000667e4bc001808003ad00de3c804429804c00520801e710fc480803208076f10004e4801c080159100fce4801821cf6c009e0817c2f002b7880120801ae301165c807c081b2ed0004bc801e03c8a000545655d8003801a7b8001e356d7c00100800955002ea480840804d2f000e94803e0818bef0020488010080169f00205880082a7978000c080013d01ac20816013afa0002008000610c75a08028020e500036020de4025e2ea77802220886440050080089b003e6c80660fa958000c0800a99071ea0800a07b09c004a6b3ab80048080006b06d49880d070ca5802e40800d851954008028080027795c01080200800551008e30808a08003f101618c80360808f99000290801c08018d7002b98803c05064000d20801e2f003624801401f054004e080458f046dc880280571c800140acca00036,
  0x3198dc00300c0a27b00000480660896aa90000f880b2080038b0b7eac80080801fe1076d2c80220802a7307bd50801e1e27cc00269d50b8001cb095500002983d9400660800ad905a68080960c37dc013c772dc40020080406703d574812a0801115056bf880a4168e0004d2074a9c0236032770000a0800223006bf48014091af4f00004480580800b7b00696c80304d367c001e7f0a58000808121d50003688024080285d024c50805e023a24000201b8f00048080138b014cc0801208000f10800445010965005e08011052c12a08074038608000a0809b5100729c8066080fa430039d880380805c75006ae880349405c0001408c78cd00002880fc08002c5579020800608228070001e4806a0293400078083b68f0006f08086064cf4004cc1b0b4004e08009c7173af0802a1000049162ce4804208001a516bb8880260800b6f0129dc8252052fe802fa5779e4013e,
  0x71ebc004a0800c89004378800a08002a10237fc809e080068313aae88024080006b08001c904ba31001613b654003e0e6378001008575870000a8824e080150b00fcd48408081b13300010482dc0819b2500009480161ed0f800260800bb90486a4802a52e668001201e2140012081eeb100023080280800035080035b209041000c0812ddf001cc8801e316e0c00060800061d8042080360804f0901b81c804e236748001208007ed2092a4801e67957800240434d000ba080015b0149c4805006dfc40070933f240032080493d002228800a08001eb01f31480200c766c004632a108001e081da5f00086480180800d8b2fa5dc80c069021c002c082b9c3000134807617e818000c2ffc700150073050037203e16c008408019ab011f04812208003130320e080be08023b1000d74808a3d3050009c080092b2998f88072080aea7001bcc8012080098f2ab7f08008080018d080066500ee010006,
  0xb5d2c0118080cff7001524806008018c7005dfc802c0801ddb015d0c806a08044c9032730803003dcb0006064959000301d9010020a01d43c042e0803533006e20801809f8127000010800a0d0e84000642477000e0081003f003fb080160801cc9011f948008083a2e30000f4805e091c04b0000188032080a91b00052c804204f390002808007cf45a020800e04e574003a0301b000180802eb10a7be0800802a8b0001c0802f2700d368802c0d94000010080517100762080b66d95440178080051100aa948074067724002408045c700044c84809a4d8c0300be51540004481ac4004a080894500f598801808052e50023f8801009084e5000018800608002b300f7a480065bd3d00018019fe000a804b5700032dac2240046082d3eb00006080122b44cc004808526670002348048b198ac002c0811ef30006dc802e05a73800f6,
  0xd5a15c00a608023dd01cf98805adaa08401940492ec01f8081267f0001c4801e0809fb300b5a08018088419f000070803a08012230033cc80181f64340006ceacc000f02590e00020080ccd10005e0811408a4af70000888130973f98003c0865fc5000060800602b5b4001e0262f8000c0800e8f024cc08032080d6e1002bac805e022b60001e228c0c00080ec6fc002e400668003c08000b5080034709a801003c2129580018080750700898880c0032b98002c08006110d838080dc0802263004f6880420801f750325ec817c7b2494007e2014300172061a1c028a17b718006412ce100002a1a7e4001008002ab178974800c04671c006608083b10009788122051c04006c0800b89001fcc808e08006b9d1a3f0817c1d2408000608039910004fc8040080127d2b953c80980800b2d53392c800608112b7001bd080182d7660005a,
  0x2977f8003201cc9400e2089cd00018080044508ece080740860d55000098801808004a9323cd880061780e40006082b5130000b0802408052c3001018804808533b70000f8804e0800481b0d4ac803a03631800b496c36000b40801933032ad8803eb3df1c0018023c24005e0800b3f2b01d0805a08001bb1670ac802401bccc0690c2bddc01c8080307103f5ac8032081302b00064080360248140024085d9470001548016080058145cba080140811d4f001b88801c08000e502940080020cb8b400240803199002a8c806042e054006ad288e0005c1d9be8005a29e0cc005a21f800003c0806553000aa880480806b75002f4880186b2388002e028dc4002608204370000e0800a0805149022c44801208000a301867880627d00d40010080bfad00311480600800b9304950c80141350c400300800c9500ca0c800608053ef005170833c08000bf0d6dd880a2,
  0x16fb5400380834ac0010033dd400a434cd140016080036d0111c0800e197e24003608000e30114988048343ac8002a0800d790544dc80e208f550004a06100400a804cfcc001608658000087edd30007808000296c0980805e08002d702d5348096185a4801dc08001cf00bea080ca081012700060c800c2e27ec00720800191014b5081aa080bf5f00a64480d8080501d00218481761270600030080006505a40080a00802c57004140807408016ed0833c880224046dc0026080c2e300467880c6080676f011ccc80341100940054080006b1468148030080075506af1480260815da9000a00801208be8c0016080006508001fd06897100fe08019cf0127c481300803e09000534800208003010cd37080220809127001f5c802605ac40006092c800007002346002fa080188f00b934830ca9f674007a17ace0000408007db0346c8805c08007bb0824608034,
  0x75b70c005c082966f0003d4800a0800c5f0036d88002027a840012050a5000d008000b51d57708018080021d014880803802917000341e97680078080004f1515a880124c6584005c08008bd0cdec4803c02bbc4004e1db7d800840833c9b00014080821ab314001808003e52a8f0480327665f800ae080e129000a1c821608004fd0099e08166081037f0005dc803202215003d8080ba610077c0811408005cb28d40880040fcf900018080160f000f60800c08031610019c88030080249b0008b88032080f0170001ac804006b7e40056cf85d8001008007730dfb78803c01ee40008a080016700ecac80c0079d6400c6088f2000621593d4003608018b9019e508030081154f0001d0804c0860e8f00004883ba206d3c000c982cd4009e16f630000a02e9bc00020800f5300aec8804c08012d1001e0082a60800db72718b48056080244102231881a2,
  0x25008003608005db00a65c802ca69e5c000c025b3400545a01b400183ff2cc0016146928000208011fb22a824800a9951900044080794b000578807c08045c7002e50805a080240b0fa7c4814a08008dd002688842c087a24b0000308050080c95f001b10801608006c545d26c804a08123fb002150813608007cd03c9cc8032080440901d320801638fe1400c808040f70031248094080148d0020f4820096b2fc000c08002d700edd4801e0801c4f003238801608358fd000054801a080051b0081888030121a680034080013701be4080540807b4f004788801a23512c00301902dc00280801c4b0015e4807809ea9c00243eebcc002c60c31400dc022f4401c808302890001bc866208008e1004658800c0800ed502a8008028080a9d9000870801808000c1080018535b98100141000089220c4880600973b9d00002880460650f4001eb026b0000e080442300356c8054050b1c0064,
  0x74a94008e08000bf089b208084081032b002898809c0818103000ae084be081618f0001e4800a08018c7004e908008080010d05d20080280802e9d03a2f0801818a680000e01aaac002a4bf05000b4080119b0101a880164ce23400921e34e800167e3dbc00cc32e38c01509ee74c0020063ea4000c0801ff3045f348018080c8ef009a3480040802c9f091e84803c080013300d0148030080024b0130748002086d88021403d3200402080003b2458ec82de0800d3f1cdb608018080f38f00035080180c484000a22396e40010080007108000a799e09500440819ecb001384808406f28400460800119179940801e080058103ad04800e080ca390001e8801c0836749000090805c08012970d809880460804b2500096c8072080cb9f00049880140800d011625e0800a08012fd0010748002759c98002251bd2400a8080125f00123c80f2100c90014e0c05f40054080580d028af48012,
  0xd9834001e0b8748002a14bb4c001e0805761008ab8805408084250017e0819c080006b08000b522369900c8080160f00bf68808e19e0cc005608018f5216950807219b58c00280307d4001e080079f008760800608010790c513c802008006c57d902480820805afd013dd080685f198000b80800017223110802a08025d9003cb4801e080033bd49b80804e6a40c4009c116d9c006e0801d7503cfd08114080ca55000b6881c60daf04020c19b4cc009c08313402586ce2e4009663905000728af974006408004cf0051fc800208067ab020bc080cc08ea95f000038801804c5f80034b62dd00044027fc800520231cc00480800aab00dbcc80060800a752e8d38800608002e3288fcc803c082665700045c800e080033b080042500d479008205ce44003c080179f039cfc80146162bc00340801d1b005d0c804e324300014c08092c3002a5880a00802b9700a4888116,
  0x8006a32504908018ca9c4000ae08030b903502c805e0802983007218803c0801237002a90803e0806023000694802408012b90ad50c800a83d6780002154d3c0156438c98001e0f8e9c00100800e7d02466c808410fe24000c0802195002de480e60b07e000f6082e123000334805a0800133878d4082be103ea403340800935019e8480080800407034e04803c081631b00044c803408029ed09006c806005691c0078213a8c004208000b30343388078053e9800cebb0d3c008208066950047b88048051708003c0800cb58d5fa08002080019900c0ac806c080042d03b464801c1a96f400800c93bc002402359c00b20804a87001320802a2262cc00863000002adfcf2c04608023ad001164801a080b1f100044080040319c800ba0803d33053e74802678392800467d6c4c0078080f7f10001ec807e0b418001a6463264032e08004a31c82288062,
  0x82027f000210800607251c006c08005f300e16c80141594ac006610d73800240cd4b00034080d7a7000b288038080295d018c9881da080c541001a8481420800515ab8ca080d80801039170430800e06ae340060089bc8100010480ac3b2e540006080321d000ab08048080001143d460805408001fd8deaa88090080bd4f003cd882008364b8014215d29c016a080319f00f5c0804e943ef400840804f25000944800608006b900c67080460800823006e648050080002f08003470d1345005a0abb30010c0801a7b092988816208005576a697481b608052090072d8801808047dd005d7880060801a8922d88c800e08004fd0872508046925c2c0060022c2c000c087ce5b0000cc80060846469000120800e08056830013b4801e3519b800125da0ac003c0800e1d33c5848018a661ec004e08007611a0920803a0f713405ee08029a70aca7080542d52c8003e1cdd2c00722bc0e8000c,
  0x80e9510006508016081b677000474800e080016f1947c8818c08006cd002cb0821476aad8004429c020003608005512694bc802e38f568003654d44c002c080ec510003048046080028301c608805603391c0022080008308000ef06d00900020824d630000dc80760800b57004278805408002b302d30080f00800eb90043e0812008013d5057c6081d409c72190000188180080120d0029e880aa026074001208003a901a54080220803229008bbc80ba163cf8013e25548c021c080048100444c800ecd374800300809133003ef8805a228f94000a0ec31000440802eeb000638803403192000200816b49001be08006095705100002c801e08013ff00b648804202c38c0064081177f002934806cdcf95c006208088cf00aaf082e807276002ac08048f7018fb88144080b4bf0007008052033654003c080102b002e5c801208211030000c080380818c9b001bb0800488b048007a7da7dc0022,
  0x2e01c04b64295000004336588004e0838bc0002100003d0f59688060098be8009a05dfb4000e080006108004d508cdf9007c080618b014f7080420b424c002041556403240801999001304800a080337f0071d0803c0809bdd00037880360b3ff400660804327000780806c080badd0004988006084ae5d0001ec8026132af00024080032b1bd4688004080003d08000710b9101014608039eb0279ec80420801ab100103080060829bcd0007e4805208ea4000fc08099c700a5d88120083381700010882e40804d950052c0812c08139270003f880640806c310127e08038,
]

theorem S0 : RSFrame.seg 52999830000000 52999830998330 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004011455014014455404554155554504015555455551455514510055555555555554514514115515514501555554515155554555444555414554551555555551514555505555555554555551555555555555515555551555555555555515555515515515551455555555555554555555415555555555551555515555555555555555554555555555511551555555555555555515555514555555515555555555515555555555555555555554515555555555555555555555555555555555555555555555555555555551545555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999829991808 0x0 D0 7577 = true := by decide +kernel

theorem F : RSFrame.finOK 52999830000000 52999831000000 52999830998330 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004011455014014455404554155554504015555455551455514510055555555555554514514115515514501555554515155554555444555414554551555555551514555505555555554555551555555555555515555551555555555555515555515515515551455555555555554555555415555555555551555515555555555555555554555555555511551555555555555555515555514555555515555555555515555555555555555555554515555555555555555555555555555555555555555555555555555555551545555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999830 * 1000000 ≤ n → n < 52999831 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999830000000 52999829991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999830 <= b) (hhi : b < 52999831) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999830 52999831 RSData.cov b hb hlo hhi
