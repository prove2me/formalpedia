-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999913
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:43.834486+00:00
-- url     : https://prove2.me/submissions/20f74ed7-7053-46a3-8f68-c51a29fa9cc5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999913. Every even n in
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
  0x8007ed001f4c80060806c7d0008988078026a98010e080033d0327bc80300b02040018080ad65001cb4801e0800ae7001d2080100805a5b006d80802a0800d550345e48032068ee8008e0800cbb029934807808002f901bc3c807808004eb3a0b54808c15959c00703ddae40042080163900a41080480802ba9029dc0803808006c52237508018080020b2064a0801208003010800337016db5004608002e30e763080986b824005ca08456c500030481a21b32b800d8080016f02b9688072080662900084c80080809f53006eb4805208000e309f1e0801208002f501b60c80540800ce302dcb48012080a97f0009f0803e0804a230003948010085dd2100021c800c0905640032318118001008516130002b8802a03c4ec0032080009508000c5019b4100280800949031fb080140809e33000a78802a49d85400060804807000688801e080327700774480e275be38001a0618dc001608000970a71a8800808004e103bd08800a0809f7d0006cc9636,
  0x80016708004c1015841004e0304a4003208006470031c080a824eff000220ad63400369f4a4000540800265053d48800c080178d002a0080560af67c005e028ff80032080046902b67c806048103401a208015410069308374083ed7900008881ba2d831c00f004d94c008a080254f00af20802a0800c070512f4802c0801c4f0d883c803c08004430405148006080025708005cb0066110076138a8c00567f5ed80034080004f03aa7080840801e0b0984d8801467378000100807c1b0002a080660ee14c0026026f3800280f2f88009827c068005e08011ef01e84c803201f0580144080103d00cce0806614cfe400666f01b8003a02655c00c61654980036187ddc002408003730135e4803208005570057108022080092500213c803e0824b650000d0801c2ee048001a01b07c01d208052e500222085b414a5f800101ce468004a,
  0x8012b5003ec880300e75980006025e94009002b15c002a90005800c6080e1bb00014c80d008005e700c06c802608031a9001760801e0811bd5000efc800c02086400409feb4400c80803b5300281c829a1265d80144250780034c0936619000018807e25b81c004208019cf004d58806e081e313000b2c809a080189b002a48800e0b27cc004206854800047f7a30005a081dd5f00066c80c80690c400040fb814002a611df0003808001fd010d60800a081db6f000834803e08004e1022af0808809a500002a08040a90369fc83c81cb16c0060080206500083c802418559c003c0852140082083dd2d00007882008bb1d800940800e95112a1081f208061c900732c801408095210006c48046035ce8007a3febac008a0b02d0000608001fd0079fc8006080031d00a7f8801e02e61c001c09440400024372400040,
  0xb6930042408000ef08003370268c9005a08230a70005c48026080120d040fd8804808001c187786880840a07f0005a080033d00692c80f40800fb30022bc83260de72800240801c4503dd6080300800257080051500e20100540804fcf020758802e78345c000c42b54400180562bc000811bc1c001c0c0e7c001408007791b01ac805a08000610324108040028590000602b14c00720802597032d6080a43ee5f8000a080425b00c9b480184dcdb4009e080002b44ccf880540803f590003b0806a74700c001428d5ac005e094cf800da0807e730159bc818407b96c0246085fa8f00003080f00803c6b00975084020804efb00960c80660800059055500804411bf280006143bcc003ab4c1c8003208145e700127c80700804121006174800e083898f0003b88010080c719005aa88038664ec80012088c4eb0000a480160c0918002c0f5c6000180800815044f50809c,
  0x80007f01e960808a0f86dc01e60811a3d00498080440800af1229798804c0800ed53ff360800c0802615056dd8800c0b6d9000260800d8b0010cc8018080be7500014c803008059b30004648064080243d009b3480921ecc580178081a747000be881341e4a90002a080b8f7001aec803a4ff93800420800af300222c8122081d417000080803c08004a30105f883e4255dc0012c035068001c0800b993c3e10805608019ab05d6bc8010081d00300039c804a025eb000a60802c090032c4806c08fcc4001e08259000060800335013f5c805c08001b105aadc8354029e1c001c08000a701c58480200ed85c002801df6400420820bab0001c8807a0804a1d003764800a0800ffd004bf080264fc3e4008e080069d136b188026083e1af0001c480c426aa2c00a8082a940024080469d007b3c800e1db5400030083e7b3000320801243bb54003401fbe4001208023e303eeb080e0,
  0x21442c003008013f925075c801614eb7800200800869002098807608000c5080010104688500a8a7f03400420800e270307f8801e026b8c000608000490629d08050080015d038270801c0800347265ab8807408007131f6790801c080b8a50059288198080655701114881e80698a800401de578000c08003b31155008026164704001c0294b400aa072c680090022b08001c0800a61020790800605547c0024085d9fb00006c80fe080010d052880808808551470000308038527600008a08f774000c08098f5007b3480d6080019931efa8807e08000a3080011502970d00200b87a73000004815c0801307164c84800a3cdb6000180c47d000320b836ad000004816808129e30001dc854c08e544008a080051b070e10806a080949f00f78c8036080e621002f10802003eb70001c040008002001bc8800160801b3700f63c800c08002dd6371f4806e0800065080013d0b7539001c080ddcf0005408030,
  0x807381002c3481a4046d7c047a0f48a800f0080033700a39880080803e77004e68800c246c10003a080dc8500153c800c021a5c0036380328005408004b1332c70805c081275b000208802a080b6e10001fc801e07e6e8001609ed9c006c0800d8d0057fc80560272a8001808000ef080017b0c0219002a17531c02d02cce940102080061104a95080120928dad00001480a8080089b0148f483b808016f900a17c80c008006c518cb3480aa01bbd8001208016a90087dc8028d62fcc001232a6c00066080150b026994801e08000530800287049459003c08003ad019140806e08004bd4ce4c480040815e03001a4c801e088d733000060802602ca440016069228003c085ee770001508054081d18f0011b88002081034f0003348090080335f04cbd481b60312f803720817b93000374801e07f4d80004100cb00024019f38006c21c8d000140800abd002d3880120800e8f0016e483c0,
  0x20324800d619491c005a13fe78004a080939700db14858c01faac000c02040c0018084174001a08014b1018680801008011fb0196e081a408004cf03adb8815e0800059034abc801e084036f0000a0805e081dd5b000f9c802487ce04000e0805e730065008030af7ae0000608520cf0000d48022a1aa50002002bf1000720804d59001c948088072e040030d41d5c0084472adc00780997047000024803208072d9004d2080e208000c104151481b80907540094080a18d007524804a0800dcd066fb080be081f2e5000d4483125f3e5001080f9e4000300800a574fe2a0802c08038a700a8b8801808064670009e8803652ecec00960859177000040801208023bf04381480040c5f04009608000e30b46d88092134aac004052700400260aea28002491f610006a08003ad026ae4802c0801fbb13d69c80220b844000200800a1f19c1008136,
  0x8024431246f0802408075e500ad9880342a4da000a8080002f08002ab0773d10008088c9d700008080480800a63001bd080be080f77300056480262060d80124024ea0002a0f96540066080d5fb008940800609081c0072080346d00c090801a08005fb00e074804e047800000a080009d01b21c802a83227800ae080038b64083c800e6dbd600096080090500ccf480520806cb300069080f2080166d0b66ec80249aa65400040800eed001a34806008005d100bb5c80200801733000e74818608039af00221083a00326700024080931100f7688026573bbc018c0fb6ec00fa080032b1545308060080013734ee10808608016cf02230c8096081d24300026880de05567c017a08216170006e8802e201114002608011450af360802e11241c000c04499400200404b4006c064a8c000c08001c908007270085b5002808058ff01416c80300641f40018234a14003c0805b0f00060c806e,
  0x47a390005602aae4000a083da1b0002d0803008001a307ea5080420bb4c400421632a8001408033a10330e080709300c000381c2ad00046080298f002de48002461540005a080042d01eadc80162caae0002606f2fc01380377fc00c60800463330568801c0935a0001408005656e5af88022732ad4000608006b965daf88014080389903784080c40801d5d060468802c091ccbf00002085c415ec68004c08082430003c0803208004431809d4801c080006529ced480060c3b5800180800259080ce88002054a9c003c08002510bb094803a6183d800060a443a300000c803801ab940052062028009c0c3f6000360806b41001d1c80300821ab7000a14803c5aa10400e4081b14900048c803c0848cad0000fc802c0336ec004e08039010013d8801c0857a4b000030801408133d3004238803603d30400120804efb00138881e42ebe700230,
  0x8014990231dc809c08080a5000424807008003d17f422c80f604b9c00024055248031260b814001801e0fc00180803b7b0069e4801a06b540000604ed0400de08010e7542b88811e0834fc900006c82b806ae9c002c080077901a47480220825e5f000090809e0803ae100a7e48084970ed4001203ced800c60be114000402c3040074039fec002e389310001808000b308000d3065c41002008018d904970080340d99c8002414d9f00002080089f2533fc810801e824000608020ed0027b080520837dbd00006c808cd36154004808004e1006164800608016eb006608805a5af014001606ceb800660803941001c448008080101f0109c480300800bfb0100f480340814ee500315c808c08001fd00fc0481000b3f0400ce23f3e000940800a99afcfc883b62be794036615cf40006c080a1b7002288800c117eb000101fbff00060,
  0x51cca400700801b7f1115348012157920001a15d7240018142e94002a0802849002698800a08258d90000b4803c08001f300db24811c3bd6bc009c08090b900800c82ac0800d0109b7f4808a43e080001609a28c100000c80540819f5b0003e4805a0cdba8001e95d81c000c080756b002b5c802a0daeb0001a08008f52f85c4801608005c900d6b080d408013190059c8818c08036e90484d0836c08005a7002c7880760800b1b04809c800608000ad04c260801e0878f40086080025708008290088e9003a080020b00f474c01206c180001e0805cc300072c80922dea200010289b0000260800a2100590c8070080085f3109d4802a53aa80000212e78c001e0803c89051440802204d61c006e0405a0002402642801de0860c7d0000fc819a08002f500faa8801c0aacd00030aa12100002417ae400120213e800e20651240032535400001e,
  0x801b470054a880180816a0b0015d8803204378400be1c43880060311b98023034a948001808204fb000d18804e080118100166c8046080008304cb30811a314c940056080074f0800827002c51000a080035f006c9c80140845a2b0000ec804008003df0951cc802a08000ad45c9c0811c020a68026808130ff002ce8817a0800eb13dc7c4812e082c419000338806427e5e000185a2bb000025aeb6400300801a2d00145c8036a4f1e000960801b41004c4c80c604fa3800de08003d7039b248010030d440056087acdb00002080180824e8100017080720802e2d003d24803408000430fc6548012080005908001992634c10044080ac61000ed88048081c5910003b8808208011fb00c50480920800ceb193900800408002bd080041b011ad900480800b4700faf880387d34f8001808000b51789a880460801471003324805a0805e130002e8843482a5a00040088ca8300012080240403f8003645ab540096302940000e,
  0x80036d36d78080eed1903403fe08031430111b88046d7c16c0006027db0008c0810f690032a8800c080affd00532080280bd51000c803f20001541311180014080b141001090800c01d09800880801e0701c788801a0809631000814801805b0c4003c08077f300046480a0019e5400900831cb100024c819808004cf1d723480de08001250301208198080035f171ab0829c9b13f800ae562114001c08000b308000ef05283d00020800d1f02e960803008015f708f980802247c67c00060469b0004a081ad4f000c5c80a6089a7890000f08020080063d16e9d0800a05172c00023e2f18008a118f04000c080079d00603480401d082c00420800bf56fe0b880380800469c127588054c140f000640804e3d00031881ca1470c400e2912630002c0880e8010608024cb07a1b482ae08001f7014410809408077ad0009a8802a4d8c44004a14a7400004,
  0x8349e1000278801eb0722c014a080078d0698f881024d9a0402f2cae7e000e6080082101a69c80043dec0c005a08002c508002d702dc49000c08008e9002d008044019f4800163e6214004a0832f1b00065880d60800c2f03bf34801a080285b001c28805e01c37400680468ec0010ccd49400660800851006ae0812e6c89fc00e80801aab01f6d481e8504f440078080bf8d000164803a08001a310c2008018428250001a080092b79e884809008084a9005ac480720805b19002fc88112080201d05ecec81140803191009a2c81b20802527000788804e4f48cc003a0801a11073428807aa9225c00820805345011ee080080802417000850803414cf58008693964c0108045aac000a08826c3000048800208077b301723c80d007b9cc007208002a107bc90805608034910016fc803408017d50016bc8234080de3b000414804208127150004b080365638d400080804e2b02f714805a,
  0xd3bde0000c3e1fa80008080d7450003c8801684981c002c1db28c005208001850c43b0802a0389940012080113900a66880900288a8003208605e90000c4800adacb8000680800cb9756d70808e07dc1c008a165480000c08000a70ce1a880500800c2f3ac9d8800a080008303ee2c800e08220610000f88058021af8002008028970713088130080020bcc2538808c3753b00106081108100029482ee08000df0f9fd8808097091800180aad28001e039c8c004c080f121000bc4821c0804bf100377480060800a61009000802608a004f00007c806009554e500001c80180801471031fac808411072c004620697000ea2eca94002442ed9c001a08422e70000a080280809ef9000c30814c10d81801600803b4501e10880568723b4003c080c551001aa4804008000c1080011502efbd001408061870029bc802e1a9910002c65caf8001008007456073688020,
  0x5e2f00084a40d48001408007e105cec08018080df990007f0800a0e583c004269841800c6082ccb70000fc806008017b3004c8c8066080565f00db60801816911000ec68a218009a0b45c4005008042d3001a9c801c0d5684003e0258100010333e70001408000c111c0d880760835aaf00084c80f60800b11008eb084dcb3d9580178026658003c1160d000080800d2b057100802a021ca400c4080045500468c800e08000a3055768800422ef0000480800e1d012ed080260801cf306abec8016233a4800d4080010d155650805208001eb00ab3c806208000431c78588076080011b08002390106bd00de08066970005408098080364d015430806a0800f0d001734805c0325fc001c2ade24000e0f0d100030051fd00052081b6a3000bdc80500800a7500a934804c3946bc005006fa7c027608000b5018538857603f01c014408649c300014c800a,
  0x550f400960813e000ca1ba23c001a079bf80004080729500099080180806c7d0002a080060c140400500294ac00120a52e95000010802802b140000210000110800095d1d705002e0800283494760828e1e9ef40062080722f008300800c1176380006080004309cf7c80040800a8500bc04803608013930094c880b007263800060800f311a971c80fa08681a1000168800e0801051008c6c80100800a49008e44804e6aa730003808016bd07e4c080040b4a98005a02ef74008c08041090004f48024033a9c002208052bb0034e0804808000df07323080c6080102100d1f480ae082c6a700013880c8080dabd000d7882d6080d0ff0065d4807e30feb002a4185808002c0800be9006010801c0800e5d06e5388012041d0c00320803853045290805a08f70730000148040080386f01913480da080170f003ab8809c72b0300138080052f00334080840806511003cf8804c1557600018,
  0x8002690e8524800626982000560800b65010a54802208003b941adb0800e08009a9003e24805a060ee0007c0800e5701057880380d44e8005a0804d51003b5c80242dc66400186f311c00041d75ac001e0815b80030081e05300007881a605d734008a08a7f1500002880220805f5d00090c8012034560001207704c00ea080013d075d6880740800599096c8080b205db34019a0801105005428805404ffc0007e08043eb0007648036080eec1000838817e082602900048c824808017cb00397480709220d4002016a12c002e082f4dd000210800e08005ad556294802e02e63800027c2824000a0909c0000e0802d1d03020c802e08002870390a880260819b0b0008cc821401feb400c2399250001c080063d005fe88014080269f00fe5080480816fff0009e080306dc7800058080050b7c4d9080120810933001d94803608490630000c08212aac4340348,
  0x80035b2cc0f080724436ec01aa08274c9000248802e5b2da4004892c0f400241302e40054080159b05a87c802020834c041a04be0800e2080009d02ac9c80141ce724000a0804e91015888801e080020910c674800c0802ec1043344809615c1c800240827b590001808054081edeb000a08800808012d10038688066080385f000614824a080eb9d0001f880ae4567ec000608045130009008020080032b0161c080780559100018080021d05a5e0803c0305c8008279ade4001e08015cd0027a8803c080095fb072d0807408000e5019118801e088f7c00702e72a400080800f0b6873c481080c055c016c19aafc00a403545c0340080018501d4cc80140800943001bec80282435f400084d25a4001e0801777108bd8804e084297700008c803c08117ef001b1c80700800c9500384c803014292c00122bccb00066080011b080045d03251503186143340024,
  0x800b3f5370ac80460800b990a04b88020021db8000addba1c008a9429f00006540dd40024afc56c006c068f64001e05d378006623a3fc006c08051cb00cd5c80200800c77015734813e08059b1012668804808003f5037b6881ec02dda0001c080151708d3d8806e3d4b7c003a0801445041d1881b2dc2514018608001a300e738801202105c001608006f707240880e653994403360800503005da080280801e3d04ec9080080814059001fc0801c01b828001208346a300057c802aa58430000e08009f526031480be0802bcd0ba7088006080ce4d0042cc801208000d31182d8803cad00d000421d77440072082bb59000c48821296b96c00460780d800140911dbb000010802e0802831000edc80180485dc000c01e294002c0808e1500049480820800bcf7759508056080f1af000154828c0801f6702df9c801226e5a8001408004a30037008018,
  0x806c5500742c8028080019117343c80c601c8a800320954ec00c0d5bd1c000c039d6c00060234a0002a11ecac00a215b8d80012080e70d000104801e0807f13000b68801c08000e57692908032063b74004c080c5a700020480781c514401b20800f5907ba6080c4257c5800300800047032ad8806c0800b7b1b7ce0828e1c15a4007e08073c9000258800e56524c04843151140062080134901b0a08022249444004408424d300024480120800abd0098b08004080283d05a378800c4a1f900026080e6ad0011248016159c18000e07fedc000a08001b1027b58800e330f34003a080017b08001d300c0a900320800e7101bfbc80780800a7500a064802a0d15700166080332f0111fc85660804f6d01a1388010ad7dc8002a34e39c003ecba0680046058404004438e3340040080359b04a64c800608010a3033018800e081b419000c8c8054,
  0xc9f78004a75757c002e0800dcd179838802407d100002408005bf00d63880080804b1f010808837604af1c003008004270eec7480f6035730003604236c0026431c7800fa08001370175d480020a68400006080050b37808c806451279c00180800059080008b07f6450012039dc8002008004d57afe48804201dc5c00220d0290004401fe28004065d138037e094e00d000024809008003290fd9748008080008904b3ac803ab216880074099e000030080f697002f20805205255400140806493005d1c804208450cb00019080223c6e04052e0802c9f000690803e080424300160c8016081e03b00088880140806f7900ee608018080241900e2d0800a08006a1141534803804d9ec000608027730006e0801608001f300be448008079bbc0090081be1100025480060826f0b000b18801603a1f400e63268c000480809c2f00151080640804f2d0005b88092,
  0x800161083df080120800b57010494806608001a300b8e080720811b0d000c8480a20800eef03ed788110063ff801cc0801537007c80810409caf9900000880e204fa04004a93fe6000240803635000b48804808001a305c87880280800059080046302e7e9000e01a68c01cc084b59f00008480ea24ca50022a0ed82c001c13266c0014080011b08001e703238500363fa2b0002417cc08005e080214902e53c806c080025705b854800808121250008fc80360807a27017608802e08020270107ac8012080cf370003188024080002f052950801a08026dd003f34805868a50400b008004a304790c81c2080ea430000f883d20922540064086a46b000024802608001a50c125080043ed918004ea5b214013404711c007608003974245a882cc08005e7003be080242e4ed8003061ec38001605330400200802f7501d914800c86d43c00040804553022c148006ccfde00042059a240012,
  0x80175d033c50802403ab8800529584940098080836f000c048072080b875008e70800408084410012d8800c4d181000068ce7040014045c040012404f380010081073f0003a8804e0800bb7049644801e2d18c000aa082beef000584802accc9f800123a88bc006c2591440018082b98b00016485b00800fd900a80c801276ce180278125f9800160b439c003e0803821011c3080427a7484008a15f988005a74bbbc000a2d85b000b65f2bd400700805e2d00381c800c080148d03c9b4802c080a5d900cdf480340803055000a8c800eb89ff0000a09b88c004408009ef00245c805222ff50001a0800c890a542480540802fdb0005248064080577d0023348044080d2f1000efc82c8803afc019a080098f0d6e80801e985d5c00420802ec30894408028322cb0002a0c37d400200ba34cf0000048024081008d00067c8022,
  0x84e0b4000a6661500096c3530400b0a4d9c40006080007f062ae880a20800be917426c806c7f6714001e08001510157c08036279544000408b680100002480ce0f053001c0092190002a1fbd5c001a080077300ffc880040800b6f001920801a0800c730361b4801202dce800fc080073701d8d080a808000839e90008052c63b94023c2220c4016e080092f1309b882e603f96c00080805999000fac8004080160900d2548002c65620000426fdd800420815e35000a74806004dd3c000e081341d001228801008074e7003318804a0800e5d0f133c80a6080006ba264f8804e0251f402ac0266dc003802a0a4002a0800e956bf800804008cb800026034dcc00dc0217bc00020805111019828804e086ec330000f484487e5d3c003c08012530354248006055128000e0b90840004080f1070001bc800208000e308001eb0a07610078,
  0xc4f74004a09e8a800300807b1d00c2d8806c08002f5049210800c081fba700101880120801ef700219480062a873800360853c5700014c80a07844c400320de1d80010d519380012099f37300002480120800029080002f285ff1008a0bc2bc0068922bbc000c063eb400360802c570052e8804610000139bd5c4801802d78c0020080085d07342c80220cf798003c0803feb00903080140249580064080801d0006c08096080000d1ef9cc803611d9a80008088fa91000028801608025b10006e480140da17c00340800185029eec80c208024430008f8808809ac50d000018818c080009d02cb5084ec08000c702c808823a123c0c00120800061059940801a02acbc0022c32208005608021950e308480780808e73000efc804c080161301728c80509a9cdc002a12eba0002e08029a1000c9c804a080280d001070804608001f708002e301b81d0020094c5400608f25dc0030,
  0x80060718ac04801c08027b90d4964805608000ad064ca08036026f6c000c01edac0106080cbd70024f0802417e39800e633a18c03ae080789700032080c66f9ca4028c080384107a634800e08000b50800191097461002408000710b83a880660e0b9c002408072110003a480229182400042080074533099c80fc028e9c00660c15d80030080250703f138802a2f6844000608001197322b8803c08001f3046a4080060816ee3000354801e0800a63003bb8809208000f1060964803623c308005e0802047001944802a0800b512156888002024ba400120802c0f000eb08012783fbc003c0800223143d348006080307907e3f88036088fa5f000034807e0265a000220801357026ab4802a059088003c08004e1082d7080620800137080014b0b3b250052083030500061880b6c3ae7c03400830d1f00009c81ca03e70803ca08000c101995c800608019a300a4e8802c51a990004cce2338001e,
  0x45b5c008215220801e8039b78017801a4480020080049d040c18804e083c8e1000524800a086df490000488086080028300fc7c80dc07587c010e0802803001f08802603140c0012118978001804ed88000608c084005a21f0b800a208001fd04d4f480e80c302400c60800359b3ba28824c08001fd08002f9007c51001808009ef08ab408002080015d08001bb00e4ed002e0800529310560803e080badd0004fc80702d81b400140800223030f94800a08e9f8008c083a2850000d0817808068990021c083b008007b50084a0803a08004ff015bf480c60801ad5006360803c080560b00421880020695bc002a27613000361d4b5c003c3a7264000c0802395010004800408007cdbe6fec806c08043bd00183c800828dd040022082171f000120801a080243d0188448030a4182c001e091640500001080a2080031d020ecc805a12923800180802da90124e8801808005b30c4a38811a,
  0x4b228400d00a63ec005a0800335005fa0804ab235c400040801fff0009cc803c080193303d614808c080f0e30005cc80060cee180040084ff5d0000a8800e080012549481c800c5ba224004e0802f4b0056f880960f4634004e0e3710001c4270c8000e24ec5c0012bfc72801eac9543c002c10a854007808080410007b4805408014cb000fd481ba5ad7a00086080566b001e94838208001f31964d081be08f114002253e110000c4ba5d8003608007e182c05c80b402304c001a3649f000302b0eb00012087064000a080055d2312e8806208001251012fc804808001f308005110099d5001c080018d19c3bc800e20243000520e0fac00440801f9d0007c480580800167a9340482ee08000c56a4898807208000b54abd4c806237d5900046080002f14a9b480201208440006082330b000a78803c48bc00000c0801693002c188066,
  0x29d14001008122d50029c4804408003050071748028081b2d50009b48002080abd7001028803617740c00882b0b54003c080051100587480240b1684005a06f888025a0a2e4404e006d18c002230ee20003c080038f009f788006080314b024aa48008064d2c002808973c000c4039a400620800b9900e8a08034080051b0050288062080b17f00433c805a081641b0011c0816008000df5ffa00801479826800169ceea4002a080187d072798802608002091d23cc8078489524002a0d6058007221ed34000a085f21f000030802c2d6ad8000608023ef0eec0c8034072e34000808cd17500001c807008025f904b5dc8012080045549d5b0806e080033d0096a48016100004f626da88020028358000a0801525005574809c086e7c50002048110685d6c003a19f1580068db7a4801fc080051778a500845008010030017a080e408019c71cd5088032,
  0x80049301ecb4803e08006cd20028880046ca3b0003808183f500136080be084c46b00012c84faca53b00046080539501f32c803c020034004a0b06f950000088052080035b00774c80320811ce900109080580806e0300a56080060693540044b005fc00d0080010d025b0c817006d2140264080085100970480160809fc70026588014298250001007947000aa0800e7d00e97480222b3b1800480800d2b00d1588056cc4d540028080017f023c94804a0806a8700071880a83fe548013c1d32500024118f080182080169700238c800c01c7bc00fa043ea8010e080062b08007270034d50030080dd39005154804aa50478002e057abc053c0a7a1c00940800af395c334800608002e30088208032026d8c0018551a14000608003550056008012117c1c004e03ebc0001e0800a1385b16481a2063cc000240803afd0099a8808a080092b00269480b0,
  0x8004cf19d6ec802a0814c39000100800a19368c003c50120400089edb6c001208145d90002c0808e080440b00ec7c805005e934052020d234001e178758000c080013302d570800610613400200c5fa4001c0807bef00a974804e026790003c297ca8001a080279b0009348046083aeef0000d8804a08006831e8a8c805a047bf00046081aa550002ac803c080229f0db534807204057803a41ec0a000641fbd08007e08000a702f10c803c19e09c002c49e1f40018739a0c002408e48c00122a73f0006001b55000160806c7300ce7c8086165428011e019e24002a0800b99038088801405a940010e08016f900511480341154c4001a286b5800120931e5d00001c80d20bc74000186f38500184a19c5800840801d8906f480809e03532c001c080085d079674800e080019100cd90802e,
  0x410c800300a9b08004601e05400c001aa54021205b97801de0e490c003e08001bb01b2b080308d4850000a08037a3003e04806001e3b40024080302904db5c817002bb2c008e08d572500007880200800b1b5f0678808810fa28005c02c15000180fdd0000720807c31008f7481320802597000f088130054318005608003f101292c80100aebdc000806295c00880815f0b0011348030cb8b0c00320a649b500000881200810dd100471882923014f4003c0807ead0008f480f608006ad1fbd20803c202c380012080b443000f8480128e85a00012080047f03e67c8042af18680008055478009c4c5a7000e8522f6000620800b89020f8480600b1ebc001225d308002402d8b000660972d403666621c8006624d94c0030083c2fb0004248066dd09200052080009765cab48074,
  0xef52c001a1820c800040800c61001500800608078ad00bebc802a08073810135608026080080f016874800a1b81c0020c32b9d8024605489c0060080085d00fa64807208116030005d8808a08035d5006c948078080164f12ae2c800608000b31421d880422b192c009a6b4e7000240823a5b0000a8803601e2f400740d28740042168230002808031a903354080180801e9500123080121d5fd40048084f5730001bc804e080019100c0c080b439fb2800380591580124100006b0ee020807210bb7c0266033dd00040080025f080047f00f5d1003e08001df012de482f20ac5900018080a6910024608008626330003408006cd002958801e06123c007e080090539e7f080729045e4005c08000a708004c1023255012a08a6c000080803761000550802a0802eeb000a6c8034035e5c005008017b90049b4803a94b72000b408004bd036288807e08006b9003dbc8002,
  0x3170c400f808008150b2ad4801c05a26400780800293290c9480cc57245400c60812d51002760807a08027530745b481f08ce38c0018081f9090001ec803c239a0c00b402d96c007a0805261014e288090c570280096080013d0c43b48024080b4dd008f8c8036024728000a0800f4d0076a4800c084fddd00012c805a069f7800c608009ef37f1c4800e14f5400024080075100c938803c03508000c0080006708002bd0fbe010138080392901f0708058464e2002a00800fad0074a080320930c9700001c80e4084d19b000154833c08007cf051b9c80523a9a58008408001a300c5708012088e3c00020e7a7800a608002a5045c9c809c10c44c000e0800d3d002ba8802e045a1400742db84c0022080009531050080420800b570021fc8090a7666401220800e7d0044388024080032900f370800a6d10640032080018d01001880180800829004028804e0800949039e848028,
  0x27dab800141739e00006507dfc001e080f1b7000268802e109e9c009808006490052ac80160800fa33f57608078081d0930010b080420805975003ffc80f2231e980028080a9fd001e48806c041820001217348400020807105004e988034080429d003db082900800283731e3081625dffc4032a080008308001b70b0f4900461bbf9400b69b9c20001e01c8ac00100c68f4004808065a10049bc802403dbfc0090080101f0b6d54801423f644000608073f30088a8804008ca1800085f02a8003a08070cf006c6c80900800af307c13480060800067080009d35bed9001803b328000606519c00240bbc2c001243d340001e080017504619480a208016eb00aec08092080046314314c8300a43834000c027f4c003608000ad08000b5259ef900a00815aab000288803608019c700609c805408004eb00939c801eba16380060d89e28000e0800ce518415c8028,
  0xa102c004008084130002f4801a0efb780022080768500036c80086e426c007608001df08003370226c90078080025f08002ef0090d9003e080013308001cd03e78d004e080051549cff08036032b4c009601d938007808039a7022778805808006d901bb2880da0800061056e64803089a6f4001e030928000462a000004206ba3c005a08000b5021df8803c08018d7000db080b40800d6900130881f408005cf00710080c40801849199578828e085201900032482c0460954001c1111ec001208003a92da680801a0800eef010aec803a3d036800b40800d3d12c5d0801e08004c1057234803008002b31dbcbc800e157838001856dbf80052081ee090001a4801e08047a50008e8801876a6e800140826d530005308018094420002a080107b006874800a55cf0800fe1c2544012c080fe4d000ac48346080214107399880a292badc005608002ab01c6d8803c08039dd05965080b808007bb00450081bc,
  0x80069d1be4308018083f6fd000480800e080476f009f8c8088089e5c01c806bf64010e01a3b800060788ac0104080068300f2bc81720801f7b0057308306080008b3debac808a08178910004508038080240b000fe0802a08008cb1b9af4804808002f900ff7c8006471bb0001e0fa9cc0018498c04001208001510800167010221001e08001cda9fa74805808008c3033564813a0361c0002e9af6bc0018bb0644004808008e9004f14801408329e100010c821a080543b0028f882002c03680168c0be4800cc082f9a5000160805abbabdc000c67c8d4000a0801253014280803c4e81a80020904ec80094080002f080033d1b7921000e080015d023ffc80040800257087edc806e0810a7100196080040774d800064cee7c00ae080016723c610800c03d12801020800b1b00423c82420800133080017f098f3103e8080027713e0c0800c0801fd301eb88806608157190004148056087c82500005080d2,
  0x80060d87c41880521edf740008080007f080022d1d0d9500229175b0006e21d114000608144250001b880280800449112998800206c8bc0012030a7000221c1f1c001e08000c5080013d2a405100720822ce70007a480420803c350006788038827d28002208001eb08005e700edcd001e0805ffb0002b8800e0c5614004c0800ad900ed54804e0800e7d007f68802002ade80090080136935dd5881aa08023a7002144866c0814fe7000e4480160a8390006e6574e4001e08037df0020f8801802a368001e1cb8b4000659d3a000840800b5d17bac8803a0800bf50040ec804e0809f2f000a68806008b238700001880300801499038718800c2c81d000060f828c00500803d970037b48016080236b0068b8803c08002b31dc700803069582000360800d0f07824c8036080ea350005b880c0080028d0c0198801ebbef54002608006fd0221c080400800407046ec0800c01a4d8003808073930022888004,
  0x80f82700152480a24b7260004a03eee402ac093946500001c81360801795004158800208003770e95fc80160b02680080055ca80022039624003c964ddc02062426f001c808012fd036d00816c0800abd004ea8805c0800c5f1f44d0801208006d902db1480c60e68c0001613da9c005a0803325002520808a0800cfb065d9c80367bdb6000140801c1900563880880839a87000258808a3b891400380808ee70007c481b42a0fe4005008003ad0156448022080051b02e9f8802c08000bf01a000809607d27c0046080dc9f0001c8804a78841400ba098a40002a48c0c402bc7781ac03c808315410000a48048352e740022084f9690002108018083c847000360800204bf8c005e0800e270012608036080128f00ee44801e15c58800360808837000e7c8014080081512274c8030080328d0018c4802a5dc0100048080137b09ba208094268d280008,
  0x8000ef1311e88046133e6c00180802be706decc80080801c55000c1c812036b13400b4080b48b002c6c804801b4f401020801f1b001eb08034721a28006c4a47b000320801f99000a6c806a08010392c8668803c0800241080028700c54101f4131948009a432624002a0800683014190808408001750800293085c6900062a8a6c00326a5a880070080008b080094d01df89412c080e0e3004ce0804808049190028b0806c0801f39017e08804e08001cf0169d48048080137b047d9c803c0801867001dc4800208311cf0000d0801c26fc2801980b22180054044400005008022db00ef20804e09087930000148022083c76100048080c824a7f0000408d259500001880b607491400840801ca50949cc80702fd414006808007b568ca8c809608065e300b5d8812604558c0228081be2900052c8024080315d03774480120804b5900179080700800017dd31f0803c0350e8006cc7c3e000180802f09036f308006,
  0x817639000158810e723af400248651fc001002415c00380c2b3c003c2d5474001e08002d7a39fd080040800ed1308d1880500c52a8004656508c002c79ca5403a8080e84f00432481e4239334000e048410004e0310c4000406927c00e046b2b401c603dd40001e0404f401fe090eb80008080006708002930aef89000c0934d650000208016107cc4003008091f10080c4803c08018c104911c800208021dd00c068801e080139f0030bc806a080051728e768803c068b5000200a33a73000010804c0814879000588803e4b83cc00f44def140152080849100061081a20801915000dd480141f0324034208006f7062c80804c0800b6501060880266e3554001008001991c40dc8038075e2c0028063114003c0804eb30015cc807808074b90021fc808008002e3032d44800453cc3400746f857c002808002e77997f4806e,
  0x21f990006c08086a7002d78801810ec48000e21ec5c000c03a264000401f854004208016e50012488020080025f0273288034080052f3b2bc0807e07bffc003e06fb480190775b1806b60aeefc00041bfa2c001408002577ac98c80584f7304000618ee50005408002e308003cb01bb8900200307b8002408000710e83a0813008000c506e4c0807408074390004d8807899c89800540800c910193408010080d709008520800e08001df0234f4804c08008db13f3bc800e080092b005ab0802e19f17c000c025434006e08002dd08004430051810030080b9b70031608028032af0002008001150473f080dc0809e81000858801224534c063870e1cc000c0610cc009608f600004003c18000480800dcd0298b0806e080463d0005b4801825546c003a08004c10d66b080c00cd89000a808009050166e0803c082089d0003d880c0064f380008,
  0x1b00c002a5cd4b0002008042e3000ef08016cc332400380802735006dc4803a08008a5001b00800208007bb009ac4807c0802669028b848030080346901d694802437b78c06b403f1d400c80800b5100296c8030174fc4000c08000e901196c806008017f500295480040ae03c0024472aac004a0800611a506f8805808038d5003018801e080143321234c816404c59400a208031450144b08012065f4400160af50000140800ce31be3d8800a08fcdc004a093a900030022e5000340804fb70004c8802c0804ed1022cf0800406f3a80030068448000208046d3001b14800c08014e7021f04802408d5439000014808a08019fd01c630805208004a302466c81ee08059ff001850852608004d53b7ef4815e09b138004c08badc70000308066080dae900387c800e081fc33000088806c1c2170008e044f7c009008006fb48a89c803e087970f00002880300a3a4630000088004,
  0x8006074d34f0800e468ddc004c3c186c002a08000b5048828805c1a06b0000c0d56f8007c080040f0426c0802c020df80006080835d00b1d4803408000c10c321c80480ad94c000c0802777058884801e08003fd0e68b0801a01e62c003c03d6940096080025101542880ca0802d61000f5480140a7654029e50814001f40800b3f2165188138080027701cb0882fe07d76c0036080617900ab00804208002a1046a64808c0caa6c002808450df00012c803208000e905d4308022029f1c000608004d59443a0802c0800eb70939588012617c74003008001c919a794806408007cf03bb148054386ff4004e080047f3fc4688012125e4400325674300016ce427c000c0d509c001a67a9a8000c0813139000e2080e8080019100e2b080060800dd51639ec80a208369290000c0810a0808ad1000f04802240000035b117880d408456430001c080d608007450083ac8078,
  0x633dc0010142284002a2d9768000208009a909448c802a080263f00f290801c0b0d78006e835da40010080359b02555480560816d7b000a90803643a48c00540ca43c008a08009f5454b8880120803d21004f7c8046757d8800d208047390104ac80ae090af80170080b39b001298800c08002f5039aa080100333000056114c1c00180abbec04141b4a3c031c03f1bc00240801085014b8c80f0100e6c002c4d7c64002e0804a8f0070688054087fc550000c0800c080052f2029988032080c2bd00100480120940ca7000020802a080032b0fb6e4801c0801c550822fc806608195e9000618804a08a2e05000044802e0801d890444a880d40800fd92cdc50801608f1d87000024801eaab3980008120238003008000c508000c7073ca90052259e5400a20ce910009208173870000dc8460080006708002e7038f0504d6080016108005e701d121000a08000c5037df480060bb8c00018,
  0xe49e8003621f724001c0848a3d00003c808c08002b302c95c803a1e9a0800b06f2c98006a07047c069e01b6280042080082329c8f4801c0801d410008f4805a09f168005404581000481376a0006e27d264001c08016f700240c807808194e3000204804e08020a11402808048080051b009b708026080a69100161c800408015410124a480440804cf30002fc800a0ae900002602ed9c0022080007115d050803201e95c0082080268f00e50880620833e5d0001dc803c0801777003364804c35cf940090b3949c0044080b0ed008174801e025df000c008029690885b080ee08075eb000294802a0b21a0062a087b54700003c800e0515500078080970d004b408018080207d00269080700819fd30000f080860807d8d0001e4800a0800463014430808a0aa696100000c800c0803821039d2c80681370fc00ea031b40000c0806e75000638809a08002f509a2fc802c,
  0x801cb5070318805808008a50094f8801a7d115400460cb2f8005c0800eb151770082520b5594001c24f80401dc080337300a19c806608188a70000a08052a5177c00487bf8dc00c273b44800460800a3102db648066080021d20e950808408004070b59088012080170f0104dc8050144344000a270e70006806f320006407bfd8009008021af0feb3881ce08003b9037c44805c1741cc000c080034708003b300772d004267e32800be080139f1cd1e4810e0800107018150805a080055d0119f4800e0810c330051a0801c080b249000198802a0800e5d00aa34800e0800287015868803c08025d9017d80819208024bb0019dc82940e19c40166090a080104080007f4cf66080665bf57c000c01b0ec00a60800185019ad0802005ff5001744f1a880028205908006c0969600036c414fc0014ceafac002e534990003c0804ce70076988008,
  0x80135d08582c8048046084004608902800240a43a00056ce314402580a2d6c0162080bdef000680807c0c2fb800081d11b8016c080127901f2608092080da0b007b3482f2962fb8002608000d38408e4800638cbc0001608004ff3fcec4804808046d502daa480800800151020a44801807082c00ba0ee2a0000a18c414004e02ded0002c0752c800761da024000c01ee040042080018d0244b0804208019ab008cf4804208002c5008e08803c3f5d90004a0800b57006cf4804e1dc7e000340801f01028e18803015b8380066308ed400929f4d18013802702802500781f80162080006d557f0480200800e0902383480fa033720037a09cc5e900001480121ace4800182c40c80094080088301aa90801204983c000c08004c716344c8012076770003c08023b10053b8801808002f50095588020,
  0x27df400720805dad00cc50806c0fb51800040be65000360883e0d0000cc81ce1174980014088819500014080480326f0002e56bb6c00320800977001970801e08086d700037480ac08b1f4f0000b482c408466c000c03da7c00120800a670453d8806e058a2c000603c8b00018080465d022d00807e086cc6100019c8024027d1c0028080045d024dec83560811e5d000340803a08000bf080022d0d128d0006080135704284080140810a7b000128817808c92801b80800841001c8880360801ba704cd0c802a0591280022080091d002cac80260ada579000008802403e6e0007808007b51c4e7080a6061fa40062080153d0024a0802e11748c001a1e211000068aab74006c080a9fd00016480360804223001ac080fa0807705008484801e96a59000600ceb50001e08b43fd00002480486bd12c00260800ab53e0ae880340801df900357080361806cc00b0,
  0x802ce3002148801808531df000048804401efd00030065450020208013f300234c8092058a480040082d6c10001c880b0108358000c233ab0003037a0f0011808000d30b0b8080489b63d00050060110002a0c703030000048004133d4c003e0800c4105e94880840805507028f90804c080b3ed004a58809c8e31a0010e08004070c243c83560803d9100ab38800a9c1ee4000e0876729000128802e4c257c000e0800b6f024a30808808060230148e0806808004a9617cf08024241f480064739a40000e080044f005a048028038544010e08006fd0f880881520889b4024408008c300210c80620cd04800060847f83000044802419fab4001c21045c00500806f83000274804210c3e800420a1376900001481f6080ebd5000798809c080015b663090803e080ddf500503c801e62e6e80016100000d8764d4803c02cea4001a0772600096,
  0x81d4d10017d0800c080036d00f6a8800808024af03335880167cd58c009c089002500003c827e01d378046003ca98000e0cdc84005808003e5013ac4808c080055d028b04802201ec00001e0e427c00a811ce4400e4080472f002f1c81bcc7e3b4005636a1c800120823623000f74802203cba000320800bf503797c800c080008b08fbe48058aba74c0026212e88000c0800b89075c50804684fd44000c0bf6ac007431a3e4005e08004812a0d38806802ff68005204e5ac017486622c00e62806a002800804bdf0029a080320877aaf0000ec80d8080154312290c818ab1e868022e080044f00371480aa080783d0174f8801c9f3f90002094ecb000164c0c14001a080064101bf10802a04f5c400541022d40018080a597000724809a0ed69000380932e0000a0836fef0000e4809c31f1ac0006,
  0x8034af00101481b00806e45000fb4800e0800c77008060802408091f10001b8805808000c714c628813a4fb0ec00dc1cf1dc00b403767400740221740006080015100bc608060524ae0007c01cf0800440800a9f22f820801c081d08006208000e908245c800a0804091007fb0800e05be34003408010c12c5c5c804a086f98009008020ab0629d8803a02ea04002c08048ef00a95484600807e2f0015b480140806be1009224808808171610016448008085ccc005e1fa328007e08058df0002ac802c4d3d7400585446ec0426080007108000b3cd900900200800e6b0750288042080035b01aa04801c01ab8c002c08020e3002b4c802a298c70001c0819bbf0011e8802a1da8c40042067d40008c1b041800b80817c8000e2203ac004805a94c000a080020b2ada2880120a5aa4002ad70a0000020800bcb06ef74801c080531500fdd4802a,
  0x800907242070800e0726ec004c18eebc00c608005e7791a9082a0080006d10d790812206e21c00e4025d2c016e374ae8006a08187b700038481a608007cd0811588012080f0710003ac800a0811a1300465080360800cb3002c0480380801181001414801e08028970010b8801608004191bf8348026080004708001f305e881001c0800191009fa8802432f70000780912f000c206cb6c0204196a9c00300b39a40042080501d01d3e0800a0816685000174827008024d707a0f4810a0808b13001738828208002b3007ef481fe080016100ea88800408065570028b080b42634a8001208c8ec000c4b0ffc00360800bcf57b280806004c44000080805a670084b0804606fd5c003008000e94c60bc800e19ad880010080164f03a188805c690c500016062e8c00c6022968000c08067ab003f00808c08028030018b8809027a3b8000c08028c108773082f80d14c001f2,
  0x48e40008a032f9402840b2ae400ee8d5748001408161a1000320806c0800463165fb880f4092760003e077b3400068ed07800f00809caf000398806c05b2a00010080038f00750080c28d4804007c04f26c00b008061390015bc800c08000ad05cfbc80fa0800c7700fe88819a084151f0001f48022080043f0089a080380800059080017b20341100120808c39010d8c80163089a0002687d61c001630b1780014121c40002208112eb0053948006080110b007530804ec4a94c0032080028d08004070076f1005e0e933400b452ad0c03624ceb4803660800d010018d480360e4d10002ad350ac0030084767d000094802808011fb001bcc80ba08001c110258881400e363800f608071510034dc804e0800dd303fb30801208002950087dc80220e2f9800240815b690001e080120802e7f009fcc801e08036110048c0805408208970000d8800808001a300b1f880dc,
  0x86b267000030800204162c0534041944000c02045c00600802da1094ffc801e08000fb0108b0800a4e8b44004a138da80088a7e1580072a183d400d8080006b02ee3c802a050fd0004408091130001b880706aa4d80048168eb8000e029534001e25b800000a081e6fd000b9480f00803f0b0027548014086eac500003480160816c4900016880a202220c001208009770095108098082ad1f0000e0800c127cd80030080881f00e638810c08000950708f0817008020ff0066b0818c11d518000608099fb0002e480901f6f4c002e080313904899080bc080143b05a9588040080011b080015d0f6f490458db79a8004604091400300801e1700e61c805a1cf428001e08000b507950c804e08001b108007d30096f1000e080034701ec4c801804db3c002408aaecd00002c8046059cd0007806f060000e01ec7400102a0ec400ce0cc4480064,
  0x80178d1d4c18801201f944006c080194911b6748020080009d08001019504bd0030080026b2f0e54808e479ca0005a081089d00015c806c08528e900003c806e0800c25082a78800a08181c0048080118302661c806082893c000c0800eb7003a5c8068082d59500030482160801a1700158080e80368d000200813fed0015b0800a08e77b7000054800c0800f5325a0dc80600800dc72d3ad4800e0233a8004008009492200f880d402594000ae0810e8f001654809a080d28b0001b080020800ab508834c801e059dd0000a10b33c00f0080b53f0032dc81c2089509900007882fc0806073003b00801c080486b000648805a0808eaf0071648132080215900db30806002a27000d80803991000b40800e0f93f40102080004f29b2e08006080685700028c803603b0c8001c08001b703ec10802c5aee880012080281f0014cc80460803b1b009be8819a09d54c005a08000bf03d480804e0556cc001c080021d06c894801e,
  0x804483002bd48008083c7370002248064083b2330003b4801e08000bfdac700800c066dc800840800509177ae080c608055c900146480ae49c72803322b2754019c42afbc005a1e73f8007e2a37bc00b4080166f226f14803c02628c00020806d0f00294880120a517c00728495c000d008004a914d1e0802610000650997b480cc0b77f4001e08466cd000100803c03a6a8004c080001d08000e31347f100bc08071c900068880ca08223d900030c8030104afc010e080321700799880e60800c83001e1c802208004b10044588668080011b00d14880160801acf012ce4801a0800a8b67a0488028080006115d5d88084524f10001208012af169be48020080b1a9004c6c801c2dce7c007201c950001a080d4b1002a94803008383d5000044802e0811f4b002fa0806e1d4dac009c21be3400165d71a00012421404002a08007cf0bcce8802416e42000020312f40022,
  0x8004e18675a0803e0805215015a5480120808231015dc0802a08002ef0161fc801e4c4a50003008008710247108028196980004802ad5000140965c8001608041bd00e9c4801e08003d708006230094e100081163900018080011b1a2360802e057774000c0258fc004e87be5000440257a8007008020b90278588050080015b0407688004080152b009c0080304d29e000260801b8303ee04805a0800061066ee080640800049044b38829602db8c06b4092074007877f8ac002e10e678003808017c9002af8801c0801afb01a8508024038778001a048814006c0808c6f00296c8004080217d00cdec801224b2b0003c08071d1001ba8802008072e3003838804609ad040012080002508000292ff6e900363691bc001808002411bddf4802008dac710000148040080410900180c80380a984400180801efd001724805e2725b000a401d078010208000e5021e6c8028,
  0x82f743000350800630cba40064080122901683c802aa134d8001a081dad70003ec80e808003df006e6480080d88b4005208000c1080013d063511005a080001723706c80c6080059500e4f0871c0820c1b0004e88004080056506957080262ab9e4007c04677c002408007510d5da4802c080205f00339480ee059310005c08001cdc3b098801c0800dc9354cc0800c0894d35000018801a0802597000c1c801c0802c390440f4800202d4d8003a034704000208030fd000dc0802808003130575d08020845c30004c080e54b000678800e08006c50049b48070088461d00006c800808035c30030ec80420a81180046080041b00771c802a03c7f80054046e000026665434011a0bd5800208359cd002f6080d259003f7483c001ae34001c6ef8d4005a0800e17001158800c035d000012061d6400142bf1ec001c02a7a400060805d6d004b30807e04527c008a,
  0x2885ec013c080065b01035c8044c4bd04006608f9d43000040803034c960002e1e3d140096bfd6d8002018d648005407d2f000460806c83002d24805402508c009c080195b210b1c803655ee58001e01ddfc005a08077f30049f880d435818000400800419237600801a08024a10056a480160e81a0003008008c300ce40805a027b64002a24df080020052048001c08009e30843c0807e08c472d000054811404ba2c00920800773007c88800a080008b08000bf0a5bf5000e02a3980022080286100126c801808163d90005948006090a399000018805a080812f001e5480ba08116a5001e608314080164f0417688384151090004e0500b4003a08355ff000060803e080024b04e3048058653e8c000c080159100882c800e08000e5b0ab0081260807f39000e8c800a151020004208003770ab4748006080319900087080aa0800a573c1fcc80340804229000b948002,
  0x809b6f00038080ac080ed8b000ac88080080155f008608811e080035935f3dc80e6084062b0002e0801c1b6f180134080062fda5e808108080024b00a070802e54c0cc007a08013570126a08028191b50004408001bb080045d013949008405f5c000ca080179f0034a480420800971002c888054256c800044089a38002a70d84c004e08156770000f88010022e78002c59981000100806b95000d50800c0800dbd04aad881380800c730d2678820624951400ee08000611ec00083f653ef5c0048089a86d0000fc801a08011e70016d08036091a211000034804e2d7298003408000e9024420801408007cd00324880a00800c5b7210f8800e080d8d7001ec48006080acd90008b080180803637039ce0806066e120005a0287a400f6080016f0a5dc08072a4b42c001c02f6f400120800503017e8080a2ad0a6c0060081ee570000848092052d4800ea8d5a34012c7413f402d0,
  0x807e730001f4819205d328004808a988039c0800d1f01b3e0812c37346800040c294000960800b03018dd481701b772c001e22e59800340803059009750802a030e34000e4a55a0002e08015050f82bc803208014bd0011e080040800293080037700dd29000c0808b070003c0802a2168dc001e080009744bf50800288ed24005e094590001e0801d53001014800c08001b701f554802a1c6ed8003e3d7c2400280890faf00006c802408001370a55dc8090081de51000ad4800608008dd842da88018080283f0021d8803604a4cc008408002abdc3aac817a1a145001be2313d400360221a800360829f33000284802e080017f02e5c0802416a2c8003c0806109009780802408007090327a880781000035338448805a08029e901e6cc802c14e24c002e08033f10023a0829c029188000c0854523000050808e08004070294cc805a06d8c000b6080051101a1dc80ea,
  0x40c68025a08001c188256c802e58c788002408003fd017c408012101b8c008048261400341551cc004e1060f8003c080009d0d7fa0802c0c5d080040887aa800364eeb1400060800a4906fc308006287e5c0008bf4b8c00660807fb5005ba88064080153704cda08072080564b02ffc4801e28e300005a2d8c34003c3849e4000c100002b659c1c80489dfe24001ab3267800060b9e4350000048012b0c3080084086e219000040854a7a8f74001a025e08001e02860c00100563c40044c91d2c019e29d4d8009408000bf731310800c27118800a805386800140803707000820804e08c7f37000034801631099800261060fc00dc05ebfc000608002950147d88054082e12f00072080780800dd3005850803230fa54017408321190002bc8058069a5c000c6466bc00c8,
  0x260a8004e080019908006df00968d000c08001a302747c8016080147500ee08801a83f4dc002201c170004e3fb1fc005008020ed0010dc806a087ae0000e08003b9118a2c805a08078dd0003b0800608004a304f2c4804808c83400580804d2f01adcc803809aef400540808c170007f48016080d9250003c08044081159d000128804c0803e290016208270255b40002c08103e5001288846008004eb2cb7b8828208027d10013a4805ad03a100036b1f294000608001b10855d88024080121d0f9c908018080037708003a901020100123dc35c00980876f8700009480100787bc00020aaf48000c09307000421ef2e4003008003371e35e4807016ea2c00080815e59000164802a4f7c48001608001a502fa9c8014080049d00b7ec801e080263f00b4f8802a159c6400c408000e911513481b22b613800120cb759b000004840e0b1c3800d2080085f15881c80540806d5d006584806a,
  0x636e400200ac60c00302679bc022c48f6e4006208051cb0010788010081de4b0000a880060f048c0012080e46d002c28800249b80c003c1f5844006c01b7b400d2103cf0019808001cd038e008462080cf650004cc80167f6350001e080321d05679c804ea5ffa800320801f7b106a1480b2080004f080014b053251008637ea540096033db800540800a3d00689080040b2698003008001190ff3488054024d80006208056d5007844800a10ced80024080042d1a6ca0800607dd24007e080006d03fa98804e0598ec001e08000958a28808048034710006208019311c1b84804833ec440058080166d0050ac800641a420001272f42c0012080ce7d0007088002080959f000484808e01c2d800380801d71014d9880ee16ee7c0180080134f03e31c858e0b6310001e0841e730002dc801a1365a00004080059f0dfb788008,
  0x6fce74005a14fae0005409f1917000008806a080109d43a22c802c0c30bc009a08006b90799f881320800e59013df481380440ac00c26fa64000e4037b2800760c92ac0138081e8dd00117c800808260050003ac804e02c6b000600801c8b095950801808017a5002380803c0a8e98002a08008f501994c8046080069d16375880b408000d306414081700d33a0006469f7c801ee83b1b4011e08003d7009000802005794000d608012af01ce9c802401a2d4002a0800bc31814b8845c026640001408001011ce928801628305c00129280c8005025ac08000608001cd008954805e080009d0433208024081093d0020b8803003e4780032217de4002a08002e713c780802408004a900e1c8802a083bf170004ac800c081b13300019c804e080560f0010d0807006321001c80800e27065f40800e080077300b56c8036082d70100023880720870aa700002c8010,
  0x8001cf345fa0801e0844dc003c0800377009d248006080015113a8a083b809e430015c080034713f15880740800f6b0106108010080059300ab90800e37113400040812dd5000144803e082dd33000050802a0802c9f000a7c80060805cbf002b1080180801a110b29c0805a080b8c7004b7c807e080069d00373081860dc64c00fc08003a904d2c480f408110c30026dc803c041e440042080443f038388800208382db000044807e0802ec100ff68807e51144401a80886d190000848018db249c003004a754004e1fa3d0001a08000610800281155ffd000401acdc00560816705000218804e0807f310007b48094153114003201a7200048b8243002142a853803aa080018d64f79c804c01be1c002401b6b40044b26414007012621c006e08001df08002dd008091004c0800313080038f0053e900080668a8003408001370659a0804e4942a40002081dc5d000640801c0803ab7003b58801a,
  0x733e3c0026225c280012080130d0039448030524bcc012c333b5c0040080026962114480aa0ada511000008807e953dc400ca7dc418019401afc0000a4367f40008080a80500badc80120249c800340a49d0007808008e100f4208378080012508001a316d5510116084c6ab00004481f8c3f844006408345a100009c800814152c000c16e3ac003a25a85000300803761067170813a2e45ac00067ba5500028080071f002100802c08039a106389880700635e800500800293080051500e2d90042175d540094080079d02424c83a803e6c4015c08003012aa11c801208001df7e1350803218ceb4004e18f1700052320f6400020808ac700c268802808016eb1cf488810203143400f008007eb13545c810e059448016207aab400080803cc705fdc4801e0fe9a800240800a391f0000803c08003b3008c388004080957500a0808050,
  0x803ec5006f948006487400009c08000e508001d30651f900b4080020b0800265014d21006c0800e4b07ac98800c61a350002a03ccdc00a81768e40040086916100015c803002d3540032080002b08004cf08d2d9001c9fb910011c2142b8006c080a7450031408132080566b0006c480700804d8302ebe480e60e74f0038408001df0139e882260804c6101728c8030080ed07001d0480140800377024f8c800a0f6b40000e06c3c40016741c48008ad9a37c004208004252e4160806e08044bd0244948010082b97f00005480800800af1829d54806a21ed300002080f8cb00367480544a377c013cd8c8f4021e2349d00034080009d0c4b78800e67fec4003c11977c000a214aa0002c01ba8804660803c71018fe4806e0817eaf0003e080162e755c003c062c6400020807dad0001e880280a3a8800480800cb3097f9880140820c1100071080422f7cf4007c,
  0x14756000780856065000070802a0800ce3179564800608002f500d070802208000e308003b303399d005a080518f0032e88036095fe51000024803806a294010c081ed6700060c80ce08026cb09d598816054da580018080136d0032b88038080055d72d418803c083682d0000508360080044961c0d082f2afaf34004a080224b01db5880060810b9b00386c800a10ec78003609b43c002608160970006e0803a08250a500014480b40e7d440024082c99f00006c80421000013345be88096206c64000807ebcc001809221c00ca0807133004848800893b55800dc0803acd0009f080800800821009830803009a130000c3fa9a800c62307dc006a080496d038688804e47b58400f6080025904c890861208007510068ac80062006a0013809f15000320800ceb073e4c80a008eecc0002317e88000c045d10001808048ef022fc0800a4c4db400182145540038,
  0x80055d021344803c063bfc0082080006108000c7032e69008c080063d06c95080c6080052f0043e4808a0802ea5000770806008000a302953080ee0a803c015e0810ec10002188132080298302aa2480ca081689d0016808320080035f0265c0801c01db980150096a3f3000018802412c5a0000e08080a50119448028db264c00060800b8900b298808a0800a6188e36c802a080084100ec40803008178ed000de0804a0804159007fc480060877a7f0000408040082e64f0000c08002577f94004c98216400e008aea850000748096103738001c01e300006c08031f702b7288012080a529000444803e9bc8280078040df8005254cd8c02ea2e76e004240e473800361ad8f400a8080f8350005dc8002024d48005217859c00788f62ec001e080210d0a44a8801a0278e4004008287590003e4801212eaf000080805c090092e0804608024d706edfc803c080038f0a7724803e,
  0x815ac3000148802208000ad04bb34803008008dd0c6cb480780425f4002c061d0c003c080e4170002d48028088a78b0000e4801ab959100048080244103a88080340855cf7000108801e08065530021cc800e033bc0002808a385f000030801408008410c539880240807bc700020080640800481159e28810e08087c50003cc8344080016795d314802a0800cb50db140800c08112ed003f0880641a2da0001402268800be28c5fc001a0409e800040801139185b80802c08ad78002a1f0fcc00160801ef70099a881501371480092047e1c0126080020910a7b8816008001df025e18804eda3304001ab62298009aadf6040078091c7970000248302080096b768be0805e2cc3f400fc3c45cc00440c14cc00823dd820003008000a302634080080280300072046484005217fe38001812ab7800a42db110008808002cf031020800e,
  0x18d5a800cc01e63000e608006792d9c6480e208002330376e0823a54ba3c01681faf04002c094e4c009c080065b174a6c80524ad9d80122080f7cf0004048034082315f000144801208000d308001b10156d9005002e8580034084a2bb0000308074080042d30324880ea08005fb002e9c802e0804109001c98807a0806fb5000a7c81420803c0d00120081442040a80002080468b0091b48030081ad890004348006080094303d8f8801e0808f23006bb4803005a5ec000c68d77c005a080041900ab208090bc3a8001ba0cf6fc00e608e940005a117c040076080060700306080780801855005e50800e6e4f0401002744ac010a0800be90cfc8081e0389cc00076c4faac003802821400640801ab900993c805008c6bc0034080066500a9ec80840814c650001d480e40801feb00074482dc0801ff301da3c800c08011c301b84c802c49cda400b40803ea1004064801e,
  0x3986c0001c04477800aa08013c30505b48096099a4800b808045c7001098831e0803fcd0011ac812008000830272f48008111bb40036032660000c6756b80024080d397000140802865f8b000365756c4003608000b30282488068751588004608036590098ac8056080c19700743080dc080f3fb00451880323d3a2c0046605ef80014082e6910007c080d20acbdc0054203d04030001d164046e0cc298002208a1101000024801a21e2a0000ab0ce8c000613a1000050025ee0003608005d5007c94801c332a6c00300819c1b00021c800e04a5c00024081333d000118803a7ba9140038080524007c08001910161648002080080f0457b880520800aa90021cc803c080264b00273c801eb7e64000305b2de00008097721b000010802a08003ad080075700754500346c3a14001e0805c05004a58802608035090010f48082,
  0x2e94cc002e1c64a0003608005090638dc80d205be30000608078bf0154bc80c00ff384002a081da17000bd0809e2bca14013e03ec4800dc1830c000024a76940036080067f23eb7080820800329080073700579d000e0803871008650801e0800f5906fd548106068ad8000e03494c00363392200070080059516da0080ea081b1b70001d483a80d2ce4007808215350006cc804408147070020d480342df74400e66925d000e8055020003e08007ed01e7c4803c493264000402028c001405681c000694cfd0007c0fcdf8014a0800d0f0021b4803208772790000408042072eec002801a75400740800329004cf48058036e94002a233e80002010024000e40807591000c0880ea21adfc003c0800fb3004a0c8010080205106b4cc813808006fd1624bc817a08012791a83f8826c0807e47017c5080340897f570001088014,
  0xc838b0000ebe72f4006408094450107948036081e34f001aa0802a04f92c004408008e9005bc480961bd628031208037a302a8248004080ac09008a9c8042ca09f8002a0808c39000294819e0556c800da0800c4100197c801008000df0800265055c75007208001c1687420800808043b5002cb08004082101900019880180275b801ee1eb104001e08570d70000808208048e100024080058175bf8880980802fc300b608803c0806b27001b80807008090e9001320801e080788b00603c801a3cc6100016082fd5b00012c806801a7f403c00800b2d001d0c80f4080067f0f30248002478e98003008024d9016dd8801602ff1c001e0dd400000824ed100042081da5f0005a4802e08006230c7bf080660254ac00563e04e8000c0755800036086ee99000074801c1341e4013808008237aebb4804208001510c95b88300021ac800f27f9dec00704268c40014,
  0x8006bb4d99a080320800ad901a7d4800c33792400284f4334008c027764012c029dac001e0276e800640359a0000c0397980018081a68000e217eac008e080059f00282085ba372ea4005808001c90a28348018080189b001adc805608502970000e0802a069a64002a02628800c0475d68004c0815a510001e080262852cc004c3fa79400082e0364003a080004f15853880b40801ac900267080480808f53002a008060ba4bc00014c376a800101dc2f80062080035b005a44812a24bee0044608008a50021bc801008004090160bc800c035b14001e0800017080018554e9a10056089bf4002808e77c00b63da1580216076fb400b80f5b8c000c4f239c01220800607041c8080b40806c19000a28803c03b560000a0800be10014dc802a87ded80026080040f010acc803c08011a11e96648022,
  0x85275f000234800c0805bc900bcdc80180808d400ba079e900006080014b08001df10ce6d004808017c902094c80420800d03869e50805402bd88001205cea4000c536e44003204a5a80294080026502096083640805f77001e7880141431b000160714cc001408008db7e860c801005d59400a20805c390009d8801e2b014c000c0edd44001a08120d3000530801e08003d102d3bc800468f6940056057b0000ac080387d0007088066080259d03840c800c34bd14004a0800ddb0636b08070388fb0000808018a70f2cc0806a080004708003a10401950060312b94000c080138b06a7f4801a265ea00048082c5bd000230805237535400d802b5b400021ee76800540800e1d3742d0837679edd402422bada0000c05589800a008006df01e348804401f7800010080503f00042080548a3b2800920f064c003a0827a00120,
  0x800107080028101f0e50150542204016008136070005dc80c81c690c00160804771009f788026143674005a0808d71000d48800a8c4f9c0080118d74000a023340003c08077b30036788006080263500161480540806e9f00cf84800608007db03a968801a081add70018c480120800061cff8b0801e0813a2d0030dc815a01a1c003a215fc3c032a045228000e0646ac0040085108500015c8020081e3c005a7ae618006a54897c00de0814ecf000198803c0800f5b022950806c08000970219a8804e080658d000414800e344b00002408013810018b880b4100004f2739b0800603efec0042030ac0000c131678002e0ba204007a0943b80028044d18012e080ecf5000cd481f20801c2d0301d8815608010fd354254809c04f1a400844c357402d02405cc00360800eb75bc3d0803a08008e1010bcc8006083bf0f00051080662a2cf4000c,
  0x1a07fc005a08001375d81a8801202c03400cc080049339c05480060800dbd0037808068049370000c18f778000408013ed056610803e23a85c003008074e1006eec8004475d34004e081097f004470800e08052190052c4803008082430081dc806a0800c6105ea40864201c6ec000e08045490378e080b206339c0048af269c00380801915004f4c8072080017b08004430222e900040802395002af080c00804a8f040dd080540815cb90010c881940837dbd00038080280801ead14199080868bc51c00160800175851148806c080013714c5e0800808000b38a70f080964ff4fc001c080b3450071dc8068080d45900154c803c9f033400460800e351895b880080807b55000848801e08004d503daa4805aa16788005a034d1400400d791c009c21a6ec009808009891955fc80640836a0900063c801e09d99800741d3f900150775a3001c60807e2b014b4480320800b1b4c45c0819e,
  0x2b4798000c0832dcd0004d080184bcb000016080f0cb0058d4802603992800ac08005db02da50804e0a64ffb00000c8036037f080024064620008c0826f65000f6881500806f3d01053881aa208d0c003c050d5c002892adec00124b3dc8001a3a750403480a49a4036a059f70000c08031d504ff3880180800ed500256880800864f250000e8801c03f570000cb47f38001208018f5230514804408167410002a48070080b56700407480020c8c98003a080044f03096c806e0ffe3800760a545df00000c8018061f2c008a0802581033b58805c080089b986ad0800c39f7b800a00ea5e800080800097080035b018d19000a2f2494006e2b353802443f4ef0012205fb64001677d660006e08130cf00109480120800161083c60800c1a56180030080442300083884680e814800540800af301799080a002025000ba,
  0x809b450019e4811e101cd000f61a301c00080801feb00794c80480f2fcc003a0a29f0005c08139970000e880ba14b39c0036080006502d9f880a8080c27700042880b402fc2000526b16cc007405b6e4000a080033b00ac8080840801bd905c448804208008f900cccc83ce0800b9b04b9f8802815bbf8000608014a100903c802c08137e1003a64801208001d3080044901a681018401e55802122470dc0016080006732d13880180826ad30000a8806e080908b0065448072503b18002acf790c000c0801f970e13ec80603c4d240064098f64000c0808b210048e480720809a9d00058880061211dc00621afb28002a080031301ee24801c29c094004208003d70534d8805440f2c0003e2f32e405800800c6d0019ec801e6703f80036048a8c000c5618340014080103f0176448006034b700016080085f039834800c08027e30099248062,
  0x8004c1146470807c080009701c6c8801402e0700028080008b08001b70521410006082fdc1000084804a0800125236ba080520842ce900003c800e044d20004008002dd29baa0803c593da8002c08019930056b0801007e690001e46b90c00b408009ad022a348090080f7430002648096080127900e700802a08001c115342c808c0923aaf00001c800407e354001ea185900066080031d00ea24802008023dd083bc480100802fd103330c80424fb4e0004a205ce400360800133217e20803405b1e800f8d68b780166080ff8f0004ec82e80800eef0599c4801208001af0a78388032080163313241c802a0804bbf021550805e03c02400140c0f51100000480700803121009b64824211aec800d60800337004d7c821e4d7b2000180800823002830804601d3c40002080004f152b60805284a71c002023fd74001267133800060801079050354801e85c57000220825da70000cc8050,
  0x80ac5b00864c8084080541900036c805a080556f0003d8807a085bd8700002c80f408001a31afb8c801a082239f000e6880420b3ccc00ca080234500099080d8080dc930069c082b824f87000fe08035d500428c834c080da150007d4806e04ed600046080002f0ec72480440800277006464800c2ecbbc0048076e7400041000097061aac807e049ce0009008017c9022680802a080025f08002c5007d650014080069d0c484c800c08003d7005d4c806009071c00a0080ea71000174809608085a9008dc080421561bc00620800265199868803008005994247f880160802185002e8c80a801dde4000808020fb166c9c804c0a2dec013e080116314a2e880a8039be800148656000028080023300fc3080d23fc8ac0638085c35100002c8024080650b0007fc8186080150509bc98800602861c003608026530e30f08042080210d00089c802808001f7015a448090543234001e080022d4789e0802c02e258000c,
  0x44529c0002080103f003c50800c0e9018007603698400360812565001260803008001fd01f08080080801981038bd080043ef35800067a1624000814992400548eadbc01b0080605301810c812a080026b009630806e0800fb539e6ec821c0f6f4c036c1e65fc004c0800059155d54800825d0bc001c73e18c002a36ec10005a0804ad5001134809808002f9026aec80100802f29002e2c800808002f5095444800c66349c00280800a9700e1b4801209c0f0000c0801591001608801808003cb2c16d8813e1527fc0074081033900104c8444081646b000a6480b4170c14007c080405d0310a4800608000252d1ef0801e0b9d0c008a080018db4d2c0805638e91c00225612d000060aa812b00000c80360800209045d988038080010730afb8807622974c002608020470027b08036080048102b1d48046080012553a61880688f4f88001608020a100675c80b4,
  0x800c9500784880086f1e08001c08000a3080015d1718d1001803fae0009c0800fb5001e788068080040700d6e881900800d85027e588036097cc8900000c803c084a7f7000054800e69e5e800481652a8024c0df3d0012a0661d4050c0802b4f04b134801c08e83c00025ff248003008239710002f8801e08002ef080074f00913d000470fbcc0012080477d001ce0807e8d464400560a308800241e8b10000a08242b70000b4805026d43c001c1bcb34003c0800a9308ddbc8018082bc790001148042c465d800560800101033a1c805e08178df000b10800e0412b4006c08048e50293748016080131900387082780800f17110de08042080074508d3c48058080141b03cd44803608002650800359014ac1002614079400460800191013c68806201e0a40216080239500609883940d2f9000180800f4700bfa080627fe07c000a08c75730000788072080139d0abbdc81040c4e4570000048004,
  0x80010d0606e48030383bec000616d598001e034d4c0054af90d40042221d00006e081a55100021480c6028b080034d28af0006ebff6cc00040800071034c44802a0800c91736518821e0f5edc00d8080038b004724804008174eb000114801ed55790000c034038005a1219bc00320800851005020804e08014cb000ecc80d008001d37d132481860800e8717ac7880b603b234003a083298004a01df4400940dccec02cc3c0ff400a2080203300c760807608082150015b4807408054d101079c8076080006d080019912f721001e08052c9006564803e08015830f79a8801c1f20f0004e08001fd08002b3007e55005423691c0030076f2c001a081d9cb0006f880880800443382f0882901dc60801da21c044003a0801b4109a980802008003a93eccc080040805ca702b608802a08a11bb0000b480a208024df0007e0801a080155f0054ac80360808d0b00e5008034,
  0x80084101c074800e080dee3000b5080102d903000021cf304007204209800d20b987290000048184080008b029b148066080b11d0076b0801a0800af30015048018318e5c00240bcee4007608038cf003d388672081b5bd00014480fc882804000202138800700ecda8002408009e3004a10804a990a4c001c0800fbb1054ec800808011ef0b0fcc800a044e8000020d241c01000808285003bac8068080206909920c80a815fdc4002a08023350012b8804e3491bc000c08008bf00787c80160f3d3800080c87c8006c080033d008d40801e08000ad5364ac801608af62b000018800c03114000a424ac780036042b54007e732550000c02ea1800ccbb69a000c6a034ec00a606dc98003808069df01d428803c0802afb00ae208058124d700224a5273800cc08008e175ded080a001dc10001a0803ec30003ac8064,
  0x801a6901a9ac8012080002f080003b2091a9002c08338f30000b0807e0802627009f748064080139102da8c828e08000c508001bb0c76b1002c08002b3016ec88028080010704ea08807a1ce29c00641e558c00204659ac003c02ac04004e0800b89148e08801c567b40000624063c00504bebc400be039348007264f554007e080ee090004c880140800097080025103ac1100400803a51002bb0802008001af076250808a08011470020b481b40349d40254432c2c005808054df010e0c801e8193c000480800b230548d081a6025e1c031e0823a650000c880eea81914001a19dd98006408008bf2bd0d08024da37480048080229f01066880207c6a1800240800b5107ae90801c080022d0a80a8801801d238001208039b30128f4803c080248502c13c800e0822645000790801e08001bb03658c8006c05cd80004046980003679130400543347f40006080009d08001674294e1005a,
  0x8015f70538048004555da40060080b20100029480e008002d7bf3fbc8088080009508001b704bf3d00c80802753005014800c08051c102068c801c0803af3009894803c080006d08000b503ad050014085aa6300017c8034c2337c000c0809a4b005e14801808a68400ce05a44800581e02b802ea1f8ecc002408009f501da048004080055d015d1480021b19d0005e080cee7007c5c801208a81ed000030800c080d1990006d880180807af5014fe8802a080103900632480720802b970009308056080664d001234829e0801ea10116e880aa0800fa101c4e4803a08000e3098a608110080006b1061c0825204ed640036125a5001000f52b0000e080049d029654801e9556a800400803cf100073880925bd23c001608001750172c8803001fae800540800259243180802401b7080050ce17280172080010d02e26c816208012291e1e90825a01fbc4004069e94c000c0800dfd032c948002080057701cd20800a,
  0x94d5d4002008011690063ec824608000f1080010f0352310012080002908dbe4800471b92c004245c720003c0803c4301c9088152080ab0d007c8480d60803d7b00307880200812b6b000d58800a0800259078b34801808000c1440a54800608001df27e65880807bc15800ee0800acf007134817a02ab2801a008019cf00bd68807e08070e5008df4809a080403100127880cc0800a7b00bfd0801a01c004026a080078b107fc88064080046923bce080a8114bd000260800f0700302c804605e48800181715580146ba072400c40da10c00a40800f9500203c800c08033670056a4801208031990155b0804c02a4f8003c7039e0005a080074f02676c807208000e50d7a488182bf504c00b81599e4007a08016d3017b6080fc08007d3040d688012082ddeb00071c808208002d713ce00803008007db019620806608000c501d6dc8054703074004a080919d006fe880160817c950017ac803e1b473002e2,
  0x1d06c002e08211d50004b080543d8828001802e698000cbe5d20006206d37c013008026c900372c81527fb278000c022840001208012bf004aec800a08058f1003a988048026508007e081295b002f04807e0c6f0000c208001fd00862c82da08013370aeac8810a0313040006081fadd00048880846048a0005a08e11ab00004c80c401a2440018093c8400080641a4002a08032a7015bb08034ae1368002c0800af1003230804039f570002008001f3032ef080ba080406d04ae84800c526a6c0070bb88c400064e8ce8009e0382f4000abf5ea8008608075e50124f4800a08001a300d2a8825e5f92bc00a4080150b00326c834636b988003e0847f5f0000ac80f6081abc30000b08004080085f0416e8c0020815cad001034801803abdc001032f904004a083480004208019c702e12480d0080047f057b648060,
  0x8003b305aec0805a0802c77000a34800608009a9087f80801e20a4fc002208001cf057600807a080010d026d7c80220bfcb802de0b8b4c001e08053990006d0802a0800fd30010548012118e0800047b00300014080c853000cc88012080176300125c80221493400056080146f01e67c804e080023b009ed8800c08010870357a0800a01c764000e0800f0b000f10800a0800815532344835a056d7803481e5868000611b104000e0813451000430810c08008ad029388800208105f50009a48012080073701f270801601ad84007401f44400840a83f4003c080b6b3000604800a080006508001150ec839003e080045512df64806003d3e40022082c2d5000198805c081541f001030804c0ef808003e87bb640006056050001e01f6dc00c0080014b08003a9032f8d009a0800dfd0118808108026cd0000208d8e83000014803c01c0ac007805ff140310026544017c,
  0x46574007e08871ff000020800408e27800bc080048b0154a082b008000c55d5f4080ce08001f70273dc8012191300017e0801b370fb8a48300080003d47130c802402a12c001401ae4c0052080a5dd0020d080ae08005e72f7bf4804a0802a6b09770080160800bdd23b02c809666b4a8009e9fc92c000a08011a7003fa8800c387840004808004d5dc9b90804408022b704625880122df0ec006a86067000320800bb7007d0c804e080f175004a90808e08690df0000548384080c01300093c80320800043080016f03d3a90022570c5400320801ec7063a0080061c66f40030080221b001534803a082320002c08003a1070f18801249bebc000c06a06c002408003f100d7b4801c068ab40014081c8c00b40800e57001394811a54ebd8032e080a2950032c481da0b8368003801de5800400801db305bfc880420800b2d03732c806e0c29d8003aa071e4001a,
  0x8771400120800061080011bb202010044080394100e40880040800ae502439080600801591005a9080200803a13000b9080ae057e44002408639f100006480160800d1f0011a0803807f430000408002c500c25880f6648dec00420f95b80014085d037000130806408006f10f18a880140816f9d0003a0807e080062b005ec481120823869000a80823a0800095027e4c8014897f0404de03cac8004a073034003608000d308000e309c059001808001250f1d788012085160b0000dc8030082395f0001b4806608001f301f838801205632c0036080975b008f08802a0802b6f08696c802e0814d31000708803e05fca40006080017f293860802208007130289148038080392f03ddfc801008148ff003834805608012532292a08036080010f0cdebc807673d478000c03e37000aa0800e1d001dbc808808005b300396c8044080073711073480b47119bc010e080018d913580800404078800320800dab080414803a0802bfd021a208002,
  0x7ef9c00840dd1cc002404545c002a081b0e50012f0802a0800c910031a4804a20e6e80010d2cf1800240800907267960808a0803d43001fbc805c2d1b1c01600806647000954806e0806d93000d78802408001cf089890824a144dec03020803feb001988802e081cd830001a4803c08003df2280e48044a3257401ea080512300aba88042d3dfdc015e080a6df007e08809a1b7a64000c05e9d4000808017272c5d8c8034080569b00434480260807de900045880100804739000468801a021d0400962cca68000a080362301406480129349e0005c04ddc8001e0803d850008fc801c062e740002080006b080008303a75100a008007c300f4b0815808018670091c0806008043ed0082008064080026b01015881a43c393000140800281080055101326903a608023530686ac82fc08022730008a48052080004908004e1037aa1000c30f3a8002608535fd000064801208062fb0004a8802208028310054cc8078,
  0x8353330001a4805423bbcc001a0800a9fb95f78807208084ef000e8c800a08001e7080024b079d71001e080022d2a92dc800e0800bfb058dd8802e08e26c000e08011ab0a8a008016308e140062342bb00006080b30900094484f0093349300000c804211b4a0047005f140001624d4dc001e08006fb0721088002396ae4005435312c00040806377003c9c805a0805093000630801408001d3027f2880060207d40066bebb300004080174105ad088044080a0f10006a0803a08003f1005e74802608006a300b1a08004080011b01bdf880086bc0380046046b5400140800d8100cea480160805921000cd880329e76ec009408001b10125ac815e080008908001e708156101b025310003ee344ab4010408ff24001608002b3094a70804853be6000065843f4007e01e678002645f824000a01c0f800080801039027358803c08ab87d000050808408004493f2c78800a,
  0xddc6a0001a0ca0cc0010080a42700048c801a1a5fb8004612701400120808fb3000288802c2f0a50001c080079d00ead88036080004f0800527036f55402c087845500005c8054080051700500c80460649e0007808017cb00c39080260800f950a5c1c817e08000430501a882600262780016087894003e0bd500004610000119d9ca480380800fbb001a548066c313a80034081061f0001b0808a0808a6d00d224805c080025f019594801c21bc6400064ce6c00042165ec400680c31b400400c88bc0012080030508003fb016b490014080993d002c608066080966500ac7c80960801051004d68802e031b0c00380800d8d08ab8c80c609c6787000010847e8d9f6c01a00802ddf03529c8036084ffaf000248804c4b6ff00048080233302f58080ae08019930b625c8060080cf6500030c80202bf81c0012050000004608010fd4ff68c805a0800bcf030fc0805008021fb0f9ce080be,
  0xd1bfc007c0800059080009d4d87f5003e059f3801ce08146cf00227c82801bb454005c08004cd00ae2c8024082710100085c803a080ddab0016c880b608508df000064803c15f07c000a0800059080023b038c7100081869400028c47e500078ba3780003c080d9730001c8802016c498004608023f3011f1c80a808016b5055a9482a047456400140803ec50286cc801c08022090b29748078114e04001a08044db006088816c082d2ed00009082280b220001340805ffb0120b8804c0800337088b00803208006d30030f4806c343e7c00100f89c4005005a4ac00060ed6f8001007cc68000e0b84275000004801c0801c4f002f4c801208000c5080059f02f3a100500800ae54d06c0802a0805bf100abbc801c0805b7900d0d48110084252300027483d208d277300005080220a8ba9300000c802c616294000a08003970acec08014951868002a9d5b0c02b601cd58031a080035510e4048022,
  0x800b6f009270802a0872fad0000b480c8308b6c01f604188000080806703008b10803626e03c003a0865a4d000030804e05cdb4000e77d8d80054080244d00959081ba08000ad0cd2e480144dcf24003608013910163d88094080004704f8008030080008901de20800c0800cc7087d6880201eb3f8017822684801d6bb8f640016085e79300018080502d45a0004608077cf004c5c81681f308c0038080910300b4c4802e1a49a800080816ae3002ea8801208009855c0a1c803a08fab4700003082ee02190c002c0c3d24000c07640c004c22c3ec016208001a508005150091f90008082ad79000428803c0447e000780805455000df08048081c3430000e080826277140182080111500282880780805a5b029ab8800a16614c000e08026830007b880460264b4006c08008e1092814809e080004f080006d33baf90058615c48007e046b840032a49ca8001e,
  0x804fdb013ae8827c08007bb03c0f081f208108a700129c80f209af88000c204410004c32b0c800240a52700024081ed730019c880080850ae5000038807c053880000607af64006e080031d02f7c880240d5230001201f96c00340808641000204803208348dd0002608078037330032408c63800180800fa101a908801c6fdec000180201f0005601c46c003cc7ef34004808032cf000cf4810608007f73683d0802c1870a80018081c6750005388006080238f01b46482700802011011f24820a08067cd0012f8806a09126c0018080d99f0005ac80180ebd7c014a08001d305bf80802408034c9050e9880249869d000080800f4d001a60803408036e300a578819208027e3006d5c802007828c002e05692800320fd714016cd0c2b4000e0815745002ae080962652a400e23feeb000082fa0a00012080092b0422848076,
  0x81ccc0007271bdac001e080110b06396081e60800281015e6481ee0e4088033a042c0c002c08118510000f480be120e1000180800a218ea400804208004fd005bd4802c28c00c0018083fc310000c4807e0801aff006e0880d80800e7d01ea58801c4ccdd000241651f8003e099c0e7000014800a08003c73bbc0880020807aa10015d4806082d5e40174027d9400be08000676c45308054052d5800061102740002520888005a6dfd5c039a080035f0618308254d90cd800400804133041b08802408006171194008084046d880014082daa9000350803c13958800340808d710046b0800608128cf0007bc800e080de0b004658800409d1400050080018500a420807c0da7d8001e0812323002154800c080045504aab480f8462c4400ba0800a8b0177d080848e46a80070080094da5f7c880e4080118100654080321c0fac03000804739006e6c806a,
  0x241f0034608090df0022d48570042e34007e08000e907a8c8800c0800a67002d30801a08059e3001a24801e08000a308007610183e1002a080b6b1001b44800c02e5ac003a080003508002bd04fb01000808002330f4bb08016080070909a68c802609c6b800365e7ce4000c03223c004e01a30800160800a9f00eebc8060080353b0031ec804e080021d0227708032ba21940048080010f9d7d4480720592480028080062f00a9f8805608009ef0beb7c800c927a04002a08005516679d08076080042d00c27c8296080161b02873881140802485086bf08004083527f00010880140814b5b00022080541b0c08041a08125ad0043f48208041724000603b5f8003c080091d01665080144a92d80006080657d0005148004080095500195c804208019ab0011d0803ccced1800486d333800260805c77000fdc80123d2a28007e1f6264002202bb48001408092f300025080280207c000c0,
  0x825543000120809c080ec29000198805a11f43c0030038d0c00560803f65006a288072161af4035a380db0004e0c70a7900000480220288300006787374005c080059301048c811811fdb4002a080059585add8801e02721c00240802af101e894801e6aada800380801979005cd880180803bad0023988016c5916c000805d66400100800c0b0565ec80501dd284002e022fb0002a082e8fd000084819a609a88035a080163302056c849008279f50001748002481cf000280800ffb0146408048083aadd00009080300805507000c308002080144d037ae48024148e3400040c9f6c000257cec8002e080007183ff0480121cf398001808003d7816d38805c0829519000250803c080026901d068800a036dec003008029a10a5e1c80382f84140016080550d0355988026080060700c04c800a08002dd021708803c0805215002910805021f7900060,
  0x681fc0030080043f0079448002025688001e032aa4001c090c8400420a2540000c080244304ada8806c080289f0009f080d414fe8801120f072c012208007130034c08028188d900080080e657000ef0802a080078d003b8c801c082d92f000204803202d400002e082ac7d0002f4800608003f10d3c08807e1a39ac006e080004908000590463c10246080119b327b2c83fc021cf4001608000610ecdf0800608000ad0b39ac801e062c2800125ae3c40024081219f0003e4800e080549d002540800a190c5c001408036e30004e480102725ec0006060798008a073254002a080095500b31080de0802eb700de3c809e081b74b0000c881d82904d8000801dc180018024de800d27ed8c4016c8066c4029606e1e000902b90c000642cae88001e65ef2c001e0807ba100048080680ade90001603d9140012,
  0x820db5000378806c08004190078c0802a083a26500024c8006d62ae00066048054005a0800dbd0053a0808a080025f08002bd02e0a5013e319dd000320806a2b0153ac80240805b2500272c8036020df8003c69f340017e08021410017ac878c0802077007ee48002035cf8002801ec78003201c33c003a0ad4000006022dc4000c259a7c000201cec80012066b8400720fbcb0001008002cf011a30803eb1964c004e08015430d7cf880120800d2b0063bc808808040b100039c8062078260000c080003d0800313214259001002ef68002a080013d011e74801a0947d6d000020801e09ccf6100001c809008049b502fda48010080017f0143948024080004904e32482e20804f81000b8880202f22080012080139f0054d4804208003a1013e10804875562000520803edb031e548038080cdbb00075480420802c35008d08806408016331d118084fa03e284017404c3c40004,
  0x12d734000208003977d144080583c6db00044b76fb8000a080269b0240248042084f9fd00027080ba0801acf097eb480b6080064d158f3081f203bd4400d2079a18001808020fb0687e8802e85d9dc00a20800b47043fc8803808631670000e88016098634012008008ad011d24827c01b924006208bca0006a05c8d4003c038a24002a08002870800373005a0100620801a6b02f804804608079ff00ee5080380802b69026540800a08697270000fc809e0207d000f608092c300b7ec807c05d60c0026080092f034940834805c21000660802e9700065c80580800095066a448002093cbc5000010808a606c4c001239303800220811a1d0016d4805008039b3001754822e080064103063880de45c9c400fc07f61c002e089453d000078800ed6317400400800dff28b1a4800c04a5ec003c08008cb07685480360801d7d12df50801e08002570361bc800e0a3e2cd0000088010,
  0x8027a700ced080e408002393500288042081685b0029c48186080025913f24882b428dcf0003c0879ded00002880300a4cd80004080017f01e3f0800808005656e9b0080dc3984d8000e01cd14001208005c9027248801c02f2b002a2043aa401bc5737cc00161f0c980030103c38008c097888b00001080722b196c002a08028130008f88082074cc40018080011b6fb1cc800c080cedd000a8c800e080983b0030d0801c08000bf06aa88801208086b70155f481b209940ef000010819ed60a840034771b7c001808005db007bcc801e08007613c84008032080006b08000970382cd0004262b24001801c74c004424589c0090c2fdc4000a0ed498005604504c007c08008f96167f4809008000970561cc803c198e04019e089384d00009080d416932801fc081631f00051081820800a4906e18c80283a58dc00382adeac009c0800ddb0236cc8028,
  0x824cf1000524804802bbc403d6080163d06331880e63059cc01540ac9d400022b4c90003a08010bb02fdfc80500800b1100fe14800a0808ebd00d96880203bea18000608106d90004c4802208000c5080010f59e66900720848a1f0000548038080032b00691c801ed5eea8001e080308507198c800ab85e2800389e784800ac270210000c080080f003168807203ebec008c08240d7000cdc807e0412c000246885f8004808018c100be1880de67872401d208009498871d880085260a8055e2a226400128825480040c1114800902b438800060e3de4001a0801bbf001a68805a2f245c004008160090011f480540ae69c004808017a5000b04802008001eb01d60c8048361fcc001e0800139091940802e045ccc001e0800eb700124880140800923003200801e080029530148480840804609022f34804c048aec005408002511807ec8066,
  0x808a85006f88801208029830e365c800c0f89fc002e087d7d1000030811c08028c10005f8804c08000492c0d60802c08417dd000038811e02553c003c9eb79400140f07ac00480800e9502fd8c805a088f8c10000288078407068026208013af3aab7481da03948000123464c4002622709000340a2b28004408017bf00262080f4080383505a6d880f008001af00ec88800808059b300041880668953e4009051cbbc001e0806f17000220800a31f08c000e562e10017808001e7d7ca0080660291e40198080103f001c7480187e7af40098085743700005c80420800e2726eb20800c023e180010038358002003eb48003004cd1800900800b0310433882145f16000114245478006e08001cd057f1c80340802e03004c8c807a033020002e08000ef080033d01e1a50032080006b05df20805e0807c190010bc801a0898683000050805802b440006e,
  0x429b7c000e0800c77055930804008013d50a0dd0801e080048b059cc480200812cdf0001cc800407a6c400382daab4005e08000bf114240804e04c44c00f041f34c001a08006490e2ed080280800223080035901134100f22a76dc00460cf990000c081ee11000c78801217201400320800985004e708028084f4a50001e08020450da0001208013df0086ec804605ea10002c429908000401bbd0001e28458c02780846e2f00008c818604035801360800f473260f480ae0800a7b612f908030080571f00099080140800ce5004ec880fa08005951ce354801e08018770142c882f4080657d001470800c0800fe906a7e880180804ac50055988008080ad450051c8803cdb4f60001e08006fbc6f7fc801e0800dab0036e88006086a83700003480a086b7dc000205b1f8000405ac90001a027de4007008005c900705c82402913cc00ce080004308000a3036da1004608004cf004e6c8026,
  0x1e8be0002c0202a8000a080006118d464803c10c65c00a4080125f2e2824802a0801619001a20806a3d40dc00300fad1c0002080005308006fb03bd090030059b58072008001e7586bf8826a0801b2f00544c80300802fa506dbf480720803637021970802e89de64002422e8ac0024080b8210030fc801201b720007a6f737c00280801db70f1c5c8012080019908002f5067519003ebcb8bc000a088e7800d210001010aeaec800c0803c5303971480b63d87c000b8054b1000360f1f8c0020080018d009b84801c080eec1005a84800c01ec0c0024080006b035214803c08000975d474c800c08001eb0096e480080802f750058848018141fdc008232bea8007e080759d0123cc802a039c48002408002ab119b20803c027e5800540800f9506330080140aa60f1000008801c73c6200020080048b02ea60804c08004cf0265f880a4054580076246cc1c0058,
  0x5f022000740800a21012ad8804e3a084c0196080bd9d0018f0804808013c3079c2084b008004ff014280823408010af0040c88026080008908000e526d9c50006b5bac000060801a93008a4c801808000a308001b1027545002402531c0028020c1c000601f0e000a80565b0002c08005b3afa8d88012080e1fd0006f4811895892c00200800175251e9c80c651f248003a0815d85000abc801ad747d0005e4afc1c00380a589c001c080160700141c80020801b7f000a48801e0823e990002cc803608039bb052f60800c08018070f0de8801c036990039e05af74063a039060002c08266050003b880301a3768000a2303ac00020445d0000a24f6240012081f0e70000788002080453103746c80943d566c0044bd3254002806042c002a08001678e0800802a08009c7039c6c803008001f31da36c801e080002f080015d0f78f1000822090000040803fdd005448800c,
  0x807ba90011d880240809575000350801237142c0048080f7ff00037c8006081286b00361080180aa660004008014bd0017a0820c081f46f00012880e808049e10040f8801e08008231a9c7c8018375a5c0056089a8cd0000e080061e5dac004e22a8b800220800ef90893f4805a8bdf40007805d0f001d60804f6d00442482760800ed50032f882b8143e180022080ddfb00420c803808000bfa08b448016080009d08000e3093eb90008080069d77f9a881420caddc002a04aa00006e081bc91000184800a080028d74aff080e40859c23000168803c080051b6f5130809e0804f7b0011248034080019108001af06318d001408015d7002bac804e080089f01a5488096084672f000074801008036e3000bdc80560826b850001908040080009508003050242d1004a129b14002208001c10f6d988152096eec0022039090000601efb4005a08000670478b080020b7d640060080641501990c8028126ec40002bb5c88001c,
  0x8016bd0017f480800801bbf0a81b48114080064748c544800401af4c00120d65d800261a64d4001618a560010e080007103ea6c803c08008590093e48032084362b000398816c7d3b500006080014b0c3c6c806208010b1001ac080060814c23000fac800423a234004858f41c0036150e70003808022bd0008c08012080618b006c1c81607a0c4c00780800209414c54813e080029500c450801496aad8000424f6c0007e01da84006e080702700087881a408011c5007de0809a0c9cb400300cb82c00260803b9f0068c0816208145f90003c48330397a54002a0803f3d0021e880541fca60003c0801607001be8801e0805cdd00073c800687f820001c89bc080024080006712666080427cade4000c16e35400806b7844005801a97c000c080b4f700021c801e033cc0010808031c3000f9081da33daac02be4c9c800134,
  0x3b94800ac08005d1017d30807aa9bb8c000a0ac308004a02ccd402680801c1900185481ee0a2e0550000088034080022d00b2208044ce7b1800609a4c1800180800d85007598807c3f7dd000786b0040005602e85c014e080102b254358803e0802cb30034dc809619f8d00076080199703789c8008097a0cd000014803408060bb00faa4806e08021af00a090810608023f3003f6c80c80d805c009a08000250804c0804808985090000f084ce080722f002274806213a7b000060268dc001808649db00022480340805dd70003848032080061f18260880e401b980004802e63000361cb64c000a0800a9f06e130807e08005110092f480840835045000084820097ec1400360374000010081660006c080189d077e088008080c93d000398802a0578e4002e08014450f2c58803c0801993003a5081be08c821900007c812a080ed95000c00809e08000a302ec34834c,
  0x82655b000078802a5a432c00240e8794003613cbc00020080c7ff003100803a0808c3b004a04807e0f5d30001803cf6000d808005cb08493080480ff960005c080244d006cb88028080025900aa5880027a52640022080026b5641b082220815997000864823608a34b30000a0805a08022e504a894800a340008000c08008270144c080200805d0b015200801c06a098003c039690001a0804e3d000a94809c084468700046c800603c898007207a03c000420e86c01080814e6100015c80de0800d8123e620809008074b100120082d60800e9b511d4c801a0800b9903fb608036579aac00f008001eb017d64807c092bb1b000024804a0599c8004601aebc00b6080132d275e9081300809e81003e708266080061701841c800a0805bd5000ed08008080001f1991008018080085f061750803a0815aab000114802a08003a1032ad8807208019a305781c80140814cdd0001ac800c080037311588c801e,
  0x1fc6800320805e7300937c80a608438f1000078800e08009c7001e9480404bcf3c00140dbd4c006a1eef7001a0100002507283080345ad218002608048a100904c80280800ddb01a16c81ec0805a2900090c810a08002832dd5a0807807ae30002408e3a410000388042080f9cd0002e4808e080a5f70002b8824230526400cc0382dc001e0802753028ab0811e03d194005008003f51d926480040800e870059f480060800bfb005640804e12941400500ae33400662f1e0800180876e8b0000388036a6378c00700800481008a0c802c094e14009a08039230057f0802004d7100034080033501a20880060b3f3400ae08031db001b60811a080b393005b8c805a0805e750073088218080a3e1006748821c0941b0006408020fb001ba880e00b430cf0000088102082d60d0002a481e0085c6fb00004480280a0c2c003e080145900b3088054485cf000f601c4b4002e,
  0x3b13c00720deff000240801aa71621c880360808c0b0132b4804e4995c0004208028db0006e4809805538400ca080c0d7007cc880aa0800f0705fb1c80fc0805171000c2c801207fa380010a89a9800020800a751d9e6c800a0800305046b90803c080000b080059932df49000e0800239925dcc80b20801aff0012a8809e08006cd17d34c801e0800cbb0028a080940800101311bf883bc05a04002b8085f345000190804608027ef023e7480540803b7100522c804201d08800507d27d800b81823580006034e54002c273ed4000605e538001e100002f08000b30ec46500460816ebf0011d080320800ac1002b34808e080048b2083b0802a0808465004df4807408017cb04e9bc80e80804d9b004fbc800c08099af0003e48012080e6bd002628802a08326d70001d48012062c10000c917178008004532800880802b6f016938800c080723b012750801e08c85c00321290d001120a668c005a,
  0x8028670024908068080014b035860801c01c788001aa6134400460800049598f6880024a8a44002a080061105d010806008b3663000070800c0801c3300cb48807002731800de080891b01050c810a02b1380142080010d017a9c80324e6320004c08001eb0726d8803e0d95bc023e0913fbf00003084a408615590000a8808c080499700d6d080460807b1700429c80020802a8b0007a080969c182c0006080038b01e2f88036036cd400282738f4001e524b500018081824d001800806e080004903447482081187ac0066027a38002c0800aed0edbf0800a0800b2d12567c802c080219702d92c800408061b5008a5480200804e8b0013fc80c6489f50003c6c79e8001c0803565015900805c081b25700108881aa080b22d0006bc85f402f374001208028ed0209688034080098f0cd680801e08002692e2294803808028f702bc0c801608005cf09c4c8805003c6b800040819000006,
  0x802ee700401080040800fbb199de88006080346300fec4807802e73400de082bed3000b7085300806d3f006e508022080065503b4cc80740a2184005455d1140040276594002c0805aa100257c801082a34c000c08044ad0390e48050aff3fc00a20c90e8008408001070137608022a534a4000c080d6c30012fc801e08069df00fac8809808c484d000058803a085ea0300003c805a080006713cb308002034eec006a1755a8000608001a5d3e53480540a1034002c080290500461c80064af2c0002a0817141000ba480040808be10003e48012019ec00006081ba19001074801a08001a3058900806c08000bf08304880ac083c35300009081fa0812d7300049c81da08016cf0238a8831c08002a5283110804e0dfac40032331bb000340800011142968806808012530154d8800a080428500114c815c1fd25c0006051f60003608b7c400380835d35000044806a082d78d0006f08060,
  0x8099cd0006cc803e080048b0044388046b73b4c0084717ccc01d01a27440088080e6d5003abc81e8020e840024080092f0fb63c805208001fd07e5b880080811c5d001448802e0811fd1000324803208119a7000bd88040082590f000be8801808000890a4058800c08005772b659080b022d03000160800c7700dcd4801a080d3c900067080ae210e9c000a080020b05e2c0c10e0800883063b7c802605a938051601bc64001c080060d0060cc8026084998000a080d069000774802a137f40006c4e17e8003c080055d00a770805a04440c001a0e49680022080612d00fa74801a080146b1ff850803a08006b90041c4810408005770cf9bc812c08041b703d15c8042080c857002978805a04e3ec001608016a90443b880da080069d0251bc80840903d95000014803a0800133024f48801e08005650136a48048080001308005b31d469d00327bd928004008024170177d880381ab2880004c56a000038,
  0x9a6aef000014806611e268002a080a4d5000584809a08000ef180ff080d29fafa4011a1fa65803b009c6ad700000880d824209801e02082580036081471900073c80300800fd30024148052bc80f800b408022090035d0801808443b9000120801408003ad3a0118801042fee800381e4808007c0804f85002910802c3626980018cf8648003a08051f50007bc801e0829b4b000258807a080063d0866a4802e14821800240800751127f2080720800737013aac82840800185100b5c8114b859140042080c3b500024880be1c8a5c0036080c0b3000720809c153e58008a0928a01000024800c105e4c00e4080028d310d048056084dc03000068809c0806c5b0008f0805a0d945c00be0802d9d00a860801e080d7fb00840c806003c03c000803428c002808030b90095348018080c9cb00248480327018f0003c0605a800100800d2d00382883ec08005e74dc6c081de,
  0x801aad175fb480ee080025108003cb00a2a901ce08b01400020805563001e988006023bf40022055158004a065cec002a0b84c000520dc254001a1f7668009c10fb50004004f05000e008007cf003c1083520801d69000fe481502034840176080024b5a5e40808a1e7f1c005a0811d3b0000c880121a554c00600801b65003224806a080260b022ec0809e19a534001e08002391a5c288010aba938003c08029c3004e3080801491d000600825e49000590800a0801e71000c3c811c080005308000a3903695003a071070005a8361fc004808000353cbba4801208015290b4f78801208055070002f4803807897c02800c561c00a439a66c015a080410b000678818c023820000c0811e87000108800804c3d800900bf318001e0811dad00031c800a1469b8001aba1544001c1764b40002061af80028080074f2589d88032,
  0x80017508003b301ebe900240817c030001208024080002b0593588030082ec6f0001c8801a08002930137bc800a0cf9f00038080003534e04080540800c250055188012080031d16220c8070395e4400420816a5100069080de1a820c00d208018fd0468308020088013700013080120bec0c006647708000060231f4009a0806217002dc080b0080413f000be0818a27ab6c003008100a500084c822e08009eb0a0230826c0a7ff8000a06615c00089bf95c00160805189001e788026080125300499c80180202fc00f00800841016ed4803a080007f0899b8803c0809c350005a0802602ceb4011803b88c001408018850b31ec80cc0803d85052bc4801c0866e2f0001a480720809535004338800e56731400160808329010e00808c0801c8d0456c88046080001d21960c81024f624800ba06189c01203227dc002a081009700309082ae080023300f244803608003e5003d48803a04ecfc0050,
  0x8025cd0028bc801233c4f8009008017f30034c8805a065064002c3d43ec018a08044fb01b31880064f020c003e08001df935170801c9f9ee8001e0803e0f0116948014879bd400060256a800040844cb10004e0804806b49000de03ca2c00121f4730000808017ff00a3a080c008032d107fc6083de080075538fcd48106080634100ad58800cab52800030080009708000e9583ce10014072778002e08196f300015c807a080a2470066f8820a089bea90000d480342969c40030080008308002410a0d05004215a8a8000c258c30002c08000e9080010f021f29005a7562bc02680800223011f948020080767300a36c802a04dcc0002408031db006838801601e96c0024080040f42d6748042080018d01908080361085dc01f80286bc01dc081fc09000e5482340861db700004c801c089c21d00003c80020844aa300053880300803f7d017278812a1092240048080078d007fbc804e,
  0x800445456ea0805c054a180414081f4210005c0802e178bcc002608012b9006758808a08fad030000148034080cbdd00177c801408007ed0036d4805208003d70db3f08014ceee580024080004305302080040bc62800360810da5000bac801e0800151023070805a0800cc7486dec809830a17400be11e1d0022e06c6fc00ae0800b0300dc08800c08000494a1300803603ff54000c08056ad00704480180800e5900339c80080800ab501950480120fa9d8000a08007610084e4801e0800ce5036b28803603855c00ba0914880206cca084018a0801ad70041e881be47f254004c28868400180fe5d4004a0899e510000d0803c0798080012053da4004008002870b2b0c801a080475d0119e0806c08052ab00b968801602d03c00140a03fbf00001483ea020de0000c16ce280058292e1801ac081411100028080e40801b91000ce8805a080cec900011c8004,
  0x6b605400f0d05c1c0018c77e54004e088c70009a0366fc017608002511010f080f4080025946d89881e208057d30099c4825caef80402300800cbb01229c8034080075100c594800208092d500fc40801e087535b00016c801c080006739d6a4805402244c0056558db80004080017f17de70803608023c9000804807e37d838008628952c000c08001c91094248004020f4c00ba08201d700007880840800065051a2080561a5fac002a08085a3003b60801e4754b4000c082a70300070c80284f805400c8080174107aee481de0988500248ad8b20002e083f29300003c80542b6e3c0024080121d08affc80a404c90c005a080050b91b27880c4080009708b650824e080006112361c80040805d13004c1480620822f5d0005188030199538004003b208005a2576ac002c080757700e384802a1c51d8005a453a1c003a0801c2d015b408090,
  0x801d7b0019bc801208001010352c88054085dbad00006080060812407000654809e0593d8009a15033c018608001330bed8884da08009f50172d480324c73000030092560001208000952c7cac800a05aca8003035b36800b0080092510e658809a080028305f5a4812e0364e800481bb888001c0cbf70000e02dc2c0036081069f000148801606db3c000208000c5080041906eeb9000c08001f7261f80801008002bd0a9ce080681271b0000608002e72acbb48076350ce8005009319770000388034080962f0002d080140918b5300002882b61897d40312c0ae18006608016af1eccfc80b42bd4e400480800f5301389c816e080149f03d248800e08000890800101326d05000a045d980054041220000c82dd1800a801db38002c0d166000764d0f1c002a0800b1b2e7be080324b85040012111e08000a0808dc5003ffc802c18c26c0018,
  0x800ad90414cc835c04fb94000a72d3f8003004daa8001e0800b2d41274c80663e118000080801a17005050801e0805387023d5c807608181a9000408801e2e107c000c08001d30596dc8030080546b00d7c4803e0800107080077300f5c9005808000ad08000b3017029003c080bb4f0017d0805cac1a9800a208009f74e443c80e489ad640012139978016c28a970006e080314b07e35c801608007b500ae4880080801a7b039fb8803c6945a00016080a829006f9c80900b3e1400660807e43002f58819a080800f0006a482ca024ec00094083668f0000488024082501b00009080200b8c90021670300c000a08003fb1acf108042dd84ac008c082498b000e2481560805c750027b880e208133d300411c80b0080374500e06c803a0807f390042f08020080004f08001330884b1001c0803db500a15880325595640030080050323db2480460804d8d0192a88030b248980002080222100e36c80165143f80096,
  0x842ad90002cc800418ba84057819862c002e081b09d00030080180810c330001508014083f2390000e88028043218006c26c28000626adc8c00220824ab5000588801a08002f959c4348010080571f0098f480a40803b2d00136480480800883d30e14803a0801b3b0acbd880247f9d700006080007fbd7b6c800e07aa28005e08137e100020480a20800493ac6ae880141dd44000700800ab500f7208230103c00032208162d900132c804edbb5e00002076c0c00961bea5001de4bf6fc00664ee928002c082a8b10000b08016080c005003624806c08003594bd44c808c080103911a13c80ba6d6a80001808001eb24fa108034032d48008408a556f0000608092914fe400060800727004370807e18d42c001c05178c003208a2f5500009880f018ff280042081dbfd000314813c08021b3047c348050081aee700053c800c06a9f400601aadac0388,
  0x8032090153e0802802a4b0003c052278009208dbbb300006480660800e3b02b5b88088080335b032b08813a0801b7f07119481f0080022d00ee4480140800f0b000f04800608010f300d0d080720802f0b032b4c80180d0b1c001e3a768000120800469067174801802a7ac01080dc9dc003608066c500c950801205fe9c0034119b8c001ad2c3b000060308bc007e080017f02a0088004080c7f9000de0804e081d61d001164801e0801c4f017c588044080004908000890b8d810096baa7d4028812b87c00eab95850001c35d108002a128d8400420809e6f00522080180caa7000480805227035760801a032b5400461aaae00048768ab00078082675300006080027f069c003002247400427250780070080116f1c32488012084545d00033c8068088021b00004c8012080010d01e28080d20800be94fa9d4800a0806791000708807808012b50014288242,
  0x81f0690003c08044081cab70000f88022080089f22a1248008023dd400404e5ff400380810fd9005564804608000c509d968802c043970002e0859cad00021c8012387690000c0891480012080060d02eddc802c08008271fca2c800a080019102182880f208da14d00003480940f7fd4013808043ed00647481d627b6c0001c0800097044328806610000b50147cc8018081cb19000ef480140347b4008208006ad1280a080062cb3a403120c6ed0032a08002e300a4c4803208044d70101f88022081c0d5000aec801a05bb80006608a2d6700001c801e071158000c080570101ada080540f3c880082080132700105c806008d4975000024808001aa8c00100800fbb0019bc800c101f1c002c8e612c001212c340007808007db006d30800c080070900de988024497410001e73bf0401a80800f4725811480c6377cb800260801f9d00445c800c080085103218c802a,
  0xafb0c00120c819000265a1fac00a008000ad35e86c805c0808cc000a08022031170d8803208096a100526c805a080142f0139c0801ece0a2c001e0801c7302492880121bcf9400420800859012a60804233e1a4003a0800a6302a528801e7d622c000e1e7750001296123400405a1ddc003c939f6c018c2ddee404a6080096b49223080cc1203e800b408002e7007750801c080013903b778815e092c7400a25ed3d800301956c8002e080397903d7c48042140508001216779c00248ba94c0002085adcd0001b8801e08007c90310c4809a08003a10b07d8807405e1f000340802c41032148806208c722f00008c800c08073810002ec8076051720001e05b11c00cc0800b111bee2c822e08008cb002790812802b0a002fa02cccc02460b19200030020f800022080152b001a1c8008289b2c0076,
  0x8000672007fc801a12bcf8000c08000e3550cd0801e0bc804006608082d5000748804808375d9000058801c3b78a000a212c4bc013402b394000608055b1002518804008000c1080010102d6790002080a8d700974c809a0803cdf0033f0801a377b540006080006b1402d080b24482cc00b0080800300964c812a0801499035b0880b60800cb52e9cb481023f591800a81269e800d0080077300514882b892c6e800bc080024b0800265006b5100280805bf10009c080140800295048988800a08000e5020e5c801a2a1210001608009d928c38c802c08003d710bd34800608003c7017d4080341854a8005c080e279000fe0801008012fd003c00804409e75800be044f9400ce080e8370010a080e408012af00bfc880940456f0002a0801ad50ccc9c80123ec35801740800a991bf6f080740800dbd00519882e8084149b0001a8837208001c12e9b5c802e2778d800180edf180078080443b005a188012,
  0x8007130d00e0801a488dbc00c00e4e440018080b3450003448012080031d05cd9880300684e8003a080cd510022d480360800043091218801a67a1ac001808237e50005a4807687895800080f60280024080a475000830804c080033d0800a310045d9014c600ec0010208019490d4f6c8066085f1470002b08016080e3c500014486f20803923015f2080120801de10dc6cc8034595cd40006100b18001e57bd3c006005493c001e080048b00ab3080240e8878003c31bc30003c026a48000e080685d013ec4802e080006b08000d304362100120807a110038c4803808004191ee1f48028204f2400e6080013d028f1080a60807ced00648c81201b12240014081e3350002ec801e080007f2b2040801804d1500034080092b004de88054080010f6aea8080a20800ac11528a487921e76f80018081774f001038801a0801e1707de8480102d37d40032080312d0162d080180801ef70059008022,
  0x801337016dd0802008002c5052c10800413e678000e04eddc001e2ac3b0001008026cb0005d0801808002dd09dfe0806040cda00056080017f0d271c800a081192f0001e08020765aa00030080a82b003e8080a208536400300806caf00193c802808015b5050334805a087708002606dc1c0040081c771000e1c80440802c9300f97483ba08001a5080062f0154d10234080bcb9000b78801e01fec401a4580514010808005510036bc80c4080d2e3000504800c080a5c1000384805008008210099d48016080599f001ff8807408001c904994080c40326e80032c56e0c0006080010f0fcb4880220815043000c3c804408e340100001c801c04743c003008006075b4934801809a375b00000c801e0805827000678800c0d72e0002401cdb8024c05d90003120801d39000804805614ed3000342a6618038a4ef6b4006608024b50abc488026022fdc0022095416b000018803c,
  0x2dbd2400ea0800b93030e7080c810354000c6573ed4000a083a4c5000060801a08000a302effc800a0337680018080001d0800097080329000808004250090888012416c440046083158f0004988278080517102e978821c03f5c00064080031d66bd18800e0c05d400367833500042081054300497c800a5a7158001e0807bf1000bc48014080079d0078d4801e080015d0e9e88806a0800a49017d5480442c272c01da082f7cb0002788286080072700537c81500800d790041ac804208005650f9948808c0801145001ea080ee4219bc005a08514490000308038080016708001f3032fe1006a080281f00da348068081f6ed0000d48006080109100569080be022fec000c08004e1071a6c80509af24400060a9750000ab992740018080092b07dd3c80080b3e8402520805f630032d880ee0801b3b0034ec80ec23e7d40144080368f00099484c0080043f0110f48006114f30008a08054c501635c8006,
  0x80123113dd9c804408fe940028080003b080015d0fa35d001227aa28000624b64c00920801fe1000f28808408f584f00004081607804800008a3ae70045c08211df0001e881060819ab100012c803c08001a3029b44808c108484005a036998000c0800e8f004910803408488ad0001c8809c02a0300032080025701156c8106080047f02acc0805c13ae88001c08006ad00ecd0803c0800761ba4278806c02c10000140803c0d03072880460800bcf045f248072099964f0000188018082bf270005e880600801625005f8881080802209005418804a0800355005aac80060520e8003c083537100011080700800a63d5f570805c11ba78009407a0d0000c08004ff011c5880b6080b501000764819028580401fe13203002cc089b441000028801e4016cc00660800419004370800c0800c9d0163a8800449d190001a08028f700c77c801e078c4000189f20b000460804c9300230481b0,
  0x801c550b2f7080540800a631be198800a08027b3017934812616912800b627eb24001e08002e308003590101810496080013308003c700bed500080803dab064dbc806076075c014208000fb6ced00802c08001390236d8801808664f1000038803ca79800009a0800dc90d0a1c808a024798002c18eda000181b7fd0007240b4940012188878002208001bb018e1c80fe1c47f8003c807c10009a082bf1f00018c800641ba70005c62fd68000a080010103186c8026080042d016f18800a08019490098ac80600801fa5033f848080085db9300010c80461d0658067a080100f28227481ec08072b301387c8052080214f09d188801e2984f40026034c400048082663f000170803608a40400160800a7540ae98806808027a7000f68804608008cbc936fc801e2c58000024080e8750007f880200e44b80010a3d688000c82e240004a08013c300127c800a8b1ec80012,
  0x8000b50800137088ddd002a080035f00a2d8802c0800ed1003ec0804c08020650dd958804e0800199bb1364800817c62c002208019330039d8805a0800293014cc48030082b897000144801e08348650001c8808a0804b0701262480aa080002f08368082760292340102093e631000010801606b544006e529f18000c419110002e0824839000c54802a08004e1d2ce4080361f3794006c080036d0ff42c813815cccc027e1113500228040cc0000a08028490043ec80360802a130072c0802009c400005e0800907b1800480120800be11ee820800c080187100328880264e72dc003c08038dd0023fc8226b42e3800420c8ea4002c080478700424c80fa08500810000a8801e0801e3d06f654800c083c52f0000fc801a4c86a00016189edc00260800f472fed3880040836e1d00036080b40800815395e088014080045512b8f0805a772154002e080001308002512a5581015c8e35d8005407d52000f8,
  0x80013d63261c8002b415e8000a080191b0bac5480566d0ca8002a6a5b4400720313a0002889ceb000ec0802c690005c880720681ac009a080002b080017506882103980801cb500a9f08114080024b018db8813e08023d502ebac824c0800cf100a76c801608044db00f408802008709800ee080082903075c803c08027350080c48030591ec4001208032d100db308006080107b1303ec80425b9320006c080002908000e30598c90006080481d000354800621a6b000c80271a0001808008ef9d6810803a04af34000c080184300fc9c804a040030007e08a0c7300001c800a08013d9012000815008158930001e0800e8a170c00d689a16804103a8848007801f418009c080069d13c0308030083e25d000530805808000e50102c080140811aa1003ae8800a3f81e4008c09cb4400ae08115a9003cb0807e08020ef00fc4480464a9fe8001e08a95bb00003c817093a6640040,
  0x6532e4018627842002281ecfd0006c0bd118003673c87c0064aeee2c000608180a9000108801481cd30007e0808fad00823480d821e24c000a061350000c5b5468000c08001510114608024080050301f9c8801e0800fd10215ac8014ac15ac00360801357003d58804001a8c8005c0802f83005d708022084eb9b000084806008009f5acd9c48036080386504f3e0801a08000470800059a8109d007203af7800c42952c0006caf5948000e080095f003dc4800a08000bf08000d302eea9008c2ba6e002263e543400a2044c1000ea38c1b4055205b24800cc49038000326dc82c0006082ae5d000190801c0449b8001a083a217000164801e0806e8900425880580800a3900e1d88008080151f004768806408008c3004920804408000e502d238801e057c2c0054045e9c00300802c87003a0c800a0f2d00008c08766c70001188046,
  0x9e5a7400960801003000f70803401ed98004a556dd4000a06d02000421822d4005a0800481450678803608013f300f8f4801a080121f0088b8800a0801a870a8ffc80260e47a80034663f00008a4d50d4016ad5b49800fa08005650cacec80620801edd00076080400800427004b60803022d580002c0801a930097d880060809e6f00134c801608008db008010801a0801b31084f5c8022a43118008a08006a300b96482120887d5500014082461babf401ba08000fb08001f3010bc100e60a498c00280800b231d1e6480246b7024004e082204b0009c080140329c80028b7ac08005c0bbdf0005296cdbc002009d0cc0018080b10500462480604d8b7400b20802a250006a8802404347000a44779c80060afa7e8001608085db00164480deb02da000480576900114c87eb803aa2d448c00540fe8fc0060,
  0x8003a13fe9a080ae024c3c005c0743b4001c0805dc1000e1c8048dd522400720800b150568e081940733b801860b79ec005801e4740212080383500084881f6080090701023c800208000ef0149688010978b28002a07c944003008000b50ace5480c6082f1f1000108809c080ea6d0003f08030080023901c470800808011e730eda0801e08006c54e83ec80180800af3c238f4800608c3a7f0000288036040fcc0088080122900459c803e064f1002c414c788001601b5c400240800aab007524813a076100001246d4940004080066501c86c806036ae8400080801c2703944c8046046068014c080173300dde080c0080dac300056080de02251c01c8080052f002ecc800a2346000068080625f00be1080ee0c44f4003c080588d02c064802a080187d026e98800607b62400860805f57000290806409e1a80060080817f002b9880ea0800251007d4c811c,
  0x80d559008694804408002f50f4e7c803c26d10c01500800b7b01b8e480c00805dd30107848190080067f0ba6e4822a080146f01925080400361b000680808d71004f008030080078d0082a083ba02b61c0042026a980016d5657c002008030d70048f4806405819400425b68f000020800427092f3c80dc0808c1d00345c8006080d8d7000288804a080156700895c801c765714004e9f2940000c4499b80014080023901dd80801c52fe4800600800a310e818880780806caf001f08800817181800885801b8007e08001cf08002f900843d00b4081f29b00023480600b412c0062080092b0dc6d08018033ee0000a0801fb504c7dc802408001d300ff8480020800a6718ec00803a4fce0c00360820e00012080184d0016bc8020083c469000544801cd171bc00300ee65c00de080153d0018d88020bc4b18001009a01b9000018800c0800edb2924d0809608014e305d1748012,
  0x24b950001c08014b1019848800c0800067080006d04c8c10008080016108004c700cad100780800cb901f040801c080160f125bf8812c0800bcb04f5f080980800b6f00fc80800a0800d850e9dcc800e08025b1105d70803c11b168000429e1d000145ae9a8008208070ab0066fc801e0800d3f00577880f03e81580278053c78003c35ec60001605829c006e0800a8500a408803a0c73bc00f2087f0bd00004080c40caa2800020810f1b0001cc802822248c001808003010599948036045798006608003cb080040f008a8500fc0800509034254836c02cdb4002a08018d90017e88008246e4800480801ee3000988805423219000120c1fb40012080001f2a7f88803a08026cb0103a4802c221b34004818673c000a421c98000e01b8fc00362de890003a65cdcc0018080be21002b8c801e024030006208048010084ac81020800acf012458800402d2a0001e,
  0x2d1bc01b208010f325a06081c8043190016685eec4001208001754a33a080440801511071c48808212b6ac00360800f29002ef88042081d5c009208002bd76c4c08004082a18b0006788020080006b029c4880042dbd9000080c8120002e519f0c009608011d103efe8803e3d6f6c011a666938012408b6dbb000060807e121c2c018e0be2e8002a2f00bc000a26fca000200545e00070080dd170027c080180886bed00009080060795fc00741f2674001c0804955021e0480240814e730003e480ae0805fcf003cc0806e01adbc002801a5ec001408031450640ac80400396240200b81e54003608020b10fc680847a17303c005ebed67001460801f9d0f12bc8018085152d00005c80d608000890971b880480802333014bc8801808018df0040f8804208000bf08004ff012fb501200804bcb012cfc804806c6b4005408018eb002c64800e,
  0x5f005c0040b77c1400ce02eb5000422c0ad4002e080370701bf3080a821f3000002080081529246c801608003a10c4bf080200800bdd70861081e0080013900df908540080074b002290808808001d30087c080260807b3700bb64810008003fd13c3a4800222493000040802947005388807808049ab0012188026052ff4001c0800e27014ba4800c080180701ac7c801e080089b0052e08060052e6000b0080107b01870080ba03ef6c00040462b40038042dc400180250cc00420809ff500226080400819ff7000120805a03ebec00242d57e40036080173302e3f880380802e07006c98811808001cd06fa68800c0800185080038f00abc1002008150e3002780806a080006d02b5fc803c0827d4f0006cc800c0aa13c00480844d1f0001d480080808119001b7c802e3a4d6000380a0b100352083ada500015c800608000e901fe0080540802ab901465880080a649800ba02c4bc0088,
  0x8000e5045ba08018448350001208055e700599480440809a910059ec80826929400002080187f03fd0c809408047b1001c5c805a020ee0000c080017500f58884e0080156b05971881d60801b371ee2548016080763300b7308020174f7000541c3318002a771104001208044bd00e930802223202c00120800d21228a08802c080241700e270809a0858b6b000114802c02ff0c00340801343006534807e02c6a00050022d80009a08013691c8e3480060297c0000e1edc9c00a808001b102e3f4800c025f64005e080673100510081087342b0000207e584006c5d71e4042a08394f7000240820c08001bb009ed8804c08001cd08002ab018cf100c2080ce4d0011d480ca08da4bb000018806c08005ad05ca6080f82413f000640802eb101fc988002086a5bf000194800a29b41000380c1ba0000c0486e800462a6bc400901f57a4001a10d038004e,
  0x4766c000c083bdb300061c800c0b7c8c70000048022080a649007470807e08b34ad00002480f8050fbc00e208036cd00594080d22800003c51544c00e08074a70003808210080166d00c620804e619654000608641170000e8802e03816c00e6080f223000190804008004250131d080300800481c9def0804e08351910001a4839208005fb2a82f080a8083fe8100016080100800e59058f80801802f5b0001202100c000c08004550e268c804e18b3e800b6113ad4002e4610d0003c080179514af18802a021c3c043a08002ef012a90802a0898bff00003480060801a4d002e9080823d197c003e09e65000120f2314000a26ca78003e04cbd4000a0800527004e18806004e7f800360dc734001208038d5002418808c24b12000120800af30140bc807808256190000f4802e08003550090308090081ad3b000450825a08006f15908e48084080114500101c800608873050001488034,
  0x147304008e0809a1b00028880b0080470f001978852601e42c00ec029aec000608005c9026c788004080103f008580801a0875115000064812422890c00b01152f4002e0806a3700049880300c4cc8000c9628b00036086762d0001d4808c2e0dcc0114080946d00100c800647c7c800640800053080007f086791003cdb03a80078080368b035b38808c9753b00018080946300062080040801aad005088800e08008c300c46c801c0809e0b00099c80aa021a70002a0907e4001638e770007e08003a1167664809052eda402a80800301006b9c81ea090f39300003080e6080ee67000ea4804028c98c009c0800761003f54805408001990361ec8018055854034a0804ded0019c0802e05157c001207a3400006082d6d700009c802c0876d710000c480362a91f0000c6a2ab8003002b2580010577de800183808f80014787000004e,
  0x179e8c00300800223018d8c80260800af30343a08046080105101a25c80200814aa9001d8c801cac43c4001e080027707f9e080b63e41c4017817732400780800a7b001e24800c08019a3000b04800208b10d1000088804e5829c4000416bc0c003c2c244c001409b14c00060812e1b0003e880823b3f1c0044023d04001009a1d9f00000c80242b24ec00ea04e4e001401cada0021002204001a406869802400800935002ee8800c0800fb3001ea0805802421000567e6afc002409c07c002802b3a4003201f2980004080006b27cf008056080539900035c800c0802c2f0067e4808803addc003c08d73ff000024807a08104ed000140802808058c7009ab0805a08012b9028794801408009eb004c7c80d008033c10062c4802a08008153337e0804801a9d0001208003f5080044f0050dd003208028670339c88004080136727888080180800be102fd30800e,
  0x8009070078a0836a,
]

theorem S0 : RSFrame.seg 52999913000000 52999913998484 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000101141104010455555450400451410551151550555041555550455455455514555555555555454551554411555555155555455455515510555555555414515545555515455451554555555455555545455415515555555515555154551550515555555555451555555555555545555555554555555555555555555555555555555555511455555555555455554555555555555555555555555451555555555555555555555555551555555555555555555555555555555551555555555551555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999912991808 0x0 D0 7597 = true := by decide +kernel

theorem F : RSFrame.finOK 52999913000000 52999914000000 52999913998484 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000101141104010455555450400451410551151550555041555550455455455514555555555555454551554411555555155555455455515510555555555414515545555515455451554555555455555545455415515555555515555154551550515555555555451555555555555545555555554555555555555555555555555555555555511455555555555455554555555555555555555555555451555555555555555555555555551555555555555555555555555555555551555555555551555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999913 * 1000000 ≤ n → n < 52999914 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999913000000 52999912991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999913 <= b) (hhi : b < 52999914) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999913 52999914 RSData.cov b hb hlo hhi
