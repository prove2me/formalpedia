-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999715
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:42:25.002869+00:00
-- url     : https://prove2.me/submissions/d033e6a1-7349-4f61-b3fe-2874e24c63fb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999715. Every even n in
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
  0x3a618006a080349100866481260458b8001212da04007a0804bbb023ba08016247824000608f868004a11adfc001808012471af5248024684194000a0800ffb0062b880140225e0003c08002e723676880820a4f5f500000c80ae2cc62800ce0802d4300065c834e685d3001bc08002830073b8821624e59c000a127a88000e092bcc500002c8006080004303adb0807808019151e61c080720802c770309c48082106908000c0800cc706d2c0807e08006c500db9c805c0f96ac0070a503540032080d0e7003358801004be88003601a15400d80a67ac004e0282f000060905f4001e080063d27586880120803b1b000c3c803208129610022a08046080667301d3c48030080136900477c800c0800971009a8c8084081d41f000b4c804e08002770800295005b39003c14298000080313d0000432d738001808432530000d880240805f09001050963c,
  0x39b980066080095f0e3624802e62eec000182d1f50000c080a58500022880083e32180046420ef401a001de04013c0391bc024e080b303000c2881500944f8004008233b7000a988024500820002a0811317000594824e080017f1a0e3080dc0800c310877688008565c4800a20800f6b647654801c15cbc400120efb9800424113e4002608039e500077880840b5af0004008013eb0062d08048555960001405688800640800295006810806e0c605c00b8a3bc9c001ad08c70002a0d322c00dc0802329000984801208091bb0003c080141b7ad80018080cf550044f887180800035080059506b14900a208010a50b24f48002026a50005a39d48c005413961c005264c71000440800de7096ec8800a08009d90a325480867deb88001e0802795000ea4800c08123df002bf4800a08002efd5ae608026071dac001e,
  0x8013450384d08042080b71300014c800a0900a800a21d09ac00f001efb400b6172768011410006110068e0821c41b40800b4080077901a1408174080199303897880480685b80010114a08005c032050001608010a33e594480023d73c0001ca1eae800244517400014085570f000128804c0a4700021808006fd0214d0800a1aedac0014080029501de0c80180800f0b2e047480221800013c5a9608018081f501000270806008004a33b5050808408009eb00994880a28fea340060080d5910020dc8054080093501af9480fc0800c910ad154803c04c5240374c5e2a401800adbdc0006080039700c178800c0acd0000340801073007488802a4fc9a4001e08022bd1289b880783956880078080061f7cea6880122bc404000216b800006c0803e77020b88801208002090bedfc807c03e64c00360814ecf0019e080360804a230006e48026,
  0x80130d0057b8802a01d9ec001c0801a871a11148012080080f1e9fd8800e08babdb000034805401f8a4009cc3dacc00d6080004f08000b30d2601005c080402b0026988040080c8ef0007c88008080cc8b0004588030080071f0691b880d074cbc80024069450001a01c3f4008e080175d0388e0802a080568300134480180803941000444811a085dddf000168804e47526c000e16a95001060811d0d0020ac80420e2fe004f804c8900038080002905b1c0801e30a064007811e3cc00340860c4000e1dd7d000120cdc6400100800d8d01a33480860804043010940802e0800199013d64820aa6095000024b6a34003c01a77c008808007c301d15481381beff4003e140888001e98287c006c08003c78608e48012132320003c080031d34f0e880225c166c007e080c59f00493880200807c310014c880120800ed500482c8060786a9c008a,
  0x805e450246248054080006b117d14802a2419680008080065b54d4488016789aec000c08009490300e48012024cc0003204e7b4001e4330a000160600240024040d34002c08038c5000a1c80460a3d5800980844fdd00003880ba07c31c0076081c447000b88831208039a701e1bc802408044bd004ac4803c0800185be36ec8008019f7c006436c42c00600e295c031e04008001ca61a404007c080010d013c44801a08004490114408018ce9a10000a0801b3103458480382000005c9581cc0586ec7e4000e080aee90011c0805a080084100a32480060a4a80003408023c9057288803c0c35a00068091bb0d00001080125668c4001e08027b90e1a10802a0801afb156934802e08000c1026ac08026080307d0047bc80cc030e8c00dc163d0400120c5d000012080c29300024c809c086548900023481624bc66006320801e49001d448012,
  0x67cf800307154e8000caa4090002c08011c30045f8801607461c001e08000b384d5f08026080a7c90012c4801632c238003c08002d70558c080180802cad04755080140b2618001c08007bb01c590800804b6e0016292de5402a6193cd000ba0800cb5002edc803c08014750011fc805a1000043216bb080160801fff07d3ac8012080003b08000c708b9e10084797a48002604d44c000418e22c00300814b870008ac805a08004e12310908008090e35b000020800408001c1008f58802a0abc6c0026081e76d0009988070083032f00079880aa10ca540010080390100111c803608011c5073608809c08023a700e100802a81b3940038a5982400520805f630009d88176a158dc00e432356c00520393c00650080111500c9e0801623ccf4001a6de44000420800329542b7c800406f4ec0078036d5c010814897400123a5b1000ae,
  0x8002872b498880e0080e035001d6880347e1920001a08341f300008c801e08025ab0144b08018080121f0025c080640800025080006d1bc28903123269dc0054147f84001a080d2fd000118800a1149b4002029eb1c002e085d9b90000d8800e6656cc000c01dc74004e0e3bd8004c08012af001560809c3e116800d808009ef008a48837410ef10004e080298301b304801211a8f000220800a2100408c801e080006b080033702835100182aba60001408170630013b88018080fb4d0001e88492080930b0119b480a808001eb00797c80160800089080013d5ce00900f6020604008608162550030508058080028d08002b3016801001208000b302634c8038081f0e700016c804621ee20001202697c0056080ac37000170800a0802b6d000eac805c080321d011404825c09f32400860800a63099f80807c08018d9011778808a0800449080059900470500da33ddc000ea43c8dc001251f38804cc3f3ab00024,
  0x221e6c00161517d00018083034d0002408018665c700060085458700015080423a25f400900803cf1000594804808754fd00003c80c008013df045cfc81100ad7ec010c06ea0c00f808023f3000d848190040a4c02c608005150f6ec8807008043250023e8802a1a571c0026080085d005b8880120814f8100085c804e059eb8002e08003b300bc9481aa0840a8002c6466000022030d74000e08000c70420a0804c5708e800482f28a8006e08040870003ac801819aabc00041d3cac002c2433dc00240802c81001afc802406e144015408001bb05ec5c8176071df8005208000970b672483566f07780022081c5a3000a5c803208006d301a1b080640554580006081d6db00009c80500c728c0078082b9690002fc802296484800183b25d800840374d000ae08058c7004a3480060801aab004f0880561a7cdc003a,
  0x800dbd0ae9e081608090a000aa08011e737ebcc845408054f700125481e20807a570006a0809008034bb01e880802e01ed74000e08001df0800251016c290004080058f04da0080240800cfb0618a88078080020904da788078080a5c10028f88020117218001e0800b8900eac480c60800d8d077f50800408006f167add8811a0e979c001a080226700172080c015a1e000a6080082300e9048072080d7a700015080142a2af800581e9588003c0d9620001e08017d5017ebc801e080062f0028c8800c0800ffb006e1080320834c6d0003f4801c01be7c00780802dc7004bb48030621f84005c1de28c04ce255e900016088fec007e03d30800480801471008b38802c02db80003c2a3908000a08002f5064824806c3bcf940014080aabf009454809c01d5cc005a019fe8015a22b60c001869906c002c026bf40132ccbd0801148321c00012,
  0x65c95c019608003a9005268800c08ecb00054080074f00b1488030081ea630000d8800208025730292f4801c080777100eba4806c04f77c006c082192f000354803e152f2000d008006171cb0c08266080078d00e51c80a20801d690a0030800a02121c006003a8cc0036199ef0000602f54400080c988400b422a00c00060dee20000a306444006808759e9000044801e1b5fc000460464f4010e08090af000e2884d0080091d2bf86880ea09173d3000044824a7165b000aa92afa400400863383000054802c08010850015ec800a0306f0005c4c5ab80046080028d05beb48008086c5bd00016c806409969fd00000c8018080448f0056c4800c0801b3705886c80064e5520002c0802ff90479a880421c708c000c022b5c006679bd600058060b10003808001b1953b0080049651a800c008d62f500001880a40f0b300108,
  0x299a640030080071300b4f481c8080893900418481020806b75000350800c08047fb001f58804c080150b065f4080120800301009c84805a08002cf10d238801808016af003108806002cbf800de080013902d7bc803e075f4000d0080010104ae20800c0800175080035b009e2902ba0808321006964809a080024b29a5a0801e0800511245a9c8114085fd4004e0800d130988e08024022638006208a75c90000a4808a080352d0035c0800a5439540036080003d35f040805a08010a300e514806c0c267c0030091884006892ae0c00180807d530039a4823a08000c708002570206610024023df8004c03a200009e026cec00281d9a540002080018d07e310800408001330661c8802c080d1570001f08066080038f1a163480a0021f84001e08000176cb808803e0823ab300012480168baee0002405e03800140516d0005a080a987009fec804e0ac4200084080346900a078803c080006dda52a08426,
  0x80061f0728c880cc0801d7b0039408040126fc0001408017c900914880281a7438005c092d05700001080066acfac006c4c90c4002201cb18000608038050057b4800c080111501449c801e51b8c8002c080008b1404708058225c0000f803bbf00066087af9b00002c80060b0f15d00000880c4064dd00050080189d0078d08078084fa6b0000e08012452624005208216170008588032080138b000e5c805e742b78000608002bd956874805a088261f00004880ea03d764019a74efd0008e389e74002ab259000020080064d07f3c082ce0505ec00426afce0002008000b3086ce08148137430000c0800a934265588014080a28900a3708034080a43b004188800c038df00062686d04000a1b7518001208012af2655fc80083037c400360802303004f28801c0fdf20006c08002390644e8804a0d7aa401c80e571400c0,
  0x8001e70399f080720801d3504c104809693780000240801df900247880182f12b800b60b8744007cacce3c003608001fd009558808007d3980090082a11300017880d60567540020080c4bb00026c806612b4e00030080222506dd80800c0805c4b026e88838a08002c52bb3a4847a0801d3f0f6f2080600712a00046080d2e900038480481ba26c00120807beb0005a08054ac5f180032080029504b97c80041ef68400180800d810666b480240491dc001854d59c001408015f70064fc802e08008ad011ca0801ea602e400c8080081507195c804001ba5c0024080098501014c805aa65408021cb350e00002113f1400520819e7d0000d881b0082591f0000d8801a080029300aa14801e080d283000488805408013ff001e80802433cea805263c8a240056080005908000f10c0d4100061451a400180804adb0011a4800a0800955006390806208028ed00064c802a,
  0x487de8001460c310001608002a50a8c6c802c0c71e400360842d370000408094c950b8002c27a0c001c6080954b00020480360d8c78004e08004cd036eac803c0805f11000bf480080821d3f0000f4802e39bb68015c080217d0035108212080018d0276ac838e08059030288f08014215438001e0800727010a9c8076035e800008081f29b000b50808401a7980040080048b4c4ad8805a077bbc005a080389900a680800e0cacf65000004800a8c7450002408001070447a880269abd2400480bd1311000004800a0812c2f0011b8813e080881f00834c80b008184c30010e481600810c9f001e3c800e0800755002420803c080d6e1004d9881a4080108501e7a082561e2fdc007e3e96e8016a14da84003a0800067078f908050080037372019080040f36a8005c0804729021d30802854960000b0080595d00dca080a008001070bd420804419ece8001e466ba40046,
  0x3fde4001e08024fb01b9b080b4726c98003a03c81c0096089bdfb0000d88006080854b0015e4801a01c258007e022ed40250041c640030a3634400c2088995f0000588058080070900c2e88050ac72a8020a95db2c00960801dd7057398804e03effc01c820ce3c00d201d5e8009a080008908002b3025ee5005a1dc8e000060800cb38773bc80f047b37400203eefcc00460802fa5001248801208008dd132d5c800c08022a300e844801e08010a30177f0803c670ae8008c080bd59000820810e080008b02d7e482ce08002659cc438805008003a1070ce880520800aed01ec6c80b408009eb0fd05c80121751e8001e080013d080050302c37d000c0ec25c005a673ef0003c0804603000ca8800e7b6d2401000800049032c1c800e0800679d6ac20812c0562d8015a08000c107b96c806e1682f8012c0666200052080059900504c800c082c72b00075c80c6,
  0x80035b0d6d78806a0801c13034944805079298c00223defc000060ad13c02e4080013317635c81ba080130d011aa882a20809de700a814800a080044503a26080628a822400be4bd860003e4d1e0c0058080366d0096848074563ce40042081514f002c48802e06bb5c00023389d800b408016a900bc0080a20800db70695bc803a08012af016908804e080125f007e54801ec12a5000480803e65000f608080345260000408b48b7000018802c12fc80003608008292a618487a80212040002080013703524080240803dab0020f8800a3e9004001e08000830c8f28802a0d15bc004e08002570336a8803e8518ac015a037e780036082cbcf00090c800622a610003e8cd214006458d3c4002a09340e900001880020dd92c009c45813400040839f400329aa6b000065e3634004e0814b190031a8802823afd80056,
  0x523ac0024c0835880148080013d080074b01669900e00457a80004055b30009059f91000300802ff9020490802a080b32700062480120801247041988806c0800dab004200805c0803fcd0369e8800c08001eb044b3080460813ad70000e4806e08006b906ad9880960805bc9013184804c21de840048080035f08004250184d500540800dbd0099e4807208a4d07000048823408003f1006a8080380288b000061f3a3c004c080037346959c81b8097dec00be180000b08000674b258100300800161028c2080028d2854007201a66800d20800833011f8c822cb0e44c000e080064100bb60804c0898623000078804e1c9884008608004fd0bb9a080280802cff000db0805008174a1000170801e162f14004608017f5004f68808c08001af08002dd035c91011e0df1f40014602c9c000403d314006e8d91d8000a080ede5005a54808c08a73ef00004480249d1614000a09d2c0003c08009ef0effe88068,
  0x804f7b00030882e049a7a8002c02a7d00076a0c5e4002a45441000480805567014700809208066b901d59c81ce1a36c003ae045734000408003972e40348006083560500033080060800b8902cfc4802c0a5afc002e02445000660803d0d007284802027e7a400060800f17370a788012379f6c008e0837b1100007880a4daba3000c40800359080045d00d909000c08000b308000e944e1d1007e080052700abb48032080285b001f308022085d46d0000e48008dc9bdc01020801271011c68866c080059f009040806a0813ceb0003e4812eb225f00040650cd00014b259e800460897f9d00002480320393f8004e08005770f362c801c08bafd300003c800802ceb4000402f694003208005151c032880600abfc8005e08079cd000f84800c080080f01484480240800a990024cc80ae080001f08001376484b1003640d34c002c145aec00340804c570176648140031e4c01c2,
  0x800577006414800e08076b700c1d08022146d6c004a1a0df8000649310c003408001fd01fb6c8230165b5c004e9983a80022b1584400120803acd000780802a03f9b400260800a8501b3a08076080338300147c802c278d94000608e80970000108024086d680090080950900c2c8802a270b14003002cf3c000a080023b05e260801425c058000a081e4250019ec803c080017500bf1c800c1ed584001e0331f802640801da502fa908020080b683001210816e080023b007f94820a069860001e06221c0028080763f000a7481e6b8c2d801da7e513c009845f26c004608042430049f88008080015d00fb088034342120003c08007eb01bd08800e0811a23003ac480240802add0052f4802802e83c001e0808c5d002e3880081b7f58000c038c50000696d4e4002808198cb000ec480183d63ec00968be0d800f8,
  0x800fd90ade3c8004087e353000084804a080052f003388805a0991340012019f00005a080434f00265c801e08000351ab3f080645f0f280012081d1fb001adc800e0ada38000c0827af9000890800a5cef5c003c08005ad003ef48026023498009c190a2000b40414f8010812ebb800c608339cb0002bc84c211c0f8012c0814731001a00803c0802e2d0038d881a4080f2db000ac0800438bb78000c3fb220000608000830800551048775000e6978e80088080002b080013345e4a9001e080123734cd9480544d5cd4008c08114df0020a4800a865d280030080006508000d30266b9005c08dad47000040800408068590082388024059af0007808085db00198080500801d210048a080d60801ab1031cec802c088d6d10000a48024131fbc00040800f0d055c2c803e080031d00d090801e29f384001c856f440008b040dc017e0db0f003ea09629ef00000c826001f5340058,
  0x80ea7100016880b4159c30001e080f87b0005dc8018080e453000a448038080fb2f00026c807c0da3dc0050080026b00f9d4804e08000a70a95e080de596594027c08011630026fc857a080c88003208030b903832c8006080771b00b728802a0828223000104800a08003730050a08036de0b64001a0800301080051b0053c10012d02854005e0f08a0003008046c904c680808a0866dc10002348024080540d0016d4805008038050012a480401d3f7c004813275c001e080037700c648802a2c292c003e08009851022d88042cd7b34004608009430073c880980800fef039da8803435c040002611535400b2082c0230004b080360800eef04584c802c080ceb7005b4c8036085b6150001a08208080265302e29083300613b003720804e4f00981c80ea08085eb001d2880606f48480008787ee8000c077c9000300869293000110800c59990800540803fdd052630801c081598f0004988002,
  0x8001f3080c4082523a604400140d7c74002a08005f301e6e08018080089f003230801e0802383013f0c804c08013f30142bc8062bd90f800420d7eac00040af56c0032c73e2800060284b400041282bc00488110140078080015bb9ccc4802a043e00008408001b1334b48813299107400c804a45c0022080003b6c4a408062080f3c10002748012627f2800040800649009450806201e43400ca04fab8024c01b7e0020608113ab00085c81ba0f2520002003b320014e02badc000e053a08001e6eebec00300504740012088c49d000038800410d1600050941f000034080121f0036188042063894006e080259d04df0880ee411bf400060800481072d50804a08026b30116cc80183d2f6400c601db00003008055b10003a080c408000fbd4e368802c5d47c0002a0802c39003124800a,
  0x8009c705322480fa96003000440246f80276025b340028d95c9c00300a9f7a100000c803820bf24002209758d9000018806610e99c004a08186a300014882ca17b054001eb753d800040c27c000122c9fac0048076224003c080097101d5bc80848530bc0014080280302020480780800d4f3b0dd482ac0804db3038774813c02fd6c001e16e31800140800abd39d040803a080076d00303c805a080005302b15880420802f4b04d064802c08003773665e48178023694009c0801541000bdc800e08142800100802a010009a8800603582c000c080006d080009705537500209bb8ac015025527400340f14ac00140801ec50aedfc80285285ac009e13193800e80567d800063fae84001e08001150433e0801808261a70001b0802a0804e2b00b0ac80ea080006b08003f10a1329006e086d08b00002c811a0804025000d4880540800dbd015a3083e8,
  0x80c1cd00060080082b7e1000840806f8300ab8880522249c400a819569c0146080c24b004d1880900808ed30059a880420500bc01da080044f05a1d0803a8c8df4001208003050e3a18803c08000a713860080f0080051b09d920807e08006d30c294c800854bb34001c073e2400a8080184300519c8020173fa40034080591b0002ac841a9ffbd000260fee84001c0355bc00c80de07c001e08036110031a0807c08020b1004518805c0cfb500088080ada5005be08012141894032608122ab0001708028080085f0037e080060805fcf0005648032a35e30003a080094f0028d48054080e8310002dc800208006170026f0811408008237f7b28804e080254300b7c481bc08005156de97c8030241a44021c08001f7008da48124080343700183c8002040810009a080631700174c8006b046f000620827be3000dc4802808000f101941c80500807321007c94802808182330001d48014,
  0x8022310037f8807e080024105f94c804e08008dd27a4d08036080975d001e9c827e0800a8b00a5c8801e080250711b78c8054080296f0005bc8004025374004a01f1d80244080da8d00072080fc4328b8001e08003d7005304802609620d700002080060988cc00340801a4d001374802009304c00481a312c00768e0d1000c008009490111908348080177700e5e081320b9a3c000e0800e5d005620801808003a9005b7080042383c80030080440b000e88800e05bb4c0006080015b00cee080360800dff57b46480640832c7d0005c4800e13e050000c090b78001c0801367000fc0807405eb980424080048b1463d0809e087a3ef00003480101f2edc004a08008cb0035e080060812b990006d4800c08003012238648022080195103d0c880620ba8985000004800a081831f000120804208002950069cc80200800e3b001c0c800c080035f01937c802e0957f67000018800c08038cf006bd0802c08bf003000088801c,
  0x806b5f00cf4480d0081065500033c8006195fa8000886766800580800805001c9881e81767580060080b1b30001a882f40800a7f01c0c081ec0532a8000a080041b23bca48030210c3c004a080079d16646080600801421000e608016657e7c007804c0440012080013d3721208032030aac00ee0cc1e0006008003d15ee060805608003f10b561c800a08003599124e08020080008b07e02080100800821001ec0804a080229104643c81ea0558a8004e17e314015652ca70000608016190088bc800c02e73400140800e8740ba6481080802a89001b6480540ee06400a60ecc40000e05c96c017e08193fd000258800c08009050315f080b657f764019e2b30e802c80d1f88003e0802b97013b2c80244f177400160800fad0073c88036080195b002c64804a0802a730b5a98803607db24000608000358275908010083565d000090803cb468b80078,
  0xd1d34007606673800081c1798014ad50adc001002bb0c00cc0e36c402b808c492700002480260810b61003350801e0822ae100031c8030046b04001262483000182d4be0002a5a54140006080002f08001c120a801002aa5d5ec000c08047cb01f2dc806c0805e2100c8bc8024083c6290003f480ae112b680088080750701960880b608023f901052c806c0802a97002cd4802ea560780042085dc3d0000b48048028e0c00aa0800cb5024b0082b80800f2504acf0807808008bf27c2608004080021d124ba8800c08001c9015780803c08014bd0023b8801a080521b0026d48124b5fefc0014080130d001fac826208000534823a08014080264b009e0881660800b997659e4804e0800a93841a108018080a397002a60801208002f95bb7ec80a44dded401860800c0b0032f8808a1f92f4003a5bd2e0004809bd90001e080064907d034806c0ac5e4000c0806d270004d48080,
  0x80991f00739480ba08004a3004ef8802802bba8003e0351c4005e080bc03008f10809e0801c9900699481480809e9500288c803e175018002808005770048d88014045df00028080625101362086680808b91000bf0806c0800301007058803a01ecb4007e2134980128081985f00219880041233900030080350901bab0801a0800623011854806094d38c001c08238e500090c8060080011b0800125063ffd0002080032b0c3e6080640800d870072d8809008006f79b0a188068082c6a7000238804094687800b60801a8916313c801808259d90002148070080b3ed0001a4804a0815ef900234880223381cc00c008001c10119f4826608363f7000098816e01dca400ca0800f1702c5c8800608096ef001b2481320806109002cb8803249e854003c541ef4001813d8fc0034044a8400140801357017c8c80641e5ba4000208000a7174700813608032cf087e94830c0806791006bf4800c0800b2d0047648008,
  0x807b77004814800a08901bd0000c080e60801163406b1c80182db134002e1c633800201feed8008408004b104906080120edbd4021c2bd7d40246db8e58007860630800ba0cbd4c002808000530b43e4805a08060f5000570803808038d7041260800a08008bd12f1a48012072168004e3b5d1c00c017f49c004e0810795005910802c6b26d8008803aae8004a081088b00280481da080738500074080ae08001750c370480b2080036d080038f0142810192080004f08001610b32ed00b428455c00620ce950003a198f3c0368080faed005bf48034080280d0079ec802623732800d204c9b400122dddf000c008220850007d08004828d08001e08301c002c08006c5300d3c8022084c9e50000308024080ffef0031f880060803cdd03d1c4804e0801fff03db608014080173300c2988052c57fe4003208010bb00cb90807c293028005008058df01b0988036,
  0x806ca901c4508070105030008603ce5400220c19200012087bd1b0000b480180802beb00480c8014080416b000784801c0e85240048a746fc005a0817245002b0880240800089526b60800837907000520806db1001cd480fe0800751018410805801f5c000d43d4c9800182fc518007e080621700abec8040080580d00d2e480480825595000744800c080e401000b4c803808bba4002a0800a210afa008148800f1001220299e401c69751e000a286f3dc02e408019cf00178c80c436d56c001e5d10b000300800119041d30800c14ed58007808024bb0603d88030063918002008004bd06b698801653cdcc0006c91890002008005cb018fb0802a0804db1011f248076080019100915081b00800565007f50807a0c3a4e9000004801808011c5001e44802e080566b029d9080ba080011b01edd4801422e3f400d20850f2100005080340b23c8001a,
  0x80de5b00015080501ddeb000a8080060d007c608048080199700683080160801f9d0010d4801808024cd0194f4806008002bd0051b4806c081104d0001d4806608001d30dbed080364b318c00020800fa30380e08018050630005406d738004608002e75cbd6482f42d4d0400e608008530298b88450080016105bb28800a080198101205480180800bfb03129c800857434c003c33d754000a08000b301a748802096f1e800060ecc54002e080031304806080a80403b0003887f8600004080d5fb0040c8805001f13800c61188d4004608011a700186080367cffbc00720523b0008c0775a8007c080003d0800071252e41003004c860005408001cd027b5880080574480064b89c2001ac080010d026cc8804e080c7bd0001e48010095e23100002480cc08020c30951cc805aaaf580000c0804091021a9880540800133080013903f3c1018008000670a4f4082480800d0100653082d0,
  0x81b775000d10802a26dff4005e0321c000ec9800a800040804919039ea080388d71b000303cb87000062eb394008215d980000e221a2c02220800c5b249ca0835808a16bf0000f0842808013070168e0804608018350009e480260800cf7003218802806796800240814ad30001b0803e0339640040074064000e0800409008de8800430e8b0000201f4cc000608001b747a680801c080032927fdc88098242d68006408002e708002ef010591004e019f5c002a325320002a0800a1f005094801ad811a80046092e93300000c811c0802135033ac480480b955c7000004809a0807aa1001fb0802c83bc1800d208015b503007c808e37de98000e44c2ac01c80ac45c06400800611002d5480081b66dc001c04df1c0002080039701e4c0803008860cf0000a08004156fd8006c0800dc9033a80804e080e4d3002c4c801e16f968000c,
  0xd63b40010024aec00380809c5f00439c8010081293b000294802a080205f0a8c6084a40a7328003c0800241079fe082c0080a2790015a081e40803bd70071588072201504001408004e1046d6c8070027c8400120a1da8002008001a3019fa8804e0821bc003057f88c001208001390e9738801e0801a03016e44801e0640d00082269124000212590800120802e850016248082048840004a0808c8900179c8028080add100104480f629241000d2080015d38bb9c8014081348d0019048036c7142800a6080154301e68480a20476580194044d80032808049e700111081aa082832d0008f4805a0241c8000230c8fc009a0b3e5000540800779591558803622a7fc00200833f3700061c803617b810001e08004cf0c1e5c803c01f8ac0006083b2190003b080060c4acc005e080002f0f07988012080793f00da7c800c0698c4000e,
  0x395800054080d6a50039b880640800a13113490808a080021d010efc801208004450811c8806e080141b00a244800a2cc5680026080eeab000494804808005651c195c800c08001c9080038f01dded001e0b30947000008807802a5c800a6080085900fd8c8042083121f000888803008009e30018a8805c0802e010009a0805e25d87401d60802291007168867e0800593014e24800c48abdc000ca8419c005a0801d5d04a068805e08015bb0978b4804a080020b01f4d88016080050b00393c800622dfd000d21750d40008049cfc00700821f6500012c803e08002230800a3d00680100ac09bc16f000018801a0802c35000d84801c0635640018080013353859c80066cae000024b782f800600800a6f05ec6880300802da9000588800c33c4800012080729b00060c803c46971c00060800cfb007f98808c080733d000ec0801e080111500336480be081a7d7000a0880240855c00066080158f000cfc803c0800c5f00cb1c808c,
  0xf2f54002a0803ed70087988010081959d001c98801e08001b704cf2c806e08000f1019960801809377000a605cbd4005a022290002c10e6c801a4786c500024084a68d000118802225671c001a11b9d0001e08028c1009d1c80160812eb100088880920a0f94027c0803daf00a19c80760804b31001da08006080232903d014808408000b3109b54816a080296f0181a88102a6fc0c015608002f504cb9880a00808b090011888044060f40005423c488001c08001c1c32be080f0081d7ad000900800208007130c898480180eb6e4000a080041bac46888036080881900026480480479ac001e08000ef0d3f80804239033c007808000d3080011b291a45016a080788500062880dc0862bed000180801e38541c002a0804255000e70826c0cf15802920805fb300d974818e08007736869d88022080023b31dd2480089fba7c001e02d518003a080102108253c8068084c4830000948042,
  0x80023b00e8bc839808009070078dc813008000f100ff848012082d4c70003f0800ccb22180024080bd5f00177080140752d80012aabcdc0010a1aa8c00420800fbb02b7a0800c08004fd0ecb9880140800bb90026e08010080052701bb408032047a5c003c98276c001808002230be66c8010080d42f005b5c80de08018b901d538838601d564001208007570094e880220804a8100054c806e01db5800ae712c4c0004c907bc00260800f2901c868832408001516d3870801c08003df005fe880622433940118080080545269481167ff1680004080044907b9f0805611acd4000c0800eb7002b34807608001990153008032080130d3e2fdc802a02dde80048032008000a82c3d4003008002ab0dcd3480180800d5522ab74803c96795c0036080108701f230848808002dd20a6e0814e12ee74009c089877100005480920a824800a84fb3b8008228374c0014,
  0x6306c004a080e275000620803408001eb1bed188080081539100038880301b1b3801a2cb076c002a08013d50657c0803c0800101080010d1a60590270302508041a06110400360804c3301069880321982fc002808006837a85e4803806e9d4003608004250c9b68806008016d325a8188006080e09f00010480ea086578003608002390774ec8072557e78002401d680002a081bda90011e48082cf8d48003003e59800140801df901dc60803c0dbc5800160801bef0016bc800206f448003009f8f80028b075e8002c08008ef001d90800661356400301e6db40016572178002c08001612e1c00802208002ef022944805071968c003408000491f548c80e008075890077a4841a056240004217e33c0046080f8a10000f080961ffdc4001208000f1096de080060492fc001a68146000040800dab2804b880620801f0d00c80c8058,
  0x25d140078080102b005e9c81c6080b495001f50818c8d295800f0080016107e978802a02526c00380807fcd000574801e08075b5002db8800472fc3000f8026d400090080132d0011e082ca121dec00340800065105fcc800c080b0cf00512480383613f40004080b729002964807e080abdd0012788024080bb090018908006080c37100774c80500802a2f01f43c809037c2f4010e08004eb3020d8804e08005b3004814801c0b357400305a7f5c0092b5463002ca04e1e40214085048f0000b4801408011a71c4cec802217c6880384080042512bbe080180d36b000c0080010706c1b0800c87f5580002c652fc00241f01e40018044d8c001c03fc9c007a3013100058080d7cb000cc080480801a2f0073b0801e100003b0916148062080139104b7108028080013903d7a08024080c595001a588032080044f01575480282dc92401322899800126,
  0x80005308000df94de510020151bd0002a08008db0020d4802408007ed03b4d48004082b85300054c8006080069d30bc40808c08041ab000a288058704718007a08001391d3e04800a0800c6107e630800e08001258251dc800402c7fc0002364a980028080023b03130880540800e3500f1508008080310300844080160ac3bc000805b74400d04bce0400262291f800480ad7280004081133b0009008024080831b006c4880de08043f10017dc879e08016db0f18c0818608001f754d98c8026080cc9b00863880180808243000238802e08007e174195480205462fc00061006f00018c86de000120807cd500913c80043072fc00140c016fb000004801232187800160802d8900059480421035d8003e0802e6f0038bc801008004259dcadc80f60801dd701e5708032083489d00056c801804d3440036022cf0002a082f36500016c801ebdf6200010080029508002a100b40100985ec8700012,
  0x8040eb0044d080380804c8d0018408078169e1000401b2d90001a099cbc004c047484006208000e30845c0804210000136dc33480180c014c005805b5cc003e0800685005ae08468da4c100018080032bafb2e08006023794009608003f13e550880ae080100f0e2d6c800608045550015408156081278b002e3c80160800cbb04906880860e4b4400de08080230028a080c60801271046b4c800613d158004212ca3c00be04c15800540800edb18be2080261108cc000a08000c7013680800808006cd0d07f0806408002d71c18f8801e08000e33d8ccc8048a39f5c0006c2d8d00060089ef6500003080540800a57418a88801e081412f001ee48048081b3dd0001a48138029bd402360626c002d0ab55a00024331e38007e080010d4947c4803a080172700b53880ec080a5e90022d080a8082bae9000740804608a2a4b000024800629791800d21a2cec002a,
  0x800dc912bb148032086d58b0000a08030269200006408003f1020e08803e080ac7f00026c804008011d1004d4c80ae08001cf2e326080540985980084027bd0022a04b29c0126080089b00535081ba0801d3500ad1c80680800edb03142c800a02f628006e080b5fd00419c804606729000360800e953d4ae4802a0806779001e9080567f100c000cc2e8ec004e08000bf0ca3f0803c08013ff00b6a8801e08287590003ac801608025cf00399080260801c5502bc6480d0129204002c080cc0d0027bc808808024050022a480fe082124d00148081483ab51000e40800ae5010878857c080163d0029708026080158f05558c801808403d900031c805808009ad00993c8030080094901a00480364e9b58005a0805b790014348074080328d00373c800c56bab4002e01bb8800a41818e000068a5794005e080001d080010d153a690048063528002648714400060800097080092f017ad1000a08015cd00525c8036,
  0x800427622f38808c0804be9002c90800608028db00604c80040ca2fc009608039ef02aff0804e0809103005f6480b4080448f00a01480182194bc016408d9dbf00006484320c7cd000040816465000be8800e080094900190480240c3d0400220260a0006004f0e000020825dc00460800359005af0802a08069c1008154800c01d91c004208005cf00fd208008080013900ba10804c2a95e8007e176844008a080022d024d98805408000290abb408008389e100016080006108001b10707f500740801a05001a1482b808017bf00149c810208011473e855880960903aed00001c851601d2d0000a080016701b7a480140800bdd6a06dc802408008bf0037dc803408037070030248012080bbb1006cc08014154f28003a080028117556c80422261a000060803ebd004fec80120585f00002090ded3000014801e080876b000230807612e7e4000c2a9f5400aa098286300002880042f18d00006,
  0x801a51001b8c801e080293f004630827c08c63803c001fbe800a20816dc500139c812c08001e70aafb48018045104000a088308f00004880540d69b0001e08006410d13f4804808001150800469010b6d000ca618ec00a208525c500004880360806be101a6048096458eb0001427b94800280809c65001d5880381f6e380036087af4500010c802a080729b0003e880820803bf500d5fc802a08002ab007d10807808001a308007bb00c781000c0809ded0014888038080023304215880940806c910047d0804202f934006c053b2c003e080582b0044f88202aa394c05a208005d5004c90800a37bc0c000e550480003c0800a1338dfc88004709b00000c080016f034e1880200d5418000602429c00240429ac002e0803e63007e18802c069a60017a08014a1001cb4801e107d70003c0348680006081053d00313c808208809290000a88018080050b16e528804e0800d8d02cb14802a,
  0x80025702999080066c007400b808008f501511480c80822b13000994808e039eb800788487a8004a0810363002c4480041b1ecc0002117038000aa72e0c006208005a702e7008016080059f003804802a07de80000808003df08004a30050f100a03a04d0003008007c9006570801a31f7fc00944f5c2401e60811593000498804808001cf820b1880c608001370e15ac83ba0ef5980122040154001e080385f00d478802a080850d004304800a0801bef01ccb0801a08000bf1292248016080285b00ec10829a05cacc00560800161054170802402d5780012080004728ad44800608d4647000088805801edc80008896278002208002ab05a57c800e074cd8001e0800a630040b4806008f49b700002c805e080130d0019e0802a318684003c08000591a4a8c801408011e70021ac800c08029ed0006ac80340800821001d94805a08003df0111d8800e081f6eb0016c480c4258cb40134,
  0x190da00030080a9bb0074408080080febd0001c0827c1824e8007608011a51d99ac8006080010f224c108050acba90007c080213503da28801425ec5000a66c8dcc002a08002b3077b50805c08009a90e4ff88150080075502df0882682210b800260801d090189ec8058080078b4242e4802c18324401b4468da400bc02582c0016080007f08000835025a90012081b4f1000084802c080050308006d30053b500162693400026080116f007084806c08133bd00026c8030cb8654011e02b68001da08000c50592ec800e080017511497080480802d1d01256080301ecac0000a12e124000808084cd000fdc808e6c2e80000ccf4f98010a0800f5904fcf4808a5f0bc000160497dc009608059d100c648816aa9715c0046486bb8000c0ad730001a080708d0003ac80160804ad50034b0801e90e514025808003376762fc815e08266f50000f8822e02c59c013e,
  0x80131904b7148074283ab4000a0305a0001e40bd14003008005bf0654cc8038625edc03c0081ac0b00022480222415f000062d569400427bf3c000080815a0f00095083ae695c9c018a05bbc0000c068f88001215617400600753fc00120803847026a6080080800517181910801e51384400285ac2c400325042e0001808009ad010b50800a0803c5b00d77c801888662c003e0bf630003c080060d0f5e88801608007cf056d8480060800305007c8080208717c001300800907002be0802608014d50567f483b2080069d011130807408087b30029488012085a09500016c800c40cc0400d01436ac003e280010024c0812479000298813808001150132f880c408164f5001860804e080142f000ccc808467b4d400680679f40046087f7f3000120802c024e68001e08004a9006044800a080033b08006d30089b900660817f830008ac8066,
  0x229c000c0080041b039ec0800a11706c0056126a0000b80b6010001a0819d2700226c800ca856ec00040800bc330e43c80302aaac40002396298005e080008b08001f718957d010e08004a9553b00815e08000490800061036e2d028e075da80010a3c638002008b16b300002880340800a8b00af208012093f6fd00003c807a083441100068880120800fa10d618c8064080018d00d9448044426dc4001608006b901696880a2020c1c00240b39f401e207b958001608a504000804a4340052c1438800c088f6c8007208003350046748042080028149a73080740800fd90185d88414837f800058026a30002a559884002c10a54c000a492e7000140819e2300230881560801bd101bbd4814a10317801ec2a7e10002e5d05f400020947f000ca2057dc00306168cc001e74e8c0000e0581b40004,
  0x1af1401000814c6f00137480980b8c0c007e08254f5000dd080a20808c9f00321480760336c0023c0800cbb00219880b469d660000a479b2c002c08199bb00074c801e0b2988000a0801c8101aa0c801e25aef8004a080125f00325c8040080220300509480020801459067f1083c00800bcf574490800446de38002008198fd0014c88018080f0470026a8801822d25800ae0801223003104802a082277b000568801008009711230188012619c14004808007c300210c800c0800655211cec803e04c5700004080060d0155e880060459b400cc08002e30151a4801842a7c400a208011a7008370801e080085326004c80080349dc00420803ee1011060807e080011b0a60848082080c9b5001ce081ca360bfc006408023e308e6ec8084082263f00009c8014c3dd5c008808062d500030c801401e5b4003a0800013080003d2b9f690282d9911c0002080127d40cee0806c0448b801a4,
  0x80011500d88480120803b530014a0801e08071db003354801410525c000a080040f17cb688020c95cc8002a0828c6f00043c80060802f4b00692880820856bbd00003c802604785800047bc810001208006c50c27cc80201f2d6c001e08011ab014290802408007cd0429e8808842ffd8004208038650048e4826c081b0b3001d7480e808000ef38633482600800b8d04e41c80e401af8c001e0803db50402f88066cde844002a1378e802f40800b7b087b808010080a111002820800e08001eb080047f01af3d004c50cd6c0026080fe8f0003e0801c6c1a880030ca1d4800240801b411eb580803808107ab001a9080226643bc001e08002f901e1b0801e08023dd0050ac804208012b518b550811a0803995023e8c800208064490077f8800403c03000f2080059f005dd4832e40fef00006080b5ab000d5c801e0842979000078800ec52a2c00226e1708003c080bac100243080c008008ef014730804a,
  0x8000ef0b85fc804a08012df02af70802e082d1c002008f03fb000014804e2f5e9800481954d8000a080038f009b6480720a995000a8080636d000ba080f0080002516a400815c09c4c8008008002ab07f538804204174c005a080129700119080120558ec00061b44e000240822021000ad8801819f5e80196080269f00129c830608051e3036ff082340c2d78001e0800f250c16a480020b2058003008026f5004778800c09db697000010803608633f1000044803c0875023000074802e4c371000e00ac3300018190ee000662199c400240804be5002f44803a8040180020080184d0056188004082cf87000930803c080015104ffc8801a069d3400360800b2d8c98788096084f59b0000348046080122908ff40808c08006bb5927f8800450c52001e051be2004b60800277029d84808c948b0c003015af8400e80800cfb0020ac81b80565fc001c,
  0x80b2c00260800a312200408016080dbf7000624804a3f1180000405c748001a08092c300250c80240808b1300083c803c01b91c00063c87c8002a080804700025480060802ba3017ca8803c037ee0006008000c102b5e0802ebebe64005c4c46e400e40800a3d23f26c817e083e29f00040880202ec568008202fb8c004a03f8b0000c5fa02800340ed2d0001e080575f001c8c80264f4a98009008024790028e8804c08199cf0004b0805408600370000d8800e08206e100049480ae08000f103ca30820e2bf2cc019a080326f07ff00800a080425500122480140336dc0022080227f0b8c808026081268b00060480280478ec00a8081185100360c81e005022c035408000e93b919c802c05311c002e08021a1012138803c080024b02a30080787857300008080f653000400803643e4340034108e04000e0804c790010d080240801e2b017f788022,
  0x801c8d009be0801c08009557e9e5880120801ce101377c8078080094d004c2c801805bbb40038080097700ad5c80343b0f94002401bb1c004232ebc0006e0801c1301493c805a08025f9002510808801e5a000ea0807e4006208053ab003178809402f760003608030b904ba5c829c9d1adc0460080085300356480200539cc00280800b6f001ddc8080169a3c00240821c31000be480180800a39012adc81240800fad005cf4805a08022b70c83b8800813e568001c0800c25028410801e05dad400320800059080006105aeb10030b87150002807fb60000e08008e9003a64801e01b35800f61a519c009a08003970070388170080db43006fb88040045738003201c15c004c61f92c00300f663c00fc080349102e644806e047d38001e09fb9bb0000148064becd64009e0803b5f0055d8808e0880d0b00003c812c0805da9000744846223c520002a,
  0x5ffac003008042b500036c804262de40000601e7a400440800d21051ed4800a0be068003803188800040810549002520803e080e54b00025c80d2080651102638080b208004d50056348012a28f28002a0806f1f001efc80483bce2c004e080013708006a100cd3900740804327033ad0800a08193e700009c8014080188f0035548016080025908002e700fe89000e0d10b40100080008312636c803c0800869001be48030183b64001a0802bf9000b0080541d45f8004602c91c00c00802e9d0491c4800c0804e91000c54801e945f18001a08024670439ac818c0800f3106551c80ba0f0898065408006b900feb0810e6d63fc0012712930002416f178000a0800eb7050bd4803006af44002a08010510f81c0801808001d301971080600800b515ae2b080a81ca100005a019e3c002414b62c00480803c71000b04800205f470001c0820ec900016880080675c80024,
  0x922c470000208028080007102adb0804808005039f8e80804a60eb4c00d20804e0500030880340e24a0003008003a9038580801808001f30274b080204d65d000969b34c40018031fac00640804c57000354800208002875b5dd8801c93f57000f00eaa500072d5df5c0014a2932c00580800305a521fc80540236ac010a080049d017db8857c08137c3000760805e08000f105b524800c0800167080040704167d003646b96000780806db7000cf080ce080124705cddc80e4063a8400160800137101ee0800e04ce1c0004846d14003cae783c000c034b840008080b91d000d64804c61677c00080808d0b001cdc8010bf6e7400660800f2506d3f8805408004b183e3e0800808779000d2080207d0115cc805a08021f50019b8806a0801421007164807808024c500d61480cc08534c7000054802a09f978015e480a7c016e11fe90039c28d7e8000a,
  0x80089f0daf908010086636b0000308014c203c8001e216a840054080023b00a8ec802a056cb0001c08000a75b291880ba080a3310024b4811408075070084b48068080179f00175481e4021fcc00324e0320029a1405340066198f200126096494029a1bd960002a86228c005a080235302399880100919e15000048800c0800061089b2080144a058800460801a7b027894801408006d309766c800a08002570103b08030040a70014007c5d00040080030500eeb0802a92525400240941f2f00003c80182c490c0012080012508003f1010ce1000617dbac005c034a6c013608021b308769080a8080013d0bbf20802402293801700801eef0097d880064d656c00540821497000094801008016c30ac25480720801145002a0080260802c93010964802208002f5c25cb0801223700c01920d1dd800cc51cc90020c196358011408030ef012b9081f8,
  0x800e5700126886940801b250325e080980804919002030800c0800119071eb880420896e410000d480040803bad002b14801208005cf078618800c08001fd00fed080240802ce90786d88024080005308002510685810060080e68d0003c0802a92463c00480800d85498f6c80420830c61000618803e07046c0010084a10700009c80fe038bc000121e808400540893e9900002c8006080d0cd0002f880280309a800146639b0003401c758004e0800c41008124802a1d8fc800327a82a40030081f9a3000a3c8090080092b006c2c802208011a10c5550802a080049d0c4a04812008013ed16b564847a08002c5139398801208019810c645c8026080020b6f6058807c080008308001a3036901004e080055100af74832a101af00024080e663006948805c08006118ba0b08028080028d078b40802c026af8004eacb7fc00520800bb72e198880560454ac000c08002e3080045d00d2ad00103a218c001a61f91000240800737477ae8800c,
  0xc1ca64024601ae3802c4080582b0011d0800e060254002422121c000c080050309c83c8010080958900f714800c08002d700b0f4804e0800b0303e7008020080e521005b408012080027700f43c8004080360700b274803e08496eb0000588004080139d001e3080560a32bc007c63e274001408004490c6efc80be08009ad045c48801e082e139000624801a0800b5711d3c8801e08009770046cc803c0802c69000f94803c080cb65003e14803c3c766c015408410ab0002dc80f805e0e4001e080a7bf0015a0802ad408540028080088300efdc8128080044500ca1c819e0476b002a621b62c00ee0800db707c308801208058a9018954805a23bf50001408074ab002b2880100800871001c68804e274224007a080549d001048807e080b56f003c648004596c4c006008028df04b3fc802c767e6400108c1b1c0036093e7000060800e9b00164480120aad0001d6082acf50000a48006,
  0x3ab834002499e10c00540801e2f01a79c80060806c59000960800c080215f0f4788800268a17c002408016c317a32c807643d970000c0802a6501f6f880a802f3b8000e0c79fe900000480d80eb7b400420822e7d0011388004198150000604d484002c1ebbb40016080007f0bf7c080c608611bf00024c802c080199301727c80be08007cd016c2085660800f07027c9482f208002d70f1830800c080413b038b08804a0801c331d5084801808016330022b480106f07a40006080181d0542b880724c94640008396ff4002408039fb048514803c0800d8d0ffe448150174ca4007601d4d8002008000fb0371c88018081a869000478806608000a7665b84805208002590166c880020802d7107ff9c803a080059540fa7080240803fd300db78804208003df00d92c80601e31ec011a086233f00003082a0080380b0106508008080013900b60080060a540c00521a06d0016a0f13ac010c,
  0x8003010e13c0802a0801bd700165c80560800d2b006d40827a0800f430016ec801a066cc800049d077000265d279400120e1c20009c0800b470224c880220d055401100802849000e9c801e210958000a08008ef2ad014804e0804ded03cd6880503b8358003405e29000f008011830011d081807efed0039e116084000c08009eb0e7d7c80e208005bf06016880240800653222750803c0c9498026c080008914af808018a5bad000660c781c002a08037ab01975080760802659000e4c802008068630036f4801c080394102c1b480683947e400940460bc003c080446501968c8030246a44002a08003a100fd68801408002c549df808048254ab000100a9a10007a080f02f00041c80308c790400b8062ed4003607f920039e494aa4001801e5a400dc09b4e4f00000c824e08029d501a320827a080162500117c80089a522c0040,
  0x80c6130011f0801208d1b4001e063fd00016081bd9d00039c80e608118bb000718804c6c94e0001e08008adb8b12c802003fc4c00b408001bb00c22c806c08035bd064ce48438798b8c03f00801bd1083f4480063b457800364a449c003407b8f4001e080010700f078802a0803cf7005a0c80a206f7e000260355f4002803bf94000608580910000488018337d88000808001bb6c2848801c0800017080007f0f5701002a4d4b9400800842cc1000044808808000c7059ff4803c080049309150c80080800acf003784802e0fc498002a08002a518be7480c2074f2001320450ec021c0d0034003408044ab03d0d4814c0d4a34049ca353fc000e08017230021b0800a098e963000024805008002e30230a4803403771c000e986df800040ec1f0000c08001c101b8288018080011508001a300f3790038501ce8000a08013c3084abc80180808dd3010fbc80ba,
  0x8029d7000c3c800648baf000aa080450500037c804c050acc004e0801163002e0880120800083080014b369d2d044608025cd000b788144080157f0015708432c2a88c002e08008cb048450802a04257c003008027d10e8dc4807a133fa80046236acc002a2b83a800120800265b5548c80200806ebd00041c803461ba2c001a034cd8000a0b043c000219fc700048080cf3b0003a080461b45e400180808bf700039c80ce080ef9b0033c880242501c0001608003b9023acc806e0910a8003a149c040068408484004208ac5003d60eab4c046a3241d0001603cccc000e0802bbd03fd488004080041b08aae080840802345048ac8809c0866a0005a10c7dc00489049a400120800409010e78800c080084172b5e0809218805c00060801e71008450801c08013ed00715880380811f4b000158803c12ebf0000c080006d0640288054,
  0xed0500096801994006c05592404d8080254b05d71482e80802a6b027b34800e5a2dd0003ca90f58006a081167d0017c4805641c008006c12d060001604e87c003c034314000e2e726000063839fc002a69ca4000240803e77014698801002407800321b106c001208000ef03de10801004ff5000020800409030ebc8064abc354002008f18ef00004480160802e0d001c6880389f8198001c08022210d1f7080423e33940056c8b7200046080003508000ef0f882d016a71ddc00046080fd850008dc80b608000a301ac18826a112b34020e08020fb0010f880200800445004da881fe03b984007008004497ce024801a048c580034080046300906080c20841aad00007c80120812e1b0004a880660800a610994dc804c08004fd14a6cc802c098600100001c80220801da5004ed8800c08008a5154aa0804808000bf03f87080061a1c6c0054,
  0x8002810174f8800408007370d32308080080189b00b0b0802a0804b650006c4801c01d7240026080183b091a788048080191b04dba880884406e8001808a110b00001880620627dc0082583c20003e0810b95000be4802402e574000a08e9080038376ca802ec08000e308002590e70c142c40801da7001c98824c080147511c46080780bcb50003602fe74004e671cb80012087c8400847bfad4006e0805a85025ee080dc02a0a8000e080abd300aeac802e080011b02ab70800c082da4f000198806c0800ceb003c00800808007550959308036080024b9d1a04804e0800da31dbc588030082af790004e8811a08007570a8ebc802a07d800000c3fcd78000608ea7f1000014800408b3b07000054801e0804efb006d68808c08055ed0053808078080079d5aa090802245ce94003208002c5080045d0113090018080062b2b4348800616c2ac001e080157d0011f08010039150002626dfac005a,
  0xd25f400a402497c00460725a00002091106d000014801c9bf01c0020084cd7b0003ac80841d1efc009cd781bc005e12f1f8001e09c6b4000608005cf009660803e6b70ec00940805a4d011acc82480956ded00001c80e20800283026178831a0800259092df4800c65bdec004605d270006208001154cab6480420f14d8002eafe2ac00620800f0b003d58801c080010119bf908018080377f0009c0806208016ed000ee4800a0805617003dc8800c08000e306303081be083734002a0800119080016726440100640740880092080017f0b0ce480280269ac00329d19e0005213c644003e0816d39002cc0801c08012b30018d88096080152b00daac800802465c005a08009a90797a88022179f3400440800b9902310481b608013ed0372a0821c02414803ac08001079b2dd0809c2461f8003209d9e4011e08ea5800360800dd500180c801a,
  0x8d8d9800107459c800020802923026e04802e0800e571beef8803e08006530274ac80780804e91005ce4804808402fd00004c80166e40000012c76b3c00b683f8d0009a0883a400502aeb0c005408395c003c082366f00011c8264080027700a0ac8010091974002a080153d014c40804412f2c8000408007bb0646508060080007f16c290802c0800089080017b02bad900d06f3888003203566c000a080028d91e18081f49f7c18004808019510009b88042080025100701c8052080305b036c6080f0074d00013e0f4074009e098048004208051070066a48196043f0800f095bde80062aece8400e808000c708001eb0cd7950032080033d00fdc0808a08006a303abf48006080045d01ac608028084b9cb000270803c78e1a8000e52375400900800823328e4c81660800b3f02d69081d008002cf6c6d70803c0d2a18004601f58401021c1e08011a,
  0x1a82e40006080041912b08880c8080badd0002f8801608005ad00d98c807e0809e95003720800cd8c228004a080179f000af4803a9fd20001b0080021d058aa08240048c600098080010f07ad70803a07df64005c0803fdd00126480100d128c001a08025d90035b08072140ca400420a5ea80004649200004aac44f400a84c19a401c60800815460ad0829c04e56800243393500042080684d00368c802e080003b080015b082d71003008030e5000990806608074390003fc802c0801615002944801e13963000180801d090025c080100801c550dae20803052d9400098924bb000244a954800160330fc0002435248004c026e8000bc0800a3100222881ba03044401d008000fb1190148030080a9c1007f2480c00800269005edc80101e1be400481aca9c002a0800161032bb084c22acb4c0062080016f2ce04880700eeb480020,
  0x80ab4d000cb88144087d387000070811408124450030b881ae74c8d4048e080494502503080580800083319680802a080098502bc8c800c08005d5070e9c802408008231e3cfc804a11ca0800300800139034c88801208002510285748042041590000a080085d02dda4800608007e1029e5080a8080051700b340800e080004f08002231b42c50010218cc4001a09a7f0009c081920100048880520801613005e5c805cd693e4002408001c102446480824f047000840804de1003828803c080ddcf0026d08042080148d003d4480d20cb178000e08a8e1b000044806408043ed017ff4804e082009f00016880e04790980090038318031208040910004948054272f240024078e6c003c03f4ac012008396310000bc801e0919a00028080119b10b27080f807dd20023e0afecc00ea054cf0000c080017f080027708b3f9000208003d104f304801e0805aa1000dd8807608000d308001750a57bd001408011154454448040,
  0x55438024c1983a0034e17075c001008000c1057594807208002b303528080bc08024fb020ea882920882f930000b4803c0800239006b1c805408000e9031824800e083d2800060800b03001e04802487763400e8080097102055c80440932241000014803aa18098000e0800f5b007c0c8016081842700024080380711b0004011e830000603780c002ad13370003c08003fd023448813208002bd06294c802c08000df0507dc809408000bf643764803c08035b700396c854e08015c50ce480825002bf2000320be99c002208005ad05aeb880aa08006d30098848012483ac00006080187d00117480607e484c009008001f7a5ee04801602e5180002c5cd74008204f020002435c8f8003c080017b08001851162e1000208001af080020b04a1dd001608005770063908012080004903be5c80fc5521a4000808030b900053c80b20275a00014268e0800f00a50880060,
  0x8008214289cc803020058400160a4040000608001f3935a6c803208483bf000410801c0ef0b80006081381100015c805a080af1300037880780288d80026080c4f7002444800a02b878001a26fa2c003483f004001408011270f34e4804e0982a80054077980003a116afc002a080c3ef0006a8800603e3c4008c09dd5400c408013451683b48212076f180064080033503e22080243c5c5800a208000ef2488ec81e208023bf0122b082b2080253d005eac82740e2044002a37b990005608052810036ec800419c32c000e414ee000040800b5d001c68807e5562540020080043f0d8bbc802208710330001988008080031d080033700ba29001c08003cb15b670805007fc10003c080059f00d318803408026150007b080140800d21746fc8803a08046e50043bc80140800d2b005a64800a046488003e080599f000a84801e08003710c2780807008108730002a08074,
  0xcb6100078080094f0fd5c080689d83b00006acc40c02080bbe54000e08000df08004ff044af900289b3568002408001b7009f608036085d4790001ec802c03394400100801d1b000da4809601cd100026102bcc000c0801ad5004a2c80400a2be0900000c8002080675b001018805a0837b6b00067c80160804fdb01279880d2080745d00035482b81a709c048c08013af004044801a09ec3800400802b1300349880c8080006706c988803a08002e3080071300576d00323800002bd0c22c06c0542a800420801a17006034800a0557100062080062b00467c801608000670501608030080038f009cc080a8497cd00020080038b02771080280be7a0004808004bd1e74d0800e08039830162148036080266f0637d8806c080006108000976c5e310018080276b0007c08060184e8000de08001cd013f948268081666d000e34833e5bc5b8019208025b1001dec804808b65cf00002c803a024db00096081a0a50000b4802c,
  0x1a2e0801300800d8d380f5880900800137079848801a04b25c00120801525002b60803a08080d70040ec80500802c81001c0c80340809feb002ed481f208000713f1740804e080221b001c8c804a09057c7000010806c0800757b114a8805808005d500c768800e09092e300003480780cc28400281f8744012c026cac05880808ec70016ec800e3940d8004203e8ac005a9d9430000608012470f99ec80360800515023d388024080f5350038f0802408000959147b880163c54fc0024168b64004803f3cc00122ea4c0001a080797300596c8010079a7c0044080b10500248c805208079570012c0809e0620b4004208002095ca9808058080d39700063080961c70ac0188082fabb000224801008016af000d5c80365f35f8000e1a968c005408002b32a64dc810608135a9000a68820c02f0200180080824f0037608096080020b0656b4815c0800257da29c480280b5c5c001e,
  0x3423780002972a7c00b8084509100006c802a0802e1f01ee1080180800199af6c808006a5ef4c00320800161025990801808029e300a4e0801e40d4940046209a780054080c71900081080840cf0a801442630a0004479014801de08046450092f48012080c8f9005da880900862ad10001f885d02ba598000e08005d10099dc804e08038330178008028080004f253ef08020080050b00cc50805e08015f70018e480060801feb108f7880329ec5fc0042080035f0328c08030292f6000480801fb500325080b2121d340014b1640c00520800bb704c4a08036080a88f000264801ad49e000064080003d08000ef30e50900020801d75012884802e0804b3b0009a8801808004ff0d5fa8826c60745000f6080038f01c8748358080028d0f5bec806c080b22d0004d4803208003fb1072e880d804496800e821e9b800bc0815c0d0025008016040074001e082ee6700007880087c01a80048,
  0x80e5250006f4801e07daa004bc0cb30802280800709cc866880100800bcb03d608800c3b8860001e084f555000084809e080015d0719f8803028d66800280801bf70941b880480800b937dce68804e082663f000084802c02396c002e0809e23000198801e080563900086480cc0cbf9401c20800f0706cf00800252a95c00109fb154000e0801b2500e2c08060080004f08000671f5e01000a0810f1b00300c804e025c50000e0c83bc008408322970000ec803a08000b34e08e880426467f4009608d703b000048806608011ab14c97c830629c4f00108dbd4a0005a080028d1dc1548068095444002e0808587000540800e080927d001b04808208005ab0102608032080548f0056b48006099ef0005408050a100030880f00800425013e5883cc84b9f000540321e80024375b20002201a19c000c099c3c0012027de0002008a37a70000a080180835479000070801c,
  0x1309c40040c67a7c0018081188100129c803c67658400de080005307d4c08044485d880058080002f393ac8802a080743f000ad4803c08041bd00b88c8032080004308000830e0eb9005201bfb400300664ec0078048924011a0800eef0554708056080002508001bb28ed950096ae7018001c08004c7006a208020080014b00b36080360800b9300a82c804e03899800062c210c00907ed144002a082b5ef000278806c0e7100006a082f59300072c83720800fbb39d0c8831408001eb1955e080160a2e7c000e11ade80006080ab7300696480820808341007968801e08016e5008bec8044080023319a8f4802208194570000c0805008002a519b9e0816e109c4c00060410080040080015d00b14880502d8d5800220806ceb00780c803804fb7c0046080062faba2a8800ed66c9c00240800aed00b26480ba0800a39016900803617c56c007008001d30ea024802a0802fc3000de08062,
  0x8ff8c0046080135715b3d0803c0801087165b58801408001750a4030802a03b1140012080013701c9d88006063814002e0d2ff000020805c29000d24804c098fdc001831422c005a3377d0008c082957b000158803c1ac8a0004831621000040814c75001728802c076330000640d984007e0a0428f00000880cc0809bb7003310801e0457dc002a080042d1ce440800c060e08000a5a423c00260801ae3006428809602f4f400900802b6f054c4480c608023b101a99081c808112690008e080400802c9f007b60801e08670c300018c81fa0a2e5001b0040010012008000c108000e90301f1006408000a3043cf880600800b57045f18801208019ab0fee44802608003f509710880040842c5f000150801ece0f6400080be912f000004802a0801bd7000d10804024c87000483b772000620bc2e4002ed82dc0035c03def801d2080004f080011b1ba4f500e0,
  0x8084230067e080080800a7f003110814e080059f0571148602080133700481080120806989000d0c800a08009079d0788800238353c0042085b7b9000070800402ed580008a1e168002802b27800120800bf576d22c805a0258300066024fcc00128ec140003808007b5db403080884356c00062089adc3000044805469ae34003a08001f7023be0801e1d379c006608009a9019ae8805008034a5002488808a08000fb9758ec8078080051b1bf54480040e871c007e0803eef000e10804a0804603000d04800a08000f1c8c6588012080010f04cecc801208005270ddf40803e0801f7513f684807e08306c1000358802a0fa834000a08127130005a0809e5eb4b40004080006b02fed4808008023c9001edc8028b6bb240036080179f244c20808012c2e0003002dc8000781800b002440800503178158821008002ef021f7883364672740012080810d00028880560806a4b0044748018,
  0x81eabb000964803c0804859000c34802a08020690033b88016205f740006081b515000810801a08003fd13cad483be0b4c6000140805fcf01b248801608028f700b49c80d2087a49b000048804a080c7670013cc801e1aa448006624b33c0004082c41900009c80180800eb1008fdc80840b20d4002a02f8f8003c08003d101320080240802527014ef8805c08001cf056900801e0812d19002594804e27c778001008050290022988140bf2c48014e0801ad70027fc82de08018df0a08508016120f240054080017f0196d4800208000970f1a6880fa080019916902c8032167600022e7717240106af4088005a0806e3b00a35c803e08013c300c54880e8080268f007d88801a1cdeb4000a0d6830000208a3c8100005c809c17ddac008808000fb01635c801e080002f059e38806220ec7c000a1e5850000621acbc0096080052f3c9e5881dc080002908006410770010064080026501a5c8806c,
  0x3e32c004807f97c00d204114000280800f1702f0d0805c4bde68002e094c371000024800e081ada3001fc0801013f7a00048080036d08005d1007cb1002602ad7c0066082edb900057880180803f59000548801241c8cc00ee080007f0d1cb88030d4ebd8002a1b3fb40014080421f0024f4819e0801087000dd081a813bba000d803bc10004e09c8f4002403312c00020803d91002918805e080051502cdfc801a0553e8002808009f5014d488020080b91b000368802a0804f25000454800a080033b08be60806e0812dcf0002d480100802ac502d474805a083e50018e81809c000602133800ba037e7400180f520400580804ce1001524806608002a100be98800e04457c0040081bfb5000cfc80060808f8300144080060804ded00032480a433698c007007efcc015801dcbc0120078d6c039408002330800281009a5d0018081a19b0002ac8038,
  0x2df9f40006080f551000128806a0800115013ca48098054904021c44c32c00de08029650017f083660803c11013dcc80f608517df000118808242bdb4005a0819b8f0001e0803c6d792800140800a6100cd00801c08aa2c900001880f20a110eb00001480040dbfcc00185c19cc0024243564006c08ae8bf00005480061d0580000608126f70012cc8038ca5364003c253f3c001e331f3000220804555008a6c80680870d401248176440228080033b0056c480300a6be400980818fd7000094800a0804451012300802008000a308000ad0736c100761468a4002608e286700002880460800133013d1c8014b4887c009a162d2001040879b5f0000888076360b34010abf219802be33dde40016043590002608000ef010c0c80583b529c00540800371297924807e0800025094b90801e0beb24002a080010100e4c08008172850001e,
  0x805a9500046880d808037f7001428800e023b64001803ebc4003c047a34004608000ad1d4108802c08370b10004f08088054d2000f00f3b40006e080586f0174348036028a98004c0800d3d707b208050080003505d140800a0800ae500497480020810ec10020a8808e5d9bf40042057a9800f004dc2803f602609400320805563005ea8829eb49954003808ba3170000a480240804b7700c77c80a008001df00a74c8024080eef1000474802608017b3028010802a08002e7122d5c8004080f521000dbc80080804b4300668c801208002aba5af00802a08048970005a4803c1bb1440082080002f076ad0805a097717500000c806e0800b65016ea0802a0800f170012ec80a025ec9c00060fb4000078037b90010808005fb00b100801402c06800101306c80030131778000e0800685009d848010782dcc003e40eb60000c0803121001a48807802ffd80042,
  0x6a064007c0800d0f002244805a0800ceb0058c8807440b7f0018009044fd00001080ca080078b3b2eb4819e085a8d10000608008038b1000340801777002c2880cc0809527003ab080d2042f2400145e519400160809dc30070088012080010d0e71a480e602345802803a94e8012808002e30c4d48804c47b08000180569d0006853b28000480fccb0002a07f8d4004c02067c0050067f4c007c06f174050c02a574001c55df04002a0801aad00b2088008080544903453880160af7640006080022d03c7808002086ae9500013480580802ec30ad8a4812001fa1c002c080004f03cea48052080358f001cb0831e080052f002b8c800c080335f00c0cc803c34044c000e0800371191648805a035b3c00180c142c008a04ee30001eb4a924009608007090086d88036080c8dd000eb4810c08b99a7000024803e0800e274a44e880a0,
  0xbc32001848b015803fc080903100c060807e0809f910001d48002080a0b500bfe0802a303fdc001e0212b0001e080040f00bf24800a08188750006008080080384700f5008058061bf002480802653001dc0803a080147106a37480780830a6300030c801e28d1600008077e9000420d87e400c671680000480800eb72dca10802e0800125102f84805003938c002a080631d010d208006106ad40024052f34000a08132e900085880380709b800b4080132700cda0803401f908002008008590609088268080014b00ade880686125480096868d84005808001b700e6f480386ab4fc002a0ce108006c07fba002b6088f3510000e4801e080006b0213a8800c08138650013208032546f440078080024b00774480580814959001fbc802a08041ab00f408801e0833a330002c4802c08730f100004480040800d8d0014f480324962880088372888001a,
  0x8011ab008530802a68dd3c0016080b11d0008d08092866fbc0066256480003c02c7b800340f9de000020815fa3000c748004080510d0050f4802a02db40009e0800925001d2c804608258f100019880ea0800dff733ecc803c1443cc018805fa74003a029c88001408007cd16cb80804c8efde8006801d25800240802be700f850800a080052f1d57ac808608e8b001140b1d65f000008819cbdcdb002460807a9f000b3482600802ba300aa3c801e02b95800225b4cdc00aa0803be30004f0801c0800d010212b8800c0802c410008a080268d236c009401dd6c00120857c190000d88054674a6000025b12cc00540e0e7c00221cd1f0003205b574003008013810c34c48078066b8400be08014e3009d8080e608086f5000514800a08001914c31a08002080577d007d6c800a08005fb121098802008006cdaaae78805e08024d70006e48056,
  0x9cd9c00a8bc87cc00ae1b01d8027c0508300252c1219c00463a9b6000260806e9300b734803a0815ef90001208042419cc4000605a2d0004e0800ce3031df4809018ed9c0042080539f037ef080060804c0f023dcc8008080510b0011a48082080018d05f070827e03a78c002a080ebdf000220810208006a3002f44802808007ed049ee4804a07cf48000a2e99a4001a08038d701f8b0807013593002a0392610003828bd6000de080ab0500a2748184080015106e154800c0871ec007a08009fd014f9080ae080148d069d9c802aada520000a08017230b55cc808008041650129c4800c0800067026d7c801cc98cc40042080998500028880140815493000470803a0fbd3c00140c285402381f640403de0801d99004d5880c81cbe98003c085c90b00014080220a87dad00000c804e0800d8b0043e08020080003d164660800627cacc0012,
  0x80258d0854388004080c371000cf0807a080dda1002d04802e08003e502bd40805c089cfeb0000388030080e3750003e8800a08036d1022d1c800e08042f101ece88010080598000c08152a1001440800808004c7a7fad08090a28e9000b4080052703a918803a01efcc001e0801b4f002e38804408002e30a505080ae131bc4000a3ebf800018c383100098080582d018ce08094021528025a0802cff094f348364240bf40200828304000c0800133080014b00fdc5001e06b9d8000605445400100b105400609e235c001e08036e3002d008014285398009408016d30381f081e00808e51001a70807408023c90471b8802208073610006b480140800de70094cc800408256c001a08009432e4a2080700800d0f016f80808c0800455028898803408000a3091200801e08044d7015d4480f2038ba000460814ee500069c800803581c000a01d250007a08007db00b7bc81302ea7e400d4,
  0x8008dd0039f880280828480080080062b5277c8805e1e67140008024d24009a08006470e1c4881860809f77008454806208024dd000fe880640807ef1001e60807a01f3f4017a08001150800305052d6901320820ab500022c80d20498b003301f08d0007808b440f00002080401526a0001e311d54000e080610f0033c8808808000c701ae08800e786a1c002e0b634000200837fc90002808004040ed8004236c234004a0240a0002210e414003c081c045000084802a08024f5000c308012087482d0000548006080025f170ee0803c0a18c8000e082255300007481540474e40072080024b35e200801e2928e4000606f5e8004a080038f011f8c80580801bc5006edc802a080025900c660800cc5fd480024080a0990003c0800e2246a4006c6cac9c048a08049e501aa4881c808000d3bc4cd882b408009256925408052077db400ae08002cf00aec08014,
  0x81c858007aa0966400360800c2f003088800a0427a400128665200048a9a43000129e5a04000208069f7008218820288af9405b410e854004608003590939f080680803821030a60800a08073ab0084b4800c18a76400360803d430092888002080051504e0348046080044f0082c881040801597002b70800408075e501369880a40801079010de0801008001a30357c08012080016f00e184806267f958009608085510031c4803c08002836bb1ec8034081f9ed00039c801e08003c7004230807a2b9474002e6e604000a408001cf038b788072083a94b0000c480360458d801f00805cc9000a0880920800a9300194c80ae06ff0800cc08001390381b080c40800ed1003c18849e0802be7000c6c800c08025cf0041f4800203103000580816c63001560801a038bdc002aacd488000c08009072ac70080480a8b30001c080b7d30004c8807e045d8c005408025f70b72ac8026,
  0x441848000c08002b3080035f00faf100180802a13002e60801008002870ee980804e081cc03000bac81b20801c2d000880801e1191ec001e08031f7027f6880420489140034080077912a584800c080045504260c8006986d7800680a608800c00524d800cc15a15000c00253f0001c5d442800ba110ba4027e168c280148081d07b001518800c0814ad90000c0801e0800167080037300adc50006090d08f000018803e080e1ef00017c801e0330400052083401b00009c80ec081e440168961e4c016008003130e8ddc800c7cb54c00660800f070146708038080013903d72083520828ca9000a148002280000723f2e8803a0308f4003c0649ec000e5b51900006081b2ed0000dc8052052680004e08000e93834fc805c0801039001bdc81c2028358011a8fe2ac00ea20a2e0007c08003fd4d1d3880120800025160d64807a08007e10042d08034094445b0000188018,
  0x8021f10006cc805417312400d20803b9b004a408018080030500777080180800c31002fa08006235134013805e2540030c0c2940072080433301eae0807420bb0800be083f0530000cc800c098b5c002608026270350d880cc087505f0001c0809624cbbc01184fe86400a8088f2c001e0800dab0061f88138106f680066082465f0007ec81be081421f002c60830408030d1015fd88114dd0fd00020080060708fc508028b4df200086196154002809940450000248026529d1800420801d7d0050cc801608000474fd7d88080080135d09a6a880102f88d8005a358a94001a08002cf354f80800c0802c69006358804804b6280010370c0800265df074001e08052e5006df08034080015b04030885280a5ac800ae0803379005b148080063ee400060801afb00473080b43233d8014e081552900063c801e08000c715a7108044148e080030,
  0x1eb1280010080010108581880664158b40060080061701fbcc80560800685aa39e080b80f32d0004208026f500081c80aa083e0f50000b880ae09da9c0010080e01700051c80e0084aeb700005c8028080018d1a7c9c812e0800e750013108370080006b0d593080780e5560013e031d64001808001cd080033502c24500661736b8001a0818b4d00062c80360826e57000068803c09fc487000010802208013f9009f54800e12bd50004ed3a644001c03c1d400140800bb798d34c8006d64b5800460358440072bbde680086295c7c012ca0ad04023a0801ad502f4a083180e1fb000ea09908c000c084ce83000334805e08000b504d658801a5a1144002808026b30db90c804e082f0a5000af8803e0805f5d01bbfc801c080efc30005c4802cc0ffd4001073eb4c000c080009d080031d018a75001408002ef0bb51c805a3391b8007608002ddbf6d548018071d840030,
  0x8027a7015c6c803e826c90004608024bb0009e48038080015b06a7d48046080013708001511d81e9003c1925d0000c080103d0024a8807e0b5fbc001e678600000e0802da100147480285c18ac001a51f260004208053f300e624803c08479bf00009480760c3b8800a8086da800861e0bb40042080302909774881f801f238043c0270f0002c080686900026880342fe35000e603835c0060533f2c00220817207002160803010134000060812ed100090c80188e4f6400300801c19001eb48090080002b08751c80cc08243370000cc808608002a10197e0801c04c51800327ab034002a08096fd000290800c0800a1301b398806c080004908000972d8e01003a88e924005c080f2570019cc803c03b0e4007603fed0000c080050b016cf880380801f670a5b4881da6858ac028c733ddc024208001b703e07880820800e3b01536c80ce08003373f44788060,
  0x8002ab17665080300800133399a30803408016930009d8802a0d82c4004443d8fc003a0bd0a800960818f9d00156c801439904c002e080c3d10003788054a51260007e080023303897c800e08008e90066c880160803b2d00a26c808a08034130010f8800c082207b0000f080540884565000048801e16ce6c00720800595012d3880c8662af803d60858540122082a137000208800453d7e0000820b5500064080085f04c218802a33351c002402664c00020800eb902d62880060df8dc0040080006b080025f1ec84d00240800af3004464800e6c9cf8000a0aa121f00000c808c04cabc00423d65e800b40803cdd00796080040816957002028803c08060e900066080140800665d0c178801208000ef080033d0310c5005e903d08028a08013810064ac81c82b6e5c00220800a2100ab30853608046e5003424800c01cf84002808eecc00181bda040006021660002a,
  0x1b09ec009614ec88002a0805003000a648034080824900a0d4802a0802d890481f8802403ca50007207b03c025408089c300cbfc8252c2b72001e0080155f002020803c08014bd0184b8807e084feaf00008c805208083cb016338806202fc74004e08107a100090880acadb65000f00800e7d0b17b0800c0803ee70003d8803025fc380012080005310464c806e0ff548000a08b44c0002072e20001c089a831000108802008000c70177c880e8990828011a4712ac006008017b3000ec4800c0801fbb0433d48002034138005e151af4004a0bd2d800060a5de40046080220f013020803c0800c950040088020080026908004270161490046c5b6ec0044080036d00b94483a8dc6d2c008803f87c009608007c9393e88802c08246a1000b3080b80800503004e00805a08103bb0007148020080fe4d00017c80de080545300173081b615037401480806e770074ac8002,
  0x81003f002a44816605dd80002a0873fc0048080130720be54807e0950a001c4080189d0101a883be08005c9486834801a0800d3f0011d8801208002955c690c8034080366d000d8c80900800bfb013f4480380468dc00220715f800200566f8008e2cfba400ec0bccc89000004801e080467900564880040804bbf01a9d0806c080062b134ef8800225301c009c525154002e7a9be0001208009430842348020080112700889c80760419d001a0140f9000348fae5800720506940134080147528057c803c087541f000044824006508c0142080002520ca608110021640000c080ae67000698802e01c32c006c0649140002080002b080003505de31008a08071870004ac804c0800593003c6c80360801a890d6e1881dc6a5b60002e08002dd0196a4800254dfc0005a030514001c08457ab00003c800c08019a900a0bc811a08cd7801265ad1640014,
  0x80006508001f302f2e9002210058401740801bbf102b4c8018192084005008432c00240410b4005808003e50153cc800e0b03f8013e0807f4300071c80ee2a276002c6c3736c001608000e914fa78805008008c301a978804608000e306d68c801e01a04000aa262a1400220800035183408821608062d50132b480021d8fa80076c2985c003e12c9b00040296370008c06a0780006080011b0db59c801e080277302dcd08066080c77500014c801e0a329800120e6654002a08075b50086f080420806221006f5c8004cd325400080800ce50e0d1c8048080341b000c648006110228002808752c30000d880840a77600186080079d0c5cc48066081013b0022f8805008004ebabd19881c0081ecbf0009d881e2080399500065c80240867e5b00016c802e080da0f001740800e01c84c0024080486d01783c80289dd88c002c086fb510000a480ae63050800c6,
  0x100004fc42f74803c02005c001e0cee600022080f35b0017dc802008002c508d58c80900a80bc002808005d100d464818c080604003c0804ac500ac14800e70aec000c0080025f0161c0854636991c0022079e3000080f95e00010473940000e0802cb301c604812408008db001e2480449bfbdc003a0800a670063608014080130702e928800a081d1cb00189c8020195b740046081dc4100013880240853483000030802c08003550800463010aa90160083f131000408803c328e000030617820003008284590003c0800204913c000c0c0c0b700000480600801a110029cc80d20800d85434540800a08097c30062ac8002080848300669880b403e840001e05fa44002e092588d00004880cc0804639021f30826c108e38032808f95800a801c2480020b04398003c0801b2f008a2080521f88c400086989e4002a04862800460805ca700264c8002,
  0x5280000320809a8b0001cc800473dfc4004e48d818009678d37401c408038d700b9fc803a0fc4500008083e1e5000140804008001eb1062c0801e080033b23d51c8024084039700021c80d20f63d8012c080044f42b940809608000b30d7b2c801e08001373dc458813e275d9c009008003f1005994824e40cfa000c439b3580018080023301429880120802acd0bae64806e0807c67001fb880120d7d0400a2080004f120700801e03b81c006c0829b400160af140001408005b301db78804808c888100009880100802735049758804a0821c070004fc8096081538f00122881980800c9579524883340808f6500e010804e047ba400e60228e8001625ae2c017c0801a7d0053d480301ee9ec00100275ac00d8564dd400500801b831112b480360bada8001c0729900074cb56a80018509a0800701e6528007e0d947c0044,
  0x83ec0001ec6a0cc004c030354001458f55c00640801c4f0058d480da02bda80510081666d000a48824a07137c01740802d3b014a0c8050080132d1fdfbc801c082b53b0000b480500943d7100001480300800dbd0016f4807c28791c001e0802e39035220808002ba2000040ecf880074343c30000a15a82400200960e5b00001c800a080033b01b4f8801e080215f00bc948006b19a8000b008006bb00d46080ba0801bf70035fc806601dda0005a1ed60400064b236000840805f47004358807028090800a2120f5400180800ed502c904817608abc801aa0813a69000ee4819e034b88025008023bf0026b8813a1b84dc00f60c3388003008007c9153bf880600fd418002808032a7010398803812a67800ba02d514001608668800128b56b4008a08543eb000030803c08c4075000018800616be040006,
  0x4332ac0088080007108000a3064dad002c57d304000608070790011f8801208018d908a70c800a080058f00f330841001b250000408063410159d880440800a7b53e120804608001e700be8c800c080ca070039fc801e07adc0003e02da24001e42b2e800041c6080007e080078d0021b48032080430f013d608010023a0000681f3270001c080152b001d5880de3167640012032d180066080166900eb5c801a080017b08005cb01c8b90054080d32100151084d40805b01001748836a19c3bc00240815fd700021c800c01f4ac001a0c06e0000a0800b5d0b841c800c26e6d400d4080080573665480640807f1900059480c60804973004c68800237093400524e33300054832878004208000ef016a7c800e0803d75038458800c05d1100018080082100b2008036d5b80c00362ab5d800b208008c3829c2c80120800fe90a8ba0804a45cc8c00120819d650003988054,
  0x8001eb08003a901aed5001408052930020748030a8729400300805683033d6c804202f4700030081fc27001370801c080009d026688803e01de7c001c08028c10011948036075d380114080028701ac70808a0801c4508a59480e617231000040801c33106f388062080e93b0002bc809643a9180018cb4278000a358ddc00e403c984002008017ff00a43c806c08002a18a82cc8006080ff1d0055a8802a080388f0091b4803a080032900ad408278080036d09f3d0838e080314503519c810e080085f0068888036204eac00f60802ba3002940802a1448f4003e0800c5f001a308114080003dab8498802250d984001a0805873000370803606d7140060080130d000fdc800c08005d500730c80060800097112f00801608002ab0fb4b48002c7f93000340800dd3012348804e62beb400243b7e4c00ae03ceb800380800d6901e658805e080023b19e66c815e0817803001dc0843608002690db54c802c,
  0x800c890018f4801c0e5bb4000c084c50d00033c801405f954004802e78c0006080011b7af03080c6080815f00f47c806411bcec00de0f9d80009e08021a100126480ea03b2f0001290941c0004105fb4000608016e5128658802a15df440060080031d00678c80140800089b0512486cc08006a1017c2c803c926f7400ac01ac34001808644c300009c804e08003ad2d97f880060806c73000804800608092f300c1b0801808001751177808060081b5d700024080180800c3101b450800c080019107cb7880260807183001c1c8022080187d00163880204e785800f6dc571c013608001a308003050222910032080022300cf44800a05fe38002ab6a8ac001e1900f800300800bc309e5988002100013d09e48c800c0df4d40096080032b024ce08072080164f00743c80041e32c4008a0805eaf0005a0800c4fc4e8006601ccec00300801073200f048456080042d03e3d0832a,
  0x1b2dc0044041d0400301db244007208010c9062128807608b87e100006c80260800025074590805e099870100000c8014066974009608021f500d5e080282bfdd0005a02af3c001208009710213d8803008001d303130880320806641000c44821c06dc04000a1027c8005408019b10753c080860608a4000a08021dd003c60801e06cbdc001a080022d01e610850a321124007e12232000dc0836cf5000078805408008dd2157c08030080c659002e208014abfe18007613482c004e66f7500024080006508000670427f90008ad77b8001642d85400365b79400084033f18000808054df00b5d88040167868001e082b96300024c8012080308500115880d414b960006008006c504b520807035ca0000481386f0002a0801c730019a4801808029d70007d4800e0800edb00edb0802e08004d50a07ac800608012df042708804e08013270025a48014,
  0xbc2e8c00040800e7100e88c800603ee98000e1f38ac000a08037ab001b18806609f6cc00ae086555d0000c08086088d8e100002c8012081cf15000f508022080057747d29480180800737061fec8074080227f000b14808aa916600228080013901ac30838e1ed2cc003808002a1c94c6c801c08003730189b48018080074b005034800c080234501ce9c80060ef628000e06be1c00060802429000cd0803c0c03c80016080444b0518f480b4088b96700008480da87a730017a049394009608009fd005290800a037ee400060806539008fd080380800a7500212080161ea0d40014080022d076684801627b9a000244b3e5800302047f800b44c31d0002a01a43c006608033a1091ef080663c078c00d2080676f000c00806008001df04c2c080120833d0f0005ac80ea08010a3003858808c080013d1b787080c40800f0b0e1d08804a09bf6c004c1129140024,
  0x11726c00122c3590000c2553380054080edf100103080480800e6b00c1c0805803a17000c8170180008e08927b900003c8110024db401840bf07c003626c0d0002c0915880124081001b0000f084a609163e3000014801607e558001a080219703187c80100a2d4f100000c804a0da210007e0808a2300428c800a0814219000240803206aebc001c129a1400b40e409c00200b8507f00000480421c87e800660809af7002dc480240c55a3500000480104d6784004e0583380092080edd90008b480280803ad500f9e4807e08000c731f668829c69058001901315200060084cb7f000060800c0f3c7800128e94f4000c417e04004a080346300fb48805e0802c0902787c801e08014a111e74080184988d00056426c440024088a04700007c80ae04454001f6180001d1005cc81a6135788011e41a1bc0050,
  0x34c5f0003608008cb010d648002080317f005ce08024080033b00bb58801c08032d10044a0800e60fa34007008022f705025c8086899488000c0602c0078a080009708004e10694ed0002bc96f80016217c7400a408002ef0d7c5c800a28eea0000c080087100589880482c43d8007828bfa800243d38c00042021fb4009e01df0000240800059085bf8805203f0840032080e3000ae080ca69002b7c80043c09b4002a384e88000e0895ac500001c80b402140c002e080001d113898806e08006f10102ac8084031cfc002e027f48005001d24801d20801b4f1661ac8102431cd001d607b6ac0226082f27300073882400807577002d188024080b477003030805412ea4800540801fe1012780803e67165c0040097b0bb00000c80020800329011080801205b5dc00700809917003bc480200818c2b001fe4804c0215640038,
  0x80001f3ba2ccc0660ac750007e08002d71bd1bc800c0823c5700035c801e080a9c100cda08096080163d155dc480180803b1100ae2c85d008000fb11a00481b608882a3000118802a8809c4004608000672515f8802a08098150019ec800e57e858000a065814001808736c00960e1fa800242cdc30003c080786d01294880565008b400400810b9500015c807404b2240010080006705d17480024e7b80001c02a91800187a3418003808007ed7ecb38805a01cbc4000a080035b0230a0802a43f8540026088333b00014080300f90a000840800c5f0022888352080004f08006df0350ad031a08269d1000b0081de08023510049a4815e03f7e8002408a219f000040804c0381480032035be4001e83d1e8008209732c001e281ad8004281d1ac00080805117003cac80067f5cc8007c0801c4f1b8430803e1dd04400180fa634009a,
  0x92d0e100000c805c1add9400160800acf2a44e880aa080c0f100022c82dc06bf84000407148400480805585002814801e363af8000c080a31f00ba00801e0808a4900636c814008002810114ec8060387d8400480804cf30218cc80300aa33c001008139db0004d48060083a9ab0000b4801408008335a84448192073f8800c0022b58009a0804d95004eb4801a0810673001880802208070e500192c8006194250005a08005950037bc806c18f8dc006c080011901098c857c035c0400ea08010c1052500801e02445c003203832000428bcab4004008023b1009c3c80320800eb1001118802a41ad8400701df9640030080015b03d20c80840dbf0c008c3ee6dc008a080082104b550803c0810f190002a8804e043dcc0064080f1550000fc8038075df4005e080020906e598802008090850005788046080edd7000ec4800c080055100d7f4803802b774000c,
  0x902898000c08001bb0562208050080096b0017c080700fc660002a0801145010b54802c020cb4000644e178013ebc022400ac080050306a25480a808006a300432c80f808007e1045c2c801c080f17500135c806e0a4680006a0803ee7045b348060026fac027e080207d033f508414663f98003c0806ca1000d10800a080acbd00176480120803f67029748805c080009708008c301fee10042080077300502c80280800b65188394806608007cf01fa4080180800a93018e1080620810d530046cc80a6080049d00318080020812373000154803a0802b55001c3880021c82d4001c080260f022fd4800c080013d08001a50a878d0012652cb0003208222cd0001fc808e0800bb9033450802008000952ad31080482a334001c801f090016c46b40800180801e07074d7880965c613c010e08004d52c526080ae08517c002a0801f0104b51080266f9644000c080061f3525c4801e4214300046080060d3bb29c8054,
  0x8003732c7a5c80da08013af00a0e8803c08000591ea400802a0e696c0064080ef6b000264800e08000c7030de88124080002f1000067136c814008a90cf0008208000a302f25c80021cfc780016080230300687c802608004bd8ebf7081d8080092b003b408078080033546281080200802ae3095450802808001011875c080122343fc009e0800373005960812435ae280042025eb40402046d1000142fcf1800720e42cc002a080354103a250803c080187d135a88801c08003770a5480806e4cd14c00541490fc00a0080058f44430c812ec7226000640800b9b3f53288026080d93300034480300803457003afc802839b21400023ad318001c08108a70032a080481d1930005001ecb000dec77e94001c08002950977dc8084d52544001a08032ad020800839008086a70015a0842c0584a8005a0923740004081bc71000eac804e080125f08d2d08012081325b00012c808a,
  0x8001bb0c00e0803622dad402a0082c5ff0006a4827008000c508007eb01c36d006459ef8c0018080166d03a524801e0858849000120803e092dcf3000014803463e9ac000608022850006f08006080010d080016100f5f500600810be500012c807803f69c00080b6fec00d2107f80002e7e3c24008682d9c800460546fc00021cd42800ca080dcf9001674800c080078b1d4a448060080004908000712fe7ad007a0806c29000ae882b80803023007da8807c06744000480800cb90ef550805471206800ec0810c7900017080100800df30fcd50803c080685d012d6880a226007c00240809409008874803c090c987000024801804a7b400062eb9a8000c0805083002940800801d870007e47e094026808008830095c4826c080221b0b3e34800c02e9cc0076080161b001ba8805a0843cb700012c8002768a1003762e1acc00381c036c000a0801183034320804a08018ad000a7c8010,
  0x715134001204ee5800623807bc0084080079f0fd53481360806a9300ce408306093f29100000c80245a326400500400240036085ae0001e08023f3001dcc80904078ac001604f038003e1b4e040066031850001e8903ec003608000957fc1f880060c31285000004805a1a8fe80004080010f0386a0808c0800e570ab778801e0803347005524829408006d9039cac808213f3e0001e0a692c0036c2875800a808012b90027d8803208004cf6c0afc805a0893f590000508054080085307e358830a08004d50b5b5480a208001750abc90810a081b679000e24807801dc2c005808723400ae0827a7300060080320a474c0012087967500011880120801349011434805208229630000f080a82ecc200066080041900a79480c00829b6300015c815e0c8098000c081242d000c40802e081eb6b00038480aa080a5970003708058080037116d520807802e5f00128,
  0x80538f0007fc801c08006fb24f8c4806608027ef0512a0800608000df08000f1040a05000e08998150000f8800a06eb4400660ba46800180802eb7003c4880380802a65003508805451cd3001d80807fc90001e0801808000ad01b39080322b25d4001c084089700006c80a2749a30006208071e1007ccc80106f816c0018080295d0050f4800209dbb8005e11aedc004208004a90044b8815c08004270cf2408264080021d4724e880ba080092316326c801408064030005b480120801b05000a48802e080008b08000fb01c10500b00821bcf00010480540801f4b0009a4802492c87c01c608010930039008276081331f003834800e082e1050005988006396ea400540807a1b0177c480483578fc001608006d9004f688014046ae0007809e5900066080019900a844801e08002cf29585880361b9dcc000c18de040070081279f002e14800c08155fb00039c801208001cf317d18803e08025d90012c480540d718c0004,
  0x831d8d0000908060116bb0003cbcad68000e5739f4006008e814005427c73c009a080016f04a64080500800d3f0b8ca0807c080029308002ab01eb29001e080004f0b2d94801a08204eb000d18801e080a30100067480042f820c0032052a50002839b64000380da4b003b8d4076001260800427024d44803808011050015f4803a0804a5d003e70804a080148d002a34802808057af004a7c801a08014bd0ed488816c0801db3027840816e08001cf0219cc805661e5d800640800709002e5080060803f41000384816808477550000b48008888c5c000a0ac290007a08004e119300c800c08030df006854801e080045d91d6088016080010d01baa4809062e02c007a08018df009178801e080286700661c804e08110e30001f080ea08033b90480c480707eec0402360807211012a7081ce08decc02dc080058f2c329480040802141004404805407151400320805f5d011218809c0800eed0173b08036,
  0x80017f1644288046080006d16bbc480b408055c9000bf4804acc6850002401c5e800220805c7d0137c4800608003cb0c97988014080064d0aba90805e08018fd000f6c806208a591900007080420806929000224808408019fd01d2cc8004040c14006e0307c0004c080023b08004630219a9000ebc54240076080052904dfa0850c04c528008a021fbc00c4096c4db00000c8050acfa8c001008049e1002004804e0800139016770800604e72c007a08024670864708030cbfd70001805c500002a239c84004c06ec1c0050dbea34000a08005fb00cc60808a080265906e3f480060801885008640801269516c00083e7ed4003a04312800a201dde400c6081f7cb000648802408020690e058080ae080050bda26d4808646cc48060cd9a8000096080c1c3000244804635fa48002608006df08923c8016080cc190013b0800c0800c5b0b66b8804e028d340036,
  0x2c1600006088a0f100003c80620807a1500fc1080180800cbb110de0804e081fba100008c80ac4000003a7965480382634bc00360800ae710ded081ae029f3400300800199012624837209a8f0005c080c8cf009b688040080074b060258800e70fe740016044d3000ec40bd48010e08000df08002510a155500160808bfd000db08008052300002a4c825c0052a28478006e080124708818c800a98d9a8005008006cd0114c880067051fc003c0822e5b0010048028d3edd4001811fed4002497efb400020803805006a28803c080024100d990804807d020001c080ef710044b8804808000bf276498804a0812f490001b480840e4944005e021300000896d2b00012080071f007814800a0f7f0800500800067053d68803c1172e00118030cf0000e08000f10f96c4808a080715f000340826291aea40498080023305682c8138080033b030e1c8032,
  0x4e6ec0748080010f189f3c80060595b0000c080153d001758809c0879f25000060802a074694009e3f217000783c5fe000040800eb109c8e8806e081902100023c80161ada50001801e8a00002082cb310006a4803008021130014bc800a042e88005c034a3000360801f0f0010348004080004f05991c8176afa8d0001e080074f1e47bc802803f7a4001a0802a8309edb08006081870700010c806a087dcef0000f0805a85fee400c82bd2fc019cc07374065c161e6c00400d8c2400120810c5b000888805a080fdf3003b9480088bd92c00040800de522521c8006b52c0000020836b6500056c801c6adc7c0002063a40002e97cbb400d40466f4000a080085101aa18801e081490f000dd4805c204ee40006028f18002208073210053f4802608613e7000028802808000474b35e880320801241001a2c800cb158f40016,
  0x8013bb008308801808059ed0071c880661d90a400a85aca8400a60514e00054087b32b000048802008bca8001e08000e9100e4c807201fc1800660808af50002e4803c0800a9301f34c805808003550786e480c008069170160bc801e080007102a468800209893c002a080026b08004fd0073d100964acc2c00880801c3d000e4c819e083c58001e9f53040026d2df30009cdbabb80060079f48006a08003df0a2d14834812357c01b609e9b800020644240016080c2ff002f2880b66dd884001808180e50010dc80780263bc001e385eb00024027db800420870640012084e6000340800511182b08803087d488007e3ecc34008a081698d002dd880240801b470a8e40801a08e58ef00004c801c081b4a300096c8074080a7b1000d94802a08078a10010b88012080b9d10065e4801e94280800240815ee90002f08078080611b00cb0080ba,
  0x802047001d64806208005ab23eb70808808001bb00b640806008001a300b58080e6037304031014ea3400020316f0002808005570648c080b61c61fc001e08032c9011458806408001cd0610b0801a247d8400ae0e4640005a33e0e402a4080c979001a9482480803c530012dc80840801d3f0aeeec801808061c900250c80100ffffc00260801db701cdf080460802db5000c3c807a3099500022080059302b194802008086b70001cc8016080605f0082e0805a08e89c001a080d53100233880645b9ad00090080033700a8f0803c08091f300031880140805789001610804e20cd1c0034080052f06ecf4803001c85400aa08003fba552a88030085f91d00008880dc08011d70543608036084155b000054805a038e80007e0800c83010c44805c34759c0034249a5c010208419bd0001e082e2080470f03566482ee0804e5f00f24080663cd6ec004e01a778003e0800eb1001a548012,
  0x8005155eb4ec813e97fd58002481cb40002c048b0800a20800b570019dc80b208008bd0501c08306d3f35c008c080563f0003bc8016080444b016a10807e02afe40008088a6490000f4808e08a6d8006e4d4eb4001206a408003c0907aa9000010800a08deac002005f21c016c2323a4028a418e5000f4081bacd00058880360802e01009cb4802a0806a870218e8800e2d3344005e08022bd0014d0801208003cb0d058480480803d7b00366c80260801e71001810801e059d1c002a08001cf00a180802408001c10800233058f19001e08000fb080026502f9b500642ece24007a2e70c00040082d4000b406afc803e60802eeb051e5482381255d40068c8d4fc00226e4978024e2e4374000c08016450016e4804e0806df7014eb880f4080064d002a9080744c31f8001659c1e400320801021006d88800c0801b9d1b4640800a6da73c000c,
  0x3d454039c080008b0ec41c808ac6f5200064080075101f608800208032b70011ec804e080e1010009388054ac44d0001c0817549002b68819808009fd005c58802a0800cf7006e048030080462500e57480cc08042c5003ccc808c083ddb90005ec81c208467890001c08004a43dd800142205d0000409f198001e01cf44009812fcf400ee083d62700054080740822d510000f880a02afe8800c0080088300304880300446e8006e0800de5001abc8006039a7003e20799ec007e01c8f0004408000c5223538800c8334b0001008053fb003b10802665bb14000a08006a145fbd081040550d8000c0607700040080368f000f9080600801a4d02dff08158077a2001c2415a54000608007bba35c50804e0348c400100808d230002c480742be544004008045f5000a2c8068080149f001f84802e08003130409808068151a50000a25ccd4000c,
  0x36b64000c0b531400383dae6c003408000e501d9ac805a08004430800649004039015e23995c000c0807361010db48082080085d7f33b080060810693001e24806001dafc00f608017b30019c8803609e6a0100000c80360453c0011c08041cb03902880c62def9c040608037a9000690808c08005ab7a0d28802a08013f30751b4805a035ab00034096fccd000018801808013c30023888090894a08001ad2fb74000429669400380f5c140168d56aac00dc08141ad00108c814a0800e7d0227d0803608bdc3d00006c8044080045538cf0c808e1a904000021f9a2c003a080055d634d5880120b1c2400080d616c007804a65c00223d1220003008006fb02238081c208708bf00003c80200800c25009f2c804e0800b15006220802a0800eb70010dc800a080df870019f88098bace48004019cf3800145cf5a0011e0c98dc00bc0c458c0060,
  0x80092b005208806808c0180030089e5e5000068801012f258002a1052ac0096080046916e018802c01f990002239e22c0050b26294011a080016100ae3883720807115004f6482e204e7f0000c881018002a08067e500046c801002ad14003c080137b14094c80182497d40006229a7000180b9100007208006cd00243c801a080025903b608805817a6a8003e26adfc00ae0801387000ce0802a080254b0388248034080011503c8c4802a05a1500024c8fe38006c08a708300003080b4080e4af001308800e8b4ac400dc0ee4ac000808005ad08ebd48028080251900d7dc806c080402b00435c802a1e8fe8002a081be35000c54803208156470000d0803004b190008a7a539c03d8080377f001b0481987494c4000c08045af036bfc802a084d7fd000070810e08fb6c00b208021af003330800608029ab076dc480060d01e80006,
  0x80edf10002048002022570009c0256e8003c874f60008408007bb070108801601dbbc009602730001220800d8b0d5c2c81a40800e172de6cc802808000891acc1c8012080005319b300805c040778004008051f5003ee880320816bd300047c80820802bfd0013e080680806727005030807e0ce6589000004800408e81a1000054803001fbe40014cff814006410e654003c08082f90022ec80300800bfb00d5e480140800f17000fbc806407017c001e2817780006baf3b4000608047e100fd20813a08f7bc00941186d403fe3997780018b2b05802f808004fd01e888800c080061f01509080080b8040005a08009ad2a823c80ba080be150001e8802877c9b80032080079f00455c802809b3d3f00000c800e08023530be1c8806a02310c006203f4a0003408005fb019248801a08045610003ac80b40767140004080003d080010106f36d004408010f100ea04803a,
  0x6609fc004e0829957000bb880023ba5140070dbff0c00ae43bf78005a082a095000504802c0d7d1402fa0809fc1006d58802208000c501335c85dc04c6ec000ed1ecc0001c056bf8000c080052f006b1080660a27a4002c0803f59002d44801005973c000e2f49700034080001d08005030a1dd9000c0802813025290801a1e962c00640874a4000ccad6f4000808118a30006dc801609f240003e080150b02c684804c087c10b0000248048afb504002a0806b8001a08033c1000aac80043f126c000c08023b100660c80060c28080014080048147a7c080f001ee6001b00808759002480810c0838a1900034880301d28a8006808002bd3f381880060910add0000448046049e6000c20c40b4003a1f29a8001e080b819000f3c8030078f0c01eebddc7002be0800a57098e1c804cc8cb5c002a361ae8005a,
  0x5f9d240020080103f0a7a448054081bddf00028c8018bd4f4c005208007cd2fa99080080919f9b00004082b6080e61d00024c8014080048b00be4c804e080010f080017f196bd1001808160f70001a0800a080317f0066cc80180808131016a0480c209e16800109374880048080003b080006d28cf0901c2086e1850000b48158080144d03e0cc82b8082216b0002448076080316d049a8880021cd02c001e0805671008908801692e95c0092190018003408009f70efa60800e0800b3f050684801c611814003c080587b000f54806c08003b34b1c5c83a40212840174080296f00782c806a08091c1000618805408097510018308006054eac0008afa894004008001cd0a50248012117c9002940f5208008608004ffb93c2c80220820f230001988020056b5800460800059bed46c80660c99c0004434f8280018080a1c3000508809608000c1017a4c80121fe0080046080017f01bbf4801a0804d8d0014388022,
  0x88cc6900007c80127280f00030080a65d009bf080220802ae303806480ba128928011a036e1c00b40de9b4021e08002a100d88083e408015bb03e008811a080c8db001024800c08032770067948006080afab0056e0805808024290046b0806608001758b860c8036080357b06d00880120804c0d00041480a8080164f01109480803ee2740048080a05b0097048016a070b8001e0802605024e04805c08014d5318c64805e080142101ae3880960cc48c000208013f30036888118080022308009f5006d39005a0810e4700209480140800e4b11632c802808000e50184d4804408177110016f480640499a4002014594c00160829c9f000b7080b426269803962e4c1c02c60800cb36fc6b0803009ea50001608002e30800851004d1d00020800cf74620e08012ae63ac005a08008f90059d8802209358e300000c800608094c300043880fc08000fb08005fb029e8100260802b9900ccec801821e6ec005e08094670045a8801a024e440004,
  0x7b64c8003c08007f7003d20802a098d0c000608000df0af5008018026f10001e6c147c001a0801a11027ce080b808004a30336f0808a5b41b400840807721002f64801808761b7000054806808046a9004e4c812a115f8000a426f28800240801cf30831d0800a08006f11cb984800e09d7c0002408008ef002968802808602330000788036932c4c006008001afb8052480440211f400102de9f4005403039c001e200f10001a08453ef0000348082080011b0f3378802608010253cf28c804cbe14240006089c785000048805008672a300014880f408070ab00bac083540df9f805040879151000030803208125d700055c801c160974001208000ad08001072643f1001408002930e904880d60800cf7191904807213f368000e66d454001e0800d8b005e408064080463d002268802601c96c002a08004a30036588034550650000e083d6190002fc805a08001250800355015a610006,
  0x800d850084088048084042d000098805a0d83ac001608002a1018af8802437bae0004a093214500002c800a050ad8010e373c5c007802a32400320bb1380022034c140002080074f48df00831e0304840034048a44003245d14800720802cff002f54842c08005d50029b4802e023ee000c229d1cc008a0800a3900c69880ee0805189009e048006080134900a0e080780ca6b000080800e27036020801603f36c00060800823084288807209a4f4003c0800c89016764805005522c00360800b995f63c080103a1fa0003008366d30008408002080017f7ba2d480102a0c9c002ab6fb380048080012500c70880ea049f8c0006040ea800061891ec0068085af7f00004481c20239a8006a080029301d39480620800b2308c0e0803608093f70035bc801e055a08034e05e24c03a8081b5ef000194801008008e903f264802a,
  0x800d2d04cdec8018081bded0000ac802208012b502a7c8803238e3e40034080051701b51c804e080003b08000e30d0321006008004c700daa0830208cd4cf00002c81480264cc003e0779f000649704b8004a1168fc004601cc980002080138100305c80360a3708000a21f744001a08002cf0093d081fe1aded4035a0801813001a008046023cf400502560cc000a082827d0000c0800c080001115ef28805a08010a5026034803c081f819000744805ac256c800020c0b9c004608006fd1561c8800602f48400bab791c800fe0bd078d00000480524779a8015e0b633c0016d7a3f0003867e14000ea2430d4008808003a9008724800608017d5003f3080500807cd500047080e2080027709b8d4836808102bf005c2c8208062bbc015ed0f3f000820800d79002c6480020284c8003a08009ef0017f480120800bb702e1d08062080108501bd9c802a,
  0x8006c506b9048062080028703e3c080b80800cf1757110806c080099b04b528805a08002f5007404805008005db00ce2c800a6f7a70005a08002cf0161ac800e033d40006002300000902334a001ea080008b143a6c824e0800e7d002f50801208020e3057df4800a0801f91014c88804204bb64001a08008510c518080ba7ffb3400180805d0b001864830c1c649c00405316fc003e080095502c9488058a69f98003c2d29a00002080202d0580fc80760b3eb0002a03861c00480801e490931a480260801a2f004d80803a66cfb4001e080151100c0f0800202bafc005808003cb0205a4804208001f3014e98810413f3700180082ec8b0000d080660800d8b04dc9c80400800599006fe481aa70bcf000d2083c7cf00021c80141929f4014802652c001805de7c00980800347008ecc801c4936740012025d28000e53a224004608000c1080011502d8d1001a,
  0x8052c9004620801e080613900033c80440800ce30ea40c804608000df080010103f57100080810e71001600809c09af28002e0829f9300030c8032030d1800221004c4007e08007edceffb8801421f7a000a2040d9c00100800779022cbc80240803e4100699c80060800425009b2880a805c0b8005c08002a16252a08004271f98003c0639600036246894001e080008912e53880d80800493daa738809e081977700252482aa08037f100616881a0081228f000848805808001391a80c880c0080055703b358800c0800d2b001b90803e1be8e4005a04564001080816dc500137080be01e444020c3d012c005a080312d0020c8800c06a1f0003a920544014604e0d00004096a0800aaa7494c00a63ce1a8009c082a52d0007b081d604952c0030085e723000034802e08039910036a880de0800133100dc48014052c4c00f40296f4000608001850181508096,
  0x800c0b003450805608030e500094c8244080ac09000d5c848008013ed005f3480320823bf10000e88034080005303fe7080ec080356f0060b880280802c77000708804a082a94d000d3c80040860f7f00015c80140800ce501cbac8006cc7e58006c32f680007e08001cd03350c801e1562a80006080020903d01c805e064f800020080089b0fb2c08052080064908008ef002c1d015c3c8b7400b40c63540012193128000274462c00545780e400060800493006c20801e25d26c00360cdc48003c3993800024022d080004080023305e41080360f929400560420c800300d1b5800a008025f7000c4880bc15ef0000160800fd903003c814608008bf00a1f8853210e18c007a0df9d0003c08006490061a8803605a59c007c08007090025d48036023748002a06a794002c21f2a40084678c34003a047580003e08013bb01b0bc8052,
  0x1aab400054083cbed00028880621169e40468080d8230011ec806a51585000300800b7b005130812027add000540814b49001b7880784466e80014080564d005590800608007eb001ff48022080014b035a0080122d912c0042330fa80032052b04001e08010f3006b3880240811135004f3080221270d4004a4141e800b201d5ec003c08000470bfc34804e080018d08001c901a821024e8f4f4c04c02a5d9c022208005dba977c08014082d8330002a88040082f7050002b88050080815f012b08801801e358009008001371d9a2880e40800233142760800ccadd880016aa478c00080340dc000a08024790e07a8801e66666c0026b392f0000c08013070dffd8804608000e90f4fa480080800d0300dad4800a08003cb2ff328802a08005fb013f4480800828bc500010480040801cb501a6c480067128c00048031770000c080173300be08816e060e640036,
  0x2b224001e0800301080049d0176a100361664dc00029337d000940805fc501ad1880480800755163cf880aa113adc001608804cd00004880140800b65007b10802a0ca6fb100000480720523e8002204844400083f3f7c0072328760005a08017f3001664803c0801acf0a1fb480d608073c1000a388038271ef8001208050d500077c805ada15c00268080016f13e9f080a40918c8030408022870007e08194080116301a1e880524af394001408004eb00634c8004c05c64004a031f3000160803bd700e664800c322d340032080136d0266c88012080139d06b15c8034080160f0213fc8008080545500484480a078102c006c075474004a4c15a00006080da5d000b5c805e8c3718004808064db0015a880ce08010b100440c8318080da0900095c805a0ad0e87000008801219c2c4000c80857400240ca7e4001608000df01e8e8800c08003730727808060,
  0x5da64000628f1480004080010100e2b0c006080a0010010448072080089f004c208048826ef0003c080011508d108803608029d5011f4c800e0800829009b9082f408012b900a568849205333c00f00847b45000214800a08ebf0003c08012d10924d88018080532300379880420800d790afee480121b5a0000380800a1fb45db08040cd899000080802b6d0131008016081dcf30003b4800c1dfae400543dd58c000c080180700bc34805005107c00d6081e359001470802402eba800120802807035ff4802008027ef03e86480161341a80008080181d00093880160e835c0062158df80028080047f0047b8805c2f60b0002802bc800044080476f012278803408021dd03a0b0801e0804c99039b048074080006b4f9324800a080133709a188803c1e2220001808005e7040e30807e0802a89005304808c148a6c00c40ea57c0102080044f011eb0849e080246701f0d4803c,
  0x8065f3018f88805e0800c25023874801a0fd59800460800653254694800e08033c10222a08030155740004e091ce4002a08004fd0033d08094146dd8017408002392889c080c60804e5f000834837e0813ed3001de880065b4d0c0008029d5c0060080089f00f284803c080142f0018d48076095c58000c0815001000120800608007db023ab48008083d4b1000044804208152470001c080ae0cd43c50000048004080021d01da8481c4080c941000674801201d27000300800a633a3130803408001bb00d7b880c0080010100f678817c062f90003008e57c5000010806408007bb06ff4881ac34391003340800a210016f8808c083c51b000230802808008510045608014080179b006428808e0e754c003008008710187a48080081fbd30014e480a6080bc770094b0805604db0c00220801d7112bf4080140803a51000d1880b40b7cd0007808b13ef0000408040080159705e8c0802008017f5024680804608016bd02be6c8008,
  0x55994800fa18a8e4000208002cf00c860801e2291d400c00800d87009fac809c0802fe7032d34812c6aa0cc04aa08403c7000580810208670c900004c80e4532474000c0820c77000e0c8046080033b0b1150801a08035b700091c80100ffef4001e080058f004c80802420e0680002c85454000c03d53400220800fe900b6b880320803e0f004184802208003b90783f0800c0800da36443288054080047f1ca730800608046e500096c8096187ff8008a0fbebc002408077b30005c4806e1bd400001680415c00300901435000024804208005cf26c49081860801e8f07377c804208000b301b12080f00802ec301e78081860800a5724bdb480c2080177b011c90821c06d298010008307ab0001688008075f8800281803780024067fb000081ff600001c0810dcb000258805c140030001008000df01bf9083b0080127d0b16d0803414ba58001827fd680020,
  0x8011d1038434858e080099b3edd70804802d5e0001e3ed34c001c08004cf014f64801408044a10210ac8012c21520002e2351ac007e080022d2071c88084024d80003c0800f670026b8806008871930001088002080007f03c76c800c026a7c001003a19400063132000012607b0c0008080056502f7ec802a15110800700812bd50003d880780f00480024080220301c3e08018080289705fc70803c080019908002a50280f90092087b98b0001548054080ed410001ac8004a78c74057c0801f9d0b5b24824c0800ae5c7c4dc805c080028d00c6bc807008027d101149c801808007bb98d9cc802068167c00900807ba100352c80241700fc0094081e71b00108c801a54bf08005e080038f7faa3c801803afa4003c9990540038036b54000a029760003204ad3400420586a8000408008ad0cb3d080380807ea7000340800a073a4c007e080009d024810808c,
  0x80385306c954802429be6c00a2aaf370000c036f780008c2cc98000c13e7d0001e1043740006080167500171880280cdf3800e0080017b053978824a0db0b406e004412c000408549ef000054803e59ad000006093410700001480360748e800100439680012845fac000208002f5128cc0800c0800a9900dbb8804808446d50000b880062c485400040430a40012080006b4229a0805601f46c002208012530030f08002080015d08001850904cd005a0e64c8002408000716792b0808a0800dd51de9348048081b9dd00008c800a080097101f6f88066045564003cbf462400260811b6f0007a8800c03f9500094815f88000808194e9000ce8800409b7f0000c0809007004cf88054080032b8609d0804237d6ac0014a8095c0030080ae590001ac80821800011103e00803c0801709012bb8807808b6ec90000488044036bf002e2,
  0x184f4c00ae02f108037c080007f01c3808290081cd110000a080720a0094008a086789b00008880062ae23c002208003f1006fa88012080106901dd6c801208168530001b08014080016f02315880100802f0501e138809c0800edb03def080fe049b44001008cde7300003c803008028c1000f84801e0800fb3006b28801e08007db003d5c800212a0e8001c4e82e0002008b0acd0000a08154cda5c802a20800a3d1f939c818603bf48030c03b21000040800239006f78804a2a4c3c003a18d440003608020ff0261548074893dd4003408006539d40ac801440cc64001234a008006408002c5007350803671829c00080f0f7c001608afdad00001880080588080016081e6fd0005948018020a3c002a082344d0001688048080050b004b18803c3a3f800042080016f240ccc80544f08540032a60210002a570f14004c08006790287948084,
  0xa05a7401040801c2705d43c802e0811827000588804402b030003008edd390000508028080094915ac2080140804be5000cf8801c0800a130096c0800270ae540004039bf400080823f350001fc800a8db730000c0800259018a0880443c6eb000ac08a001300001880261d0edc01d836b5a400080aa39c0028031cbc0098094aec00600379c4002808020e30410dc8084065d84005c0897147000034811e08001cd1f9c8085b801d25000780800a21001920804e0802e37017eec8020570b9c001875adec002208005270037b08006bdc9e4006eb0cf08001e0801709007124800601d02000f605111c00480b257c00e2083963100006080025a5b54004808006790b1c5c802a080db9100083880120d9d4400480800757002c2c801c07a8a400200b82faf00000480180801d41000a5480720803f9100be18801c080683f00d2008116,
  0x95e5b5000014800c70b8e40042312710000608002d7d02d648018080098500adcc807c547a94001e080004f18cde08044080452b03ebe8803c0803805000be080660816d2700011c81200802c0f004f4c81ce080189d0069388226080028d1bcda4804e5ac7b0001208009f70035dc8020053764005408050930008cc80240826b9d00008c8144080095f00b79480f6043c880046062a84002a0800029080079f0971b90030080d375000ca880440843e4700038080420832f630009048012105808002e080e7fb0005c4800c0ea27c002a03a770000862ed0000d608002e701842c80602ab304002a08021b503ce40800c084b1b70002288042080247900099c8084118554003204d3f8006003a2b8008801a5f8001426b540000a080438b00bf1c80962241000060080042502bd40817c08746b10000c880be08000fb08002ef010cd5015e976fd0027001ed1001f0080417b002fd0808a,
  0x80011501ffe080200802fed032c6080060802c9f04378c805a080079d4bcb6080401eba60007408bb15d000038818a0804ed1007a7c850c080b3e100154c8040080928300414c8042080017f0391c88008080178d03e6f8804808008f9003bc8800a111a140042080a075002850805a08055f300792c80261064f0003c020fc8000c539300008e08001f70df074800c080063d01c74c806c081933100054c81280812bbd00032c80de080144500efd881382e5b3800580800c0701cdb880de0801d71001cec80f60449a0000c08002b302b548802c04e5f0001e080076100938c80ea080059310a420803c0208d8005a084c66300009480d60800dc70bf7d8806c080896300645081e0116430007203024c001a2c76f8004801b688002408000f1072a40802408c21bf000038800a02e6d40126978dc8029a081eadb0001ec81080802573024564801a08001330800167026aa1001208045f5002794800c515ac4009c,
  0x2027000942cebd804d0080f079001528802a082c9ad0002cc804206b7b0003c02a1e80028080358d007b48801e93bafc000808140f3000c5c800c03271c00120805f470002c08024080163d144c38812c080095901f960804e0800455d3088c80a891f744002210ab50010808000131551608002080050b0512fc812ad09848008c0812f4f000790800a080066514f814800c17c1cc00207148d400163ad328001204af34009608044a1000558804806e5f8006ebcfc5400a00836b4500080482900d1524003c478a740018080b6290004cc80be49bb58003008024df014a488056080159b004b1c80100801885057174806c064464010e0807b2b011c58806c080022d02f760813420e1c80042028d7400c670c74800d208070a500346481c0091b5400a4442dcc0010038acc000c3a54d4000808397690001cc800a,
  0x80dea10057088004100002f3f6360802608024cb0592dc80425f8e500052080775f00ede4803c080015d02a3b4802a04fc2000262d4fc400660803b230429588106080074b02f994804422b05c00284efbac0078acd70c0084080326b0464f480c80820eb500028480280bdd5c00120801bd9005bf88012053cdc005a080001108000351d5dd101d408068ef008f28800c08043f902c0108032080019901a234803a3aed9800aa0f929c00360805273016448819008019db022b48800c0800e0904c80080a802fbb0047c670868007803c578001c08036f7003e1080205ca850000c0800bcf34563880420336f400240800e87007cfc8046d0cfe00042080000d080049d22e53500260800bc30a7bd0801020f07000bc7763d8013c2a4200012c0c33a800b60e5984001e49ca0000529ba0e4016808040a30014ac800cb0e41c000ed63f480054,
  0x461a800240800f6b0019c0805a06ff4c00360800061080035904fae10028030db0002a08006fb1157c4801e080038b02f940809608003550757ec8014080098f00286480040801ba7019be48012080010f00dec08008a329b0004015ca50004a8abf540060080004f088544801208001c103ffb8805a0828a0300011c819008003c700c7148116080009d080080f01c869012a0801ec70fdcec8050080028100d2d480460809d2d000c1881a0237358007608168d10011c4813e080047f01347080c80273800040d30b00000e0800ed50019c4804801df9c006c86de0c0016065c70007808003a92a3d20802c01f918001808077810075b8802a0ce734005e080608500d8d881580bc708007e29f8e40180beaa9400222777880476083cc9b00025c806008001bb080080500a0b500280801e2f005c9480180800b8d0130a4801e2b46d00042080010708001b1022d95005a080033d0206e8808009a2f80048,
  0x8001510800337028cc9002a0800eed020ae480b4da5944000c0800ed142692480440800bf5003764800c08002a52e330480242a2a5c008806c77400260800295008d70811e02372401fa0864dd7000040801c080038f0d5fd880302d5a78000e0d7d9400100803e0f00f294804a01ad58003a0d7874053a1529d00216080006d134fdc8006080312d0057a880200801bef0e09f8800a905364001408011c334499c8030070bd40016020190001a18c27400cc0800b3f2a24748042080061701cee080060300bc0042205850005204db4400a808000470491c480e008005f30069c4803c2d3cc4000a08000831b71d0805608023bf015bbc801208509db0000408066081a0a10003ac817e08000d308001374ebf590006080058f032e44827c0853b3f0002ac83e40800287046a64804a0801c090044688024083f6bb000050800caba3e800420b747c002e9e3e0800080801ca50065d88060,
  0x18bacc007408001e797e8d48096bd65c800120800edb0086a480040800bb70031a481c204be280264080640100c45082b83ee68000e408007eb22081880fe7f4aec023a1cf148000652c68400060804c670077f0802808000c108001a503876100548dfb88002c5651e000480803c4f0073108004081807d000fd880180d88580002087c0400040e57940038c2339c001201b178008401c510001e02422c004c0e3d3c0032087ed55000028806c080007108000830358a1005e107b14015e162f9800480a7ae80004080548f01b2d080783deba0001e08005e754de0c800609f737d00001880b0080002b215138801c08000c706618080360886af700006c8012117510003c1452a80054043d1000a407295800540483e003940802419028638807a080015d080028307e96501060839719000048805c0a7f00004c0804c7f00caf88030,
  0x8002a10655a4808c080317302024c85da0bb36800ae020bbc0006080004710cc80801a08001d30349dc8006394540002208287b90005f480360800b65005c7080060800cb33a863c800837430c002a0800061490d20800a08013911ca0f4801a0800a9902cd08807823d90802c4bc04a000520800083042d7480080806d27003a9c805a08188330001e8806007a5d8000a08007bb018a8c801e1eb148001e0a50c8b00000c803608006490c144080682a41900082469a0400a8030bc4002a0800593154e78807808002cf198eb88056084e1c10000ac804c7d3364038c37915c021c54cf8c004c080370300422480020800c613ee108803c2426b00028080006b697620804808ed0bf000030807808001bb02c8208030cb7f00000805c1d0004608051e300953481ec080030511bd04804a138578002408a37e90000508012080199701777c805e0805563002550802608001850230148004,
  0x5e9c1c04780800095051a14800808005171e314c801c08005c90190bc801eaf16400032042e7400420800f7f00e978809a0800071080020b05c035003e080059f048a5880520306b400bc12ed8c01861000013257380807c08003f504e4688008084c2eb000088803c08001753e6600803a5842ec00360809bcf0095a08018080349705f010801e08055270020c480ba04a9400036114ffc001809de6c0002aa3ce00010080f535003480800c0800829001f98808a44ac3c01b20812d190016108082083c73d000054801e04c2f0001e08016e1004c8c80ae080010f012f1880780931c8001a0869e090000a480121432100094080027714b338804a080a141002b9c805a14c4a00198080004308001d3072311000608171bb000fac80b80800823001fec802a0800d1f6456608012cb808c00b00800d8b00359c80ca080263f0080e88026080775d000fec8018080035b00e2c4808808004c1008ab480780610a4000c,
  0x15939800160831859000054801408053e900106c804608030c700c1688050087dfb100005880be080159707494c800282e6980046080ba610001ec80da915628000608098cf000964801008329ef00044480121033c8001ada048c007806a3840114208394001c0801af3023004804ecf73080050d76428000a08059e900443480c862578c0136080004f3e1e5880080800f0b1280c8802238dd2c0024080a6910076a4802a314a480036095874000e13546000dc2fbff801f48331800240080033b00520081c8a354300058051240002a080085f1d6ab4805a08006d30045d8806c0803d79000420813202e3bc0056100002b458d50802a04b934002e42fa2000020457540052080007f08000a30c13f9014a9ef94c000804ab64000a0801d21004ec080368a09cc004e0800709034b1880203332a8006c2541a000f6,
  0x8001c1023e38800c080d463001170801408003cb1e206880100801b7f0e3f888036082fe2b00006c802608dc70000a080094900452480325ef6280030082f5bb0003288010b9383800360802d7103f18c8086cc44600148080075533b85081b623c994002c08016a9061d5480420826e81000548807e080d9a9000724829a0800a2100c69883880b7df800682b3bb800280800295043ea880240a7a60002c08004e1003c988034082a875000960805a08c9c4002a0642d8004e0811461000b0480201f0e940114449cbc0010080010168a1a48056080038f0e2568804608001cd05f0dc801208000a3cb7978807e1251b4001e806ca000544c5dc800325ac7ac00c4517ddc004208008c31a1dc8815212add400600800f53011e34804c0800137896a0c80901c19f400063bb6e00008080103d0945508060081374700013081200802b33008cb0860a0d5e640002,
  0x8012b90c7be8803c473860001010000179bec808282080003507d3348044080eb61001114801080f1b4000e08002e30060e88090080e4470054e8803408001750321f0857e026e6c00363466a80046080163d002a24801408004e10146fc804008002591090d48018082b9a50004448014089d7d500004c802a905ea8000654dcc4001e555460002209f52fb00000c80080800a934ee5f4803c0809589000eb4808808009a90143dc801a080011b17db50801e08da58700001c800656cc78004e080708d00021480100800d3f01500c80420804d050027d8803208276b300006480820800859776fa0800208053ab004a3c8012d42df80012083bf390003a480fa02b56000420800a2100a65c807208097330020b880b021b8e80234206cb000840876603000028820a08002e301af3c84c21dfab00022081690f00036c80360c1c20004a6fe59c000a0800a853cbf28808a6ae8ac000807fa840016,
  0x805471000ac08088080433300e3d0800c2288580012080089f00df5c801e0800377024f188012080eac5001d7c803e08a0a270000c880940802a6b00acb081dc02db3801e6080036d147ddc822e133b10023a080056506622c804c0801a17006b64800616b4f800020801db7052f0c8006421c58000aaf4fdc00360802c81010f0880060800fbb15da7c800e08009350d3e4080a608003fd33120c80242276ac0054250f7400b0d733fc015c0809917008984804608000e90425a08050263bc0000a08037a3002bec80667b5d60001806f5d0001810d280001208000ad01944c801e080116306bb20802a20f55c001201c3680072080094f0021b480a80b6484008a0d7460019a0800283080035901bbd50034080011500dd34801e08044bd005c28806e08180af0001b480240800641003784801601a1a8003e058e7c00640800a310bcf94805608000ef08003e5033729000408092990002408014,
  0x8007d300450c830c0800ce5049ca4806007461c0116070cf000160800581107994804a0885dfb000130801e080bbdb000f2c8012080155f2f85b0803a08487610003fc805a08ab1cd000078804808084f700c318800608006cd54f15c802c080062371068c802a04e560001c0804e6700efe881701000065080008302cee90264490cc000de084e60700005c827036020c031808fd0400580aa874001813fb54009e0849f190000c8803a08124970006b4803c080010d080022d02d33d002a08009595aee98802c2e2140001e080085d004c24801c080042505775c8030080044f15b97c8012080017f083d488002082f879000334801e08033730338d8800408000b302b800807e0816a9f000a14805a0803d9d0069f0803c080b5ff000ca8808a1441ec00a408009eb02014c808a08000b308000e51e543900760800b93003dbc802a0d1bc800261e26b401560ead3000d00801933001cb080360b4ccc00b001dad4002e080033500d1588014,
  0x12a478002a080052900a38480540ed64400762c87400008080ee4900023080c60801fb5002f84809008000c1d9f93c8156041a8800220802d1f0046bc80180802419002afc806093c96c000e0a18f5100000880060800119020b648414080a493003fec8232080033b077d9080060849cc0032080042d31c400812a0accf0b00000c805608157c1000100804c08b875300007880784d7a38004408001af0b13d081ec08008cb58c8e8805202b13400a204017000120812b6b00018c800208613f30000688010027d08001408000a7080015d035841004e63ec74000a277dd0002a06aa0400360812271000150803008017f301e5708122084d43500005c8024080ab1100056c801633493800484b646800b08e35e8012c086d7410000b0814a080008b02c4a481cc08214e100066c804a06dbd0002e01d964004a080038b006940808e158e2c001208016e100210080200ca8400046,
  0x800a210054d081f2080260f02441c80d2064238017a08002330140148018050bc4007208004190f976080640802c09037e188110ce538800520800c9520aa1480241deddc00a2c3ceb80054080480703ebe080364f5cb400060801c8b0e68f8809c0800d8d005eb08018082fbfd0005408060080003d05b680801409364f3000028801e08019930008fc803601bfb0000a02e68c005a87103800e408003056df26080e40802c170037c8803c08012b90010e0819801c650002a0800161b1d9748032080008b08000c501d309007c08188a5000600801a0814e2d0002e48012,
]

theorem S0 : RSFrame.seg 52999715000000 52999715997500 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410100104414014510414504500410514500510414104104100414400110514504514514114110100514414014510104504410514114004410414514110514404504004514514414414514114514514014514414504104514514514510514514514514504514555554514515554515514515514504555455511555514514514104415514515514514514554514514514555515555550515555514554555555555155555554555551554555555555555515554555514555454555555555555555515555555555555555555555555555551555554555555555555551555555555555555551555555555555555555555555555515555555555555555555555555555555555555455555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999714991808 0x0 D0 7675 = true := by decide +kernel

theorem F : RSFrame.finOK 52999715000000 52999716000000 52999715997500 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410100104414014510414504500410514500510414104104100414400110514504514514114110100514414014510104504410514114004410414514110514404504004514514414414514114514514014514414504104514514514510514514514514504514555554514515554515514515514504555455511555514514514104415514515514514514554514514514555515555550515555514554555555555155555554555551554555555555555515554555514555454555555555555555515555555555555555555555555555551555554555555555555551555555555555555551555555555555555555555555555515555555555555555555555555555555555555455555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999715 * 1000000 ≤ n → n < 52999716 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999715000000 52999714991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999715 <= b) (hhi : b < 52999716) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999715 52999716 RSData.cov b hb hlo hhi
