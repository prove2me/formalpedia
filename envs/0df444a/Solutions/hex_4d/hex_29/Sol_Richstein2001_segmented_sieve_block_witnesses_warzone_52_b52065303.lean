-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065303
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:52:37.077036+00:00
-- url     : https://prove2.me/submissions/13d0cff6-5619-4946-b4ae-60104cb22353

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065303. Every even n in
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
  0x1dad800780254b8019208003d70d4304800c08001c99ad94c803008bbdb7000024801408003fd080057700aad5001208006cd2d4c90805e972b7c003808f5a53000014800a08e8f0003030d290001aadca34003607e4d00036031b040006bb3018004c83f2e0002c02ce780004046d40000c042918005a0538ec00ce08108801da080228701b5d4840c04e3cc02de2fe57000ae11620400480822dc5001324806c080326f00539c803cbeb91c003ca6b6a4005e08016250986a080061c338c0006042af8001e080685d00636c8030060a5c004285912800180274f8006008002c52344f8802c0800125d9a360803c6c4d4800105a6528001808002ef01198880200a0993f00000880300802dd3001cb8801008054eb02c9288006a2bc7c0006080006b123cc0801e0318e4007203e8201614,
  0x899d30003e023944004e081b133000128805a1126940106081c7b70000a88150293bc8031a080046900929c80ae0803259002ea880a6021924004a082515d00099880be08095e300ba9c812c0800e5903b5d480f0079b8400541d3e1400060826add000360801a083bc690001ac809608010c925b080806c0680c8001c08016af0abf90801e08000470800125119a5500080803f3b00136c80ae6cafa8021008001eb21108884a83418380032082b775000694800a08043a5041e20801a080aca9000c348006019ca0008804f0b0000c08000d310a418802608000895ad8f48090048d0c004208427630001188018028138001c01caa000ce35ce3c0024669f8c000a0801aab0bac78803019b0d80012080151f04dae480de081dd610006a880380801ac91ca57880700810a0f0001688018448638004202e2fc002c0827e5900005c811e054ab006ce08e4740076,
  0x26b280054080011502e2e0801e084480d00019c80240805beb0226ac80be080564d0046e080aa082607d0004e4803608002e3253ee08022080016fba65ac87b20ab1b800e41715b000220800b2d030384801a080576d019708805808003df15a8a880540800f0d65a5a0806008069d3004320800c08012c1001c988002080e44900013c8024080fb2d0039d4800a0415f80060081364300184880687bc298000608884d10000d4800408007cd03cc0c806003300c004208000111e780080180417f00014111ad800121eb56c000c491a2c002808039a1067314807e04ae2000780280500206083b39f00007c83ee08354190005888006080031325d24480f2d2f5a8010c034bc001ce1adda400ec04f9e4000608016cf001ac08018080474d0027508016080006703519c800801f4e4008e08000fb019ed8804e0801ad507ce9c800208010a30a7b488016086f2e10000e4800808041b701b9f48016,
  0x1f878002a03b18400060819cc300043880085d15980010080094308074880603cdcc8001808000f108003cb04fd29001a08061cd011a448022023f40009ca850e80078047658002a0ea144003e0b07c80036037e7c02b21a1478009c08100fd0029c080102bb7e000860800c5f00e8fc80060801b7f0e69d8805e08001cf007c5c800608001a30f4ec0802a0800d2102dda480de05115000420800be1003624810e08001c906513080e00800371007250807262e99c005451e7dc00be03976801b008028ed00b44880080af1c2f0000088046226d040168081fef70007d482e40802c8100f20c8028080c4b700023480060800e950a8bb8803e0dc064003056d60400100801837013e3c8080081127f00016480062edb90004c0824fb5000a38801a16b64c003414c334004808021850006e48050083944001e08008ef015e908060080065508ae308054,
  0x80363b00741c82ae08004cd03ce38803a0eea7c002007405400300807a59000614800a0801147002e808036040884001e01e6a800c805a68801780800f5b1b7f9882c0080079d0e243880760800af1417b34800807b364003408017a50aaeec8062080222100c7f0803c08000c50800161037959000c07e4a0006c01c678005a08094690018ac800c05f83400be080510d002d00801808006797088d0803007eab0003e041984004c08008a527987c801408010213d5d4c80b4515414005291f5a8002ab8d57402120800119034a9081d208027770522248002027f08006a082de2f0001448032080008b060f10801608099af000bf4803c1bab0c002a099b28015e4cee6c01901710e400140800f59003b8c80b205505000143716f8003a0802737011b8c802019e57402dc224fcc01ce50ee40010c082dff7000768801a080089b00f6dc805e,
  0x802d3b00d278852a0bce99900000482f80801c27001a64806c27e28c000c080019108002c5031a65000c0804b65003a2c806e08006f7033e2080d20806ff100155c811202a528002a080025f07c524801e08011a71297388008080042d122608803c6f64000024080429d0007b8803c022f40001c6a49580002028414002846281c000808012bf0010ac8012080004fd9b980802a065c440010c63bdc00b008020b9020014814408151bd0003948702335e6000582906d0000c0494e8000c080050b2b0140801830fc90002abee7a400860cc050006c261968000606d8ec004057efac003c0bbc4400440808ba9002d1480160800fd102aea0804828ebd0007208005b307e5948036080074f59b4408032490234000a0d39680038397778003608002ab10bfd4803008001010df444816c0808d410003cc801208018430c0f9080b6bb9b5c0190,
  0x80057700dfa880060804e1900d30c80a23da428004009423a9000018802c04f0d000480811939000140801e0c80140064124b84001403415c0070080089f002064801e0808ef70001f880480d25b8013252ec0c0026080349101ec388040080071304c818808008001fd0afc58802264f07400061e8c280032081a08d00049c80360801d9f000778800a03c9b4005a0800dd50073b0809c0801cb714b9c88084080bdbb000210821e0eb6ac0234080125f00135485ca08034e100ab6880549df550004601fecc002408008213af23c802c080141b1931bc80049c2ba400149abb14006608005270700a88004080055d05b800801a1f357400168b5ae0002608000c561ccf480220237900024083db41000168803606f5dc00420800469345be88002024c64004608002ab21850880420801e17020d6c802408690400360800665003c90801e080006744c2748066,
  0x51ab0001208003fbd043dc80320805003002f08801c049e90001a0b95cb900000481180b4714013a80f1580084080055d016850801c0801a7d000eb880420801741002a848054093d2c000e0802a9d000610800a080003506b43c80480fa1dc0036081bf910000c0800c08003ad17b998801218bebc003808013d90b371c80f40816a5f0000e480900aa904067a0803c010236688040156078000e08005ad00499c80180297a4002e149070001a08006c501fbf4800408057af001704800208001c10cdff080480ec92000c408000b30174d8806e080fbb10023a480400800281080035500afd5001e019980004414430800820816769000384801e08002f5780e88805c7df3000064080568d000b28808a2b2f3c0014468124004e080fb7d002fe080a00845a0000e3c723400a60804c930012188032cabbd407d2080a4ad0004b0803e080013908001d3013a0d001c0807fed0002948002,
  0x19a1b40026207ec000180f90d000300800cc701b11080a60800119072ce4800c08f0ac00a44e3f1c00e4080167501e46c801209c158000a0a94ac007215f060002448f288005c08010a500182080e20800ceb0018fc82484ef8e4030014ccec023a02fe1800120d0ae4001e08030b90040a8803408018550069f0800c08a3231000018805c0469c00028080296f002190803608001f7007c5c800602e878000608003b303cfb480300f642c000e080044f2947908042080478901d404806608048470047e08198023b70012c0801a93001b88807008002d702e3388012080348b007e84803608000e9045d988012080016700fa14801e02389800180283f800540b0910001808035b7013bc080c80800ac119c4f0804808013ff002de083460801d6903dcec80023703d0000a0811d0d0000fc8018b58da4005008024fb08390c80420811771004f58801c,
  0x8002937a789880b8025998005608000bf468c74800a080a0f100286880a40a7480000c08003a100c418803aaa6c4c0014082dba700065c80100801b3b0238ec808a1151580062019fdc00341e5c4c000c08001670b8e54802408104ed00459c80120802b990816d8809608002e7080033700711d000e08071c3000da0800a19497c0042026418002a0801e9502f5bc801271ac30000e08bbfab000044803a080004f08000ef03c001000cb8b4680008081707b001b088016080029334e924805a1887780050027b3800de074cec00280800cb3002154800e09429a30000108052080dd5f004d1c80de228090047c01ac4801ec053900019c22b01800ba038784003006ce64002408023dd0091bc800e0800abd011b908006b6992400c4080029500558c802a08003e5dbe8f88056080384b003c5c800603cef000040806fbb001308808438c5200014956b180016,
  0xc86fd000300205b00066080340f002ba480060800251211c68803c08001df06540080320804c57008b4c804808043f9003f2c8082123d08001e2405dc000c08cc25d000084801e95881800126128c400121185f00030081e3a9000270805a02d204003804545400060800313074fe0805e064554000608077ef003a98803c04db2003a40800cb30a18b8834e080061f0164b480240809ac300aa2480b2059190000c05e78800060802e3900576c80680803745029d8c804608006f10063f0807208205c00b4080030522088480f608023d501d1d8803808759830000288064080668b0005a0800c2c9aa800140973a000820800419080044f00bc4d000c08089fb00027c801a080109d0028f0803c080065b455858804e52096c000c085271b000154803a080092b030270800e20495c004c0c63e4007407a32c01a8080340100fa5c81a608172070000c8808e7069a404b2,
  0x800ab50657f4805e094ba8000c0800137018d80803028ba20000c080003b08000ef2607790012080015d84a0ec805c0803143033cac8154080040941445c80480891e4003e3311780006080059f0057948058081bc5f00108c81f4082463d00010c8318080c18b002c24801208065570018808096081997b0006bc803406408c003c08004691fd5ec809e99b25801e62732cc005802991c008a08003472b2f7880441440200046080067f00992480140b76f5b0000048010080149f02a564801a08142270003e880dc08001b10c8820807208000590800329159d2d0012080039708007c90057790024c101700006081ae9d0011ac801a08004630a3430801604fd4c00260c9bf800040802b6f00ced0801408000ef176d8882340803469040040832a12876400de08031db00f550803a08061c70004d4813217065801340807f610001d080a207d8c4001c0980f4005c0802c39002b04801008228c500021c8032080004f02d9888004,
  0x6846c002408017f500f7bc802002b9c4008e1d6778015e0800335005ac4805408020ab001384828c087810d0001a48048083756d0002c480e4024504003015669c008c0432f40324bc58bc0028080138b0157748008080048b0075bc803c0a4704000a080064789311880020898ac00fc4ef25c014e08000950d5000809008185950002a080380800c5f0021b080ca0800277014424801208003d766277880200ff2f800960a792c003c12361c000a080024b3be5c080120800a852668ec80361972500030045e70028a0800b9b044d04805e0e7c0000360801949162c0c80560800427102128802408040b70015e0801e080031d0641548276080006108000e90c9fb901920805a1300126480760800c251341d8804e080022d1270d4801e080217d06c3308014913ec800400800287037bd8806008005a70068b880560800685377b54813208038dd00048881560802a8b005ee4800a0800359cf21a88002,
  0x57968c0090603adc00524bc2b80008080c95f000538800a0805e2700122484bc057c3c00260801981000e308066557fd40004082b9a9000054801a1d5918003a40b60c005a0801ca311e6208020b6d7a00030124b40001044d420002c081d86f000128803008007bb00c4b8801c08392b10000908002152f5c005a08216af0002a880be0800ab59029dc802a0833ac90001f8803e0c3964f00000480040804bf7002d54801e027048002014e76800e4096b6000ae080041900a1bc818c6300dc00b809b2abb00000c838c040f4c01cec4cd980012080540d0003ac804e083abef00026880ae0801327001e7c809408079cf000ec4800c01c7ac00da0801ea10026988022080a6d5000354801e082cb4f0007388018131a480092080588d0019cc80101ac034005c080181d0026e4801c08009230ce874802a03b700002a1a2b3c001a04b0c8005e,
  0x80101f00c2b0801e0802e3f02ebbc800a08033fd001c20800c068c2800e401f2c00018a2af50005a080094300ca2c81be080006108000a702fda10144080a65d0005688012be979c000a080015d0341a08038071f90004226d40401a2566898004e080028102934c81bc08368cf0000fc8102074f10018208305470000c4802e080772d002550800808007450a6a608010081f7e9000540801a080110b01e6ec806001afa4002a2ce34803be08001b7040d1c806604c8f0004e08005cb54621c80020800c950126d080600800be90083b0804802774000580248d000a40800dbd21ef6880463d80540026080152b007fd0801e053a340096083668f0005c8800a080058f3319a480300970d4004a0800a81aaba8080b208003773caadc83ce083ccb9000080801208360d10005448012bf3038001824b6d80040080a6b500019880180802209109e78808a047874003008035bf000f848014,
  0x801c5500db18801e080061118ecf482342c64540368080475d004f6c804008077710055a480200e1794006c08000470800209036f7d002a080045500b248804608001cf06534c800e169520000692de8400280805b2501386c800e23c06800641c0da00006110c4c000808695990000bc800c08009070766c480be08001750595b08126025b2401084c533c002c0891b5f00004c802a08015bb01fda88100082f7cb000258800e0826fe9000a0c806432ebcc00264e98d8002eb12e44004860d9d40086080db91004b40801808044a5000650802e1fd79c003001afac0416080028701d278808824019800300800fd3003a388026081f74500008c801e0800d8700db10803606550c005401cc94002a08024f5010108803c080179501b2b0804056b41000a85fc4000098a4305000be081e7ed00041481b816f0240012084fba70001c0805a0cc92b9000004804e,
  0x601130018006f8f000180802b69011920800a211af40084333fe4029a0800f0d009ab080da084255700007481120708180140080035504e0c8813c06dbc0003c82bf48002a080c091006c0c80142fa224001e080366d06bd5080300800bfb146330809a0e1cb4025a0838fbf00008880ba02006c00180807d9f0071cc801208001c95e05808064085a0d90000d881220822f09000854830a76f7a0001218e5a400060803d7300cff0801e0800eb107be4c8018d5cd8c004808006f702d4748054a6128c006208051710072e8802e023a24007a8ccd2800520800ffd0125048066042a9800c2b911b401380800175170f5c8018080e83100025c8040202cbc002a0800d8d0087f0801826f2e0004a080160f006cf480420cd558000a08000e549c05c808a08051a70017a081920800b5d0030b4809208008db1d3b4881b003b6080028090af050000188060,
  0x491880000e09bd8c00ee08002cfd14a0881140801bd700a7a0801a762fbc000a08605350001f88006345b34002604cb40008808000a308001b7094771002c7927e8016208001af080052900acdd00481ca84c02a607e718002808a65bf00004880e44ecd20007a08005bf0289b4809617d38000240800581ba9c28802e08207550000e480ea08023dd06cfa8807e3419f400960800089080059505736100ce17a5d40070a0c23c000c08b843300006c80720800cf700628880320804b6d0028cc800a2d897000840802635055de8816a09b59f500001c807009bebc0134080300d01d0bc80601375340016080153d0637e081da08665db00020480aa03c908000405e77000200837067000230805807722000860824be10001b480460800dab1c9818801a08e74d500005c80a00d3df4000c080007f0666fc80aa0800d0f02d118820248f0540006080099b004f388098044df8000c,
  0x802b13000f10803a080005907641c800c0800ddb2915f4802a6b95b0003608035510090b4800208002f519fbe0810e080051702fe04819c0803dc903761480320801a2f0311a88076080ddcf0040ec803e080107301fc00801e0803661003d4c80960800095147ae880a20801723000a4c82680841d910003848080081317b00199480be0835abf0005888140081400b000338805405cc20002808b309b000030800c08000b505545880184a8ae8000e4fc49c01de01a4f0002c0629d801c20802629001e5c808a08001e7036e8080586f4050000c080115f0e0a78803c0800581cdd1c080f603aac4007aa807a0004608000891b806480503bb3fc020a080128f00b9e080a808008f500ae108096080119b0c0d64815c052b44006a080797300085880360800161059ff4801403388400404979dc004e481818005408002691b84c080a808c475100003081f21f39d4001e0804f07002df08068080746b00d1808100,
  0x80010d0418d4805a080016f05629880024c7ca4001201b85000480804ffd0022c080c0270f4000a807381000e20800049080006504a275025823573403ae0401a0000e08497fb0000f48040025f5c000c080217d003e1c800c8ccafc0062277f90000a08004634ca874800e08007d30052a080240836019000118805e0802c87004be480260e3110004208ab82700007c80f60800ed100242081ea08012b5017d3c8006422ac0001e2259fc006208fc5cf00004080420801ddb001c54807e08009a95b39c0800a669414018e27ff5001380800949072a6080fc0f8b18005201ed4400a80804de1006e1c80080a16355000014801c0801a691b1bfc802c080b467000214807e080020ba83ad88132080e61d0002ec80a808002a541208480940292d4004e08044c90012608036031bfc012e0808edb0001d882b678165c001e080044900c8108054053a78002a04497c0062,
  0x439b00038095ba0000a0800f590744b4800e08278cf000e908018663800000c0800755058e08805808151db0000a8802006cbd8002208058ab0117b4803c084793500005480620264b801ce278c84025c0800e7d07bdd4821c080096b001adc803e08003a90f307080780801433345f808004080142f05a1c88030080348b03d54880440802ddf042e50804808002b3be7e00800c03bed8009a0800623009534800e083acc90000f88016080013708001cf00fa75001e820110005408004073b69e8808c067550009a0ae21c01a40800f0700b034806208001cf00cfd0801e371a7c000c08004fd072a1c8012051ab8004872d568008a0484cc01c60802b550032b88134080ada5004160802a7013b400582b746c005004cb3400d21d3b28010206537400120803037000a7080340800371014e38800e08011390a40bc80780b668c0004080563900cbc4807e14e9080006,
  0xabc06c000c1029e400320800a3146406080041557d8000602bee40020080a56100190480700a41ca500000c80240800283023c94802c05647c0072080c51d0058d88334021b400066080832d0030fc80321d15f0000a0800e5900560480200803b8900046c812c0da48c00f608000a7065fc882fa47a734001c080015b44e8e48002080ab07000898801c08eb05d00003080180800097c368a0802a3573cc00540d7ae4000246e560002841235000960cfabc00840a0164000808064c9014cbc804e921950000a0858c0d0000fc80900bf034007a21e7c8003c0800a6f055cf0804c08028070035e8801e0802593001464802a2ce488003008040eb0066a880c00800e8f056958815c0807a27002490822a08001510245e4817a0805d310079e8811e081964300035483ea0807c07005c58801803c5e8001a080184d024acc800c0803d73006a248010428f340006,
  0xf605c003a080006129bbc0802008013f3007a008064080340f032778805a1b94a4002408001150183fc805c080074f00373c802a087bc95000070800c0818b1d000458800607a92c009608032b3005320801c080061101717880e0080091d61c138802a0806e9f0072f48042a7d730002a0838c77000094808838dcfc0006d37a60009208008ad0247ac80700805f7700075c8006033cf0005c0a2058001601a49c00320806ebd000238822608025cf00959482cc080162500b0748016c82e1800b40a1130002c081e83b000c68804e0800463007c94800a26aee8003e0caa54b00000481da080044901239881b00801369000c5880a8080119b0021588028080013308004e102a4f900ae29cba40042034488001a080008b44d9a4801034e39c003208007e1033e00801c08000ef01cf38807409302000420800fe904d33c80460803401000e1081100a8d30022608017e1000bdc8146084462100012880be,
  0x13109c000a08018d700457881324f1994002c0806efb00861481b035410c00b80812497000a7481160c0410000c08009ad29f4b880f4080a9b10002108014080c06500515880060809ef900392c80460841dd300039080c60f53c40008080605f0064dc8064080222b0c07748044080045d1c85ec8064139d4c0108af52340386080882100fda0812608268ff0003148010080010d0111cc806208013bb00c590801c08012b32331d8808408004c7009570800246d954000608011f5020620804e34db1c00601f5d7c024a45c6300084cb3f58015008032290008b8800c38e230006c08c4780020080242900e038801e07e07c003c0800335009ed4800c0631f4003a055a2800442c3830004201ed64005e78945000680800647002900804202251c00ac180000b392cf4810e624cd804b82bb0b8005403a7b0000a09aabe300000c8014,
  0x2b1c401fe0800e5d05f4d882dc049830000808003df0708a0801c080031d025518801e08048b9007584802c65bb6400129dc150007228bdfc004c08533ad00003c80720801c450081f08044080949f0005f8800c0809f4300dc9080d8362900012404a9b80116a6ab6c0012080e1e5000248800c4a24f0001e02095400120807f19005bd0805206561c015208016c300c86880820800fe90c11ac803823257401023ac4f0001c08027d1009c18802a0830e2d00048c806c08084f700731483f6082d3dd000060802490274800cc080024108002770396010008082cc9b000070801c080018d0cf55880200589e80070080364f0064f881640800115240ef0801c0802c5704849880020800257709324802a083d5bb00004080060806fbf0075c4806a080079f2c9e20804a080079d02cc5c807c080006708000e30678b5024e042d48001208427db00010480be2a5c88000c19278001640837d63000058801e,
  0x80424300baa080246d2e78017a08006fd00e0e481d80db20401d00801ca501040c806009868400220ca6b00012126234001e08007ed03b730801283e4c4003608000a708002830a0f2101f40804f85002ed88018080431f0021c88024100001d73c600804608003ad004bcc810259337000fc023da8027e080103d10eff4801c0805df1000b7c8014095584f000014802a0743a8002408000170cba808232034f44021004bb9400660800a8b586830807220892c00c23ea5d800820800e710368f4801a0bfff000427c9994003c08deabd000014800a0802bcd08d18080028b0bbc00280830e89000054808053258c004e01fbb00078082db230009208202080006d0f035480f204b9f80040080ca9f008448817c081919b0001c08034080001f0e9a48805a08058c700099c804e08005b37b3c78800e0800d6910b05c804c0805f09001ee48098081855f0003d4805a08000c508000e35b56d10046,
  0x800b2d0016c4800c127064006641f2e8000c0288e000240803d91059218801201f79c000a08056b1001320802002bca0003408170630021a8800c02916000325342bc0036060370007e04613c001822d1ec0018154fac0016964d880014792320001808013ff001330802e08072ef00060c80f0083187f00093c810808026ad00d43485ac0800b9907b3cc8066080020b008400804481bde8004808002cf0c25a880243ce72000169ccad4002604b7b8005a08002f50438c48040080061f01fee4800236b83000600d86d0003a89e704014608001b108005d100a15100420ce89c000c14a0f4001208118a300037080460800161049b2480140802d4902acc4800408016c3002d9c802608116fb0003c8802409956002c2031a7c001e08000fb0433208072085bc730000548014065ac4002aa1cc00001634dae4007a,
  0x10cf240448081a60500060c800608022f7002580802013f7c0001e20b36c004e08022630014788022080e4cd0002ac806c080082903a5e4815003de84005c03ccbc00300c974c00166a29a800180b1e8800320490640004a5552c00569f2c60000401b438009808001911de5e88076082666b00006c823a081ffc30002e880e063258802b8080e749006148820408c49a90000708060087e5c300005080040804fa5000948800e08006d303818c8016068c40000e08023e300073c802e0d29d8002c08162070014b0804008001fd0165f0809c0a8fa800440800b9925c27080160806713000f54802c115804000c63e7dc000a08001853a0980803625e9e4007208006a301bcf0807e08000fb02e53c801e0a98d800ba08003b9053b74806608034ff00466882fa07e7bc0594c0afd4012008002a501a16c8078081260d000a8c80020802dc50027c88006,
  0x8000ad01a7b8831c861810004e0800fb3001884800808018850030ac802218dd40004408007731491b8804c08003591c8d2080500802b3f00178080040325980026085e03700026c8058080383501313480420802a97011fe8801a0806f11003994800a0800089022dd0803c067ae80032080279b01ab94808e084c4bd0000a8805a438444002408002f5080060d00c09d008c0810525000134804674d738000c0800517009600801408038990036888096c73904001c080121d1553ac803c080233300813c80c008000ad04f77c823c080016f04456482080819f75000594802a1df8e00018080681100f390802c01cd78001c0a0aa000480cdfb0008008027b904a6f080e8080af5700048080320815155002a74806a9028980060080091d0958988018080025f02e5d8801408000fb0560308006080118144a01c8088081099900396c804a080017b3bca80809a0805d3101f08c800208098f500c96880b435f2a0004e189ac40294,
  0x1596a8005008013df08cbd880a60800527071a3c8074093fb6d00001c8004080ff4001401fcf4002a13f01000160b5cbc001e01c8d8002408002ab0080a0804a0c2b94001e081e5cb000b50802a1db2a4002e080015d36f42080a208050830056c48048076a04009e25a750012008032ad0019f0802208212770001748284083d7710002748034080021d080025108145d0398080c1e700053c802a09b8fe9000008802e081d7eb00167480b401b48c005608006bb002bd88028083c580024395490000208025ab04b224805a056218004c080009d06ca8080780801d7b017910800c0808c8f00070880a20801d0901f1f48006053508000e080281305c25480c4083c895000534800202b48000701c3920000c081ae67001fc8802c360af0000ab492ac000c0806727000b7c8068080092f003374801c4266e4000870d794001c08018671d0eec8068081460f0007dc843e,
  0x8001cd028ca0800a054504002cb97e9c002216bb700012082c7490001a48002080102100cab8801008021b50016688002507134003c01a57c000408c75401142b7ab40084083879b00011480200846445000184800608001b7080036d04af39005222d4840008227e3c000a0802c0f05e56080301389c000ae622df4008090559c046e0800067028eb881e61df3e4000a080152b009df88036366ffc0050db466c00040803d73002ff4805a080004706f960801e08004fd08c8148020080025904e12480400aee04002c0800c07001db48016031ce0002a025e84003c18b19c0030080103900902480620800ed5001e108018080644f000440806405d79800c00810a7b000288817c080004708000650c4d0100e274cfac01d0594ecc000401e72c001808000b308000fb02fff5004e08003f10baa6880c6080399b02df8482a801c34c01ce1305100034,
  0x3c7158000c0808a19004c8085462ce71c00380805e39006a54804008070570041c480080801591000b84801625d268001408702f50000208010165a80002c8d5f98001225c5040058245f0400080802527001ce480060801843000c3880300a07c8000c08010f100214080301585a000420800dd500653c8016b38ad000120803d85002cf4803e08007bb038270801210d94400cab490d8000c08000e301b3c080269ef1ec00c008003131d75d4806a08000df01abe0801a12a564012c08004d549696481780800be1030e1c805420f28c00c8179ac4006a0800161076bd880b40800c9109dad0802008053ef000a30801c080716301b648803c0805c87019140802008008290087808078021f50000c113b4800040836dc700009080980508c001360916fd100003c838c080059900d3b4803608110c3000530807e08318c500077c800c08038330355ac80820260e8002c,
  0x81c1d100018081c4080f367000208828c080b82700372081b8db8150001cafcf0800180801a7d1e1548802c05aa3000480800e212b8860804608051cb002ea480a407496c00105896d4003608000a3080028105bec10032080060d08cf2480a00815ba1002a248024081507300029480080802077003a0480160b60580002089eb5700001c800602f4c8002408011c500674080a009660000420815dfd0000b4807a08033a3002bb8801c0809b27002850844693755c00d009f3cc006e2751e8003008041bf045f8883483a1f38003c0800713138b2080fc0800355013f4880a602312400065d51f0002c7412180010080159b05fef8802c7933c00040cf09c00020080080f07310080186dd6b000880807a4b009fc0801403f08800360bb05d900000480040802e1903ce34800c081e0f700045c80360841293000120802a08083e900030c8018080e9d700020480300253740492,
  0x801bd9004554802c25e514001e0801da503ad80808e2a5274001e0fe268005c098d019000010801008040a3009ed08128152b0000c6080d169002284804602092801ac0860551000190812006b150001808043e7000520801008000710507008018080003d04c5f0802605aa3c005a0805b1f005ff080720d952c009a98e99800ae02a3fc02b4082bd4011808023ef03d7f480420d2b40003c080b3f90017e88054084467b000060814a1212fc0008c04594005ad066a8003c3804d001360800b11003c54812208016f7005560800c082f9330005f8804e080108700988480b208024dd0a1ce8805408005b3d29ae0801a080010d044da4800c19d3b4000642b1c800640814791002c4080a2084690f00012c800e0570a0005a080260f008e54803a08059bd02d648808a0800061080006d03de3d021208007f71ad100803406c8e8000c080003d074e80810a2cbdfc0076,
  0x2c4320004e01c59401a2080012522290081702f4020002a1a37a400281bffe401b2287368011408d338700005080040818af3000b2880b4019f80027608032f9000b94809e764438002e1c60a4005a0800c25023c88803c085424d0001b0801e0803a1f026b1480b608d51800fa080da0f0017ac808c08049e10016e4800c0807af9016b048076081c18000813db8800045a390000021ec944007ca5fdbc000250000029184d0c0400808923001f80803808013932106b0803c08006d908036880c60f835c0054080118d0037c482e0080040903cf8481f42eee5c00347f81a400183ebb84001a0250d0002a08041e70045ac805808b7fb300003c821075447c023c080151f00193c800c02b4b400160800b1b00297080380335e00096035264000c0c3ced70000048012096c0800640800199c3177080021109b400ac,
  0x800eed0bbc088006080843b00480c800e088eb17000020802a0801b7f0b49c480a048e8ec00662f0c40016a04fe04004e0298f00046083ba9b00009c802a7d40f00038080122b213400803a08000a7d4cc4c80020802e1900a7a88046415f1400262940b000102fa2700036080121f13655480f008978e90000548068080699701afd4808a0842d850000a083cc0803cf1059468800a6342e402ea0729e0001634317c0078088824004e0f490800180800a99013428801e0806521002934801e080035901f080802a080080f001bfc80180809c010019a4801e0806c5b00024080b613f934001608024850a5468805a08034e1001d0480240800e5900c12c8038084a7790001b4808a0801675007a188030080006708006f7024bf900040800fbb02cdc0801a08002cf00f104800a08008ef8329088036080089f00d434804e0801c0910bc30802603154c00120800185084b808046080187f016c4480a20800ac10055508068,
  0x811db5000e30800a0800eb10ccc0c80200800823a7af44805a08082d5005258800c02d4300010080028d015990800c08044590145c88078080d4ab004218812207f2ec01b00230440438080065317a7548010097ad5b000024801e022758001a01d98c001004520400480801ce1003744802008006471e88dc800a019fe0008a080246b002f64806c080024b01674c801e0d72f80036033b340036027c60000c3b5038005408092bf000c60801e080240b02a0248120b040e4008a080015d17f430800808021fb0b3480802a8e5b8400360801933000940807e0c220400040802db5002ba480ce0800da30542e0800a1bd10400a408071c301765c86e40d0a8c008808009a3169df48056080410b0008c0805a748934000a283098001209426c00200836f7d0001cc803c082ab4000408008db04cc7481040810f51000ca4800409d519300000c80022ab480001c,
  0x8079a300445c8192080045505ccf081f0080122900d77080ec080006d2a29c880b20800aa978deb480260805fe7000898800ac315540096080003b040128804432c500005e0811aef0010748078868f8c0006c055980014d0dc6000240801381026df88078c5cdc8001e03754c004008230d5000c8480b60800b1b001f40806402f508006208136f9002bcc80480806a9300094c80ee080002f08263880600800c5f00c3488024080035f069b4080443649e80178047268010e080121d0029dc8572196268009a88227c005a080233305fca0805ab920a400061d92e0000232314c002a082b3510009e88076d46cdc00900809185000324803208003e500ebb8803c599f60001208088610014cc8046774e7000260810bbf001784809a05a27001020824ca90007d48084080012511bca4800e6de448000c29635000788138000180080050b080063d0053010018,
  0xf8f6c0094080009708000d303e3c5010e07837800420806989000d8c802c1b890c000608085a30006a08028080063d0b76f080360e927400488bc6ec0072080143b030e70801a05e364010808d975300001c804211798800c41e88e0029c0806e95015f98819c04b4b0002c8906f8000409eb50001a080130d0243ac800a082f86f000138804408008bd572f00800a08011c3006d148038687c6400781767ac02980ab402f00000c80f80b019400726d1a5800460800bf53e697c805408006d9012f54801e0800fa30144a8804208001c908002a5012f2500260e34f800a80480f8001c0808d4100aa40800c0818b35000168802c080015104e0d0809abe2f54001a10000119d72d8809608681e500004c807c080013d0130a480c008001eb86ffc480f2080e6570001608088081cbfd000930815008009fd07acd0801eb37624002442507c00b608004fd00c7c080f008033b90020e080c6,
  0x1b11c001eac6348004608008f55a978c801e085ff2f0000c08008222010001c080163900c558803c080001d08000a3bfbf81006e3b04ac00ac8b38cc00120800757346548812605b3bc001a111868002a080634301c75c8016080bfb900040880d20801ad501c254801e2b0f0801220802ff90004f482ee0800b1511dfe883a80c1fe8000c08001af080020b00e8c1001c0801bf70009d880808a6398004808004d50044488076a8147c003c080013721bfdc802c068a64001e081965500020080a0080012508001f7019bc10020031a80001204769c00600801877059744801e030da000a00805e0002a080872b000654803c0803095000b7c80c008059ed022d04801e081ec9b000fa88024057e700066096ce4005c08003ad8eb25c801608874210000608044c42a18021402f2500260080042d4a76708124080025105e608819a01ad640022080227304db50804a03e1740048,
  0x153eb80024080064d0070e08018081316f0001b080060bcdfc0078185f640026b51458008808000e5049698803c0b06a000d225fcd4016a01dd5800340800067150fc085ee081f1090000b4801414ca1c00a00800d210065f4800c89b6a4004408000d308001a507fef50058080029522a46c8036081f9a9001140802401dd78002c01f8a0005a5e64a40006080c2e3001de0807e0a8424003a08019a9000b70801e080044f00381c802608077e1000ed880344f230000242bb468002a0802303001be4802c080e3d1002e84807c08000fb0ab624802c080024b02f12c809619d030002e02cacc004a0519200016080033501f26c80bc6cb5ac007e080057700ce00800a0ee17c030e191d1000520805815000cfc817a437718022408015050060b0805a0d516401cc0cf78c0006080121f01d11880180804a7d01c48880680a4428002a,
  0x873b980070080065bc3d39880b4080127100141082423204f4009c09db8c007215e590000a0805245000864805008b0c7d000074806605593000fa11982c003842e10400720800fb54a996880e20801f85113d0c80f0080006b078564805a080092f009330800e08005770cec9c803a06e160001427cae80028080009508002e70478f90014bc648000ca30cccc01040803d91008c5c8022080026b40cf20805605283403120800dd500a37080e808000c7017a00807e08019b504a42480060818c7f000eb88236091ab77000014814408009e300269c81da4f559000640800a1f006d9880020804cf1009b8c80046ba7440012081173b00094880240800355908550801a062504001e1918a0000a022ecc011408007553b667c801208008bf6a4040800eb8e9d4001e080027707a0d8806641c4ec002201eb58003608096d30052d4800808001b7009efc801e080014b080061701e6e1001c,
  0x3b818c001c069bf400a45fa98c006a0800115b6ee0080120802e6f00051c80380fa37c004c08038ff010914801218513000b48f2218009269e69c00a603f22800c0080c811005418829a7711bc004a1d0050001208002d70800883005fb5003a391a28019227ae84019a0307a00016085ee670001bc802a0e982000e6080127d0029fc804e0806751000368800a0811389003cfc804408004ff42895c808a0981f800640800e71001bc08158082792b0004308016080015d0185ac804a063af0016e081a177000404801020ebe40020121d74017aba9320001e0e2d2400840803afd000f4c80c4080219501260c801a01fb20019e08722c02b619e70800f008005e700c048803c06f7e00080081e1bb0000a0803008054f70007c08016415a6400500436ac000417dad4005408000e50ad66480060685980080,
  0x81aec90000c8816c080006d080008313299101d6cd466c0042080007f08001390280a1006607874c000602d388000408005b309cf008030d4fee00012021384003e080056500a0008078080016755a2d080220800b1510af1c82180804c1b000ab4812a4ba45800e603223c006608000f109c13081ae08ce16b00003c801202421000240800a630025988006ab5acc008608024f702167083344179d8004e038fac003e08013070ab230801801cee0000601b1f400060485f80052080156700411c80aa080e76100061080280ff6c0007e08016bd269d24801408003590938ec8010080800b001f74815e058e40005e01e894007a0801d63094bb083ea080059500955480f0a35bd401ce021f400024080da050021e88022096dec006c0d6b84005002b0c4004811465c001030f534001e5109f0002a08000e3033c24800608000e501ab50800e,
  0xa5440c008e4808580012080f04f000744800c0809a57000594803e080233500509080780fa240000a080193100293480140a142c0078080824301493c804e0801d87000808812cc1c8e00238062610014c08021c70023a8800c080a4570002008028080080f006e70802415b5f8004e0800cbb0af2cc80782c145c00660802cef003750800e080099b0020a4805ab4434000402eb9c000aa0802221000f7482be08116a50002308034cc8028003e03ecbc002ed4d0f000121cfaf40014aeebf4000a08001b104b030827c0869dc7000048800e0ba5fc01d806b5bc029608367550006a080640823b3f0010c8802006d74800580800b23954b58801e3f200400128a21180014081a1d1001720803a08077a7000ad48092080cabb0005188022080059f009804801a1b9e30005408174eb0001a880040801a7b002220801e080631d01e50480320836eff0002c0806c,
  0x77fb8c004a782fb000540803b5f00d798819e0800fd908341c815008003c7003c4480049d2fb400d211d4800008080049d00e650805203b0f400240802f11000e04801e080351d004548801a1728dc001008119ad0008ac803ca29f54000e080014b0360e0800408000df018bb8807ebc772c001e080090706b52080360800b8900d644808c0800bf500c02c817808018eb09bea483660800241006ba0801e390c6c0018086888d0002048086080115f0b75d8800c4b5750001e0800ef90168f480300835fc003a08000e58f3f4080305e446000cc3be3f8012c080100f03945080329bc67400520801105001f98813a020a34005e0800137589de8802008011830025b8807c35b68000180803f0d0574b08020113f3000608c96f0001e0e52f40568b22f9c003001b444000808008e98c2f94809a0b8e60000e03641c00840801e3d01e884803c,
  0x808b93002838800211931400420800595039490803492afd8004203c8040036080150b022b188062027ac40048a62d3c01aa028f30062e030f0c000c178d94001208002c5116b38805408004c100fab08012bace6400080816255000f8c8030080263b00ea14809a16fab801220e80f400106948fc006622dd7800a80804e05004c08803803ccb8003014ab38001203a96c0012082f27b0000b0800a05b164004208d1f6b000018807408002f900e83080e40800acf072fc8805e01ce24003c10c91400c028f614004e0806401000558807e08023c9005d3c807408146a500108480220802033000db0804294b23400e4256c74003e01a37800120820c090003a48064080b66f005acc804e080000d711d8080a8656e50002408008db2aff1880e6080245f050c24809c080800f002e7c81ae08003df00aed8811007caa80292,
  0x8956c900001c82b20802d0707d1e882201d41f801fa08002ef007eac822e05da8800780f578800309707480052aa7264004408000c508c03c80280800ac113905c8090080026b01f314805408006f10ee71c8002026660000c1608e80046080116f16b36c80303800003703d34803602dab000920805c05023dd48022080008304951880080814485000e1880103a7f580020081374d00098880045a5fd00074080285b00f11880042a1ce000380800d0f00325080f40807cdb003d388024080002b191f4081bc392a18034e08056b100bf7c801e080076d027e7080c2071dac001c1ec1ec006c08002230167c4819ab467e801900fd8180008080bd8f0024388028080043f05b008800208069f70072ec806c15d3340054226aec002a2dce50001c080007f49e3188006080908b0081cc8038432784005a14d8080010080002f08000590630d900360c0d740012,
  0xfd74c00020807be9000a788040080037708003f50056e900d803f8b800b40800bb9490f2080181cb030003208d85c000a033a380050c8289800067ab30400520805713006468803c128fd0000808005ad171e2080b8080008b080064901f411001887d44000660fa17c00f2141a10065e85224c00240800f0d02f22c80500800aab0044248028241a34000e06d300004e76762c001608004cd00391881a4486090003821f2800054057c98005286e2fc0008083d529000184801c1b2fc400183babf400b4080f305005b8c8026040388000608001e700980c8024080069d00577c8040648204000615e388004e0801645000cb4800c08000a702f55c801e022f6800180802351061fc880421d13b4000e0807d770007b8804c080100300cb1080c808011c3009a40803c08083d5004d788006080105102533c801808004b102f30c80f0,
  0x5753c4000e080492b0040d0800ad61a840014be4a8c004c0801a2d000e34809c080312d008c64805a0803217002850816a1e1ba400d204cdc801f2021bec014414b024006478222c00380803b8904e5fc800a0da700002a080045500e334802a080016f01039880060800a5721bd6c806e07f49002a0082d6a70004d08084384a5800360815c4100014c80c07fb91c005402753c000a08000df1f2a80802408002ef0066a8800c08000d30d13a0803c0800481006b2880060801d69006f2480907d2eb4009c03846c000c08164170005dc801e08003010800493009e71006204e08c009a0801cf903c37880380be6d80052080088301e474805408005272d5c3480a8080022300edcc80740802abb0a10b4828e1089c801e605d734000608007dbcb2a30809a080103f05fde4815e100ba000cc08c158020e22bf6c005c65354c00180291dc0004,
  0x802ff9074c3080a22024d400460802e5b057c608194080084184161880060dbbb400160800925776e808002080043f077d7480060824ec50007d0809a08001c98b9794808a0800dcd052d888042860afc004808055c0026080028d00d948803c08005991059708016728724006c09fc0c022a8c08180424080123103825080420802ab9000a5c801808000ef054864803208a32bb00005880166270240026869c200066104ee400e21664d0005006a3100078080021d00fa00823a0805b2b004ed4800cba5b9c001c0801475009dbc809608007eb002df08012080052f0800827003f9d00569322c0000a0803c4300261c802c0a9a5400420402d00082080565d003a74803608015b50244e0800c374178004a084412300007c83280807361009a8c8042221ee00024080008b080021d024139001e08001d33de4448006082a22d0004b0808a1a13cc00500800251027aac80700a5fb40018,
  0x80259d020358801a65a70c001c08a8521000054801a0275f800be0b049c004e0408f000420432e4017401a7fc02b40800dfd001844804e0801d690035c08028034350004408023f9006b688066080c349005384800c0800355beb76c8024080adf500137c80ae05eee000e20806dcd00635480b40806283005b1480563064a8005e08004bd0c3e9482e408092870005848064080084101b414802c82764400880800593002b7480362468e80050080006197ceb88006081930f00010c800408001850557dc803c043b9c003e4a39c0001e254164004c080098f0096b48032080017b11cfd8808e040af400b61d8180018608cbbdf00001c80ba06d10000840dd2d800820800af3b81ae480300800ceb025ddc812c5c871c00e40800b6500330c800e17f258000a02b9d4006608023dd033df8810a08018c11b22048232082b4b9000900807e370be400aa,
  0x2284ec010e08c9a7300001884b2c2f5ac001e081e425000f68805428f570001e080295d000cec800a08003b9cee200801a5ee17c001204778800340a77c0000e080158f001594801026d09c001408045a300478c8076080167501bed0801a6f367402a4415c14019a08000a703a640806a080024b022d948054080b56f00087c801a080035b0ca6708034a9e70800e602743c001c0902d9d00003c80ae07378803ec0251b0002a0800b5118f0c4802214d9d800260810d89000194801e080096b00c8b0804c17f148000e08065f3000cac805a083d4b7000058802e3f027c001803a56c001a080092501ae488048a68808000a613a64034a08003ad014cf0801c080da1d0009d8808c0800557039260804802de500010080011508463080b6083ef5700010480221b54c00074080012509ecc8806c2ae20000043330a800207ea8580028,
  0xd48bc0048080258d00e484814cca01b4000a0805a2f001320801e20afb400aa020750004c0815f23000f4880d8080215f007368814006638800541c75600042b324cc000408015d72b03748090b055240026065ab8000a081328f0005dc80500275ec03fa08011ab028440801e080040700381c801e0791b80002080280d00080c806c0814ebb000134807e0800283a46630805e025074002c13add4001608170e700021080300984f000d4086c66700003883240801e13004720805a080139106143c80160800b290c3780801408002e70320c880480800c83040ca8808e0374ac0024056cac004e0281e8000e0803f8b0009d48052629268008005d98800420f2b94006423c0dc003608008dd004ad0819a4bc77c01cc0ab27c00a2020ac00018d542f0001a069b8c000a0801d9f0aec4880300800067066c18805a,
  0x808da700590480720dc8f0004408001610ec338803401a3a0003202339c0010afb4ec005637a150005e07a934006e080139f227c0881000800259010938801a1a1c7402200818c970000cc801a025030000ab76a7400440818e9b00014c805227bcd0004443d818008e0801d630148d4805408003730fe7e48126756a6800185193a800480c3c4800560c6d54004e080087100841081800803daf000bf080f6080524500425c81bc0802047011b6c82fa08004cd00ffe8804c080003b08000bf6abc61004e08170ef00204c80060851f41000048801a08029e30042f4802a080421f00f830802e9bdc6c005a08005db00342080b608169df0007e4803ccc581c00180882140010080006b0404ac80360800017080001d1f1401001408003d100adc88010c07f3800660800161042a4480263c686000400800aab0ae660840a08048e501418c80f4100012506638481dc776e6c0028,
  0x80116935335880388982e8002ea82a3c004a04b6c800042a3e70004860dec0003e0bd80c000a080025900db308012080d2110085d480541c188c003808002330148848054080051500991c85809ee98c00321ae298001608000e54a4d14809c080ecbf000dd48020a50ae400b4080346d001d2c8016080056500795080600278d00008cae2e000a60800d3d170c9480320800cfb0024708100080003dac71f081440805deb00085880c2034c0c0028d9b98400027693f0005807eba00060b7c660000e29f044001838ecb40016080028300d5a883a808c072b000078800808020e30024288022082ed03000abc80500836a9f0000c4812caba9f40150081b2f3000cac80227f78380056082a0b5000bb48004191034004e10c458004a0801b4f004e2c804223ed800030b9cf60007008024f7002940806e6d1c440238,
  0x8000fb1c405883600240d8033c08069e5000240804801ff500176080156700595c80a04fa4e4001a08033a3001150803001c5100024080c18b0010a880160800443061134800c08007c9199dac80020801297006920803a080022d0f80048020023be4001e0804aed007ab0803c08195590002188024082d3eb000050812418000170b8ba88062080080f001c3480e4080092b0299e4807e6c3320019e0ad9cc039a6b6d90002c0808189001ca8801c056760004808063c5009f90803608018df0009848042080008b038520803296497c000a11e008000e08085e100d75c801e080c5ef000a30800a131f3400027841c8001c080006b080010102a54100143e9d08007e08ef1130000348018080101f177394803c0809ebf008ccc801603e238008a0807b2b00042c801a2f228001e40686e8023c01d740004008114c5000840802c08b6db500005880ba082ffe3000224803c080f0bb0027d48022,
  0x8776ad00002480e608007cd038140806008013df0230008030081593b001de0802808006070076b0801acf698c00280800d03377c3480680cd60d500000480be040f800092081177f00016480a608003a10a7fd0806e080874700439480540803145003a9c801c080037706222c8212027d70007e01cde4002e08017d50101b8800e02bed4001e93628000880c33f001da08000a31046dc82642c07cc00320802b69006a90802a0801e4f06d00c80a60892321000030801a080bf8d00040c8036052730001e1d2ce4004c080021d0091a48036169f5000860800a7b00ca0c803005d37c001c0800f31041a848140082ccb7000184816008000ad080022316b87d0008021ecc00220800f0b66751880a80b380801583f3f9800242eb8f0003c080292100165880662e8afc00120866b81000028805408fa8000102954a000127d0784000e08001072c3ea080347721880060,
  0x81cbc00220d41900050211250002e08680050001d48014089bdc001e0698f00064050ef8007868d7f80018080037101c3c8802a165a8c0008080406d0011b480483641e400120800397241e5080100804601023e5080600812f1700027080ae40bda4000c5f472c00200804b43025acc80b40814d5300019480ac08005092bc9a48008080758900c80c804c085a1b50001ec804208bd22f00003080324506ec00f60800d2d00e920803a080015108002dd044eed04d0088f57b0000dc80decc7eb00048083dec1000340802477cba8007208012bf06e174804608038c5001098802408005bf007bc08008162d10001640da6c008a08000a30167d0801e080058107d964804a481220008e9a0fd400080801d3f08f75c808a0217a00172080079f003444800c0800167040944808412963c00620801b83002bb8805208001f700827480922719100328080015d07140080ba,
  0xa900d8004e080019103cde4803408039250006cc8066080016708004090349c90024028ec000380803cd100907081300813b2b0003f0803e0801499003fd48004d9d904006c080166f0014348026097101100002880640808ba9007f80804eaaa96c002c0580dc000a47cf28004e08000c512474c806e0800a7f082a0080340899e8009233adbc0016080008b08002c50227b901d60253b402c8080092b002c0480149d87ac000601f8580010048b28000e0bb4c1d00000480540592dc008803bb2c001e2aa6f80018163308016404dff000100a73d0001808001af163ce080d4846fe8008e0800a5700600c800c22940400ce9f9b3801c608001850347dc81580266cc000409e600100000c803208043c70003408048af64300036040624002a08007e10037f0831e39469c0112080540d005790819208089570007d4801203c0a8001a,
  0x80002f054e0480420801ead06afc8803c080ac6100048080c6080ca010003cc8030080033b19259480143a4a1c004004e98400080808c1d00137c802a0839b050003388018451af800ac0802af105cd008008a4f990002e0801c730048fc8198083faff00008482a604e6d800140807f310045b080360802221000e548072091ae00010080227f12b2808050080ce1500062081b60803103002f0c80f60801fe1002c7880361aec4c004e08002f9186c80817401d428004c080006d080010f3ec401000609e4ba100000c80121000043a8a170801e1fb75c010a073e8001000d1b8000184aac300024089860b000018801e7ebe5c0006653c400026077b0c004208196f70004708006496f240082d0746000540319c800240800fa3027c908050080007f08000bf02549100041cfd88006208016f7001c1c85da08001cf6634b080268a0ea40006080026b07bfb880a80a7d71700000880a8,
  0x800065177bb8c1342797100132080384b001bc482b80655f403360800dcd4731b0802a87c57400880807e0100e7cc800857698c0112080203306b6b8803807b3980004081a2f30011a0800c080067f0add488012848ea400845016540072080032b007ab880201e66f80022080016f4a24ac8056085eecd00002880cc08027b30047b080880800dd3006ae080080800851109e508022034dac003c0874cdb0000848030031074008408036610212c48078080dae900051c803008028c1015edc805c08001a3011bc4801e823fd800ac0804c4b0054308042080009703e72480185b9b3c00c60806a4b011070800808001e7080040f00d7010034080010703ad88809c51bd60004801dd3000360804c93000e048054110934000e0e98a00010caf68000060801d7100114c804e080909b000858802a9d37f400da67645001de08031c700279c804a0801733008c8081127af4b400f0,
  0x800d3d0019c0843008005150d3860819808007c30aac1080209b0ff0001607aa24000209102e1000040804ca4cec80044d5dee002e8033110000a080006b0800233098845001e0802441014e80801a02f1ec00520800167011b988072080028d00579c800e080ee490024f88018080385f000448806c080160f2a4ae0807c0915a8001a100004f66c844800c0a871c00a0026c940006080016f0aa3d0805637e17c00c614715804c608006077f3d64800603e1c00062084105d000044802855ab74009008003ad10b3248050080d823000b248084080916100c15480820807dd50044a08030080365303ff0080b02cb160000a08175f3000d1480cc0d502400020800745001f708172ca8b1c0024080045d3a5e1c80a208002e72a4f8080080801ba700181080360800ab5003b8480242088ac002a08003cb365738807e0814c81000194800a0800595035b9880180b3d4800785807580030,
  0x8546bf00011c800a42df0800540f7a4002dc0208c8014a080564d0007bc80f242faf000280800af1bba640801a0e49ac00060803b8900b4808058426690008c98892800a80800b1b2a82a8813826bf1800640806d7b0002108002080010103cd1c803c02c594000a0803e8101faa0806c1473180006092e2c0024081f3e5000f84804a080017f012c2080dc080074f00d8d882a2080096b090f64803c0802f6f005ad480f6033380003c080393d000f888154060120000c5c2218002aa23c3c00380801e070a9ec4804008036af015dd481a0080220f00d654811e03d09800600800337018768803e10568c00ee080035b2f553080181959c000087123f000160800329055be4800e05204800100908ddb000048802402b980005005b360000409dc08005608012470cdd0c804603e760006e10142c001c13db7400e6,
  0x80074b02a7448060049ddc007e08162c50001e080302ff70000c80c79f0021c2c2b68010e039cdc026408000436ff98c80e4082e17700037c8010470304000608016e10094208030370e00005008025bd024b20808208006fd01d88c801e0445e0000c0802e3900d188802a19446c0006080015b287d188020080366b0007a880760e114400420a9a2800ba080021d007c7481220391c0004808005150484f080647740a8013e08093e5009eac804a083bfff000068800422a670002011b250000c0348f800ac080317f0011a08056088dc6d0000dc802a442c6000a2049c34011208081af000d38803c080026b329f408014c55d9800ac323ac001f80977d002903cb810004606a464000c0805ced0008048002080d2a70001a8805a301c8400c608042cb007b88801e080275302b1d4800608019cf0120808034080049d018858800e,
  0x80017f01fe7480d00800335080047f004c2d004e08093dd00075081b229e1bc008801afac023408046b100060c84ac083b7c00040a4d54002408002830159fc8126bf058000a80802593000a50801e0804e35003e94801e081e6710003488002a16c3c0012080118104a6508030040390000401f00800020800d13088c1c80100800209067fd48008082d35900016c800408001d305360480b00a261c008424d20400180936ff300001c800608001b11088a8805a03037c00720800685003e90801e0802c93000fac83ee08000b31b1bd8802a08073df00039c826c0bd20c01ae080084100501080983383e000360803841000574802227327000b402b30800200800593002c188018080099b00fc38809a0e4654007a08031c7000f10806a08002d700846c80322be008002a081865300014c80060b5e980042b152ac00280f87fc000e08623f3000278801608011a100f30c8030,
  0x131118002608002d7027e2c805405c294001208005270034308034027c480020ba5668001c0802627007d70802604c8ec01865a11a800a816e81800a01eef28001e1efe1c00060807f6d004260802c08002dd086608802e0814b7b002dfc804a61d8d8007c07a6a0018208001192df14c85c40cd64c004c0800833045114801e237e40006c8d3138002408002a56c26a080080805527020290801c097ab8006c080013908002e306ee8100540800095436ff8800c27f54000d20800269029154803c0800de54752cc803c080c4f7007f8c80080823ccf0001dc80420b6a2b50000088004080052f1e9cf0805a1ea0bc00a801cd7c001408017b301c264803608019db1a342880100800dff056ce88030080429100e0588014215c90001825c2a0004e023834000c09eec4001008ca8cb00005480480355d40020080d1e3001984805a080134900fe18801e,
  0x82008d00047c8124107d6c003047a60c01040b792c009c08011a1002cbc809c0aac74004209c0b800280801df50019c88054080313900aef080a408006cd53052880400819e1d0000a8800cd0c89000e609571c014e86e2d8030e01becc0018080bdb3001d0c802ec2e02000263f9034001e7f80b8008e080013700cd14801808003fd003d748024080072703a50c81107238d4000a0802513004b90803005ac3004760b8ff4002a0800a49001eb0802e02358c0012106bf0001a08016f9022dcc802208001c104dda8802a298b3c001e080630d0004388030083c9a7000228803e08000c108001c902a2ed002812375c00620818e29000d8880660a87dc0012ad22b800c408002a1080037301c501009e4e428c000c01e29c0298082b29700036c801a080fa13001e08819608024d70013ec809608001b11f95f0804408007f7002318805408015290065c0801c,
  0x8010a50027d880320800ce3001e148058108ffc0014081a95d0004ac802e08007d32c1a20802c0800c910094288078c2cea80082161d2400020a2670002808060650034808054080363b0025688050079b28002e0800ffd02fae480d245f858023a2c2fa400f0559c2c00200803e8105c6bc80fc045c1c00400801b911b5ab48018080116904098c800808000950608ec801c080014b00deccc00c1c24ec0002090046b0000388076772734011c180ebc011208001eb012030800e08006d91ab67c808a02c42002800804c0d033ea080da04f6ac003c080f805000254802208285e500009080c803986004900803e0f002d0080080d0f9000049cd188003c0800035062310804808022870ed720801a080599900e1dc800449adfc0078040a6400783e7c84001a0801bd1057530805e6b9b1400900806a2b0020ac802c4e4ccc004204fb980036,
  0x19ddc4004606f7f800445064500052080187f075a7480f24159e8004e1640440060080055d00478c8016080089f045240805a080048101629c806892bc94004e0800f4700cfa0803008000c73172c080040800de7002ce8804e0806bbd00285c835c080e2ff00275c800a0800c9d70f050802603e51c004e5180c8016c084475b00009080f2083034100061c80d808026ad02cb64800c43dbb4002e0991011000018801e0a9c1400920843379000158801c0801945080c7080202c4c10006a080303700f38480020dd07800160800b5d1983e4800608002570c13e0800e06920c00d60804333039d0881761249b40070d542b403c6080ced70052808014040e98000c0800cc72db140802406a468002a08037a30107d480ac080684b00135c80480b9e440266080ca730004d08070829bf00014689f48002a121a5c008a0cf08000480807d4d000830801c,
  0x8001a535b9988008071a080042080079d16cd5480c4480864001209889800060800e174deca480300803f3b028e84802a080326b0110888008080014b080033501df990088ca6158008c0d49800018079250017a18275c04800808621001c4c804639d6b00056081ad7700052c800c1345fc004e0807a4b0084b083180805d95000dc0801619ceb4003e24e198000653951c003a0816a9f000288806e4948f4000a181458005408000e907488080061cce6c002a08015f70157208030081b9c1001140800601995c003c080026501785c800608026c303147080a4350758001e69791c00363f90400016089c2d100003c805408079cf00a52481b2838af8017e189da400f008001df2d9b648318080d925005484824614697000aa0801e2502f7148054c8d074007e17c6f8003c0804d510043008010080025f08003cb0230a10032247804000c,
  0x8045e3004eac80ca08003050da238806c0800823025530803609536a700000c80c80800ed1002b1c80360800a99012e188022081c529000a748012080002508005090a9ec1003e02daac000c0b8e440036080095f127fc0809c0801ebb057ad8806052500800160668ac004446335400160380580174297f00040abda3b400c4080127d0041ac836c04068c003204940800a217696c003425d4840032065ed8006c08007db04b940800c0800283771238803a0800aed59ed9480120800133400a10803e08e7540048080010d03ee0c801c083166700006c80120471a8002a0430ec001e08003f502bf6880021590ac0058092f80500002480021f9d6000b808001c1092190806e0805d6d00089c828285ddb001ce0800f6704396c8262080ddcf006570824e086078100002c800a0fd680004e7a4a2c00020800e6b0057e0800c19233800462fa99c0042,
  0x10ff680032080351700060480ee080022300a8a88014080179b06f160800a080a5c10001d48086080d7830050c0818c080510b002b88818c0806a8d003dd0816808004cf00bec082560800e8f07d46c801e0800c910fa068804401ed70005a069ab40106087db0001a1962dc001e0dc6a0002208565af0001ec80140800d4f0183c4802e080023951c708808408005e7ac053081021fd51400240802fab01c77c806c080013d080026500f63d000829bc9c00120801147067dd88004021210002a03993c004208009a91698d880140bbf30007c08002a5029d78801a205904005208001330239a08074b886b80178431f880032080ddc50001e4805a13efb0004208000c71df09c802a1f7be8005ab700a402e620b0080504080a28300c630800c0811a4d000168804808000657a93e8800208085d30045dc807ebb9568000c080009d0b1b50801c8ad33800440801aad00acf0802a,
  0x80040f006ae08048080007f03a0b080262b717c001208009a900182080700800035080003b138a8103e6080024b01099c84020809b8d000a10800a01cca4000602fdf0001e4f11cc0032080386f043490808e0804ac3001c8c80202890e4000a5eb480009205a26c0022124938001208294890000cc802a080290300daa0800e0819c8700056c80100803cdf02214c802c0381ec00900803bc3003524802a08143d7002e58801c081fac90016208026080042700b4dc801c8c115c004208032170008b880260c35f6100000480167d2e6000305b758000446f77c8004003ca6800b001e66800d00809e47005cb882b447e9100096443054003a5679f00162083b18b0002dc81be080730d0006d080344da828003c0800455021cf08044086859f00003880606329a8004e0e68dc007608008210061808062381ab4005a08044c900d9288010080026509b8f88150,
  0x2466c01c28a0d6804882b1f3800580800e21002ef8815e01fc2400fc0800097044ad48016154e7800784b7e4800140800edb003940801c080007f1e8958800836d088000c2504e0000c2d66b8001c07b570015c0803b5300bda8803e1cefbc00300805d17001354804608032a70008108032080103f098c4480280817f4b0001bc800e0812bd50042208016080028d00e97c801e08000c708000f10a9d89026c08021970016a080cc0514b80252080fc0100227c81020818a31001220800497aef8001208eb3c00bc083062300033480c61d29d00024558fb800a822d1080046156e6400c8080007f08000e90204d500340800c2f001c14800e0805539000e18804008044bf00f8b880121cdd9c0018080043f052fec804408082c7012c4c80162ba850001a08056ff0197e480160802d890005d080d86115e0001877f49000ba07458c01be085cced0000808010,
  0x8006c5009bf08058083f45b000060802a0803d1b02c13c800e080041b8df0b0804c0808f99000ca8808c0800191010b80804e0e674c002a080136d07747082ee0a614400de019d68003a0803ee7001554802a080028305bcb080600806c9101b570805c0800f0d00377882dc0804879000d00827605e87c00780e486c0006c376a8000a08005091756a48006c4864800140806d0d00071080286c6480008a08003fb085efc80420800f31002a18807eb3c0ac0012080016f5b5c18800cd23e10008a080067f04791c801474a8d4006a0801ea10f0660801873d190003e080011b15cc7c8004405e4c00725c86f8004e082afd90003fc805a887b38004e08026ef023c7c801e084ff450002a0807402ce88004608000ad34011c80a80800f171126d4809c0800347004d34806008000e308001bb01c17d00240509c4002c08092570001dc80041c5b7c003e080213500e60080300801349010ee08052,
  0x800d1300124880120800167029e5c80420a284001b809985cb000010803606d76c005e027978005c10e170000a08011e731977c80aa9c3ba801ea4bdd34000e08015bb000c8880180802419002578802872e9e800c808008595e51d8800a039e1c00500a7f9c00340802653000d148018080013724a88480aa086b26700003880826848ac002c7185c4000608000bf03dd00804802251000340800d8708f268811a1abd4c002c080023b12281c84de08000ef0246c0804a08004c100677c802a08015650842d8800a0800a6f0022748012080138724b0a08054421158007a0967ac040c0801e710bf07c802c0b6f8400360801247028b388006071a74000408003a985d40c80320802351002ab08010605070006c0805e73001278804201c5b4001420c7c4002408037ab005a4c8006080f7790002088040080034700a1e880300cd03800320801fd30702dc8012,
  0x80051100476880360be61c000408003a102e92c80389de3a40010074694002605ff08001615c0fc000808171e500040c802a0801c8d03e008808a1571fc000c08009c7009164801e080002f05a5508040036c30003804b82000180467f0001208006c5003844805a21e70800a6024c6c01ec0b53ec001e0800047080013706a069004a080035fbc0b648040080788b000da4800e0978580006080335f004c94800c08304130002e4807225ed400028019d1000360808015008d6c801a47adf00204092b69300002880ea20165c031e04a108001c080102b0e2e00800808000951023508028048a20000cb10af80002a73c5c0006080a55b00024880220800161027e04810208001511383f08002080067900273482fe081816d0003f0814621802400100815ba50000b480121d7de00018086fc550000308020386410008208008e1b56d1c8042,
  0x4dde7400360802acd001bb0804e6f48bc000a0800e950091808020024740000a1071e40018080521f0036e4800e1ed06000160af9a400060ccfd8000c080011b63f09080ba080052700363c806058f0bc001208003f10118f88012080044906b01c80e4324954003824badc004c080061f03a674803c08091f300738c80aa22afd8001e01f694002808016ed14a21c80120801ec5016248813208017f306ab3c840e0230b802ee081112b00033c80020807277015b48809c082961d000230801e42818c000a5dc1e0003008001bb00df80803210a1ec001e08016450fd0a0809008001750380c0800605281c000601d758000408018f5015de080361a7bac000c080276d0032ac800e0800551132a00801e122ecc000c0808eb1001cac8018080161b03efb4805a0802405058c1880407461d80522080291100071482d0025f2c001a08014330011f0800c,
  0x80480b00051c80143613e4007e080013d080040900bcc100280800fbb00195080262516fc00040c926400080800e0900233c806c9145b400a217cc3000180800125010dc0814a0806571003c04806a0f96780158080046900d6188054026b00005e08048550336548032022c600010019740001a0800c3100154c80c60800b1b001a0081fe08001250136e48336780db8006003dc4800544dc77000820800ad900402c810a169978001c046ce00018127cb000060804ec100f77480060803703041058800e235c64001608000bf64b630803208282b30003ac801608003054c7040800608000c54d2554800208000a701c930801e01f1bc00642f844c004e0803acd0092d0802c08001df4dcac8800c081fadd000160800405c1d8010a08044fb011654801004806c0032080096b1e550080ac08168cb00013883c22a082404c81f3ae4002a0800d870823c080d2,
  0x684c0002a0d769400bc57e48c001c0804bbf027624800608019930033f0804408013570a670880782b3b88027c19ad4005ec080385f009618801408022310007c080100801f9700aaa080440817c750003c8802e44fc94004e01b7e00008080021d007f308028048e40005c3994580006adf894000a082d59900037880480804133002418805408023090009308042080015b04c6bc8002083a5a9000068804c01fcb00084080970d00061880140800053074ea0800a08006d901d5ec805c9a5db4007008001d312684c80920c3050005a06ff7c007605757000240804b130158e88006cc7cd400c006362400ec08384c50006948118019eb4005ac484e0061208001af00e64c80060800083045e108020157250008408010c105b028801e08009d901c0c4803408329b700017480086ce2b4001c080394d01be04805001fd24001c0801d4b05b5248060,
  0x803cf7002778804408003cb370dc0809a13f65c006e08002e300701080e4056908000a080143b0148ec80b6080028700b13880c4080014b02a8a083aa080028308004bd0198650090a07a7c01ae0288900026145294001c080035b213984802a0255a8004e0842d8b00015c801808007cf00be7480083d4a8c00183b5a3c00300805179038e84802e0800871004c5080540803fdd00b358801a08006d9a57da481c6080ae71006a988062080c91f00341c80280805c77001dc480360800407041c88800e08001eb2ea0e48004080036d0054b480200f866c00304b06ac0064080013700e1e4874c070d1400040887ed1000054800609e6100008080028d244e40807c02af48002408008c30f8d008024063b5800180ed8b800680c5948000c0807bf10023e080360e963c002408038c500087480368a1b8000360801445137674800c060fec005eb781c000140340b800ac,
  0x435380028099198000e07a294004e08fde7f0000508072058754003a08002a502254880600fabd800020801f7516f1fc8036080191b002d98802213227c0002080010702a94080a0080002b080009507f801002a08006fb421a4c801ec547b000560faf9c00180801433010c64803a080013908003b302d1e1001ecfceac000c08001eb012e34803c080134f00204c804ea9387800120c794400200801b050039bc809ad3f3e003b60800c9504bc64822e0804ce100753883000813db3000118805408021c1000cb0801c357df8005027c538001005fd18002a0802acd0070bc803e021178001608002cf00570c80380800a31008c3c80220823e2d0000d880a81292b80006075f24000e037390001c235938015241759c006002555c0010267744001e3034c8000c071b80005a1f9e6c00060802195002040814c7b5b880070,
  0x284580062080906d00035c808a080004708000b306434100960a22a4004611c2c8003c0273f00060080042d005a9080061a519400a492b37c001c145bfc0008280f6400460800709008c28803203a73c009a0804e950034b08026080bd4f0004b4800a080794b000db0804e080136d019e9c813e0821a67000b28803811d518069a0aaca5700000c803803d2d4008203e58000440803a510014f880a20821823000bcc807808021e900698c808e03c58800020800b9b57f9d480940802bbd001e9c80060524100050029350001808043e10031a08016048dbc0054690b34002a01eca800140806467000b9080720849c930002a480060800e1701eaa08018080055105cff0805a08021350d27f4803608017330035f08088080004308001012c37010126080188500270c804808008c302f094800209b360001c080009701b6488018082badd0000a8813a5bbaf408081a2d64000e,
  0x53cbb000980806ceb017b6080580800043189810800610362c0042b1d32000e0080c18d003da0832e03f6fc03fc0805a17001b0c80babb156800080800c075f04c88006080804b00c7b480ba0483980010db73380014136f00001808bdac300007080300800f4f056a50812c020f480058023d48000808001f307f5b8804c221340001208b97050000248044b050f4003424392400440803edb057ea4807207834000220801391092a84806ea76f60010808002b3007250801209973c00280820843000564817601fcd004cc046d8800260801cb501c0348078080151f0c781c80045623bc005a04f4a00008c1ae10003a02f634002a026bc800080803daf001b58806c08005bf013720809caa015800245f33e0001c02b698002a0808f3f001eb4806c49c284000c01bc9c003c298614002a,
  0x82bf15000358801e77e2f40010080490d000384801201b9d8004207620c008a08dab0009808054b30022c0800408087bb00190880486ce6e800440803d0d00272080400802089019fe0834e45b4840024083ca9d00009c841408004bd0272dc80060802923009e88803c7c89f00014083134b000158801209b0d40034032f340042081a0a1000528800208005bf00958c8024538d140016029220000808c369700007080185d6da000066b258c001e3c7948003608016e5003f748060082c897000214802e02cc7000ea13b78c000e9ec660001208020470722cc800a080015b080023b00ceb9002608030550007648006029330004e0804a41000c1480f6080011b1cac188216086afcf0000f481cc22bccc00380800dff00226c80de592bf800cc2f12c0001c080102b1d6328806c29685000140800043080022d2ab459000c080076d00347080060b1d0c000a,
  0xd7d640001c0ffbe8004e08c667f00003c80120800b8d004008802c080115f0216d0801c2dbfb8001e08002410084e4801406a84c002208004c7366390801a0801d69005e4c80b80b2cd40068019f7c0276430430007c08131b300208884220808ca7000424806c0882c4019c28a58c001e08000df011058802a04575c000274c17000be0813b2500054c801e6cfb580006080808d00cd8c800834aee40006084d30004208000ef98830c80180802be7000acc800a086e029000048805408011a5002b80801a03b9cc000a0a81f8002c08025b101c4208048083bd9d00037080fc0805e2b0019a881a2080016f1b52ec81586966740064116e7400c27c1b4802a0779138003408000c10b4cf0800cbf7468003807cb28003414e080009c03fac8009c0800acf77e8308008080033b04f900804808afd000600847a250003708054,
  0x801241093dcc80460800449023160800c08022730e5c08805408060d900042080840800445076458802c08004191e6940801c0b9bc801ec08000c72a50108276036534004a0803419009eb08018251b0000300806d61000820801208011a70021bc80180bc82db00000481e02d718c0288080518f00238c80820800119d24218801e36afec00184c8b7c000e0a18f0001602e98c00080800949004a2c802a9b41a0004e774f04001008014710150fc81022900a000ba54363c01380800c5f63540c8014ac9d9c002801a07c000808353c00040bcb44001a0800685003c98804c0800107080059300efa1002621c61c02b20801b370029f082c408032f9000e38816c949050007e1279ec001e3b63e800185859d800320804021003904800408006d90035048296167fb000040800e9b00904880080806f7d0003c88016100001d37b6b480260800989073f4080c0,
  0x80023b00a11c804208001a5330a8080240d810800860ab8a4019008b8c910000248038180000d08000491376bd00e8080169706f4bc832a021108008a08010a502dce4803008016b500603c80388ac1940036449cf8002a0804135000c948084080229d00646c81029abcf80238129438005a08006f72d8184802c6108ec003009e76f100001480404c283400e02218e40004413ff40030080071f07ad3c8032080509f000fa08028cae270004401d5a800423d8e4400043b087400c008003a902ec5c84f408033ad02ea9c8016037488003e06be9c008abb1ea8000c08083a7001340803a02e2fc00480784bc001408014cb000bd4804c09ddc6100000c802008008f90072ec828e080028108005990076a1007c25c9c8001e0271a4013808002590d11b4807a9f24b80058080006708005d502ed8900126392f4003208029f301baf0800c08011270037288066,
  0x666ad4001224f030005c3a3a1800a81435b8011e08030a9001a1c80440b3c8401ae08655e10000d880f20874d3b00004481de080008b0800269122e69008045ebd8037208003f1041d148034085fd4700006c801e08090c50004e0801a080c64f00259480c62006e0002a0801b5502ee64800a6cdba8000c06ada000200c4760001e01db9c001001b77400120818b9300012080060801d21082fa480c6080263500358881740517e0004a1f93dc000c080a7b9001acc809a080817f002a00800e34ea6c009a080eb31000150807408037ab0003f88252080024b01eb9c80ee0801b9d0019c881a6085179100013c80841c5c04001c2347d40006044970003c080281b0108788036869f040032080076133096880e80804d0f018fa881760805c29000874801888cbdc002408001511b2fa4800c08427f10000dc807c02184c000608011a704fb78804e08003f108007f7005ebd003c,
  0x8019a902d14c803a0800065080017502508101340fbb18000a080bc5d0002f4803c08004a300848480c006e6f400440536d401aa28abd0007e080186701d63c805a080101f020a80813008001330634e084e85c1a70003c0801273001978805408001cd012f10801c113d78002a160e3c000602e6f8001e2e020c000e0800067dba1c0800408001f3080028700c409005a99fcfc00486b270400c281d45000044e208800aa8a517c007e080259701e308800a088160d00006c80fe0801a23002f7881e608003470118ac80040361ec002a080041905e56080025cd6c4000a0803599000c48800608de7c0036103e3000c6080c181007cec842201e08000d802f2d0001008053470357f0800e7a54ec011e080065b0ad3b880de096f24003804534c002e79f470004a08de44000a0802a65000c78800e20a9d4000a0812ea50000d88012,
  0x240874000c2811a40016080c979002cb8805a08058d50035dc80142677ac0004080e447003d5c800e08010870341a880caca0e6c004e081e5b10000a8801408000e525318080760461040002080c5d70005b0807008047870057f08012080060d0171e4808008010c11e1004815c0801de10012a4802848615c00420800ab57b420081b89bc6300198324460002e89040c00240809ac70050348006193c500012082b3510008dc80480a3b24001e72114000023a256c004e08004b166eea081c008006df5ccee0832a5b61f40038d5d58c004e080010f021dc080120801253000eec80160800755023fd0805c08001a3258ae8801c0802c6905310081408aec80034015d800010408000890436d8800a0a7d24000819bae400300801a6b00eaec800c3b992c00060800377639710801608000e51c59e4801808011150151a4800608033c1000d98804408025cf0012a08036,
  0x800bfb05aaac801001a16c04c43b00ec0030080550d00f6ec803c04d41c003c081f55f0003148034080775f00e9ac8020085296f000124803008021fb0023b4801608024c503a3b0805a14a9cc003e03b08000280800e7d037710804208000e302e4dc806685cb6000de080007171eac480180364a40042080049d003630800e0363c40088036654002c79fd3c00520800d0103af988002a274cc000608000b5080036d0261f9004c0808131015a208054080033b5cbb18800c0802d1f0475e0806808039eb00e8f08088080025f249f00802c094498001c08b392d00003080260ab0040022080856d000ba08030065880000c0807255000a08804a02e6c4000c0800a7b03f2b482da08041110444a8806656865c00060804337000510803e187054003a0802a4f0054c0800e080815f0013fc80a00494dc001491877c04ae0801139148020801e098a6c000e92453800f6,
  0x800fef000ee480280ee7c4006008005e70069b4803008008f904dba4800c19e894002a08d8b8d0000308060080003d08001df145bf1004801b8a000c0084b1ed000420809e088bcc100006480d2125d40016208004eb11fb6c800408003130c0cfc807808003a901c3bc802a080022d08002f90129310036080b2010006fc8056084c3cd0002f8804e0804b49000a5480360c96100148406c80004e3369b40086b8a368000a8caeac019a08003f5003c70800a080562300063c800c2dd3d400120813edd0000c080ba080062f00518482f008046030003ac805e0a4af000601455f0005c0800cb5413d28804808002c5732e0880040254a000320800e090011fc8048080010f016db4803c24ffa400c60803143007c58809a2c33f4001e080289f0069a880bc080314509a4c080d60843d810004a480c808000e941cfcc8010080440900783c804408002774595cc80061ad5900012714fdc00c63f75a00162,
  0x1b01e0002003fca00058080025100b7f08086080b6090033bc801cdb59ac006e0805c5101ced0805208010a3001b5481640800f6b08dc4c86760805903019ea882580806ee900037880780800b5100ad288024055470000608002e300a374802c47da3c0016383c40008c0800259132ce88082080004f0800257264955004ab5c090002e0800101424cbc801402e1e4007861ab34002208af55300001880120ec64c00200804d6500079c80780802ba5004f34803c08003f529c0a48072082136100008880700228a800320cb0840058060654007e890e0800a40801f0f0a7f5080ba03112c0126209390029408069c100645880540800955ab8c6080881c857000060802ec100c21c800608003f50074b8805a08002a1217e9c8098177ee40058080032b08003d1013f75002a02dd50002a080068503198c801a0f0de800160439ec000c01d334000808185b10011748354,
  0x3254400d2087de1b0000488008081dec10007b88006080539f012614802408016b5004084802e0803419010ba8804808000610583c880aa080012500dfe483d008045ef003984801404832c005e080094347e95080200a5406500001080d226a9d400c42d0b7c00320844207000140801c0809ac3000a68802008044fb0007a8800a232ddc0066080043f004cc88030080033b0e7018808c080008b08000b5025f310082093b0c700003c82de0753d0007c145218001a1c0c04001e08021850fef088010cd8b88002c080015b1e5ef08010080fd550000f080de3507cc00d40806ac1003f948496081d081000360800e08023ad015b14803a080035b05cfd0803008072fd000f90803e08003370800347011d8d0096083ead1000578800a1141bc002c080c487000374802e0800c8900a8c08008080033b4a207080162ab82c003e080636d0003f8804607b0e4001408070910106dc801608026f500544880c8073ad8005e080016f0c1e3c801e,
  0x80254300387c836e085f4b3000040843ea8182c00960804fcf026ff880060808413000c1c801608000a3080044f0533a1002a0801a87007824800e03ae500048cfd960000c041f1800468a027c0012027fd800480818f2f00229880606c66d8003cd63890001a081707b000344805408549c000a3a82a00054080033d00c88880d808017bf0666d8803608005f318dbb480080e5fc400042234ac001a08023f30129d0803c080aa350011f8802808725801440b6e8000120483e4000c0800b5d94b5348032080521b0132a080060a4614007c025dc4001a0802fc3000578803a080107900138c803608012af145b48812c0800c770051f0825808005d5d6f440803e44574405580647a400240299fc000408001d301d94c801458de6c002408043330027948006084c50700029880060cac24005830c9fc00c00803eff03456c800e07a630000a,
  0x8001b1013fd880760800dc924609c80420801f7b11d4c8801204452c000808006072acc2c80586e703c000ed2f928000c0801c1309fb80804e08acd8d000044801c080065b014244803e203b30002408005c9002df8800c9d1e30003433a968001404c1c0005a05d15400780807d09017404805a386d38000c1f04b0000abfa30c00546bb98c019a08002810561a08280080055d03c2a084e2080a397003ca4801e0800a995927e0802801adf0002c080088306a50880840ba23000060800ed500107c804008bf440008095594001608000f1010d28801a0801df9093904805e33eda800562b5b24003608000ef049e2080303800002080002fac82af402808011f50a99508044084c4830000c8802a0800de5002b04806449c41c001e54ad70000c0a5f180038034e68005e202ee4002c0488d400106dc80c02720800bcb02cfb0800a,
  0x8002d71b59f4809e121f7801320801a111d77248012151e80008ecee74c005408088210075fc803e080061711d640803455ed3800080b8a38008e08004b10114fc83c8170bc4001808008bd002ac4801c08ae64001e0825cf9000318802009ef031000008802403c910003a080004708000fbc692ad01b066d71c021e080023b006ca08042592c9c00040808c9900077480120801a8900d890804402a8d8009c6eb69000100801e0100915080de082713100039c80140e693c00780cf53c002e20dba0001e08006172684f480502936ec000c11759c000a080958f00142880301ad6a8000ebc081c007e0800d690608208028080006b080020b1d5cb101220801c8d003db48040080ae4f00086483f00807be900030c806e081ee5700073083a6370d64002c08004d5058d8c8052080002908004bd1604b900140800a1300ef6080a882e61000420812f77000bec803c086553f0000448006,
  0x226f8c001208040bd0268b080500865f5100013080e827b4600018095136f000030835c080026932c5288036046f9c00161986600030048b40001e028c2c000c08000bf0140dc84c2080184d0013f880900538c8000c10a430004a08021e9000724804891585c0018080122939697c805a080486b002818800a0432fc009e08006230024088006043d74004008024f50009cc809229e56800cc080161302057081240800bdd354b28818e08589e70000748034180abc004202e2c000360832def000444802c04405400600d5154002208007eb1288c8803c080009d08d600802a08d48c002c023cec004e08010911eb3a8802408078bf007d9081a40801e0702d60880900684c80358cf63a80036222e940062080030508007cd005579003408003351341c0801e085877b00008480020800d55087080805e080025703a62c802a08021590896708026080027703b8048070,
  0x82b4e30000d8800e13617400160804897010d7080060800c310152ac8066021c4800243c87300470156550001067be70000e08004a907e08c801808002a12a3e44804c080026900ea3c84be0800e1d025eb0806a0fdf8c001a08008bf00f7a8800c189ad0000c080020b1f2c38801c22158000140810bbf000f688016031fa400362b1ac000f608d3fc0014080b01b00073c80065727e0002218b784005a0801a93000a08806e054d3c000601d240006c10000490694b88004080009d1dc16080b017e28002140801433105e28800203bdc4001e0800745062108800a0800095224eec809e08008cb00fe38803a032c04003c080247f00366c81dc08020c500135482a60f5b48000c0808d0d0001c08058080df370029d08032080059901fe5c804e08003cb00e33080a00800469033f90803e054d540064a48494004e08000890800161021391001808003ad1080c08006,
  0x2b519c00040800bc300246c8006177d9800081afbe8000c08002e700613080160803995010df4800c0869e41000114801e08022e5019c50801a0b2d2c000a080000d10f518804817c718006e9faaa4000a08011c3008328807e080010d091944801808012cd0014f4801a0a5e4800162b1ed400540803c4f009aa481fa08001a30245e080de08000c501904c80a2095a0070000208040080005911d4e0800c0800647096e88800c353fd000780801807001740800608004fd00bf948002080c41f001090802a081ad13001ed4801c1312440212159280019e6e52dc01da0814c590000d0807004c590029608099af0011b4802405ca5c000408044fb02223c8048096894000e0801b6500371880a05e8e88000e0c43783000004807005dd8c00e40826b6300006c802a12bf70001a080391d00071c80040227ac000804e65c00c40800313028ddc80b60800da301bad0801c,
  0x8bb35400901c1334018e080006708002f50ee84102986ea8100038080d159004ba080280800257373e30802059165000240802a2f00500880460b4bac000c6e55b4002c04bc04003a0688c8003e1ea79c0060081434b00053c808a299fd8007c200c7000060800aed03f024803c2b9b9c00320800d2d3fb7c882aa080179f09dcec82340800f25001a64828a06eab800f4243f90012203c5bc000c957004005a23d8e00058080249b026850800c0800c77643f988030081952b0000d88092080103912061c803aae3a20000c080008908000970212b900a403d4c000060803bc300433480064848880022080ae23005b14801808019ab0eb854801e0838b730000a8801e06cef40042bfe2d8000810f958006a08eb6c004a0e9540004e0413d401380806191002054811a02b10001f80a3de4100001084c8d35080017a,
  0x3f738003806d558005a33d3040034086e45300012c80261c2b200054038398004c03a9e0006e05686c02aa0800e754087b0806e08000bf080014b01f07d002208002f50678308060080159b25e9f0801423e44800540874cbf000100803c3a52d800460800eb70763d48054b69b2c003811de5400dc0d946400ae270e10006e4b982c01560802f7504067880b4080388f003020814218d95c0240249bc402a808003fb00700c805a0800e17003c388028080015b08001a300b1d9000c0801777014cd0806e08021a10957f480842d041c00420f9f280006080089f0110cc800a0800dcd02c568801a09adbc0040080955f0005ac800611c358001e85760400020ad2a41000008801c08002ab080033b005cd1000e0d7314006a15e640032c0809bcb00510881ae2c373c00bc08005032441cc804e5fd0f8000a033f3c004a01f370006a,
  0x80028d080062f007bb501dc2d9d6c002a080524b026c60800c84e0d802b204daf4016e080006b08001a516dc090034080003d080007f0421e100140824605000088812404f5f00104080356f04439880360805e2100084480100800ef900c084800e08008bd00f380800408032b700b8c8802a0801931008b8c8018a1aa8c00241eb814003c5ce8e4003c0802fcf006024808a0b8e7801aa08000a308000ad0b6c1d002a08000470ae60080149f3508008e7645d4013208008a5125c88802c075a00003a0802bf306606c800e080139103a6f0805ea6212c020a080335b000d20820a08003f514fafc822808069490037a480382200240018080393d007bc480360804801035db08048080037105122080a215a93400420801da5002368802e01c5cc002c2da4b400280890c61000054802c08057af00918480160a68f00014172448002408004fd00ece082320827c250000848170080a3a50002e48004080037308003a90065c5004e,
  0x8298750000e4800e3f0178007619ac1c00bc0820aa900019482fe0801bef02980880ba0472d4008608035d5006458839654f37c00e20801a6b19bdc880320805243021e9c801ecef66800102ffe08003808012370043a880182e28a801080af9d4d00000880160828e0d0000b480260804f810005c08010b903a0002603493400484732c4003a02bef0002457295800540802c17015ba0805a81b28c001404a19401ba46e5d0014a777a1400086a768c000608064930048e08016080025700d0d480c8081bec9000154817e0800d3f043f6882b845ac98004808002a504774880c60200dc00ce6af60000180803b8101a3f0800a08001fd00ff54800c08001cf0800329012c3d000c05df3c00563f6f20001e080728f010b6480b8080ee7b0009cc80242f8d040002256c2800765b79dc003e6e6180016209a70c0028,
  0x80024109a6448026085726900012880121080c4003c080062f00779c8052042048033659796c0014084905b00013c8018080095900a9048054080025f151154802a08050ed02fb788018038d6800042697c000025883f4003608000ef08007b5010d510046080326b0048b4802a0528f0004ac6b684004008055070002f4802c063e3c003c02288c010e0685d000580808ce9001a4080a40b12f8009c90ed40001c06c798003e234a2403885f654400684fb3a4007c04be3400440806fe301a02c8058082ed2f00006c8086109b50013c080b309002c2883e008006410e5bc8805e0800cb50287648014023b640012082068d000110802a737a7c004c42660c001809438ab00000c800608023b1004038803e0806f3d00208c801608034bb000ba0800608015c10043bc800e01a708004c9e53e000969b2ddc000207fff0002e,
  0x2cf4b400f6080022d1bad4081821f8b140064080279d02bfd48036080260b07fea8800802c938001c0486c0004e0803aa503a0ec800e08008db3976b8801e21b1ec003c0715940016080118d110628805008023dd017de880100800509d6a358802a0800b5100339c800c1925dc00920800665003cc8810c8edc40001a0801d23000854809a09c007900001880743b13d0004c0270d800440807be9003230838ab0db44013e0800af30098c0807020cb2000e001a7e00004039e28000808002a10800449018219001c080023b00b910800c0800dab003a98801408012bf0027b0809a08010b109e27481140800b93009bdc811c13ec94001e09fac0002404a2b8000a085a2a700003c802a08000c1061d7080480943800038080d2b3000910805401cd38004c081c1710002d083c001c6b0020a08003a1b1417c80c0638d54000e3e25e0000c1698380022,
  0x8726ef000094807c080010d0158048048080076d013ac48036081181f00040880244b0e10004a050f5401500593e401b60d66300024110b58001018000050800095baacc9007201ba8c004a0800e5908e3d080be080351d0015fc836225ecd001860645ac0010b37c0c009808000b301431480100e38bc001e08033ad022e788006080042d017d6c80967cb42000420802cff00936c800801e4cc002e0804dfb000450800e0362bc0022082a0b5000330803201b52400a0253a94006608002c50638a0804a02992c003c0343840042080170900dc3080d80bf360000a0d7c94001e08010a50089d0800c08001010f85f880020864a810001dc807608030710006a88084081088b004e0080600800277905c4080ea080b8cd000da480bc0800fad03c1b4802e08006b9004c3884be081ace10000ec802466688c0034064014007808003f503780c802610ac300082,
  0x1f8ac00ea6f850000040800eb169e898803c080f9b9003780801a7adc5c005e08004c103441080200938ddf000010800602f3b4006403618c000c3cb04c007808068ef0014c480800800c831b169c803608026cb002a2882c40a5380024008000e91244008462081d4a3000884806608001f31ba910803401d508001811ee48005408031b1001ad0807408000a32358f8801801ce6800280275e800300801d9f000ac88036084e3d70000548038080157f1186048022080048100f798804e01b36c001e108db0000808047bf00b4a080160801c4f01113c808a082a1db000960803c0800dbd166db8801809f02e5000018800e080118d34b61c802e080e6750021008024080006d0423d8803001ffc8000e082904033a080061f0a86a8807e0856b3700006c803208005db9d5638805a08060ad0047e4800411802c0024022f8c00380801a2300161c800a01e5a000442fd1480006,
  0x80384b00783080145400b800e8084bb6500013880380800d870ca8288016552c0c002a393768004a081b91100040480220418500032080180707352c80100252b400d80807fcd0002ac84f40800d3f001564826a08003d1003d4080120904a9500002c801608000350f96f08012080375d00045c800c08003730c3bf48020026edc008a2c8ee0015c080017b0192b8805e580fec003c60c5c4003c09aaac0002083610d000568800a08001a56f3abc8072048c0000360cd59c001a043fa0005208034e1017fac806279ffa8002808003470c37c8800e78136400241a8c34013c042a740006080aa150099c086ea08033a3021cb480660224a0002008028d503a960800a0b4d1400140804b1302ad948006cb46e8001e080147100385480300803631004f7c800a08000950800097020dd9001e082a6d30009b480a466ccd4003c08000fb130cfc800638dc200006,
  0x9e1ac0048028e34001c0800b110026f48084c0b184039eb2617800300a193a900000880780801723057d488004082611100039080307cd67000c6023184003e08010c100bab880340801aff0a662080120816439002bd4802c9dd32c0030081193f0000f480dc0887ec5000054803808049d3009eb4804c080135d1f3e9c806812397401ba08002a5061f8082841cfb680024080018508008e100c711000c291218001e0800af10491fc8084196cc4002e08d0e1d00007880121d532c004208029bf003e7080ea3b6004042808095b70006ec802e094b337000030802408028bb02e7b88024080051504a4c080020b9d940006036b90000a0a3188f00000c801a08000610256b8807c085c4d7000090803814ce0000600816e43001cc080660b3fbc01420802c770b7d50810a0706ac0058080b657009504809608000250800043095a01009228d684003004d2fc000c04114c003a,
  0x80060d1a0dc4806403dcd4002a080045d0ce760801e02355c00a80806781014334800e10000e3042f38801026bc6800266e928400be0800a494583d0819408014cb0215c8824608001390341cc847a810da8000a0805b67006b94803604414800780963387000018808a01d2140024d1eaf40024080163d00e3dc8006080102118aa88801e084774000808214510002148100080051500512480500f4a6c005e0a75e000060800cf700a92c8036080003b08003f106aae90002080026b080047f00913d004608000e903eaa880a81829e8002c080676f006470804208038e30008a4800642fce0002e080445101d8bc80cc22463400500800c9500139480120814f530010a880f608013bb2c937482dc02326c00286fcffc0012080222107eb70800608262a900045c80120802db5067da0803c08005030040c8802a0800713195d8c8042059010000208227c90000a4804609a2c00024080ecbf00019881b2,
  0x80082702874080da0387340144aa089c00b8080004f29a3cc801e020688000e0801b7f106a5c8082084617b000108803c180000dceb14080c620e98c0062080013d0114b08006080094f0c5854808a242f90003408a70510000188068a687a801d808000a30172c8825a08032cf002ac48160094146d00000c81fa082bba700050080b831bbd0008c08009591e8108802e04d79c00aa0818b9f000208801c3d4d30001a047e7c002208423ad000408801a028e2c0018083715d00029c805e080ec4d004ea8803c08007d300c4808030033720007a0804e2b004ba480a056aa8c0062024158005e7e2cf40050267d4c009c080043f017fd4816008023bf006bf485161d39e80012080085908cc7c806205b040002208055ed005364809c7d73b4000857476c00fc08024c5013f24804e5d266000f00aa6c000600801b37047c00803a080827b0007148008,
  0x8003d708005b3004869010e08009a3b11634805e434550000c080024108002c500b4190014080041b063df0805a02e9fc00ae0803e1d0497c0801003afe00026940d9c003a733b60000e03b35400460806241015918803c10a94000420801b2f0026ac810e080025f00ae608270080031d00c24080b4077988018c7d7e400002080374500bc2c80069523300024080032b006a4880e2084ca170003fc805406657c02ac080121d000ef4805601d78800060800a75001c84800401a67c005615fab8000a035d5400303afbcc0104080228700369480ae08bf1b9000020803c09d0e33000008813c0800e17408630805608006530113748162157400001001f260000614d00c006c059304002008014d500ea4c8174142b4c001e119768004c042300001428c04800d6081a65f000d2c800c08007ed01896c8042080015b080022d09105100320e92dc01f6,
  0x80007f09222080309a89c000480800869164a90801808006fd009c00806c607f68004872d608001408007f7002db08036087e1690000d480b40804505001bdc80f6a01f30007e1dead400842886ac000a41335800ba33a2cc007a0800443177eb083cc08001fd0090b8801018e71800780555a8004808005290c5c88800c0819637001ce080a808001f700e5b08072080d1950001d480cc08120df003c24810a08020a1003b00802e08001fd080046902081500300531fc0096489f48000c08004cf2a3f00800c08009f708a52880126e364c00cc080010d01cb3c808058813c00f0150de4004c080080f0097bc801a4d6a80004008018e5001b0080380800935006d70803c080323502c738801203016c00241b5234002a08007e12209e881720802113056d2480620800ffb125d5080040801d390030a880da02397400a8080018d00cf348016082508700025881100800eb900ffe882b8,
  0x8109b700562081da08570c500025480f611e480049c081a2bd000a0880540800b290370e0802a0803707016fa4802c0293d4005e08007790a6f98802a4f944c00360802e5b0252a8800208000950800097094da50022080a3a50012f0802413b348000c087cf31000090803008004e1020c10801e080291102e91480320798b0024c072bf801bc5dab400006080065b078a4c807251bb90000c626a5800240ca030000a080016f00e7cc803c080052f01476c804809a378900000c800cbfa1d4003801ee74000a085583100016880180478c801040800509004580805e2231c4005a094d10006020b8f001dc08303f5000758819e080a86d0042ac801c01e0fc0006080019104d988806673cfbc003c6159cc005c088ffef00002c85ee0800cbb0097408016086bcf3000084805a08a3691000060803208463030000d4801208005ad01e57880460943a40044080011912b1ec8052,
  0x4375b0004e0af9d401fad56e00004608001250402fc806208170d5001eb080ba9286f402520800641002b2880820800c25663bdc807408023510681a4811a261da8005a08003590805fc80360800bdd005e788010082b1800440800577002ff080c0080074f78fd70819e0bc504001c0a253400440800199080023b013de500220b49f000081a636000520800a753f03e4803608007c91a3c1080660800095080016101b24d000c4dc58c014c0801843000c648022831b100174882048003c08005950087f084a40815eef000f18800e087e40900001c802803c39c0080080625f003b9c80124becf8005e084348f00039c800208023b1002018801237c844001c571d7c004e080426100a0208138022a100068232e2001bc08000c70309988054081d279000740802e097183900000c801808e176d000024800608007f7027af8801a080597b00517480240a3084003404893c0092,
  0x92bd4300001c801e08001f7030338801061eee80050170e88000a1862c40012080febd001f808002080434f0022fc80900c7110f0000048034080007f0805d480360802cdb000dc8801408077710005e0808a2ffd2c005a0fa5b8002a03242c002e178ba8004402a6a000b4080d289000178806a0804f090015b480440b40ec006c391264005408004a301210480120800a61001b88808a02eff400180230cc00640a9f36900000c801208001e704c4b88056348bd40064d4402400b6080097703ac78816c08077810015f0804a08026dd00bccc80060800a8b01b4d0808a09fc34000606e09000960933bc01e69bc608004c080014b0adac08026080008308001bb034dcd001805d8fc020e080f52900010880d40801591198e808018080011904d450803a080068310bd44806c0800eef1d83148066082bed30001388060080092b001fc8808c0802a1d0927e08070080001f080006b13c6810078,
  0x61bd140020081b89f00012480180816cbb00286c8046d1c9b8003c08060110046b0802008031ed000730804004221000d89e886000500800ac14aca40802a66f55c00580218f4000e86e7e0004611e1f40012080017f08003a100bbb100560800a85044aec8040113b5c0084c5f76c001e080092f029700801494f078001e0805aef003164803a01b5b8028208268910001ec86680800065080083302546d00120876355000170800a0800e350b25b4801a368998001e2650dc004608024af00e4608110080010f08001190343010012c9bb1c00160800b6f00af50801e0dd16c00140d6f24001e0aedd000a81b7940001006e9a000721fef9c0006083fa270005708074080170f03d748800a080f2930003fc803008fd6c002a099c00000c08000890222a880027efd1c013208007c3005780803a08046cf00147c80b40800fa70011648570080080508eb0c8008,
  0x803dc9022a4080382a815000460800dd500f7d4808008b874001066eae4000e665d880024058240000408051f5000c788050080040f041698809608003051852ac81e0aca32404ec8ac34c011a08011d120dca0802219650c001e1ada2000421080cc004e226e00002a115674000608003010140a0800808000c1030f5080ac36a3f8000c84a6e0004808000650543f0801a0812889000104800410a97c00384627240106080044305248880120800ed52e3e84806e0800577298ee8803c08003d70077608022db2dfc004e3ae480001a52c21c00280800407008a24800c08008f5001a04801e080025fb00bf8804a08424210002cc8018080397d001864802e080047f015cd8809c78807000f81d5c60055c02faa8019a08003a900c044806608001b100e69880100800aab0b4be880900573a8000c080033500d5f08014458d8800b2,
  0x27fb88025209e7e402ca08005ab198db0806602222400084710140006be7e48005a08037a3000e0c800c080357701c0fc801e044660000c118ce8001c477ed0002004a570001e080024b04a39c803008003010800527007865007808004fd4f10b4801208080db00422080d608de2350000548132a91670002c08030850013788100080098f00e418806e03aedc00e808128dd0007bc8032080017b01902880220238ec00320807a15005a8080ae360644004227f4a0007e0829bc900017c84c608008f900343880a85839c800180800b2d005178800822de88008408361d50000808082ba24b40086041b10005e080078d00636c80027bc010007c08014712e030880d80806fbf0003a8803266058c005809f8f4007a080002508001611f4801001c080833f007c0880020801d7d0047d4815408001b76efe44803801d86c00220807d8f0022988044bc90200010,
  0x2877c003808037d50032e480420800bb90024e08022099a8a500000c800808003fd03be2480660800c319a3a0080188c71d00006080169f00358c8022084638d000480802a08017e901cc148018080d8290003e4803c0800985001d6480800800751489fc4802a01d7500090080a3090001f0806a08001e7080035f01d76d01ca15e368013e08009550081ec81cc0801d5309045c80720800371093ff0801208032cb068034801a080377f001cd8807c3fd1a001a00800dab00646081c808054f70007f08040080fe9b00015080541c8f480020081c94f00008880b40816f39000740812008002dd0a808080248e47880006080052f33e0748004080025901c86c801e08004630f7ed8805427fb40002006bc0000280fd0500006084213d00029481e20df1e001f604eb04008c946324000609db70005208004d500a8cc807e08010e70019b080060804e1d002ed4802c0808483000a6c805208001c108001eb0a8d69005408127fd004080803c,
  0xb3efc8009c08000ad4636b0801841b02000080800443513af080a8080007f080009d7e4a01002802f670000807e7a000100d78800080080ca07002d808012b21aec000c0800be903c73c807e080059500ff88803c08146a50008908016080074b18efac80023d21a0009411b81800680a42d83000008802477cae00096c689b403fa06d8c000180dd550009e0740cc000a08000a709c54080200801b8300c880805825cbf000140800b15001658817e08008710ac37480aa02b73800de1078e400900812ed100289c82200a489f300000c8026060ef0001c134e380038082baf5000268800a08c6cc700006c802c084a0c001608508010000f0800c099348002a0801615004fa48042080006108003fd04d1c100e0b209000448080019100da7080140808ac701164880480bf998000c0800b6f007f60803a082fbc70000cc80080a123400280800e2f39411c815c,
  0x2601000bc094408028897f918000a86f33400180800293080034702bbfd00120b52c000b408001cd3062b881c4081d7bf0000b0805201ec9c009002793c01c8bdede4010208007f70040c880f2059c84014413bfbc0036080008308000a3563961001c52c7b8001202b164003c0803f7d04431c80320817ca1001e9881440de6a0007e0807c67009274814e0803a2b006b88805c0692900046080028100e46c806e08000fb06675880360806539001bec800a6d6608001a036bec01000804ab101d6dc80840801a2d0507fc8186089530900006080060464dc00f60b6ec8034203a55400660800071080008b02d259002c0802b33000bc0803657be9c001e08294d9000358806408006b92cf130807a08009f700c0bc801e0802fb3000820802a0763c4000602eac00018080033505c410805a01b3d4001008057e5000c2480f0031e9c03380800fef007ccc8052,
  0x800dcd19e864813a110f48003408005f302bfb0804201f89c00d208006fd002d78803c0e3850003201a11c00180808af5012464808a0282b80006080dcc7005d2c80c00800f2910fff4804608000c10c9090806e08006f7d08d4c803a01b420003605c94c001e083bf3900040880120800a6f1312bc801208003f53768308038525340001c06e5f8004458f480007008178c3001320803e0800dab001564832e0800293006498825e0ac5eef00000c80080c5fe7b000004801c0804243025c7480140803ee7000a3c801e364ca0008e080005308003b30cc51d00a80800dbd034cec804a09f8e0003044d500001608d78c0086129578001624d86c006e3db94000460800f172c84f4815842f574025e08032d1001e288126083f8e9000074806408012b300789c80509fcc8c0028080044500d46480080d543c001217da900012d4cb340042029218001c,
  0x8006c500d7dc8012a0d748001a0e3af4001c9d16ac010e05c6d0030c08002954ae3088048983b38001e0800d810173ac802c0b6114000608806f90000f880107dfb6800d4080041b00e300800c021518000a09359c700000c80302b4a240038258d9c000c08000978107cc803038157400160b892000125a57540018023d3c0038080068305b6ac800a080078d00dde88002080099b0020bc805a080e363002d50806c0810bf50006c8800c086af7f0000a081f206cf7401da106628008e08004933c323480060801525035160800e0803bad0475b4802e08003b30af0c88048080051b2c6bf880380800d4f001dc8802408000950db020804615ca8c0014080050b0030648432080187700153880103eafd800f633516c001808004a300339c801809b88c000c6a08240014096f057000014803c080877700588480463d5e2801380cd728007e,
  0x8019b100f6e482c612ce20016c103cf8005c081572d0005f08018080094309c8e080400820281001260801a08006f1005c5480060800b3f009ce0803008001192d0e8080840800449005de8802a080015b108f14800a0803be30026d080aa0800edb203d8c811a0ea11800ea165d2400400803749004f448012080004f02ed10800816010000160800257080044300cc25000c4030740012080155f046c0880308181a8004a0c9ab91000004803c080028d01222c802a08e6b800541cae900108080de4d0009e08070080077932b44080e656f9d404b408005c9640d6481040804879000434802808007eb0216fc802a795ea00008080004f039f708010080877f000cf0806201b124000a08000c501a98880aa082a5db000484804c0813f870007a480e6080029508004b100572100040807f6d004db880e40249f0001408001df02e748800c08398b30000708012020b0c0034080d397000ccc805008009fd586dfc808402650403d0,
  0x26d96c01500d16dc0002cc28f000b4080142f00dbe8804e08013df00251c8030081c5dd00034c8064081ee530000cc802a080013d08001cf0aec9100181fe8a000382273b00072080130d37964c804c0850e9f00003c8002cd1d5000660230ec001808330c0072a6aa50005808005031a90a080480800599019b30806610000590d635c835a0370b0000608104e700015c801457b47c00720801d23020398802a0811c5d00104c8012ce5f000042089850900001c801e080496d00074080780802a5f08ced0800643919c012a084a0e900003080de066f9c00f05608d40042150270001e5c7b6400da0800af309412080360813dc900043480120804531001c70803c3365080048087f82b000128803008010f301196880a008013d936ee0880140800859d7938080a26fac7c0034086abe3000054804201bf3000c6490ddc006e0f519801b4080295d012180814a,
  0x8003970582a880382a53680034080028125cfb080440804a39009c288010080008b0800223091909002c080006d9430308088080909b007ce0800808e1900028081489f000300800816c33000048ca97800266611d400d2080a8970009b88024676b10003608002e74fb25c804617dac80048083aed300028881be08191dd0001f480ea08065ad00432882260366cc005408006cd00f8c4805a04dbb00002aa48bc00900c9919f000004803c084e23900012480be0fd1b8031a09182c00dc08016f7000aec803823607400220655c80054080078b007590801203834c005c081fda500178c800a029ee0006e080585d00c3bc8016080038b08abe8804e087ca1100008480120800313004f3880080802803022b88801808002ef02a57880c6080a11b00062c804ecd8d70005e08007ed0165cc80f8ce67ec02020b880002d83f005000a6454b5400067cd86801c2,
  0x10e66c000c403f8c00cc23360400482943fc003c065bbc00260811c230017d8808e100016727a43480440808041002354805e08003a900661880300801733000d98803c100000d38dab08030082c5d90006f080e0338f90007608002dd0182f48512086faa50000e080280803901004890800c03d8d8000202862400160801b550008b8801408001b100b420810037cda0003209615db000014802a088850700006880120801ab10cd3fc8004b02c5c0024080673f01dde4800e080109109e2d880100807c1b00034880200801d350065988010080002508003e5274399002a080019903924c815c0800e5d00156c801406bec4000408302110000fc800602f9d000240801ae3016998808c08036d1001730801e08024c505ea44807c0802485000e1c806e8e642001b02b3b8001606045c0033008159cb00066082c005e120002e4c611c002a0802849001590805c0800e1709f9b880ee08006170308f4802a,
  0x8013873912f0803608003f16237e4830008001af24702c810408340d300061c813c0800f5b060f0c83080386fc004c03b8bc0002075748003c2f8e80002a02a23c00542bb9140052204720003c0800c6d0ecce8804a39032c001808002870be77480180402640048082e25300034c803a02ca30000c08375ef00004880540805d0501005080020800c2502dab4800a01dad80020083bc1700038880241cabf000100f9810015e08006ad004d2c803609b06800b8080157f001c08800c2f64c000140800eef001498801208477550000a4810e5daf88005a09b534014a085fff900007081c266822400160802773014760809c08018430870788048180001d12d2d8800c0801aad03a500801e07a5ec007e080025101939880c269100c00d208a4cfb00002080e4be682800ba02dae400d20803653000d40800c0804e91027448807c8710b00012,
  0x844b4b00003c800885d5dc000639443800b4d3c7e0006008ba6002b0080022d2d678081760801733025cfc812048cd1c0016c7d0e80002080016100bbcc80100837dbd00021c8012080004f12e6a0801a080073700482c801c1d646c00263880d800520800d2b08006480620800d3f03e6c0815667960400a6026808023c08002a501b35080225710ec000e0800a850026308024045b68002805dbe80060088338017c81272001cc0800bb908ea5881700800397007f1881aa095fbc00460800949017ad880260800a7b04a44c8012080015d7b46e8809008001bb21a0888004080023308005a700ddd1002a8313b4000c1e1c7400328f492000160815d730014048014d40ca40076080305900c9608014081b3a1000778800c08021b505a220804e08006850084f480b2853860002a025554008456c2a400a801983c000c2a663c0006,
  0xfe878004c6685800020080913d0049c080640835680002080029530431c807608004a38d3768801204050c01a6080095500bab883345af0f0004a0913b4002e52224000202f7680006c0abc980084463f6001a208fd31f00003c80267f8950000c04e1880030019eb8000c0800239c2fd80803608c88d500001c801cacf23c00a808004c103258c814408007bb09bcac80e00803173032594800410000b529b3d480140b053c001604bc48000e7718e400246c4ffc003a0801393019a7080321955ec010008006c52e3494807e0802fed05a7b081da06bcac01320811f8d0022f881d40954c750000308080080006d27a790805408006470ea54880100491880258425dd8012608007ed03ef4c80323f3b38002208008c33b64b48038080121f21c65c804e0800f0d00c54880600356f80046c9c9fc003eb485700046,
  0x8aa1d9000030801a121954061c0801421003f6c8060b8d8ec003e026b880012080010108001670268850018423604000c08d843d00001c80221245d8001408013af005810800c967b98003a83b7f4001a1394b0005408078fb0002c880242c8ac0001801e610009c1bf608004e08526c700011c800a080b939000e288006080c24b0001d4800c08003356624fc807a080d0a30040d080420820f8300118c802802a4ec009c0800125080017f04737d007e022e480080080025900e248801608034f103e4cc81ee080025f009c80807e0803c9702254c8004ab4e0c0054141d2c005c0f4484003008026150b91d48004569cf4032041ee4c01020b6f3001ce60a5ac00e2510ed0018608327dd00093c800218b000000a080124106de84800c08000df44814c806609585c3000018800e0801a210010c48010abc9cc00c8280b1400060cc830000c,
  0x53128001e08021f500c5d48028080021d0223d48024080c8ed001c2c8036080013300bd78803c052e6000202cc860001c38cf88003c0484500084080004f08005d105a16900308a7a580024080084102ab40803c0800de7022818801809d09800320e21cc000a082694d00006081e00dd520012236dfac00ca183be8001e08007130069b483de26a1b001220800df3016c9c80462448c000320803cb5000a3c805a090e029000028803a02142c003e1369d800180f28d8003a8b6824001e08000c7180228810a0462d4001e0899b950000888084026c00002a081c6370005d480060800251081ca08072080024109668c8012080f155000b6880300850fe900014880040f9690003c0800565003ac8807457973000040802bbd007de8802433eb800002064eec008e0b5b6000429a2aec000c0800e27016a1c818008001af0b95d4826a,
  0x801ce1081ddc800c08007f700dfac800406ef4c00240800abd04f9d4802c08002691b550c805e080095503a4e8802a08000bf080040f079e3d00d402caac00e2080094f014238804808013070435a8845e08f81c004203d558001c0716a0008cd6d06800424acee40298ae03cc00de17c7480042080018d0202ec8032080045d1dfbf080340801bd7004f08800608151c300015c803804a794003c085c2c1000074800403c90c000208091f3000fc88036080385701f87c801e080a0990032e0800408f9fe5000048801a0d16ec00a00803ebd001704807e53d8880032432934001ca5de54000204adf8003608233230005248012871148004e6646e40090080c385000224822e3e492003d20b88bc0234086edbf0000f4800a0800b15117cc0801a01b5e400a83b37bc001e1c3e800010080040f00eee0806c080043f02b338802608010fd0021d48012,
  0x800e1700195c805a080b1d30003788006080044301665c8050080c013001504800c332cec006a34ec900006080129726d60c800e528748003c08008bf031690c00c0808281009088846e2bd8f4007c080034701a1fc8066080006d0778f880a408c810004e080043f04c31c803a08005a7002d0080660ddcc400380a09f4006a0800bf517c430801e31b414000e080363b0035a8807e06dd3c00a60edb7000620805deb001174808e8b6f50000808932950000e0802208148790001448030107f3400440800e8f00443c80420801a7d002050800654a574003a0801aff0ab330800c1442b8000c55da00008c085d33d000068803a080f17b00551481800800b7b02d35481d623c8e8027a0a1dcc03ce25c318004e026d7c004004b17400242ca9fc003e02dfe8001c0802273020ee08012080b6e3003bdc802009a04b5000014800c08043cf00941c8060,
  0x2788400900800c5b03b01480fa0805d31009c788066524a5402dc080510d00090c8006084e1e500004880c81f7c98002a2b4d8c004e08078970013e880460605dc00a42f549c00a20802717007ca081180800e8f00729082900817cdd0003708018731da0002e080336b051d74800c082f3030000548020020944003674b700000401b618005a080026b0e5914801e056808005a942aa40038d7498c003408027b904c3ec805c4dea3c0042063ac00084080114701c598815608004a909107c81b41d691c00c80819ec000a194280003208b117b00001c8010080357d002f7c8018080003d08002cf06a88540060801bbf0020408030080055d01a3a0800608051c102a3cc802a08005ab00ff0080b605a70c009c082cc8f0000a4815a062b98033808026c300627880040801ab9170b508078080329902a3c0800208005f30033d4800628b3b0002808008512d97e08072,
  0x80060702aa2c803e86dda8000a34c2e4001a080010f0b3ec08004080d6030002b880063670a40002d25c38005808023a7023c58801e0290f40026222a10006608028510052e480d208001bb010b80800a0d3be4000e18000171487b08114038608001e69cddc000c051614001e164f78027c095960037e019844006c081fd99000514814a024428021c080134f00230080a004164000120800a3d0062048024082112d00006c805608014d50222688082019b54002a08007bb009db08024509aa8001e085d95900006c80180800757040b0c80242ccdb4002a02b200004a08008f5021374801c08038b700510c803037b414003208000b3017a70802a7ef164000a679338000623e5fc004a0808bbb008fc88024080025f106e20802ad93b2c00d60c67200018080025111877080181b384000960a3914005c,
  0x80098f0020ec807053e224007a0800e1d0049408048879cb00028080007f0218a0801e07fdc400240800e6b004614802016973c003409e9ab700000c80260801b3b14d628800c082fd1700007081480804db1004bc0800c08006d9003be88054562080005a08021a1003bac803808031190025cc806a0631c802e801b5e801b2080fe6900010c80ba08037df000ce0809403d458007e80702400ec100002f160054800a06f750000e08018c00040808ce900243c80260803afd001720800419ee28001a7450cc00120800f0716790080160837ad1000294804894707c005a08162170017d08024c0d908011c0804393000a9081ba606f9c01340800137055d74809c1bca8403e23f7ab802400cb9e800720801b471ce11480260faac8000a0800cf10c0d8c806204cc3000040eeff80066087a4c500006c801a08004fd0875c880360800ffd00d874801c,
  0x1c67400300800ed501113c80e008001fd01757c80120806f4d01943880040804a3900f5708050081280500013080120a3dd400423be5f8007274e37c0076080040f037c0880a41a113000e42ea128010c08246dd000a50806e08002390100f481480249e400c8080016f016084802eaa6cb80006080007f080011b01d9ad001e734970006634aa24001208036350032a082b40850d9100009880be080289f05d594826008149e900076c80820800b152799a88018081553f00091880080800301099a7880120947dfd00001480300819f430005a480644c512c001408000fb0800137010f4d000a0800a391778d0805a0806fbb00552c80b001f3ac02801f4cac000808024dd03031c80640887be700006c8008080110517d0a4803c0800407335a2c805438db5400120802bf900cef0802808090530073208038783df0007c0804553001de881340800b2d470bd080a846dcc000ac03c16801c414af2001e6,
  0x48e3e800140802bf304edf080240800955002618804208001df00c1fc800a0800f5b016710804e048144000e080035508aad8806a0800b470048848272080009d03e0008082084040f000054823001e12400ae080022308003d7013e41017e11efa4001e080023908002bd00a57900320440fc00120b2780000a0f07d4004208013430010f8800806437800300ae35800d2080033d17aee48072080025904421080400800bcf06e6d0803c080063d00415880a42725f000e808043cf0008a08036080014b02eac4800c08003351f4c1c80180d19dc007208000d3077e38801457f92000960805bf300046480700804205037cbc85cc04a3fc002e08003cb010fe080e438f9e8010e08005d500266480064ab6500036081cf690003b480020800283157340804001e84000145eaf9800220803cd104dafc8014101a64000a080067f0455b8808c08002c54abe808018080035b00fdd080940801877114f188096,
  0x8483bf0000f88076096b04005c0200fc00d808042610004ac80ea0800f4306bf6085b008083dd00af80801eb0cfdc001e08001af08d528800c08001df0800277014eb1002001add000dc080018503c2b8801a284734005220000053509a0c05a080051700c594808008000a34f15ac8006080a87d00cc208010080009d08000fb05f641000e0800cbb00580480240a6324001808001670889e4802ed88790005407e618010408302270000e080220800a990038ac801a21d408001e08084cd006fdc803008003470b4c4c8316084742f000060809c1cdd7801c8080553d0022c8830008015b500139880620802a730073b4801e087e25d000118800a0727a4005a080535d01e0f0806e08001f7007594801e080082301a1088036080025f434e9c808a080224b065bd8805850d5e8002008002dd9cb9d8806a38fd6c00420394b0004208a81f300003c806e0820f9300041080187113a0001876a21000160800b5700182480c6,
  0x8005ab00623481ac0800b0339377c80400845887000054803008000d3385dc4800e08001c901e040804617d08400925dfe3000640800097080011906a06940f09884880602090361b00001c800c0866a0900006480120800f95302ba8805e54b97c00600800d1f0065dc8006428be0000809d1e57000010804808018c7001a00803a082bb59000c24800cbe697400440832b7f0004fc803c08038c902a604801e6b2e68001209975eb00001480460806fa3006108803008040eb04eaf8803609bf38300000c804808000611bf9848044080229f003f7c804e2b892800540967831000020820e080e61500128485540800e1d3db02c800a080029521bce8803609190a5000024801e08029230022208020080b70d0029e0806c08029e30a0c48804208006b967d13480f018d75c001008002a12aeb44800c0801f1b0687e48014042214006408016ed00143480740803761000b6c800a0948c0000e1567e4002e0395b8007ea665fc0062,
  0x8008a50d2a08803c0c285000a208056710004ec800e43e1f0000a0a93d9100000c8038080020b020d14803a080123100103881c808002810950b88456159fe4004e08000fb06ee20803e0801b37002c44801c080027700933c803803248c003c2a53e400180ac25c002410df3c00060800083026ec08018081a7f1001ed080240232d80072a78e4400d204d5c0002a0805293001b94808a532c7800480805b7902bfe88016080774100023480920819e7d0000f8800c080079d00d66080300800a1f1c148080cc08000bf1301a8800c374e10002e0808ac1012444802a0802665000a2080480800bfb02ea70800e0800463093f7c801602c8f80020693ab8000c080178d003cd0804c0834b1900007880300e34a8003275d4e4005a08154d9000860800c0802ae3004ad880640800061063600800234186c001e08006170697c0805815a770006e01ee9c00c0082f1c100013480d0,
  0x819d87000128803608424400245017240078080737f00505480062cd1d8003a0800b030060248044088cfc00360228e0002e080946300362481861e4218022401975000345b8b280062353bb400480800e5911e3c4801e080112d4ed928807c0811d350006c080e0894f80001e0808fb70004b48022080040900480081560844d7300033c800805a43401780821d33000624816a080ece7000c8080180bc8d00058081e0f7000660800c080006d05989880140800bcf04bce0803020ea0000120801b4f01345c803a06ccd8007e0804d5900144c804246b6a800c80800c2500f578855c0c97e0003252200400061d9fb0000613bcdc006a08000d308b290800e08aa4c002819a8a400260810f19005338800c08057d10257808010082c5cf0001e0803c080010d7ba188806e0800e4b232e7c800c08000e9013bbc8028c0345c0048081064500015c8306,
  0x9f5cf40014a364840064081405900189c802016a54c05ca080a4e1005840803603aeec00460800a971a0058800e080777101ae9c8010080082300ed0c809c08358e100009c80b4080121f001044800e080e7cd0034908088080032b00b340805608000a30178cc8022c14af000e4737568000808004b11585d88034080097702db1080020816d3900110c802e0629d000e0080cae500017080960806e9300d54c82040800419078d348058093bdc001e08000ad018390801404d9c8003c0dc450000408034f1000978806008030a3013248808c080007f097ed0804c0800fbb001008827c0800af16ed0c0837284c95400601d83bc003e1a3ce001240803e7703b7a88002084e5ad0000348012030710002a202334005a08053fb00434881a20a1214006c0800a31001b6c808008441c500004c804c052704004e08003f5095598804408002693b1190802a0e93440010081e00b0009548032,
  0x8132a1003538804c0800bf5001fe0801e080079f0149c480200cbf54005a051170008e0805d1900b1fc81b20801459075610811e0801f9101512c81020800581004d1084860801e71044e448140020bfc000a0800527002df080c6080049d2c4dec801a08000a301ac508058080e401002520801a4ce964007c037a34001426c3bc000c0814111000734804e0dd5d800607788080010b3a798013404b43001d40800449055118800a080006d03fe1c800205605000a656a444003c02f78400360803a150042608012080008b0d89b480263ea13000f60a5d2402b61dd078010a08bf8f30000348072080037302cc6080180801253000c1080120801faf008b2480120814f15000db8804608000ad01d55c8006084e1ed000090807e8be714006c0749f40078019e3c00c2080dc49003208810c0811407003cf08158083904f0001c0801c087b88001a01c58c00e8,
  0x8008292905e0802c080169f0206a8802201f32c000e0809a4b002428802a275d3400123ba95002500314d0040a08013ed0b920c831602ee900018080049d0095a08026605cd40012196d90002eae72e4006e080149f006c38803608000b308001f70152bd00280938ac000203635800480802e6f018158800a01df7c005c930e24001c63f8dc004e083b557000348804a072694001c01d3340024082d4b70006fc801a0800985008440801e2cd7cc002e430e18004402c5a0006408016ed000b588060030c48006e7d082400540802b8d0062cc8028080025fcf6fb48380073b940042790f4004ec0b795800040558600030080bfa100090080121a6184005a5bfe780012413c7c001a061cf0006c08000df025d3880060c511d7000004800408000e5080021d015d2d003008000ad03f5ac80664d3e080020,
  0x8000a73aed8082040981180072080058f02f604800e08004550269c880426f2d74004249d5f0001808004eb008140804204f654002e03e3a0004a08020ed0b6dec811202f988039e33981402260801ca50a85a0800e08e84c300004480041ba164001e48c3c0001a0805855022e9480180264f4005808002ef1a9a3c804a08011a5001d088024080260f001db0801e080538701a48c801e08019b109c6f8808214aec4000c080006d09be8c802466d7ac000e08374f9000308807601feb402a802240c02140208a403e02825d4004e08009070253b880100800f5b02f9588036035334001a07c1f800280bc4d8003808000bf6860f88022847f8c001808b9e7f00006c808a0800481094110802c0d4bb8001e02d41c003a08009f5001a288026bb0ea400120818f9b000a88802a6f7c6400b40804d27001bbc809408002b305d3b4802a,
  0x8003c70d380080ae3c498c0302098c0c1000020806a20163c001a080038b0108c8801e080745d004dd4802408012df006a04807208483b5000070804295b9c4001224fd7800425d3adc005e656c5800cc0801df90009308026080040913e82c802208016af005760801a16f42c02bc080010100dd7c803e0871e3300006880703a198800180801915000ee88032c4d4dc001608005f303a458815652269c00c8080771b000364801e0813b8f0001a080120804bbb0099d481a80804e85000b9481aa3f301800de0322ec00fc4845fc0068080092f07d92c803c0802a8900d0b4807212be1800c60833d0300008c8064080c8d50048e480201edaec000a0344d0002a096054002608263cb000a7081ea0800481714cb4801a080753d008ee8803c0801885047d5080602cfad0003008045f50271d08010081bae70001b080c80801c13000ce0804c080152b00aae880d20801a7b00bd6c8072,
  0x801a3f0d0bb481c83de834008a080d265005070801e291504005612ec08009079a2a8005408012410865a080120801a51000c948022080026503c858801803e44800482466480062034a74005e3ae6a800800859bbb000028800403cab00164251cc800de0842b1d00004c83ea0800b473e18d882703dc0a800605de1c8000a080514900a83c808608001d308fb48802e03210c001404e6d4000a3140400030bc09a0004855fe90001e401874006c0804325000b4c809808002ef01abf4800408009f51f005c802a08000250d82708014c736e80036080238f003f04800637415000700804e79009b1080300803a2b00087080185248e0009c0800469007ff880e608dfd2d00001482bc708a1400360210180018080025f012d38802c0808ab30004708058080887b001e0080a20800de50d971c80800f1e8c00460800e0906c5708198,
  0x8008f5357f1081a8080016f080025700a68102fa0800529003e6480f01218b400060800335043260800e0800bb921761c803a6017d0001208007eb20eaf4802cbd76840054731ef4002a0811e6f001d38804008000c5012dc8806e550db40186935d1000581825800012129c24001e080062f9dd820801e0800025063f9c801204ee40001a0c36d4008209183ab00001880440801567001300805aacb57402ce2fcf10025208069c500071480e008492bf0000f48016151260000e0eeec4002e0800251051e28808408080ff000f6080bc08001cf03621880b2080089b1e8814803c080ee210002c480720803623027708802a08042f1000f9c801a75ac6000660281fc006609e5e85000008809c08155fb00019080221bef9400380802fc3001cac804e080058f00bbc080a6,
]

theorem S0 : RSFrame.seg 52065303000000 52065303997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004141040010411550115400011510100055455111451014510410104511100411004414500450400410004451504550040411111004414000101141154010454115010410011411511051400550041114450014055000504510440014005004541055451404455410450441454510511555455055455510450001441454411145550410451555555445555455515555555555451514454555555555555451554554515551554555555555515551555455555555555554555545555555554555515555455555555555515555555511555555555554555555555455555515455555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065302991808 0x0 D0 7540 = true := by decide +kernel

theorem F : RSFrame.finOK 52065303000000 52065304000000 52065303997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004141040010411550115400011510100055455111451014510410104511100411004414500450400410004451504550040411111004414000101141154010454115010410011411511051400550041114450014055000504510440014005004541055451404455410450441454510511555455055455510450001441454411145550410451555555445555455515555555555451514454555555555555451554554515551554555555555515551555455555555555554555545555555554555515555455555555555515555555511555555555554555555555455555515455555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065303 * 1000000 ≤ n → n < 52065304 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065303000000 52065302991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065303 <= b) (hhi : b < 52065304) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065303 52065304 RSData.cov b hb hlo hhi
