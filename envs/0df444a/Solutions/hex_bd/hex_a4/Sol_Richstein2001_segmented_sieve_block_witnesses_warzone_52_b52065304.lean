-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065304
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:52:42.214477+00:00
-- url     : https://prove2.me/submissions/69f47ae1-d06f-466f-8310-1fa4bd2e82f5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065304. Every even n in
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
  0x8003fd00552c80322d44080046199c5c00080821ab700017c806406fedc004e08091db004788826c03c6a0012c42c3380046142b3c000608024af0012f08024084d83f00007880480581b80012169914001e0318a803c8484e38005403968000120c8f8c002a0803b45059738808201fb9c001e05923802961f8e9c0012080f50b000148804c12d260000201bc74001c080cfb5001d7c800231b82000781edf70002282188c0014a3d614004001b0fc003608005e700b178801a054a84000c74ee4c009a0e176800d20903d0500005480ae1db3080018078f18003c08175000120800eef08c9c4802a0895207000048803e08014750012048010080443b000744800c15cfcc001a08008f5357f10802808b680003e068fec001ed8a1f80070082c3815f8,
  0x80028701d7bc816008261d700012c8012080831b0035a084bc080015107ba98801e0819b2f00099c803c08001f7144ccc800e08152bf000568806a0491c400aa6939d0001c08046d500c078807a080010d080025f0a96b5000c441f34002a08006ad00b8a8801808003fb0055b8800a080229f008a6c800c02187c000e080006108000b5053121004244384c00224438f8005408014bd005bb080ce12707c004e0805beb000ad8800c080ba0011ed8e15401880806817001ec480060800dab04f61880900f26f8000a08075e5000e34805001b86c001208007cf0c4e50808e080022d032304804e0800107058458815e1e670c00540885b1100003480cc080094d68cf74827c66f02c004e2382f8008a08d6af9000064806408011833c936c80120800f4f513378806608009a30077c4801e08000430dc500800c0815b8900217880ba08057a9016a04800c024dec003604e030008008003354eff1081ce080e3ff005d04801c,
  0x1dd0c001e062040004e081ed1900078c8006030f780006706374004e08040a3006f3080420803a8702337c8048d0929c00260fd810007c6986580110062af80022058d9400420247b0001202142c0032022c78004610a85c003e0806745003220801264c3fc004c08174e500060c80920800c2f00d940820e03d3ec009e18584802440802f75035b208204a9d3e80068080f0e90058788090117a580012080060d21dc84805e08321f10003a880300800d79023f5880ba08020ed00315c813a080094f00db40801208034c9008f84807208002930d25d8804c0800115050820803c03a098013e455274000e0eb51000120801e2508800480340a165cf00000c80a80804fd9001464800208fc52d00001080240800ac1016528804c2df99001b80a72a000be080033d19b42c80060858a8d000078806e8dd75400ac5a552c00b0,
  0xa0c1490000088004080092b04e540804e08001c105867482000800cf700118c804e47a15801020d148c0154053f94024e0800a394060c08010080074f3f8820800804da100082080b4dd0005ac81e208000c70fc3e880100c69a80036113574001230e9e8000c29ad80001a0801d5d019fdc80660800f4f034b8080b205006400e6021e30004002b29001760809f5300165480c002335c007c08008153d8a44804244f3b80012cba4d4005a080004305115080501288d000100801f39007890813a081480f0014bc8570100003b13063c80040801fd300a5e48014080016701342c803001b23c008808023030041f4800608009eb00e6d0800608183b900012c801208027d1000660803c086b8bd000048804a64d4ac014a080069d004e80803a78378c00120800fe9176e68802a0801c55005eecc02a080015d035c40803210000139ba464800604dc30001003b8b0005a,
  0x1428c4009014f47c033008016ed007fdc8010080299b07e4bc80a80808d29001b248026080044901c1608022180001717289c80366d05900054469bd800240818be3000180805c0800e8701b9b8812c0803991004ab0801e0804d5900097481a408004cd00b054800409f0fc0036080075700f4c8800e080120d001864802e08c100007e23d204006c080035f3bf55c801e02ae1000085411e000040800ae50946f8801e0f453c002408010c102349c8020180000d8e56648066541d08001e024f9400b408075d9004bc4807c08025f70704c4801e080007f0271b085d803484001d2486354000c29934c0050080079d0318dc801e08001c10a6d488016059bd4000608000a708000e90b103100120800071199fbc800c41f94c01b20804325000a90800601e58c003028d06c002808006bb00e364803e08000f1080011b012689000c03eb0000103d82a0001ad8e8f40072,
  0x23e5180024199b00006208782c300004480c40800bcb04227c804e0800c9d02a94881dc77152000460800b65006e4c801408600c01600800c11002f94805a08001b1070878808a23cafc000e0f6ea800a84ddde8002a02095c000a0b94f0006c100000bd43d48802a2cc40c002608019ed001018800a038bbc00500d8e1400cc081246900055480ba0800565b06ff8801e12f2b405b6080020902757080560803bc300066480060813a8100036880be036ce400120802543004ae88032080098f00a0cc800657ab68001608036b90012fc804808c874001a0800aed040e58804c080e0f9001f20800616d67c0096080ec1b0027d881160802851000ca4829a4e7148001c052d10000c080678500619880540ca8300042064f7400244a5d9400180801d9f03bba4803c39f53400300801a17002ab4803c39a1f4000c07ad240068,
  0x8016d3000f9c8038bd4984002404cb64005402f89401ba3c5460003052998000020800fad001aa4803c1206ec00460af1b8003208005cbc2b24480160804c67006f4880da080208915e12c8148083fc2f000084802c196d6c003c696ca400584be5ec001803d7dc006208021af00c11083d012dfb001ce08003c73705b480200831a4d00056c800608017f31caa3880180807321006e68801c08000b3068c40800e080c5770051dc807c0800a97154aac801e0800d1f0b4210806608009e30eb6a480320ce540004008023f906aec0810208016eb00f62480c8080119b07708c804201aa98001608000c7099e1c8258416ff40044080122900c02c800cd7891c004e080199724f4d0800c08002836815c880480812dcf002cc880600a3d61900000880d80b4053100000880d2081d82d000a2480c61d11d8028205038c0010080ce47002ae48012080d8bf000d8080600d1040003c,
  0x80016101b21c800e493df001c294a834033c0810e650018ec80400801633000e9480300b5f5c006c08000711dd1d4801408c09710000148070082179d00008480060800dbd00436882544ba7c000a80801ec50613d08012096a1e9000014800408030cb018234809607b2880014087cb000460982c8100000c807ed373b8000814ee08005e8f48f40014025f4c012455461c007e0800bdd00429080c8080110516102080360800e57001a6c801e08067cd006cb880580801a030012a880420800ed1007efc8234029664023a080014b013908826a080015b0410648170058064000a080065543ec60802c287a9800061ce644000602593000460809ca300d0a4804a081bb510000b0809a024d5c0006609bd0000208018e5001324803c01cda4000c0dae9c001e03338000480fc1f001f202569c02140d542c00d802fa6c00c0,
  0x80009501a6d080c8894860011a080097132eec4813603a44000480832315000270809e05894c006a23376000960800a7500acec82f4d33b5401400800107c1457c8010251cdc00182711dc000e0800aab004b208090582100001c080006708000a72e7d1900140809b170046a0802aa4c2e4003c08001d30800595009b9d001c080eb6f000e4c801e3742e0002c0803fdd008308809608059e300316c801808013c30ab71c800a558cd80126080161904fddc8012080003b08000e5336be9010e080009704a4fc80fc083bd4f000144802608408b30000c8800c08011630067d08094080004f0daef881200817077000288805c56c1b0001e099fbdf00001480160800bfb01714880f231804c0184aeab8402ea143a0800a60847483000234801211f178006608640a900017480140803b7b007294801c0c903c0092080b39b003f58805a080193304a4a48084bf5874002808002c502e0a4800c0f77ac009c,
  0x1f225004ce019924017a16334000161193c4006693a2a8001a080073704a8f480520800301080036d017071000e0814ffb00045480580802e79007974801a08000c72ca770800aac8144001811eb9c000c1a748c001e0800b8967e4c8801808001190297d8802003f868003008006238c55e88070081f8c5000078808c08140fb00307080520473040084080069d03ccfc804a973990006a42f0fc0266081c231001b50802a080021d00fd8480520800eed0c91c880140800cf1025390802e08019b50476ac812e0800b9b037b68801c080009d062ee0805a364af401568fd540012c08050fb00052883002734380060165888003018163800241a01000038082fd83000070800a48c624000e0805213002d20802a0652ac00340f168c0008a35c1400e402d2140006080848b001e40809465b4e8001a2200e4007e0820d8013c,
  0x3b4ac0015c0801f4b02432883d62a411c0062069698000408000f102af908002021e5c003a08011c5183e88805a077f04001208000353f00c08032033be400ae18be0000120801b9100136c80460800f0b012ab0808a01a1e400140fae4c0084081b1ff00078480b2080071f050118828a11cd44003a204120010ebcf904014c45c61c005297a44800de08022b700894c826a08002f5025ea88014080aa150001d0800a0801fb50135b4803808010f1009fdc80244a33ec00100800595018f24806e0800d3f005668804608013f90f91148020080222b01766c8006236870005a080528100034c80c00804c4b00035c805408d1ac00720801619012130800a080058f47328c8006570ab0003c08013eb3120788074080055118b05083e808004c7002ee08002273e1400060807eeb0043708064b03e38000e36f7c400100801b05007bb4800c080006709a77c8032,
  0x11d9300128080f19300026080480fa0f00022abce6400ce08187370016d0800a080512501584c802c080051b005d14803c0800191a4452c80fa080beb100a008804e07485c03440803cf100094480f48ccfdc00020856aa700003880284f3728003c080021d459e408044080d9910030c8803449509000501253f0000a026b8c00b497d94c01281b718c000c0802d9d0268c4827c285224002208008f500855080080800b57720100804608017b9296ae4804e08564950000a88018cf5da8003093ca38003208009850061948046080050b0064c880aa0800a9f005cbc807808003730407cc807805765c04540800397d6896c80480800bfb0e4174801408009f5006694802a0933fff000010800a08032b70066fc806207fdc8000c1ab88000160808e7300069c802c080e72f00112c80421136f8004008205c3000378801a43bbbc000a052bf000060800aed1789148032,
  0x806c5f0029c08024080b587000478809c080244d02324080e40a86b8003c05ef00002e080037700b55c8054081320b00042c806c1362e4000e0801ec7000ce88010080236b03013880203ea38800961cc27c00240800199009d248042080f0a9000c708004082c1170000d880200809fc100264880040e1a20001e2e050c0060080009708003d10338c500500788d4003a08000a7114cf080b06424f000220802a83001704804a041818003008000892ac6c882c408011c3027410807e2e0fb4008a0338e0046c30a9680104080661d0014c080a808003a1005b10802e080477d0030e48036905c280024021960000c08007c93b27e880866ba9d4001008002650a0104805a0207d8001208011450049a48056080ed2f000f988010080006d03586880180800bf500a7b8800e0b5cc400e808005c9456fb4806807c2740018080636d00c67480165307f000720942e4004e,
  0x230c68006a091388100002480142990ec001808008e9003a2480160800ac118e3a0800608003d708004b10050dd00d40800eb91f013c8006815fe0002e080151700294c803c056cf4008a0ebe78001e143f64006608c4493000090800823dfe001320823d910003148048110e7c0076056e80014009fd00017808001f30800407014c11018610ae2c0120080031d0e079c82040805ca70003cc80ae02c8e000ba08009d9005994802c04912c00460978f7f0000188050019a6800483637e8001e0865bf900014c80e20812079000168805008000e90b0b58805408001611dc6908006022c5400d20800f5b19d7a0804e0f0d6400180ddc44002e0800c6d077118807a0d9f9400340801d990056c480961b4350004208001f31be1fc80b6081e3ad000140808215561c004a0800283cf40e8865e08046e50170dc805a1d05c800061ed944004e24ad700068,
  0x1e4640006082babd0006f88076085695300018c801e083091f00027080380800b9b002b60800451b0e8005c08003c7110ea080f008008ad0046c0805e08001c900e37c80f2180001f161f2080229e4b7c002c080002b1ce60480040800dc70065dc807a081b1210003b8812a0812e6900215483da08005931a660080060806811002384803a080035b017b8080322c4a04007608008bd005af0805046811000eecfdfa400720883cf9000030805ca12a78006405db70016e08004432db69480020806d31000d30802e08006d9012c24802008000e9013d4480160801115001548806c13d0d00012080b2630006b481ce020df000020fae8c000c083773b0007248042080039700cfd0800c0800dab144a2880120800161032f8c803c0870dc003c0844d1f0001f4800a0801a2d000c3080780713400464052bb800f08e5c9800e408002e73277f0801e0800551013834802e0808d7900169880b60800329933d84802a,
  0x80017f08002950456610006026de4000c080138b0813e480440803c85000fac80f60804a23000748800604e7b4000c080481302011480ca085e19900003081c8062700005008003710069a08018080374f0076d080580809ba7000180811426cfb8030c032ac0001a068adc0006080bf4d00050080d6080465d0004148026080c47300128880822be32400020800923b0660080045f7168003208227f500098c806608011270014c8809a0800259005e2c808a0802e1f011e808080080003d080004f0cc881002a02260c000614dbe0003c0800511005ff8801006ceb8007e895044003e098bb9100001080b2083f85f0001a480c28663d8029a082ce0f00010481620809787004630800a0834d3b00009c80e0cec35c00063bc5f00024178f1800dc2112900032161f840012690ff8000c1c07f000280800ae7002b20817a0856f210001bc81e0080011b0441b4800c021ad40008,
  0x80002b2572b0802408005e7483528800e082cfcf00009480220819f33000a98800e0802597000acc810e027cd00186283d0c017e085d5a50001c8809608006a31db4f4801ed03140004a08003970468bc80160806c8300348080662bebc40006095bb81000018807e3b0c1c01500806d0d0196a4800e080d5370048b0832e08011e7002ab4806e080014b080016f050b5900780800d1f7dc5b8814e0800c61196014809c080049d2c1fcc800e084818003408007b5002b50800e0800e6b041ac4800cceda24001208005db004048807c08001190249608006080749b00ac14803808b89010000748036040388005a086f74b00002c802e1c88b8007e31886400620800e17009728807e180000b5434648244b9241c000610a5680002080282100476c8048886124003a080a53b0056d080321b6e9c00460800f53017820806008006cd00b46082406a7d6004220805b19004dec800c46ea6c009a0805beb003f308018,
  0x800de500b3c48066080004f080024b03a609001408011e70093b0806a7ac9c400560800a93005c90812c0800b2901c1488268080036d08cd48803249f37c0004dbd97400b408062a500ee8c801a08001396da380800c52c4180012080015b366eec803aaf94d000481118400048080027708005030134d10218080026b00788083f4080392302ce9880a40801733122450804c0242e8006e08010bb003dcc801c08001a30151a48002c396a0009a457c8c0012080048b045648803008004fd1414c88036d77f8400140b53cc002e0803c71036948807a086543500002c80123ca460000a089e2c00200cca6c000aa57428003c203400003208015830455d4813608001f301af70832a0aaf9402968032900006080253105adfc8030037e04003c3bf794002e7ae290003201aec4000608016f913c40080720bad040004d5057c002008005270050b48022,
  0x801d410008288012080d9b5000e7c804e080006b083fb8803c271e6000260803a6700077c802283601000f2080033702af2c80880801625014ab481f40802a2f000f1481c6080483d02cc88835c129ef001c20813fb70001c4806a07c3f8003008006fd032a48801e08079a3000594800c0801d2102736c80200826a850002fc808a0819067000230803a082c5c005008042d300383c801e3599c0000403ae18001408002abc4b31080100bf97000561dfd5c000a0800c732898908068080062b0095e0802ea0287c0018090e4c002008011f501c3f480e808002330cad7c80480800b5100498c806008079930008348062058c9000d86d040000ea0800ffb006c0480900800c313f8ce480be04d5b0015c3db37800f202d07c000a054ea0014a0802f050597b48182080582702804882080828efd0002e8812808021e900d5f8800a080028318282c800e08a7411000038801838d48800b2,
  0x80008b08001510222ed0186a2b55802e80801777041548800a083d45700006c801804c6a4002a081143d00228080360803f79000b94802404d15400ec080651100a94c82aa082d3d300042080600800035055b608068080024b0444108012080244300463c80300800293018fdc8016098b20002608a298900005c802805d15c003c293604000e88ab90006001e590004004c410001208312710004ec801e10000170b71b0807808000892396a08068d68eb0004608035b7001bfc801a09ae7000b4080a9800484cf4d8037808009490093f88234022dc0034c0824b8d0011b8813a080217d002adc8006080096b013228800c020e90000a080041906cf0c8008080f4030007fc800a9f26b8002408011c53231308006088a6bb00003c80122dd86000062a4f8c0038478c04000a2922f000a4d85638007e11658400160800d8700a86080780802753010290800c,
  0x2cfb40005a0967c400160804fd90028208078084a2d3000090808a08009f700255c803017f46c000208023090cfab8801647d354001403e2ac000606efc800540257f0004208000b3123c5c802a08005b30613a8802a39bd8c003c081a3b90001e480120800a6f0166188088080038f06a2788078080025f080028703ce59000c08001fd032eb084c2081f54100057c81d623a4a001f83e83f00042322afc0036081b395000100801c37a4d8000c803790001a145544000c04b53c001203e8c000340803ec5028578801e0aa85c003e0800481a37da080b4c97978004208005d512c1e4800a8dd4a0004263f1bc000e09f9800016049854002a08000e908001c9031e0100a8135ab0004a30d214003a080013dd00ed880120800223692e2c802008008330071a480280a1d54004805b1dc011c0a6f34005e0fcbd0003e,
  0x7ffe400160801aff0aadd8801a0807ef7001b7c803c0336d4002e39612000180cda70002c07aed80034075570002c0806ae10002d880480800907008e588046080010703a944805c33580400160803a1502c4a88050080a2d1001d18808238187c00420804c2d002df080120800f1736120c827c12d9440416080377f077a38826e08049ab0016d480020806f8f001618807608030c70022a4802003c224002e02f94000c608003cb02c10c802c0ba1ac004628cf50000208cd11500007c801201ab180012080010d080032908e4a5003c08070ed00c5448016720c60002a080223100072c803801aaa4004e9a0900001666a92c007a3b4be0004c08145d900037880201985980046af655400201a0b3c00b29e21b801f40820a110014f0859e0712bc00980801e130c52c48034080014b052c44801205719800320802011008d7c802a,
  0x35a5401940b19ac00360800dbd444140802801f9b000020b26ac002e082157d0000f0809008f1657000030800608001af00d23c801e5e7388000c0805b3d000330805a0800ae707e114809608150a30018f0813274c694055a1600b8004205434c006a08001c108002d703cb4100180958539000030804208006a1195834800819877c0022bfe698002009ea297000008800408fcd0003e08db3f100006480040c0a8c001266b358001a08009f7116ecc80520802ec3000ff0806c080375d000b5880320801d0910cdd4800c08005ab01d77c800c9dd084001c0800bcb05a384800e0800d3d802250805ab34104020e08002cf13506085720866ad90000d4800a0800115303df8803808cc0800520802b3f0112bc804e05ea8800bc08003c70568c0802208008f500de3c80023d2fc8004e080037701abfc804892cb84001008050e300576c80261bc3a0004808332ef0005f0801e,
  0x800b11017a78804208004254e111c801e3548e80002080111500116c800a0803e2f000d208014058e58012c08020a1000be0804806eef0002e0806e81000e7c8104409f54009a43318801880800a850cab288196080059504313480900800f470092c4804e43a4c000020806b9f00169c801e0801a2301ff0080300800989044ae0800ac20db4001203b0880030080bed90001988002080011b13478c80180800905001bc480181a1a84003c0825f5100014c80040aa274002602a6e8001e26b63c00c608004a300a25080103667b001be080229f081fc483b4080085f02c9548034081aa7100099c807a0800e75001330802e08002d706a134807a1be72002161cae8400d8052814002a080006d29227080100816d29000c90800ea9e784003a024180003c08001eb02ed88804e07f3ec002c07016c00960810523000838805a0805ebb0128b4800a651ea00066,
  0x8174c00f602606004b4bc03e80002080024b1d1b9c800a082e609000060800801d7b0003408006b90061c8805608093ef0035fc81080dc88c00764def8000e4036858002a23339400120954c0002c35f7e800460800d79023184800e080097100af408048080026b6b6ed0801803758000100805245012a20807a04dc84011e080585d00039080e6082467f0001fc80040800a1301f26c802619d2f0011a080042722afb4863c08004c133e2ac801e0d20380064080151100dce0808c1ac9180034080006b129120804e08013812f5cbc802408007cf00fa5c80500779cc00400807277000234801e1d62e0001a0824a3300022c801008028490008ac805c080043f0063348006080161b0067a880040793800012080003b04536c80120804e1d0003a880180800265462f7880480629e80036080177b001164802c02a0ac00660801dc50da9d8819644f28c0282,
  0x8003e500f06c801e08010a54742288012080076d22f4ac802a8130f000b008fa5df000010805e08020b101620c800c12ff3c001a0804847003098804809c547f000008800c0800a7f6a1b40800a08051f501fa348012d63098002403e340000c494c88014a0800821003f84801412352c015c0882bfb00001c80340446c402be09d77004a602594c002a0f6550003607881400240819769001ab4805a08060cd019538801054ca68002c05add000220808159000504805a888018001a01f1a4007208074ab0082c080520800a810bc4e4809002ed1c000e08003d71a34a0803c387668002a086d76f000154808e08711bb0001c880060211140024207c8400060979c8001233465c000201ab30001601d76c001a09bf103000010804c08010f10030a8806c054de0008401cf6801be0800c0705e0c4803a1267f8000e,
  0x426e00040080136d029520807a0801a87002bdc807e043f300066bf85f402bc08130ff0002ac801e03c330038c080206503c1b8804e233ccc005a1679a80006080094f9b2ba4801cbc196c0024081258d0010d480021a91680004080184d076530805608d35650000148102b6dd40004008c9400002071c540184106344001e8966e80014038750001ca72b78002c080002f5462c0805e01e27c005c2b361c001edb2770017a019d6c000460698400240803f0d001d64805c0803be3000f14807c06f03c0042ac555800bc08082cf0002e083ea080ac4f000d34800c08016190041e4800a083de43000360806c080004f08003f10336a900621f711c000a07a3d0005abf44a400840801e250618b48012080017f080019112e9d100060809acf00081c803008032f3000624801208001330b4f00805c08463801d4037d20008e,
  0x5c50000e206822c0008089193700007c800a0831805000858808608005b332f1c480060800f95001a00803c0844993000098801e080281304c98480be083471b000510800c080038f005c58802c01a960002208001610361d480202c897c0066122570008228c41c00148758c400880801915067ddc82ac0800af313bb3482220800a9f0042d8800608003fd0040d4801808043070007d480860800eef00ba108006386d4c004c6f73bc002608010e73ec8008060165ec0004612093c00660250f8030614dcfc01140800b7b08acb4803208007730cf5308030080012502f9f0802a08003970123f480a25a4838001c13b5a0004a0b556400c61000067213b008268a3a4f0009c0802ba5009438802c02f920002e0642b4009c08e8b4001208004cd0383e8805608003a10067e4805a51b938000408000bf133c808020080008b1e4c408018283eb00018,
  0xdf5c400282ed0940074105cd4000c08006df1b5fa4801e081b13d001b988012019a8c003a0803d0d001fb0800c080d103000ac88030019e480024080370700291080060801ab90e3f948036080553900a218804408005fb00355081b408764800aa080074f02926486be1f2f1800180916c5d000048800c992af000c6080187d0462b4800208013573c4a60803a34b7ec000c099a5c003e08007bb0026d88034080774b0030f08038179300000aba714c00660287a000120a1784000e07bbe000404409a0001422e5380070206778000e086e9400246b9a2c0078080013905c8dc8048156c2c002a0800581221f2080300680c0004e08000e585429c8012080446f005900801e080fb3f00313c804008000e902bbe480560704c80028080087106e9e88050331e08005e5e78a400b02d3974003408c42b900003c8392,
  0x2dcf3800167a3f04000e0231d0003408001b10562988002374ecc00c4080107b024d4480026c2938001c0800355396b40806e3ffeb40022080226700156080840951e85000018804208000a702835c8392080524b0010708054080003b08000b54175790004be524000c009b040001a08021a100215c803a090af8000c08004fd003480803008000e5080038f06f7e1005c01ca48001e04badc005e07b690001aa1d2a4003c080018d04525480b257bee0005c0808fd50006b880460801c81000bf4801808009c7159e7c8036080a7d70001808164034a98008a132a9c0204160eec006002508401f20822067000e0880a81535d8007c03621000e6c5beec0330080046308005e7004f4d002208008a5004bc080300800551d4262080660839f9b00006c80600803b9f06390c811a279060001208000b3561a44807a1e5128001c34ac1000ea44b8cc0014,
  0x130118012608088a5000b14818611b91004020c6df0f000004808a08030e500bd68802408901c700011080220800c2f01b57c800c08013ed20c01c80180812175001dac802a5648700002136f24009c0801c1914fad48052083c6eb00069080fe0a4cd4003608000fb1cabb8800c058f70002808000491b3b40808424b9e8001a08135230038fc804c07e8f400125206c800d430eba001c0621ae001325a2874043e2f70c000b0080ca7f0019a0803009aa0000540a4ff8004c080089b00264080c8080038b047110801008000e3080023b040951004450e4d800600c10b80016080a76f00bf7c804a080017f011908800a035334004e0801b3b03cbe880920abd0c00240800d850020ec802e080046907adf0800247d21400460a9e00003e0f7b2c0010210ffc016839e784002608006fd048ad880160800a9900b2d4804a08004ff3c92d88468,
  0x8005a705057c80100802c3502daa480240250a40026081477900088080ba03283c000611500000180823e6700025080780ba2e000540800bcf00611880461ed4dc002008067df0002cc80041aed94003c024f6c00982a3104000c087eb4005208000610800851032101006e0800eb7001bf4803a07bd5000320806943009a7c80ee09e9d0004e081b407001d34803e0488c8003c08013192379e081ce08000df080051b0224cd00c6081378d0001b8802a35edd400ac0217ec00b0080059901c28c808211b9f8003c080edd70000f080bc05d69803a6082204500051c81320629b80056088050f000034802e78f0000002079f9c00060806317001750804808089cf0013608028080003d0566d080021282f4002e1d823000720816a0b00042c800605a24000140ac708002408004fd163ed08040080a0ab006750811a021f0c001e0801e71013560802c,
  0xe0970009e19bf5c0070080100f045f24803205dd90003a03129c01aa2f10a803782c1b280026155e64008a08002654b8a5880f00c4508006408077a70024f081d6080098f0f481480160335b8005c080082911dd408012080102b2bdb94800a057be8006611211c006e02bb20003c083ad8d00045880100dd118000608002590156548008111cec00123a2d480004080002b0800151089281004a0800e2f0728d4807008068710012848008080013d3ae05c811201aa4806de080464302c9ac803008054530321848192637428000e0684dc003c08005db015ecc805a0809085006f10809a0800b11003c8480fe5534e000100802f0b0ae30080200800577025940800c1033280010116118003807f47800a608d042900003c8014374dbc002a080ed590008f080100803541052770800e19a084008a08021e50d610080160a2e940050,
  0x800a1f00e24480240f9684003801cd6c0114080b393000514803608000fb080010d04582100048dc378002a09d8b4002608020e71190d88070080003b08000f14547290116077a140064081c0ab000d7487200800fef292c2c80300800a6104aa24800e0802d430083f8802e080115f001be4805a080637f00b92880125d58ec001408128bf0003f48066023c8000ac5fdfd80038080288103b0f88004082b5d7000150804808003290b8f20808a08005cb0286bc8050d7515c0012066788003c0ed53000540800c950021f8800608004a900ab04803a213f780020080337902faf8807c08000ad080029510e21100440801bd10008a8801c08030c700a5f08110357a7000961000025da0a8c8046083b8cd0000a883fe1b389c018a081497b0005588108279288006609d01400143dedb4003c0806b390007c4801860fa840066026b1000183432a0002e080e01700120c80020800cb9025ac08058,
  0x8009f501839482a6080010db1dab082c2087a7d700002480b008006470c09f480820b1a0800c810c6d8000c08005c901534080280865f6b0001b08056121b7c00a0715e24002a0800071080010f04e391002016dd50000c0801549002ae880100800133114a68802c080399500482080400800bc30046208084068bc800320801aa700319c805408298c30004e48096bd7a200040075a20001a0800bcf02446c80462b1ca000540809733000318805c0ffa00008a0baf1c005e0800683050f70805a0800853004f2c80960801357089430819a080043f5469148300cc42dc03720810aa5000328809408004193491d0803c080d8e900115880480800a9700ae48802615d024001804403c00069f6c80006c080ed5b0005d8801008128a50005e880306491b8000c0b5f50001e080157f014f1c80d20810c87001c50800e081387f0004fc802e08005d509fa9880860922dcd000044800a08001f701bee88036,
  0x80d03d0002a88250080003508000fb21727900b0687c3800fa187674024e0897c800782b57480010080059551490880500801297015e488096080373f000724801c09ab51900000c808a080139321c3c0802a0238ec00300b1a440032b588f800363e66e4009a08005c90101288020080072700b42880ca021a1400243defcc00240440640026044e1800960809a2500433c812408019b1000e6487800ab72c0062088d02500002080060a8a2400220882f000080805d0b000640801e080493d00143c80b4058304000c0d265c0046023ef800020d6d14002e395aa800020930140010023c7c005c080006b0ff7e4801e080310300280080160800e0900fa74800808010f31c8eb480a808000490800097263ead00288390f40032193240002405a0b8002208013df04c17c80c8083c7a50001348036080061f01d0c8803a08003df3dcfd48014,
  0xd831c00640409bc001805676c006c0800fa156f4b4803002afcc0002194b780016a3c8cc004408011fb00691480040a8ca2900000c803c82bd8c000e0438b800180800d0f0265188094080003b1177e080540dc78800240800029167970807208000c7080076d011de5001a0800f070066f882c40eedb0007008005b353f25080cc080037300d99880a80694c80006bc5be400020800025080048b07f149003a080aa8d00050480a2b75e8000080800fd100b1108034ca4568000c080025974c790801a0cbe9c00040810a0f0002f4801209d530002c198cb800040804f25000db080421e5b4400240809ff500083480a408025cf01110480d208025f90180288198c33568001c100b300008063a0000ac0803bff001158801808008710095b880142e8070007c0801da7000a98808407f17000120897df9000024803608003974afac080920802507006f948192,
  0x801bd10014d0802a0801ecb1173e48032029e28001e080027708003e501e975005808076db0064a480060802aeb0089408006583e3c002a7290600048080183b000d5080060800199008bec803c0873fc00020a78a1f000008800c0f6f1000060551540018085b1dd000074803c0aa98400c40801f8500551480a208031c70471f08002163e1c00cc08005db02a3c4819c1ef8ac01d62198f001600800b8d3f3570828a02816c00deaa52e000280264f000140a2274f000008805a0800dab001dfc8064a7642400563a07000078081ce59001310801c05977800480800ec348b4a880b4083d6870001e08014080065b5f1e78805408020ab00577080101c4fd0002c08070790004e8802808003a10c7d288030080031305b21880a8080001d080010d4007b9006c080003b89c64080b4131f88000e57109c03fc08022210076648300080452b041cbc80340800923019f2c802ac175980086,
  0x56e3180046080065502cb2c8078080038f6160bc804e08002f9a19dc08018080042700b3d080560802d650334b4801e080d3eb004c188040027f1800ec01b4900012080224f00269c804808015c10012d4804e035d8006960800281009e1480b203d050000c080e6950004088012169494002a06e6a00030359a00005c2d2068000608002590159dc805a210cc800de08002e701352c806c080017f03677c806608004450043b880100805c8900ba488060080082300271880b0961ec8002808003fb0052f8800c0a4b800006083eeb5000534800e08088d3001d0880a60805ebb01dd24801a08008bf018668809413e6f00012080051701395c80303cd3bc0066080058f243ba08008080224b10aad0802803f60000d4080d531002828803a080048100552c832c49c33400400a661400501e9634003ab8a5680024080050b355d7082ee0801b25000f6c8266080254b013fe8804c,
  0x101c5804141170300144080016700aa88803e080096b2a1ce48054080b44900655c801e0813f69000388805abfd3d400402966f4034e0807a23000f48802406c9f00068053b0000240803ab70032488018621e380018080ae050004e8804e990bec000a0800c2f002058805c12b450001e080a05700166480120800133866d7080040a40e8000808005f300eff8800c080f21b000b20800604496c002a4800002a18a18c00a084a24300005480b6082f1a30003808004094248000203cba4002a0800c95007360808a0803cf701c62480482f3bb400a223b868005e26ad8c022a08011c5024e1882623d84a400c808ade1b00002c819003f9fc01c8080010f080015d02721d00422950200026080341b004da480342568b400440801aad0907fc80060812e690002c880480f1888001e08002c50e6794803c080244d001c84807c08001a500926480120472c80050,
  0x6209c0282080103f0204c881f811c158039c081e2f5000670803a080024ba6665c80360f39f0001e12d8e40006021138003c080006508000e5023af10012089fac005c0800815049f34804e1028080024080179f18cbb080580dcf20000608024170e244c806803416c001c081fac900021c804a1c005800b20b1d440026089fc3d000028803a13c404003c09cb7cf00000c805c03aebc009a0805c3300a2f0800e080037706d694813691daa801e26c5aac05b6321648002a08000b5080029302c1e500240800b03018c548020075a24000620c81000280805da3002f408006080cb3b00951c800808004a90780f4801c0804bdd0032dc80b4080059f0033cc80200c1c4370000048042080042d1aad40804c08513a700004880140801105011380805a080038f63ae9480b4735b5c0058040b6c0062c74cf0000a1820f4000e08000470e6740804c08001a35c77688018,
  0x2960d8003444bf8004e268927c00ee080149906bfa080800800223026de082500800e59013bc0808c039368001007ad4800420800c0b03f8dc804208000b507ad00800eb8cf9c000a0837ed900009080381a1b20006c0369b8007e080cef500223480240ceb1c000a0802b69000c30802631a6d4000c0800455018934800a3b4c7800300880389000108806e086095b000134803cda0834004615ea1800140516b000464d0c3400680801afb0a100c81fc08000c1891e1c8054b46e94022a279100013808047890025d082ee1b3c94008408000d31e74e4801c080127d00477c803656a8e80018080c2e30016988020663a7800180801b2f002818803a0837ce10002f4808c08fca6100001c800abbc488001259964c000c59a78c004e0803ec90004b0804e2e5fe4000c0801a6900201c80326807680040080032903a488809e,
  0x8005db002d78803c01dc400030d898a0000e0824f89001184802e95eab800180896d1f0000d8807808143630021d8801208101f5001d4c80aa39e5900004170ec800c20802e370017bc808e553728004a2a4a14004c0808c8f0046148002080312100a6e8801c104dc0001e080005926954480900801c73000ffc806e1196c8009c08021b302bb10801c24874806420a995c009823c93c002a085617d0000b080c40848f59000258803008077f90002b8805408024f70c8880804e080078bd29b64804a0e2c30001c080a6df0001f88060a8a2480006cc1dc4000e080fa6d001190800684dd24002e4182780030162b58001808037f1000d688048080093527edd8800e38d49400600802c23046fac801806889c002830464400540801795004ddc802a08007c30390f080a408593db000098800a048b4c00600800737335e44800e08001f36c43d88018,
  0x6ff98000608f8b910000348198081823900146c80be04f110020a080016101662c80cc08002090104ac8086080881f000218802406157000cc0573e800247d38f0001e10b5b40064082aaa90002dc80846ebb6c03b40801b23025b9c80a208000b5015f188014415a5000ee0801e4f000edc8014083da4100046c803c499f5400422ef010004c080052f0a1478801404cbd000120907b6d00001c80180800f47001dd480482450e4001c07b32400443103e4001608094970101a0805627d994002e080038ba0f81880082937880006c9d4e4004005efd400d2149868007e057ccc002c080bc990034cc806a0800281076350801408002330109d8807803d5f8002a0aca44022804c78c03be080121d00f708802c05bd20000606b22400cc0b035c0054080060d0e2bdc8060080024101d17c800601b6e80028,
  0x3f5e140044019c2401f60803bb700516080300800f31027900807a08187070000bc819e081a1f1000df0800408343570000a8803008012fd2b969880ae080009702af24820606b50001b608bf2c3000014801208071e10013f080400aecf0000c0800d69038208805601f6940082080011b0403f8800813f208001e5134cc00c0b1862c01ec080034700791c80280c450c005a026280009c08052ff030be8802408000f10747008068173e1000225b371c001201c188004a0fd61c005e08005bf14242881f408210190000d080ac080062f026598800e9e87ec007c0800cc717d30c8020080ad3f0006a4806c05993c026838268c008a080047f0e89f8814c0803bad001c3080040800b1b389e68803e01eab4001604faa0002a0a0aac00061dad80004e08048b9009534801e518a4800480800815012408805008011d701c408803076a2e80078,
  0x43be800d6114e1c00ea86be78002a51d1dc013a080144d0035b080a60800679015c0c809806b7dc00100800f4706317480862b94c800060836a0f00023c80520330180026080094d02d6d480d6080024b0329a08044080043f1b8708809012e39800641c73d0002608010030029d4806a0800125130230803e0335cc003605efa801320516440234705ba4031c0801145005d84800c0801e6d000aa4802a08219050003a8803c08003df029dc08032098dc4000a09aa89b0000188030027e580048061bd80030080015d040758808a0801369002ea4800208002a15e63608030080a9a3001b80801e086736900008c80c6057118002a0bef3c03460808c9900217880a40935db5000010801c080e9d70022388014118cd000540801e0b00cfe880400803aa900112880180819b91000918810a0806971019534801608014cb1e84a880440b323000fc3b4ef80022,
  0x8015c500fe3080060d09540006dbc7d8004e0aaabc000c0801b47005d1c804c08003a1003da4800208028c1009d788016080177b0038948044767404001e07f858007008007cd09e118807415d3d000460803a1f00326480a4022f64001808044230010fc8016080002908000df0695a1002c0839511000098804008300f5000198804207fb24006037224c011c0808867004c24824409525f900000c81dc29d664000a33fd3800660843fc0056080004757d6c0803c08004bd010378800a79ab14000c080006d0fef4c80cc080011b08001e703be8d006e01d48801e4094c200084080013301fe7880620cbd340054802d240046081942f0001208042c4b96c002c080152b00112c803c1020bc00a0085149300020480b03cb18c02080800617003e4c803808037c9037114804e08063b300b750800a2b1c1c008401ee64006e08003d100948880e24b7bfc006e,
  0x3e60ac001205f220002408004bd010db880180575e800660f48e4002074fad400480800da304d8f480040860cbf00006c802a2c5dd001fe406dac006608094c3001398800639297c001412076c0018097050f00001c802a215b9000280816723000420819a088512100009481e408100730000e4814a947a9000023e51d4005a06dc18011208228e3000144823a01cec000320818697000ca480785d5834004e080448300431080d2080010d0e7f4c80ba09daed500000880524a93f4006c08078d9001224802a0806c350005288050080e3fb0002a880dc080124700519080de080003512269480f208263470001d0806012cf5000a86242e0002e080013300d554801403d1240004081834300113480180837de90000848078080368b002cac803e08008db001f5884ae1179e4003c08001bb195dbc80f6080bbdb008328801808000b32a05e880020ba8d4008a,
  0x186ec8000c08000c1071e30803a146a6c000c08015bb1ec4a480720801993001080803206aa1400100824be7000294808601a21000283ffd20001e08006850204b48014080221b00e804809008066d1001c7c802a06263800520800e6b0019ec8002080116900f52081180800139024b70806c060138001a08346670003048004038a9c007a08003a103a5f883b4080044508004bd009b8100ded3867c047e08005db004158800e0817beb0004cc8018095a5c0024384e2c0022024a5000420cbae4000603c7e00006040a4c003e01cfa8001c19dca000500800b6510cc00817e1d26a4001e161ce8004e0801421000fb480a2080052f02e3c8801408006a3003040802a080a9130001648082080127301156880180800257042708811a08000e5012f84806808613070000f481da0802abb03f08082d60800581017bb4804608000ad08000e51130e9018208472f100017c80303daffc0070,
  0x92aa45000044808211ad800014080059524ab28805243f29c00080ccb9c002eb6fef8002c08004e1003350800608013eb003b84803c080016f08001cf017745007c03e8440006080398303c28880420800da30cab84805a02571000140800c9d07e0688162080298f009104812a08001eb4a35b082d608cc9310000848060082c5ff00026481d008028670396ec82e60802f4b032e3880300801aa7010fc8802c0800737080079d002961002880da5000300800655b21f1080540daad8000e078724003608014e724a780803008556690000a0801c08006d300de18802002e658009601d614000a08076550045d8800c0803235002b508092dbcbfc0066912260003a08001eb00d35c811a1bfaf8016808002ef0554888002b2afb40024079c1c00a6080f2b30007508024315df801d6278b0c009408001c108001df008a25040a08039fb03cb2080940848e530001688030080f265000108800e0807c310003dc80ba,
  0xfe8cc0022080032b86a4b08074419e88003c0800c078b6f30806034be300048084096f0001c08012083ddff0001f4808a700b5800900800f0700d19881c0080090723eb78809601b42c00a408000c705908c83c021286400b2080673f000390800c08838f70000a8801a8ee374002a28aa10004e6a1044003c080043f05eccc80f416df04000819cc04001208000e508005bf02044100580bdf9000240299e8005605693c000ac79278003c08006110168f0803c08245b9000078808a6c603c0018080045535478c803220813000347a2e7800080801147002608804e0bb7ec00160800b116d9050808498428800ec0803f410007d082ac04eed8033c080010715ec00824a133a34000610000e924b8e08030080b8070003008066bcddd400321eb15000900800fef0012d0802807c6200024100004f0ab0488006080080f0348b48044,
  0x64cac40068080050b00308c8034080189d0482c4800c0676bc003e080468d000c388088080a0790047b8808008015370029d884781a3a18018e08266f3000064804e01b200000a080321500bba4800e025e50001e0810e0700160c8084100001f6417148094080062b00f114800c0801d89039024800808001cf051d6c801c5b6b0c002608024670119f8806603d7fc0078080286101502c8066086d4510001f0806c08002cf199628801c0946e000de080531d0010a48062025a60004c08018711475288024080019100bf40801808000ef0443108086080978700d60c805408530510000c4800a040bd8005a1f394407640987ac00100354e400320800cb90569c8801c08002871f9650801a080655300025c8012050768001008dad5500001880600802077003eb880f65b21740018085fa35000264803c25908c0006082f1c100007880440800b230988d08010080063d80c2b0804a08023a706887c8024,
  0x8017e90314a480061ce290007c080c03b001d58800807eec800d20b6abc00180827e9b00005c8090080a8d7002ca48010041ff4002416b084004a080b755001c78801208c301f00001c802a2000007b5f46080128adae4003408004197cbccc802c9353d4001821b9a4000602c6c000600800c89011e00802e025314004e0800ddb057d0880e62ecb94002408051df0056bc811e082ad5700061880b608ffa401204c813c021004d324019e026650000a0801c2701cc5c80620806a6901916880280800eed2c58a8814008004e11295f880c60bbcf4700000480042e7f7c001208004cd023550805008001f30099708016080187702c034802a080040705619080d22edbd400560254e001421a484c00300805d1301b8dc80542940e400540804613010e9c805c62d9640028356664003c08004a3022c2c80180b63f4000808211c7000bfc8034,
  0x22d28002a0802f41000c2480c608000e501fff8801a08011fb00b1f4804c0812779000c3c803008016b5007d7c801e0800a21031cb0803808000f10bad008070080017b19e420806e08025070011e480044faf7c00c68ad350000c080264b00166883e402de1004c2062cf400360801525001f208020b7cda0002e08001d300e5ec802c0800c410046f4802408021490008fc806608047390006f8805a08038e10005a4802e01df5800921988b40060081787900107c801208191710001c080460800209015f6c800e0816cbb000ff88010080018d0141488032080153d00e1ec80160800ce5389f28804808004690047e8805a0802c4102f52c8012080017f00960080b408000471115e880ea10ad5405c4029694005c0845af90003bc80240fd504005e08034bb05c8808044035728000c6699200006080035b7f30848060080492b01e66480280a86b4005a020010004e07b14400140ff8cc0078,
  0x263c0c000a08003e52161c880124bd71c00060949cc3000018808a0800b9b008cc4801e080035b05e638803cb92950002a0801ddb01e84c807e08017e9004b00814a08005110056f4818614e1a000aa083861d0003d480460801e8f00348080980950900028b3e80000740870a51000038803c080011508004a901d5a1001ed74a3c011208001b70a4640803808008e900395080041563d800bc044ed000401ee3700008080038f010dc0801008005950f9360801408000e5060728804002e788008008d158003420ecb00078080d2f100036080e40a88b8019a08001151a7ee483ae0800a1f00d2f8808408001f30f2740c1e0785a800012266044001c09df44005403270c00440805d1700460c803c03fed400287c7ba400020802a5500ab58806009ad08000c180ad0001c0800b8d02acd880a8026898002c0801ad500c3b0808e040f44004e,
  0xad8de8002455f6b0002667571c0012bf5f4000660828e0d0004dc82e60341580294080088300b10082d608032ed094c14802c029314004c080232700495c80320800a8b026c0080760800aab06f1ec80207dbedc00340804b1f0106ec800c0565d4005635ec88003c08143950018b0802808000c51f5360800235b03c00580807c370006cc803e080826f00f290805a9c4c04001e46814000de02cf44001002306400260803bff0651e880880217f8002c17d6b0005e080867500cdd480380802e5b01718c82ca108ad000120290cc03a6587d0000260ba30c3000004804e5a5528005208d5a85000024802a0941a000560429dc003c080e3c5001004801e080869900154080400800c6d00e1c0804a1ab45c009c080970f002374808a081196b0004a080880805e9f01b270801808616d3000120800880e2b0004608000491051bc8014,
  0x345900018080096b05ff4080680802351001970808e080292108007c807208007c3024690803221d30c001634dfa001b2080016f01351483125e6d98002208082810001d4802c057af4007008001510be9ec81340800b9303e564818608240bf00038881c8444f280024c4ddd000040800ae50094c8801a0811cff0025e48040742a6400b006430c001808095b1006484805e080191b005838805a08004a9003a74802a92bf80000807d810001001e330004e080158f00237c807a08b2777000040800a0802b33000a748086178de000d6080133717c19c81e00992c40116086fd5500002881600802a2f000f18809c0802b13007ef081ce081a1d10003848176080026b080029500992900ae08003b31db214800602c360002e08000df4a5f7480200bee2c00487faac4000a08022210067e0803c081708f0000d8808c0800fbb45df1080d6080004f3bfcdc800602c7d8000e080ba530017ec8082,
  0x8042f1000c8080400800277051f00806e080534b0102dc8010033c0c0018080016f00dc2c80540e22e403861485200316081f25f0016bc81d00800b57001ebc80720dd290002a03ecec000432b97400260724a8001c080003b1916d0803208de0a90000148012080013d010808800403ae0000840ee2a80026b40214002e0803daf01aeb0804208001bb0433d480443a2a4c005a08005cf0290f080a808052ff00e9c08016084ce4001468ddf4001014b854002408069a300e52c80d80801da7009aec805c8b2d1c0052080fb1b000108803203e084018c17258c0070024bdc051e08002d70a1ce081560c2d5f7000004801c0c84540002068098000a0800833142674803c0802e01002de4804208001cf9e0d18805008001e700b2e8800a559f7400440eeb1c00c012e404000a0298380012070fa4000e0813c1b0008f88034,
  0xd0a580084935df0005a053dcc000e0909a0000608000b508002c50667c50048102efc0078080e6ab003d248060b7dfb4000c080540d005ec480182ab794000608000611f8b00801c303b880068080384101b30880b208019b50025bc815e0800ae70afe3881240800a31001cb080020802b270020b48096158fe0001008009a301c5c0804a767f5c00101631040068030d3c002e08001e73a656080140822e850005c88040080011508001df0294d9006c08008292a7c2080a80800d216f789080bc08076b500056883ae04d774001c2decac0074086738500013c81f216a6c801aa0802dc5071e3c802208004fd108120800c084610b0000a8804a08246970000f48042080158f1055308028486120001a09188e5000014803ab791380020080417b042b0880040266d000420fff3c003608007e100984080420807e73001af480483c6294000603bbe000600be0e000b0,
  0x52394001240820cff000078821e080a22f00aa2c81360fc69001980800b1b06d92082640802ce100547880d462d1900100c485100018033d80001a03d6e40016384ae000446f38f8000c022b80001008001c1080035b03a62100240804a450006a8801e0546e40056084556300019080040812d9d0001c8803208005d5008e4c801207322000300800655002e40805a0800e2f01034c81ae08001a30649b082600800af100bc5080d2058c9400a6b15e80028e08002390189cc810e087a08001a08007eb01aaac80060800d8500e3f8800a080051b006e64801808329ed0002c480ec080003d08001eb1a048d0054091c6b300002c80060803a1500c2d8802808018d70016f8802c08010fd004a308012c30574007e128ff000160800ae5001be480eab697900134101e58030a221604003208001390d8130800408000c103d578804a6efb4c00360802875002678802a26cb3c005e,
  0x205cc0030961d8c00060340a000467b02ac002a08014bd000b4080a4200c18005a080013901e9dc84380809ac700055c815413044c00180804db301413c801a0803f3d002668802808008e119dfb880084d8cb8002452e46000040801eef002b38800c08000c108001076f66010042381954000805231c0028081c1710013a48048080224f079e3c8032199588001e1305ec003428d36400d208009e302f8e081a40cd818011a852fe4004473572400941b87e4013a0804e17029240845a0291fc01403ab2bc00040806ac100069c8006080017515922880147420100018080013724e3e0802a0b58ac002e0802309035d9080020230bc000608137e70003a0809008feed3000040805808000a7056a908018286260001e080f86500153c800e08033250020688006080092b0da36c8118090d2c0008091f4c0024bbb0f4005a,
  0x165adc001c08033cb0017648012318378001e08005f300281480660506a0005c057c98002e080090700684c80aa0800f31025f5880360800a610ce6fc80184ceb8c00460800af30042f080a408010bb00dfd880960c30b55000004801cacdf64000c0804e5300711c80026264580018139c48006a4f878c0014021efc0004080a3c7006ec4800c081b7bb000654800808007375785e480ac0462e4007208030bf0062d0809208008c3023294801808263f30002ec80461714500030080267b004170803808a9ffd00008080460800edb0187d4814a080006103966081860801c09002f3481d651b94800cc099fa1d000010800a86e98c001e3123c0002a10000432fe08c801a0202d800363b0a34000408036cd021ef4805008015050018d4801e080061103da388046080300d00699c8036080006708002a510989100965965d4007a0800b7b1a8eb0813c0486480156080708d009a5c8110,
  0xf759c00260807edf0031d881bc08048cd030b9082e80801795001340810001c14000600430800078080509f028d708030080008305c5b080600802267009ed080620887fc700001c804c30819c00380446a400065cc948003a01e7ec004a08004d5027230802a02a6ec00189e066c00222d4db800a207071c01020813e01000180845608002c51498ec80920803571003d10802408028df02d388805a080146b2ff81c8090080031d288e548018caa444003a080db850002d08014087f7090000c881440800aa9002fc0807c01a868004ab1876400100806df70005c4800e0800d81003748806c7c33a00066091f26d00002c800a0800065028ec08008ca5ad0000a09ec6400360c1ad0009e33d444008863ef94002a1ebc70006808000fb01034080f64b161c00541a1f1405e06d83cc00240800a6f156b4c800e17f5180042,
  0x802a550425b48394080013d044bd4819a202bf8006489340000900577e0003c0814da3000228813e08b148d00003c82640804639006aec800208025ab0006208046080136900bf4c806c0801d69012cfc80840876da500011480440800d012ce574800620d160000c0801c4501db78803601f304000a5a6738004e2b8a7400140829c29000ddc807808046d50004ac802408db37300001c801008003a958d7b4810e080127118b670801408128d50000e8818c0298100036080283100890c809a0553b00212b253140426022600000a18b85c00120286c80068052228000a21686400a2043fe00008080157f008ff080460b3ea4008a080081502a5d0803c08001f30126d88020c68dc8003406873000120800c5f025cd4802408001b708001eb0be89d002008013d50799b48028082164900092480cc082155900015c8170080060d05c27c806008061f10023cc806a081ef250000d8817a,
  0x8005f343858080ba0809995000e5c80280ca23c000608022630011d0806226c8c4003c0801edd0596bc805e0956a610000188080080229f000ed8815408004c100da70808608024b5001f1c819e078e18005e0eced4002a080004f074da8801a082d4af0001f480d6318408004e14ae640012080003d1d7e28800c08013073bee008038080249b011c508040081719d000810816411318801c80811e150001d88262035ff40018083ddf9000084800e049298003a080834d0003fc803c020634005008051070022c4803c1305c4000c08068110058b480762f7ba001ca0260cc02ac06259400460811975000498801e039504001a0484880036081fff700064c800c0853dc0004080059f121eb48042080024b0800295006df9002608678b50000ec801208005e704229880180809743003a28802e100005327e214806c039f24007e1094e8001203e37c006c08059b100daac805c,
  0x15d098003e08072b3004844803a093c02100001880860804f7501799c80163d203000061ea6a4002a0290d0000c08019c700b6288042072a7400180800ed5553e848062083679d00008081840800e2705de5880680800d6908042880f408005990b9ac0836808004632d61d080ac080078b007998802aab65ac002627c8c8001c080013706aa40800c080cc91003e88803202d344003c0bddfc005aa79ac800600800313031e388028080224b054d98805c1b17500030399af002a0080ee67000550800c088e68001c03c5a00012080019195a44480849126fc003033fb04001e080023b148e78807407db70001008000354ae2f08516082d4bb0005f48012080153d10464080120800ef93b7fe48060080106900230480624e7a0800160643a4000608dae00080379ee0000c08000674664c8804004cae8004e08013bb02f064801e0602100038,
  0x80135d0a4c90804623be3c005a943b30004e01d3dc004203d71001321b91bc03540801073453f0c81aa100001d606870816235667c00200800eef00425c8096080062f00250080305ae2a0001602940c00866bb298002a0b72b4006608f0c7f0000588016080040708004e100393d000e5000002a37cfec0ba04d14400420a566800be0800f7f024c0c8008072eb4002ace2d18003a119de401d0031384005a08051350002e0804c0805a7f016c9880980801aa7008f48805202c8740128080191b000e8c803402790c0008082893f0005bc804608006ad01b7e081b808006d9081110820a0801307013ed4823409dafc0046093e517000018804401d12000640806557000828804e08000b5126b648012a21c08001a212f4400b408020e30bfdbc82400801b55031de4800a08059db0007f8804a087a540028080343707eaec8030080c2530079448006,
  0x1b5dc003e82a4d0001c01b888005a080405d00d6d481f4080080f012e2c80a20a466801fe080f6370001ac80581b816c001a0801f390060088048092e6db000028800408007371a4ae080180817bd9001410806602727c009611cbc8006608182a5001bfc81d608a940001e08011c3009fdc80120800e1d0308e0801c89b878003e080569b014d34801c61f1c401b0080094312a944808003710c004ca1a024000867f0c400ca08003f135e3f880804e66b802e208c87470000148138036194001623b4e800900804b77009558800c08012d11eec40801e2450f4000e0804e8b0052b880b80b4d08004208ee1b700002480420800ae713fdd080e008200e7000fd0819e080015d10de9c80fc021d540012080210d00ccb88004c03990008008001df03bfb080280800047080026b05f28100303106e0002a1d4bc4005c08007790396a4800a0800101080011b356a010008,
  0x5c19c00fc081acdd0004ec826a08027e30264c08020080a53b00028080700800d3d003360803c185e0800420680f40074081fcc100009480120827abd000d58802811a6d800320800d5502c66c8012080090596dfc08004059f280026080042d1c793c801c08012470051cc8032412f30000c084464b00005880b40800f31016ff0801201bc4c00545c4944014a63131000280828d2d000060803808006b915b030800a08002573dc7648120062de4016a0bb6e80460516918015e38a284003c08009eb004e5c8004176a3c000608000ef08001fd09e701008a080605f0013a48032bcb8b8004209d18c900001c80300800b570717c480a61ed0f8000c080099b1854c0802c103568004009a7ae50000188056080025f02ca8c80646a041c003c024a8c00ec08003b3d364cc81c20800ffb09c0e08018035650003a080082900341480a808008bf74da74823036ffc40070,
  0x80015b080038f02a4e1018808c71001c208013af003544801c0800eed56d4d4800c8ece9c001a08039bf000bf880c0080201d0501b88030084b5dd000308806a0800f31018e1c80ea0c81c0001a08000e3013e6480900823afd000a7c808e42d65000b6ae27bc000a01e7b0003c0800e7d06d6f880121dd954004a08017e9011560806042bda000280804633010b3083140801f0d03b3d88004019f2002220e3e14028a8d5eb800068335f40018080640900023c807211d748001c0926d0000e085ca2f00016c809609e3bf5000008821a08027d1010134808c0c8854000c08009ef29bd9c800a08040bd02aff0800e080079d00b60c80100800ae504623c801e082ffa7000888800608003c707202480180800da3049e84808001cb8c0030590b3c00120800517005198800c0800a63ac5b208012080a6c9004a14800a0874c8008408015170058208176080ae8f0003648244081807d000c0c8270,
  0xad8128005a26757c001a080008908000d3086351003a696aec001a0c5c0803940512a00072080332b0004d480502cb4e40042080023b050a38803c08000ad0276e0801e02186c00100804339018114801818cc3c00120802fd1039b108008080143b20d820803c0811f8d0000c8800c04d69000460802351010e0c806c08004ff2300dc80320800209d20cf8801c0803a6301137080e608008a500415c80480806571000eec81da080186700274082404f27c000fc10674803943186600006089664001808135fd0001ec80060810d3f004c9880720800a8114acfc802009392c001c080fae700572480360800bcb22149080120800407d47b64803c08005b300792c8018080f99d0001d480120b3820002a08078ad0019a481d6080035901a8a080060770ec0054080026b00942480a80aa06c003008e95400663feb10001c30cd98000e0243dc00d65f7e700048,
  0x3ac3e8003c080009708fc0080e8d0bbd0002635e45400120800bc302894080480802e03002e90800a1c893c000e08002a549fd008058b5c9b0002a04866c00b4063cfc00260b2388002e9f563400e6080029500ff2084560802c9f004864836606779800ba0438a40004080a9b10020dc800c0801c3d00990c800c98cdcc009c08009eb8e84d48014087fd3300007480643d041c00560e4328001c08007d301c770802608d972f00001480040ca59c001e080345704f7a08008080926b0078b08042080af130002a48040081cba90017f4803cb32f44002a08000c508003e501908100300205e0004e0806d5d00ff3c80329813e000640800481342768806c02ec8000b01a28200022080d57700435c80381a416400761516800012c3486c0036080085196bd90801e17c40c00300800e5702c91c8048080008b03f4ec83da03b0b0001c,
  0x800d69014664803210a740007008000531082a0800604d1840048080065300d374804e022a88000c078c9000aa1e3b4400100bc34c002c59ece4000c062164002808000bf2337e48128080079d004394808e07e210016808016070710a0810e05f274000c08001cf063f5481be080164518c590831601d484006808150fd0001b480820802ccb000c90803201ac2400421dbc580004080bac10013808024201f480008080ac800240801a2d003e6080460820759000084805a08015cd000de080740e6bb8003c080004308003cb0e0741004e0800d8b0042d480361e34b8001003421800fe02b3fc00a608043f10003f08048080004f080065b0567c1003c908b9803420ec79c01b67d30b803b60c4ac490000048010061fec001e0801bd9047070806649929c004a080377503bdb080180800d6900278080240c59f80024dc2350003c,
  0x100003d75684c802022cfcc00401ff1dc00444dadf400100801f9d000c2485180802e33006574802808050770008dc809808003d700a90480368d7558005a80b454002e08052730008b880ba0802b6f00074480800800eef002e1c802a0800c41013c40801e080026b0157fc801e1d9e58001c0e8ef000180809da9000a2080128550fc0008107c24016e089c8350000d0814a0800e1702c75c80f6080028733ed70803a08748ff00006c80480263040002080510b00d7d8800608038d700389c8010080102b06e64c80420800ce3710868809006be98001213acc4036e0802239001b5882e208034f101049c800aac73a0004a2b16fc0034080804b00054c804a0922fdb000010800a2e71b4003c080067f00fb34810e08220810000a88006045e0400ae5b9f80000208004cd041dd4801c0803e65054b7c804a08000c501f930800a080083f00c144802a98e0c80006080416b0058d4800c,
  0x804b0b003db880660801fbb0347e4802e0800b5d00c5a0803e08004d56b7614808e08004190446e8802a0e1e9400ae048e5805100461e8001a1dc4dc00160800f590b1fd8804408018f5002f30804814630000480918831000010800627fc04008408021e900091c808e081636100024082521507440048080dabd000ec480262441c0001e0245e400060b03f80046a8a52400da0b229ed000008802e2d8fc4000e08efb9f00004080124af1dc009a0806ae700079880301353d8003208013c307733c800c725b8400e208007131e1c98814c0614b0006688ba2401782a966c00a408028970a19bc81260756a001d80801c2d00393081740da4d80060080017b08001a301459900480207d8005c08014a12ea3c08078090e87b00001080a20b521c001e0800449080045d0076f1001c080299b0177d8802a01ea2c001237c4a0001a0801d7b0027bc8028,
  0x80051b00fb1c80240800751005acc803e05cd28000a24129c000c17cc34015e151f0001fc0ae1c80012080528100096c801a658a30009a080069d00366c809808357d300008c829212e53800180800b89927df880063e78ac000c08005f303258c8002080015b03fd10806003d2b0004608019a900135c82280800aab03f5ac80e40678fc000e217cf0001008002f900eeb0801a9868640030027d7c00a2080040f0991b88012080014b080015104012d000a080026502226080920e7b3c0004b75e5c001208025ab00d110802008002691d7fb0800a8ed8440032080556f01d098816e080097703c66481da163a68024c03ee9000220801a0500ff84807e2e1c10005a0800fd306291c81f408078d300fa3c8022140d900026080ca25000214804210fd000016058aac002a08004a9014880803202003c00768a1a10000c0923b80008,
  0x809df1000698807c18f2d0003e0801127038c84807202119001c00be7700224caa828007c02b77000080812ca3002780802403cba80046a1193c0042080430f001188801832344800486703680012050e2c001426ea3c000608009a908f6f080d0082bdc30003f08020080b3930003d0804615aecc00ce080a03f00bf6880220800a7b042e4c8006383178003208006f10beec483de8d86c804c20825da70000a4813208075a1002ed0801c0800059223d88800608012fd001bcc8036031500003037d1600002080151100c23c80280809ce3000d448008080014b31c93c80161211100032080074500c94c803008cb063000014801c080514900090c80060800a75008b088050501818007c0808015000750802a0800d7900380480360802a2f03b49080265c7674004c0803143002ab4802a0802fcf000708803c080024b5181008012019aac000c698afc000c,
  0x80058f031d58800e044d4c000608fa7000300800bcb003b3080061b36c4002409f58b9000014804e028600006605e8bc00180800595080076d00280d004208ea80005208193ff0021cc8020122584001c08e606b000024802a8eb090000808002dd018500802e0aa907100000c80321708c0002e0a84ec00722a390000f00847741000060801a08004cd2fb1b4807c29c004005645492800d6080016f0800269051c55006e06604003605000002b198e4c34808023c5005c50805201f80c003008081df0011c4800c0800a1f004794802c3e98cc003406b2740048027f54001eac2438002601a144001e080450500a3c0800403dff800261ec034005808000bf86a6b480de02d1800008a65ef0002a0815f2b000a2480480511f400360800949005720808408026f500084881180800af30803b8837e080008308000ef025aad00e03e9b040042,
  0x80055d00868880f2080008308002a50266e500fc08c8e40018080013933c1cc805e593d900048181fe0001e080028d08003b9016fd50036080e5450013c8800208000e3080026512189500360797c800040800281017280802a08059f3007ddc800c1db8e40038155924005a0800083080058f039471036c0800fa7035e188402080eeab000154801c080341900077480320802fd1002fc8806604a72c000a0c87a8001e153b64003e080269b001de0802e08001f70a514480425b1a000012080598900b5bc80666d18b0001408059bd001eb8802e4763dc003008004630049bc80960804e05006f008090033de0001e0806ee30099cc80384a56ac007c0807aa1000324801208003a95e9cc8800e91a5cc00360202d000540800dd56f6d588030cc85a80012031fdc004c0800065080009713cd9500124228c8003008060bb00a66880cc0b3a3001200855f002d608002a508002bd015fb5036c624fb400ba,
  0x80031d025c2480401fdbd4005a0800f6700630080505bf1200030080020b080043f008801005808002832ebf308008af82c0002a08002950ad9bc803c042af4005a08003c70076c0814e31503c00c603f588005c0818fc10000e080b8080e1cb0001b081400802921006dd0805e08006c5008de48122211eb00238080009768cb80805408049e7033b88815e080011502a9bc80064b7670000c08bcde300005880d8080136d000cc8800a08011a5003d14801a080914500100080b8022e900090080993b00dbf080203d025000f0085932d000110805808107650001208060c241e000068c7dbc006c08009f500240c805008c15fd00004c801e0803c17005b6082141286e800387eb2880016c08f4c004807e24c002609e780001c0808c6f0007f8806608000fb345c3c80420730f800f008116a10004c882040800aa9032a3080260800287592cf480840801357000b8480a808003c706cf14803a,
  0x1ba5c000808016db14e0cc86ba71553800040bdfc000420678e40024082b96900099c80543e0004001e080077903b85080240800527321a68804a0801337004a8c801008001cf081114800e0262a800062a018400583a1bbc003608051e301fbf0800c081c3df0012788080080041b102b68800a06ec7c007a0808663000ad0804c0800b5d9dd1188036700a3400721dbf08001e13ef5400c00800a9904266c8002044578001208024f5001964801c08f3640032030788003c08003350136308060080261503c610818a3e6964019a0800139046bf880460800fd107725c8158080049301b37482ee6bd0b000ca020f0400900801aff00dac480c8507f7c002a03f638003c08001f300d160801c3ba288001870e708003008006fb1340e8808008002f50ea9f880104e2aa8008a08000a308003050c057d003c08001c100bd6c802a228df80092,
  0x7715fc005e056688003c080002b148740803e08002570800347018f4d001838674400600800a632484d482102f5aec009a4a4f00002a53e89c00627c5728000a080163902b884802a08004ff0682808008080f881000d90800a0985be500000c802a079638006c0801843000b7080440801a93018308801808000c108000df012719005e08000e381e25c802c357d4c0016022c38001804a4d8000c080443b00069080aab4c04401f2080349d054b488552100002908000970fc47d015c080189b0b9a7c808e0800233008340801e080007f037d34802002c4f4000c02b414000a0800283080067900bc59001808039a103aa58800e08064f90020a4804c080100303eb44803608014332bea38801a846a94001e3148d800361887340118039a8c00240804577019a04800654dba8003c0802ce1004e30802465f838002008001f3109ee8800a08001b7080025702613d00420800595024e108018081378d000660802a,
  0x8043f9000d94800a0ddee0001e0817d7300020480b03200e4001c08024bb00147c800808002a506a1e480160800065117270803e0801a3f01099480404696d4003e06a748007806eac800340806343019380805076f76002fa08003cbb1584c80941156a40066080015b01f0f88006080486d00b3c48066042de0004216fd7c0114080e43b00033c820c022ce4013203d85800120809007000c4c804e080013d04bf28800419827000a81e8e2000421fec9c003e08002bd0051e0803056138000160e1384004e08006ad005748803875d178009c08036e90131f0801e05605400480800b470021ec804c561804006e080bd67000d30802208009a9009654800808000530800119a6915500a8080023b009724800408012cd0f0204800c01f0ec01b80814495000e5c8486080009d08001910202f1001c2b55e800aa0801241088b1c80700e4834004e08000c1024a68804a,
  0x817d4900129484865acf58008e1af4240020048d6c000a08015250107288018080060d195a68800e080c857000164802e434160001e288a8c000c0802e93009bdc800e080015b105610800a080582b000bac80140815a4002e08000bf99acc8813e47280c04560f231000060809d2700159c80080800d0f2fcfbc800a080040004e070f440014080232700b644801808000b5bebfec801208001f73491d8801e3448ac006404005c0102413520000e080063d008294801208010930026e0808a81f1dc00123499b8003606082c010e08164a1000b20815408e355100004881ac080018d08001d3047ae1001c0802ea50006a8859008157970002d8800a31c23c0006080016f11c3e8802442d260001408670c90000b88012080245f0051c48016072798004a080481900361c80060aaee80010080002b08002cf08c89900120800ce302c184800201b800005e0804b07000c248068,
  0x7d7fa8005a08001a3037e9c803e1c5a28000c72eec000285900d000e0992950022003f330009c0803b1b001488807408008cb004c7080241f0018007008025bd0423a880027a861c003c080010f08001b701b40d01664c8ea002a00802c39003ae08050080162502d3808028080184900ebb080140800a210e98a88004080f0f700150080741c6f18004c080021d028c80815201a6ec00360807a150191b08012949a44003c080d09f000334800a0819c0002a069444002a0801b2f000f1881e806804800a208004b1a37914818c080078b004ed48172080035f005e3880484aaf180026080594d000dac8048081306d00011c8028080020b87eff4801a32dba8007008000ef5cb278804e081cc4900162c806e08039dd00a24080280800c9d01e03080569a6e4401320801a87006860808a080c349001c1c805e080003d06f5d08014d12ad80052cf6a2c001e080269f00aa588062,
  0x82393900012c80083c73ac0070028adc000e080314b001ad88024080015d124f3080040800dff0b6628803c0800da3411ab08078715e0000d808086a5000c30807820c2e001340800d2108e17882980320b800665956ec000608006ad05f7308062080143b0420d4800c08019970024a48046dc23780044201d00018c683c080004084ae000380803b45047cf08030703f90001e080ef2f001244803a08001af00ee2080b63c9044010e0258f8004e080085d00215c81d40805dad00061c802a08000ad080033d027741005269dd64002a09106800720374940006226878001e0808c1d00510c808008005db02b1cc836619b05000280800419019200806c08010b1291eb8804e08f3ac00420556c80042082e9ab000654804801d19c001e751938002a0800509007374802403f96c004e0800971023880803e0803d37000e7480b208032ad00c360800c,
  0x4f43e001bc02fe880196080ce150007448044089ddd100001c82be8b26f800fc65548001240800067052f988026080c0b5007bdc801608012cd03bdc0804e1317b400a85f742c004e080146f1f282880d8080358f049ff8801a3176bc008e091248001208021c701af0480780800ef9007bfc80b6082b3cd000088800a0800c31037f44800608080e10002e8803e049b7401f2081421f0001a8800c08099c700faa080e40f7fe803cc0800bb78438c081bc03c9c8003a310bfc00566f675800220801675001044803c0800db7717324802003e8fc009a0800e9b0010c88006081002d0002c4803808273d300053c80d0056b74005c2c8bd4003401be940030080020b0080ac80208784d400160801ec5000f30805a0803f5f003b348054027dd4009c04f3d400a80806fd3000624808a080041b088f68800e4a959c021a080046302ac4881a6079d8c004c,
  0x73ecd4000a080118d3e61a8805cc49af0002208011a500a8e4828a12f6c8028003a158015e16393c000408072e3001b84800c180d44001808009f707f82480080804d81000374808801cefc0018080aa4d00087c80061d9cd000020819eeb001c3480480800aab03b0448016378f90001a080012500d78c801e0800061494800801232f35400ca088eadb000078803e23defc001c415014000c08004451d2344803c02073c001a096310010808002bd006740815a0819dab000774810e08000e9187890828e08006f7003c84836c08057a1000c84808c1e241c0048080321d02f06c801c12132c006608003a91358d0803008ad38f00003080ba4a5854001a08037f70033b880180802ac5035a28802e115a94001e7df280000c051738003217cf2c00243a1f3c0006080080505ec108078b2f3c0005a0b2f7c004c0800347005dfc80aa,
  0x80f01d00173480540255b407580802ec1000ed4803a08000a7021c3080780808800006080c9050002348060081dd3d000084801806da940126855cd80048085168b0000a8804a08030bf074f448024080c011005584802e07a850002016ecb0005207566c000e364fd0002209c6b4002004e24400042bd88c002a0579900008083ac9d00008080480800c0b003f7080180813dc500034080220407c4001a083cf8006408008f574e980809e7a8fcc001208002c5c306e080180a675b7000010803008008e91c53108358b0af600390082c531000b4082c65e9fac0048089c66d00001c802a0801ee3001030803a08021b3031d7c801a11d7b800040248a000443c3e080040080156b003768804e098aa9500000c8002084bb990000b8801c080051701f1408024044898003e63400c003008016bd0015dc802408003fb005b9c80a80802c39004fac8024,
  0x800af10094bc801e0803775003300802405c3e8005008102df000c68800a0800b8d0501e4802408012d1071b74801e05b6800036080076ddbc7ec8012080134f260df08006085f2c00ba0274b00012080a693000ef480420c52980042080b17f00018c80ba080015b26949080f201feec0030080261500418c809015f6a4000408008f9051bc480320825097000100813c0801f0d020ad8801873a50800aa43ac440006305d380022216624002408005b30076448080086e7e300009482a0034fac01fe3d235002520802c69000afc801e5e39300016080031300ad34805a0813a2d0000f0809e36b68c00900834be500065c806014c1940006080187f001d68805e23c52c008408006410aa244800c1fc374003208126490044d8802a025054000a080a4ff0007e0800649a82c005408022ed05430c80260807fcd00b660805808000a3080013302b6b1001808002512b47c08042,
  0x516c38012405a6f000c808cf9a100004083b2884d24004808034bb002f1c800e0805c7d011e3080107d64f000300800445080079d0058b1005408022750804488002088c4c001054098400260800f3103c0b8803c08023510be5e0807c0810133000648803009d698001813c458002c6124400028080753d01569081b008002d75eb0f082fa08013c300117c80320801ab9000f9880249c7eb000700800a3d2dfc30800e0800f5b00131c8004c26f4c005c080191b019eec8016080f59900013880023233e4003c0815dff0026bc80300672d4001e1263b00066042d340064080bc3b000b4c803268556803960c410c00d2024f2800460e439c0012b8f308000e0812ec50017ec801c0800b1100798c801417419400e21f3698003e140dac04320800a99bbc5e8803c917920004e08001c1009b84804e0813ee5000b18800425e1200072,
  0x4965c04f2080006b080010d0b043100380813865000100804e109bbc001c08038d7000b7c80120298f8005c02deb00030080279b009e9080be080040937250480064120c800060810d810051cc808c080b50100024480e804e3fc0006080119b002088805401ecc0001408045bb04f38880f007493802aa080094d00f5c4801a19de300012099b2c007e08007c300d5d0804008003770045f080324142d403a6d7dae000d208027ef00c87c80445ddacc003a08001fd0078c0803e08006d302f0bc80a00a2e7c001401ec44001e174ee000b21ff8b4002a3fa638003c0fc030002a030774003e93ef60004c08bc6800020802b3f005d1c8070133ca400180801a2f00411c800e20a7e800c038136800600801c13017cc8828c08003b3083a00801a08002a108004b100b08500040821803000bc4800c0807169016f1480441e8cfc00c6,
  0x80c7bb00057c80020832bc3000118803408021f507f4d0803e0e893c0010312a2c001808001330c2e2c809655f9c8009208029d5001234807008010390aec3c802a0800a7f61f380807e082255f000474800808ea37700002c812c107f2c02ee01ce40012c08510bf0000f88040080545302af7880e408000290841208012080036d051d44802a080037310aa1880360809e230028d48012020a18005a0875a0f0000cc800808001397234f480220802c2f030d5080c847bf00002e64242c002a08017f50260108008485bc000d6080017b03153c805644db08007c1f42b0001402769800b80801de100265880240887665000030801804b12000020804a5700d214808e0811227004bc081f408012c1001ad8811808038dd0088f880381ff5c800b40800301007bd0802e02c244005406011400421000049088b4880603eee780068080cfb3000728805e0827ccb00078c803860590c001c,
  0xae6fe402d046b44400140801f7503c7fc8046080501d002010802c081741d000158802201fe84006c08028d9004d1c8002080050300a498800c96d780001e0aee440096080629501afa880060804e6700f2e480c603cb80001669675c000c9f62f40062085ef8025024409800f0080021d03c198800808006490078288048080061f006bd8803c080011901d320800c080095904edd881960800dfd0b610c82a2083b79d00035880c6094bd45000034812a0801843059bc8805c0800059040cc08034080709101e648803611981400061c46a0004208002dd275b14801408009ad07222c802808b93e100003c808602cd38004e085370b00029c803008011c300100480c6251ef0007026aed00002080010703a27c80c41cb144000208008cba5f82080f4078d3800f00464b800e607b7f400a816363400a030b82c01fe0802527000e40802008016130029808022,
  0x80177700a9c8803808013930aaff8826808006550671888168080023906d3f88084080846500042080140803901000fe8804c2ea7600006020fc4000808026dd034064807608041e70007088048080086900376880020b43f4002438246c001208019cf1caac8801608001df74052c801247f328002008001f7044818800408000ad06a800805a080746b01680c811c074e0c018003b10401cc04362c0032080f107000ba88010473fb800540803fbf0116d082005d79f002340818341000218801608054c5015b94800c080062354b31c801e08102230004f880020800f31020a7c800608039af0012e880360af264001008113330012fc806c080010738d2ac804208006470045f0803808003f500aa00800408001df1aa528801a07df3c010233b0c00040080159b01404080de08004a3010e8480ae08005ad002e388032033134007e08038e1002a88803a0801727017a548042080094f02181080c80a18c003ee,
  0xb05940005808008cb32d81080120ce4b400020800481011348800a0810dc5001fbc8008080384b00fbcc80a808075f50058e4803c08535fd0001dc802808079390002dc80061cd76000680804f7b000a708040080834d000450801e0800a99001df4802428fe6c000608003f1005f408024080038f018d08805424975000060800dff01ce6c82003dac2c0064080122900a64481a05fba1400b408008db07ef64808208026810009308018080004f05d9608396080045d012f0c82be0892080084080b7f5003810801e0382bc0014057c8c0018061c3c00104100f4000e0801741092f60801808002ab09c7d0801213d56c00c0080043f02a08c80060649c0002e01dd240012080312d000fc08012119d240002080026b00f3f880be08002bd0ddf4c839e09046000e202319c00141a218c0082080010701a55080741169a8002aac072c00420800a9993a25080dc,
  0x28f7a8039a080060d4c50e480266227a800be080102539795c80140803f0d01831c800408019c71b8f048014085d0f10001e480880e90340020080008b0b4d54803c08028bb09977c80ba62646800540800e09014cf0803406d1e8007402d640004606bf9400c2712f9000ae0d2bfc004c080019908001df00e37d00a4080b25b00061480341519a400200800a93ae0494800a596bc80168080094301bf7880aa080065b005bfc802808011d701dd9c86c8080d5c1000e3c80040801867003a2c8008080040f005474802a221338000a08021590068dc803208074b700f1f0804c020fb8006008018d1005f588014080022d0bd7d08004080013908001df0ef299001e08011a1002b7480a2080026b2cc658808c0874683000050801cb7ce58001eb61a2c002a080b0e100a84880441a8ca000040802807000888801236efac008a081aba9000ea0801801cd100056583b5c001834ce8c002a,
  0x890f800a8b160c8005e08011ab0014f4803e030380001208027530a1cec80e83ac38c00123a31280026bf642c008208b9c51000078801e08027af000a14800e478940004e08001b126b34c8064080023324abb4802606d1f00076081f1bf000eac80a2355b600012230f0400181e9ffc000208016db00cf28801ccb7e7000060801acf01f164809667c24804080882bbf000078808a030a74004a08513610000e0800a03822c002a08076df00b2f880120817ee100044480020800035058630807e7b28ac001608006f105cce8805c08019db0009d0804208001855810ec82e60b5f2001e0694260002a0800cb3001704807e08001fd330bd080145cf78800300498c8004201f4bc00240804b850037b48004080c9530071f4805008a863100009480fa080275f04b8a0808a080577d01119c800229fb880006080042d017fd4803c0806ff50002bc801e,
  0x80023908006cd00b001001008009850f72608044bf8f480064464d90000611352c001e08007790a90f88012080043f06d5fc801e0469c8000c080033d0ead5080427f68cc00620800dcd221d5880a0080332f001b18807207646400080800757231554801e08001fd08008f50084f9001e0862cc00d0080103d016cd480500800d03074efc80041618ec0048082f31500041481d6081eabb000c98847408923002fe0803d430004ec800215c910002808012793f5be080420800607009bf48048153204002a0812083000468800864f528000c106d900046c68a0c00600818f730011ac800208001eb03e6c0801608f0b0f0000248030080dcc0018080089b002e4480b4080b3a5000144801e08002dd080052700d9e100261345f40006080229f00fdd8800c08022bd0036b08036182bcc00820800e35174f0080080800cc7010070803408039290005888026456c4c04d4112ad402040806449001b7c8042,
  0x8000df43b0608032080229d000e54802e16a46000180807a27001650805a01cd94012008003df00c6848014080ac7f0001f4800a08006171827c0808a08001a3140994800eac2e9000283312c00110049360000608005c906f824838e24e5c8006649db8c0260080010d08005e700da5d004e0829fff0005b080100fae30003cdbb1d800ce6180dc02100cd484000603e9b000fa78471c00240800527131fdc805c08080ad00046c801c08082cf00c60c80260802203015a48800a0525b400240a89fc001e080006708000710afda1003c080141b006438800608002f917ebfc80660800e1d032010808c082337100116880a8a5e678000416536000301ceb400008080040900df7080160218c401e2080047f1c9cc080306905200094ae742800a4080033501f61082c2080a943000bf483aa08021590f2d68803c08003d7089a20800a0801cf300180c806803547c00de,
  0x8030e5010400803c08058c1004948801c080332500b910816402ceb8030a08018d7000ccc81b60805b01001428800e02069c003a0827d6d0009a8805a080e80100282c80080a02b67000014805a21e300000c6f24c8003401e48000088506900096080164f002d348006529168006a0b327400f802296400960806cf5019df8808a353a7c005e0813f07001a88803c240300004a9cd3ac002a0800241054178813e0800071080019114240d00dc08003d16c327c801808211070003e48008066814000a0800269036150807a08024fb00185c851c080016163c1e481de080275507dcb8803e08026ad086e0c801608000134ad000801280c064000c034c14007e0670c8003c0817e310014d0806e083eca500007c801008001f3759d5c808a08003291a81408038080042d0240d0802808000ad03a38080020802be700f44c80280e57f40008029444002401a6cc0018081250500016c8022,
  0x65b94005a14a37000d0080c8810034b0802474b428003c059fd00012080a02100036c807e08006df0637b0805676463c0030080202d00163c801e08121b100447880602a18980006d640540042484928001e09b7f85000014806c080021d0bdaac80660800853ce5ec8808a0810c690001dc800a69f630000e13516c0048082418d00023c805a08000bf016870810202bc04004c08007e1756b04801e0800ffb3b1b58801808032cf003528803c086214f000030800c08090af003498802c080009d01e40080f408022850023b8845c08001cd00a9e082c6d5f7cc00521dc310000c0801d390bb098802a08001df00984c8078072dec003c3f5ab4007402e9640018083894003008007c9106c94802413fe9400165c0a30001e0800083080024b021ad500440c77ec00240801d41000fd480460ab168005608017411eaec48046080009502d1e080300800c070513c08020,
  0x80637701dfe08016080043f05ea64802c08001b70612f4802a080986b0047688022080363102832c80628ef340001e080332f0004ac8052080004705d120806c080022d382f0880f208221e90000a480a608013d518a3088032280000599bfecc0720ae590027c08001e700a7f88586082c77d00006c80541c4de40014088868b000044801e0c430000a60800e9500930c80140800d0f04d1c4802e08015c50069f0805a08005930067d480080216d4004c0803a1f000d1480242213ac0012060a98002a080021d042dec800e0800527080064d006a29009a080085300711c801e08390bf000108804a1bbfbc003a19758000020800757028724807e043880000a068a0c001e2047b0008480c5c800020ade4c003c086c9c005803681c01220801b3700c008800c08008db3952a0808e0804a0f01982484a4080661d000c24815c08016e1003f8480121cd8e0014c2ea3380084374cc0004e,
  0x80074f00c8508034ca14d800061c278c001a5ffdc8004c78663000121301c400aa0386d80052080010d08006b900dd7d005008008cb15fa0480586cce3401a6485e18037c080121d00108080600803437001bc0801e0729b4005c3a5dcc000c083034d00004c8094080335f068d6c80cc080df730018b4804208000bf080017f05c67100a4191678004e0923d4001c7e6e04000808470ab00016c80ac0803cc7000fb48078080127145aac4803208213c50000c88012075c2c00a0593ba40038080510703854c80040801b47004794807804da9c008c08005571d17ac800a08000a71100a0868a858624017a0801fe709d96880360801e95009ec48026080a70f0076608070019b00003c08174290026288012556e0c000c08013bb338f94800608055ed00b040802641d04c003c0800397283ea480040805f4700e01c806218ecf0002a079afc000609aab0f0000108018,
  0xa6a0c00040801565082e548026135da80070080048b004488805c1cae7000640802b9900220880060802cdb000564801e08003df0e4840804e08002bd1b7a04800613cff8000e77f47c00400fc6e40006080a7b1006990807e2630c40024080718300f7bc80360800bcb73b240801e0800455003e0480060731b80008080d6af000ea88010026928004e08014451fccec800814e2f4007038baf400a212c948005a080025f02cdfc80e608078d300392880900475a8051a080410b00057c80ea1431f0003808006531bf820803a0801d9f01c6d480260801c27000e6080280800191050910800817a640000a08a62e90000548020080017b06276480340520d40038082342b0000c4805241edd000680801fb501dae0804e25f20400300800dc9003fd4800a7cc3b0001e706fd40078080ba41004efc80e001bf4c0240080a033000e9c801c0833a330000e4803e,
  0x8007db7bdc5c8036080c7730002708036746ff4006808000a3080028103373d001271ad9000460802fed003084800c709d3400063336c000200800c5f282080805401cdc8005e0800655004cd480060801f850a3ef0806e083018b0001dc80c65d8be80010847cc80018080010d08002a50b4979034408001c908006a3008c9102bc2918e8020c044140002e02a35400060801ae3002988801e08049450069fc806e08009776f814080760293f4000808f3c7f00001480460205f800140800b7b00a2d08016080489b0004bc80082048740066021718007608f81a700003c80540614dc009005ce8c00140805e8b00041c8016037500003e021bcc000c080eccf00043c802e96cf30002c079eb8001e0827a870000948144080e83700487480b40807e3500059c80a6080023b406740801a054de4067e08e1d2700001080a2081da050000ec801013106400c02675c40038,
  0x63dc50002449b37800081331c8001c08000651840208080206e60009625927c002e0801a05051378804402af50000c0800b475feec8c0240803d0d029770803c0f408800301c46d801606f6cd803b408000f108001af03e4310386080ef270009748012080035f00844080be982fa400320f6ca0001e0802717071e84803408050fb00102c801217a1f8007208b9a4006208066f5000730803c71f5e800180ecae800180800f29001118802a02740c0022080003d966600803808131c500019080840eb798006608002dd00fd6c8004080188f03cd74801801c28400300266c4003008000fb00ff84803e0801ba7004808800c08229550003d0806402029801a60804ecd000374800a459eb8009e05aca4079208004b1037bb8802a229654002a04250000060800551092e6480160350b8008403e640000640a6dc003c,
  0x80035b00fcf08050080208905459080a00806553018a5080d208009d90e589c81320800edb00235882100800a6300ff188084c1efc0000608004a3004fec80a203d290003e0838aeb00043c8042080008b08001cf04f6f1002a55c1a4000c0800e17052054807817888c02b602977800e008003fd00455880120801e3d0021d4801e0874a7f0001b880941c5f6000980807d8f000b9080d608052db006b648008080287500a39c8024353d040006080edd7001460801c0feef800080800167080016f0d3ce9001e04220c000a08091f90002588026080092fa5b03c800c01fcfc0070081333900017480260800751126ad8808a09b2ac000602baf8009c6955a000de6162f400b2080006106720081683d437000a8080016f080024b014e21040807bb1001c202f45400fe63be90000a0800859002034802c080210d0009f4800c080064d1789dc801271baa8007e0801c550168f4804002c2bc001e,
  0x27630002408000bf0c4248800c081e089000510801a08004eb03746c801e08074b1001580806a5e649400c226c9c800c43bd660010a03df5401e008009a3013b8c81da68270800045908b0006608001a3015fcc808c080133726500c80820820b1f0000788072098784000608089b30025f88032080092b00db7480160800107115ed8800808065c5000c0880340801639002070807a337c34007667d9d00030080025f4cb3f0803008013430014d08048080006b2d5a00804411817800be08032b70374dc82ae0a2fa001fe01fc94002e0fdae8002a4d80bc0050082910100046480062b404800486db3e8005429d7f0002808001af00fcc083381382f000d8027860000408059750014e88018078e58000c2dd230001408007d300f08880240563600094079a5800240389d0001206d74c0008028a8c0076,
  0xba8320002e03411c005a080010f0431108060277590001808000ef08002ef00f4210036190824000e0830b87000158802e080e7f10004d4801a04caf8005e0801a6b0018e48068b9b4e4013c0801ad70027e480d4084d509000104809406efc4032608002830b8568800414d1e0000c094cc8002a080b0b10003b480560800f5900c868805a082eefb0004dc802e0227e8002c52d420001008001bb080042d02dd810030100005363e3a0803e02a5d4016c27a65c030e080055d0108b08070080a28b000bd080120bfbbc00540a63f4b00000c801408011590015dc801c0549e4000208005db0adae08072a50e14002e3680a000260867bc7000134802e08002650af7b880e00242f800fa11cf04005c0804e2b0049f4800a081b2ed0000d8805a21012c00244773cc002017615c00a2080074b2bceb880280802e070488b882c606a8bc00360806023000a908010,
  0x5e28e800140800d0103eaa0807808066b90008308006908fa4005a3a06300040081210003e39d91c0006259b5800160800d8d0064d480120800d13216a3880020922cc3000034802a03968000120804db302f8cc804c08108d900020480020804297003d40800c080132d006cc88030083431f000398804e081127f001b5c8048080005303b704800a30dc9800bc080ae8b007f90800409c0ea90000188050080067f00740880241164a0002ebd6804008a08002651ca910800223d13c000a08810af00004880140804a570024108012081b97f001c04802460e774003c38383c0042595fb8005473be2000100324c000740d4af800a802c248002a5ba82401f80d48c400cc080184d000e8c807e08002f5080035b02545100ee05befc01320800fb5127ad0806808011150058a08102081649300026c82642a35fc0046080029300b14880240261000050,
  0x5eaf000600848cb9000050801c09a55e3000018804a15a31c006c0801dd7000d0c800a0810bb30008e880488b663800440800683004ba0800413213800269c8c3c005a0289580046080046901e1d48042080059f21fbe88042080092b001a64806c0800c9d068604809e081136b00127080460ec694050007678c00ea0824a250001d081080800281991400812c080375d00f8c8801623fd0c0014079e8c001e0393280022041e5c005602181800460800af1007224803226dfb80012080f937000bfc8022080108501d910802a080024b01959c80180630e400060825c00036080541300768c803632c7a800663b3e74000802acac01025c87a8000a080005908000830ca1ad004407876400821e92e801140800373a4f3408006c3317400bc0800833155eac807810f49c0084080419301610c80b2081627d000ea0844408002dd5c18b88228,
  0x96f28b00000c80387fc9ac004e081fd2d000088805408004a926e870800ab897c40060047f640122080a943002a98818a08021950033b481ce4876680074088175b0000a0803c3d560800a8a9e6c8029a080004f08000f113bbed002e080dd53001ba880bc8533d000220386640026062480004003120000600daac000020815f91001fe4811e080003b0800329041d01001e08064f70054548038080027701873c802234d6d0000601c53c00724b11a0006e0800b9304ab548090048d54004833616c0028089df0f0000cc819e1b7b180006080238f0028ec80420800b6500b0b8814a080011b36dcec805401c4dc00860800923059e108046080035b1442ac810846fa1c012808038b70006ac80c40806cc70051b480e608ddabf00001080042b8ac8005008010871e75b8804c08136e5000390803cdad828026c08038350011e0807837ccd0001e08008bf03556c81c2,
  0x800af10047e8800608007eb1e533480121eda5800960803b8906bd84801a080013305238880dcc9ea60000608048b90013ec800e020cf80060ac938800f408000bf0a06b0806c080444b02b1588030080008937705880682cb6e800beb0454c013a080044901ef68821c084146d0003e080ea0b353c003c0efb0c000a084142b00054080a858b8d0002c05703800a60801f851476848026c9d900002e02cba4001a0806f9b00b3b0802808007510938a080080810e4d001b70846208071210003ac800a080012502ed8880120801a0500165c80065588e8005408016970253208054080298f003cd88012511b0c00200bf85400be08061c700607880122cf6dc000e083e5bb0001e882700862f5f00009880520800dd557a83c804e080052f14ca488078080295d019ff8804a032eb400168c0fe8019808010c100715880065c9d6c000e0813b0001008003fb2453d08006,
  0x8000e5080010f03f5350008080016f08007cd00a3c500602e95bc001e080033508d46080b208004433754d480380353b400342dede400cc080112d0fb10c80380b7e44007008032b3023184803009081c0002080ba7d00105880121a7a34002808000a308000dfb6e5cd005a080006b030570800808002513618a080540f4c4800522639c400e48b887c020608036b902b0c0800a080103d01cb9c8008068444000a08e9f33000018801a0223dc0018080199901f5ac8066056798001245c6d401b408001af080035f01e26500260803dab001e8081a2080032b04eda480c2082097b0000b8831e4e8f3c00a2196868002810315800180840c370000a88006080156b02c3f48042080063d0624a880440800e57002e6080340a903800124829c4004a04648001500964d4f000020816c2f00280104285800006a02be9c006eaccc3000f4080041b52abc8803e0836c4700023c8082,
  0x872daf000188800a76e654003c082d133000054801a08000b5015bf88028080d159000bb8801ea251fc003c08004cd09bfdc800e08009a3001738802e0839c6d00012c802a4214e8001a08016b508db8c800a08019b1043ec08048080001dce60d080183621000012080a6f10045b4807a080a2af0004b8808204f854024808061b500221c804c0800059080018d159c0d015809116c0084080b8c7002bac8030081f9b5000224801008000f1163c5c800608005cb00ecb88014080317f00f0508424080009708001373ddad9004a08221e300009480c60802f57006208806a080010f060c5480362cd2e80002080263503b9e4801c0801a110429cc80440805bb1002f6c800c5420d400122207180082080676f00bacc80c82531a4005804634400922437c0019e0f96ac006ac25c50010e08018a7004cd4806284bab0001c080024b01fab8801e08281c300012c81ec3948fc00380800c0b00291483de1182280016,
  0x809a0f0016bc81ce0803c89000450802a21e8bc008608000e50f7c30801816f04000420cd48c001857715400243deb24000608033fd008dc880240800e9b004f10804808049d3001f60804e080060700330480822bdf400066080074b4b336c818609247bd000018837895e72800260800985d10a048010080388f000e34801a08008f90c5a08802a080006708000890499dd003c080ea890006bc802a0dd2880006080157d168cbc80900815ad90000c48082080078b02e5a8802c04c7500084089c3fd000028821c0a93d0003635082401a219eb4000240481f80014359d10002a4a531c000ad780980030aa263800423f8634007e08014750c4ab88020b06c78005a41158c015a080013d08be608042db074400ba0825009000078813421f40000fc084fb8b0000c880cc0800233150d90800408007f7008988801e0832b250003b483ec080bef900093480de,
  0x8001c1036764801008724c00800800bb9002ad4801c081c5e9000ce480020819f85000680803c01a4b80034080316d00102080500a2700020e08054350016bc82240386d4002408096e5005ee48042080039718c8b08004080e5250002b880ae080100f00917480b014effc00120487e8003c216530000a08000e36208ec800608008ad007bf08072333e64005c08019c70021dc823e08006f1660f7882580803af30584288020080001d08004070fd229007602ca0c000c080281b00210c803208002ef036920803cb24f08004608000d35477348224035e3c004c7819bc009e601b4000060801af30d9a548042066430001e0806ef30004848046080f11500268880a8023f5801ec1275c000300801127008d60800808015c104277080120801db7002adc8006024a60001e08198e900020c802211ee600002082d5c00540800acf03b944800408069b302130c838a022f6800f6,
  0x325c1c001c4d0e14002ad196100008080026502e760800a4b591c005c04c0cc003c0800083148444800c02e4a400a60800137016ed88108080112d03fee88006098f36500000c8050ab4b64007e65abc0001c08693d70000a8809c0a73d00036080020b0202d4818612b5c802be0988ec003c080008b0800137405edd001e08016e101a1d880680aa828005a08033b9000964808e072d08000e0804c79001904806a0800233523fc882840a56700028080043f0801c08038282e9000580801ae30019e0800208003f502600c801808004b11b73ac8004080e5c00b4335214012648f4b00024511fc8002c9fd810002a0199340030204dac002a08031db0042888018082666b000658800c8e51c0001e47faf4000a0806cf5000870809e7cd824000c08070790007e481080800617016114839408065e3002814800208227d50010608042,
  0x80410b003168801e0246cc002c080050b08006a300313500460e818800660802527002b8c80120801807023f88841c080132d3d85e080280801cc917abd080f0028dd0002408009250027d880260801c4b00511c805a01e3b800ae488a5c013e82d4d000a06e8c50015e0800b8902be1c809a63ca2000ec0398c80018080050908005f30047f9001c08086b70002a0801263011400300201540038080329f0041ec80100804d2700030c80800aa7ec00280879add00008480240800fa3006ffc812205b7500088080033b14b4a082700805921001440814a092a6c001410000355acf1480d60800f4300ea188068019fb800a89271d80012080310902897c800a08003a9010080808c08009ad0d740880780802af1040a6880540806b75002590801008003a10044108036302124005c0802173012014809a08005c9004158811a0820aa90008ac816accd4f000100c53d00038d015c00042,
  0xd44234000c08007db9b51ac80a85e5a74001206eef8001808009c7003858807aa2aa2c00d2cb31a000fa0803edb00075c802408055a90030fc802c08000c10b6174806a32df48001461f670005e8f63dc0036080026500a8a8800e116b1c012c50c974010e03d408011e0863485000084802408010c902f37c8096081db610003a88024080006b815a6081985d52b000fc157458010e6a917c00680801b2500128c8006085b48f0001408016080159b00a92c8062080002f05fb90834c08009f5004278801808029870a3e4880141855a0002a080152900562c806c080028101547c80060800c25001c1880221bd41c00380806bff00414480603f73840106025398007435b0c000f0080e5a30035e0818a089aec70000fc81561067a00050724a000004092a48000e080cb71006a24806c114554000c0ab7e4005a08a01210000888088,
  0x138c28001631f4ac001207a568003e1d0ccc001608016090e39a08002080e143001954808a0800dbd008258819028f1e8025a08076c3003754801208114f50046d0800a050184000801de34001208002a513f978804c08062d7018cf0801844ec80000c084559b000078808608280930000a4859e080100f0d51e080446c52780094220e300042081ec91000084805427173400020801cf90170c0806408008150d6e48800808039cd052358802e021fcc00140cf844002401d434005eb15ca0001a1b6584004e080022d009c50821407c6c8000862b4080010368b38002608000ad552a3480480800f7f2b57c4805e0802fdb002d6080180800871009930807a08092d5001444803a02cd18004202c27401b208000b3100de082be08087dd00261481e608005e7008ea8810e088959f000104803601f79000042e41a8001808027370015a88012,
  0xa20ae401b00fca4c000a4de740005a7704540056081ad4f0002608004448cf8009208030c7000c7c810603abd8005a08005ad00c24c808c0806557000eec851c080059f14a95c801604cba801c20800445017c64800e080147507f1d8802e08da3f300003c803ca16a6c008c03c884001c0cc12c01440802beb0067a4802a08000b305d58880421f24bc002a1dec8000020805a3b01850c801e65e840007c18a1e8002002c3f800700875d9f0000d880500812cdf0001888096763c240034080037705e13480240855a110001a4800203fc980048087ef89000098824a28000053dba448020080344500596c849c073fbc014654a480000a0808405006e348002c694b8001c031530008c17f428004ca88580027201ecbc000401faac004408035bd0025b4800a56a7c8005c08012733464c080220800da304efe48032,
  0x83b0d100007c80cc027cbc02dc16c39c020822755c013e0800779034590825408000f108001010533d9000a6038c400200e2b94001608016972b7e98805608006171ec5fc8010023274000602d69000c60a278c100000c802a0a1e50001e08009350d2ec4810e0800407041e3880500800f5b224db880460802fab005d848012080029500a6c8801408005e70026008042023774001203e42800240800449009190804c4d5608010a1236bc007214c68001260cde34011e3c5418028e08003f108004c7006805033e080139300416080a008015c500162080480800f29006bd0803e0803805001b8c802811c34c002408000974986fc804801e7bc0002054ab8002808076db001d58806e080022301fec480301bcac400660803d9d004b70804c08001df02e9f880660800709003084802a02fec8002004b4780030351428009408003b3005cd08062143af4000c,
  0x46a610000e0d19e4003aac8780002a0260dc002407ae74002c49cfac000a09ba361000018801209ca2c00b608005f3026428803c11543002a40800ae7786258816408046d30064608018080f79f00601080b808002cf0c294080061a544c00361164780002080c383001064803c09129e100002c818a080096b08b668800c0818a430005a0819e0801d0906608480ce021f98017231b5dc000861d06c001e77cc68006a0df3bc001408001c108002d700901d0058080279d0016ec80440f1a5402bc02475c0036081e265000180803c08005c90211088008595ca8001e08029f300e744807e08072fd0019c08052868314000c080d76b0006fc8008155504008211481000080804e5f0039a080c4d25cb8001e217fbc00380314d4008a03d7f80016122dfc000c080012506861c80ba08007d30037208068097e100042,
  0xc116e300000482160522b80312080501d005a4481c80801f9107c3e480280ef7cc000c227634000608032cf003ff0803c080009508002a50186190024080083301d49080380800b231ee1a0812606542c0064026a9c008007387c004c03867c00b00c06a7b000004804e23ea9800580800373042f188078080016f034ff8801208006f11205c4801808004c700fd2c803c04112400380807a1b00055c80a608030fb015d50805408d3e9700001880cc082002900009080d808003557f4be0800e383c8c007eb63d580024086c335000100803c6886d802b80251980444080a2830006d080fa3034bc0056083d0c10000b08046080144d00219c802003c9c4000408001190188c4801a08004cd04f628802808001bb61fff8804a1bf67c0004080008916cd34808408546bf00003c802a0800da30011a08062046424003a0952e1f000018805401f5c00062c33d54002208015cd0014b88054,
  0x8000df1f0188827217b874041e168af8008a35af84001808006551a6c3480060804285007698809806e6d8003008003f1b43cc880040801ead001bc0801eba7d4c006e0ee978001c034c50004808000430dabe0803277486c000601abd00036080189d0d1bc480540800a6310d9e48016080064101d01080680800d0300b620801e0830c9700020c801eb0b628005e080253d0085a480923c6a7800b808001af010e18823c092fe0050408018850201c8809c019fa0013e4181cc00040803857000984806c0df584002a01f8f00002d95c44002e087e64f0000f08044080a4d1001148802a080059502f8b4801c080011b01968c8042043128000602295c0026080136d006e608024034348004083db88001e08119530005ac802a080031d08e008804a723a24006a08000e30a33e0803008006650051c0802a080006502f5bc801808c063b00006c808c,
  0x80031d030f64807e0d2f08003c082177f0004c08006080013d00e06c800405ef14002c0847d0d000034809608003733911a8803a080003d08001af047cad00088ab7ec007236bec000240802b5500135880242f2e100012080894d0002fc800c08002c5006d6c8094049824002409707bb00000c82900590140004080094f00180c800e08000b30244c080161769dc004208020b1003cf080d2dab34404444a6c4c024208000d35cc7e08052198eac0006080554f001a70802c2ab648007008023590764e880083ddcd8004c0802309003a5080060803533001d7c802c080040904f15c800c09cd2d300001480300806fc00220204300038080337305dec0802a03eddc001e08000bf08003cb019ff1001c080033704bbe8800e1eaf0c005801e38400442573b4002e03f0d80044080485501cf40803c0653f800fa7d961c0116119f6800181d9b580058,
  0x80062f00e668800a347a54001a08006d30032c08010080c1c30014a080c60800377084ad480d4080c487003c648004026ba4016e08114c10008e88140ce29a8054033ed580120023648004805d8c8007825572800640800185428b8080620803a270066d4800a098af4f00001880089b5d48005808062270021188020080065b3087e8801c100001308000ef0d55d1000c0800685057558801209705ab00000c80181c547400060801093011808801408f4e67000010809a080015d0236dc8030172884003656ddb0001e08020ab05c2a48042742e30004402d1e800ac3d30b0001445bd98001c080bbb1001710801ab7d384001e0233600022083ea400f6086645d000030830003be50000c080102105fec8802c1108c00006080139d000f2c80820f363003c60800083080026b081b6501f410f2ac0040091f5970000248030b811240012080c1370016f88002,
  0x81ee09000630807e080d9330008048024080006d193e6c804a08011590090588036080c1db002f1480040800f4300240c818c0bccf4028e03879001a019aa70009c01d4f800400804c5501387880f201c69c00660abe080006080a11b003194804c08045e3027b04802c0251bc000a1a7468000e0b488c0012030f980040046818000e01ea54007008003ad03186c81347936ac0046938298002c080128f0209b08070080040745f3f08044090acf5000038801e9dd32400660899ce50000208012080abf1009154801608003a9008d3080960801c190075cc80c6b4f138016a05c554007e08011d70274e880540802acd012fa0801008001bb08003a100a8c1025a0f33c4017808000e5017c4c801855485c0030080003b0486fc806e08002931272d0801e0800de512b0ec803c082835d0000648058080ec4d00048c8032080028100ae98809c040870001ccdb3a80038,
  0x801e2b001b0c827cd0320c01bc081c8c500039c808c95ce0c0010080312d000a8c800c7cabbc00020813895003b98809007afc8000a082562d0000e480022be440001c08026c9007308800e94ed340010049c5c00e60801367000f80802e08d0e4017a0800107080013314247101e62ee50400140627ac0006080335b001b10806c08000c508001010e3ee900129f4264003a0399c00020709180004e2b93ac0046067f6800140800d852c467080280800449022f20802008005290416e0808a0806809018c1c800c0808a4f001e1480360209080060082e16b0000c883b40e52a00096225db4001608005e7004f388002177bbc005815462c009808001074efe3c803403830400420800a570092b880900fb53800e6081b72d00046c802405945c004e081bd31000c68802209723c0014037184006c07ef0402f208028750e97c08018,
  0x369954000e080022308007510070610006080045d02ebd4804c0800065076494800e0815200010080004fc39240800c080006b02c238800c0805261000b1080181110600068092438b0000108034080154122afb880180810a4b0000d8805a0800175023724820a080014b1201b082d2080079d00b3b4800608255f10008808022bfdcfc00080815a570000dc80a8080154919271c803408002a5079554800e0f50980046080017b00f06c8038aff4ec001e0d1ce0001608011390049ec80a808000e30681b4801405e22c000a0803b810052088018cfc91800f80800107080033506abe903c6842234002408001198c01dc800a080491f0015608018141c30001815480000020800ddb003184806008067df00085c80fa0d7f28020c080004f0a56b080ae03e4740048020fbc002808026290a682480020800d2b4166b08034141d680024080002f08001b1055141008a0d99d4007e08004e10542d08078babf4001c2,
  0x56a4c8008c037d20003601dc0c013c080d1d5000294808c9abd0c005e086298004a08023290038e4801e7adbc8007e3c136c004008003b36d1cf480363658b0011a080393d0015fc832a082477b0004088104080aae900b560805801f290001e2bf98c0044080e609004cf48180261a04006c08442510002b480a00805a110006b4801408001af08009f70085b5000a0803d2105be1880380802b990019b88036022a5c00060800de512569080900802b4b0065f0806c0231b800ac08228650007e0801a080c82900290c80223170580030080028701afb88096564ec4005c20dbb40232080042501a34080180868fe90001b08006080744100978c803201eda000121475d400120372080052075324018e080dfc70002a880480812af900012880fa0eaa2c006c08092ad00bc3480cc08009f52b413c81400801e25000bbc81f801d08c01320bb130000a,
  0x2791c001c08044bf012624800e131300004e08989d500001c801c0800175018eac8018069bc40018080b119000f84802a0b8a88002008004fdc1c738803c01c540005a0800b230426ec804e080002973c21080347547580024080008b3246c0838a080025903fd7481e6080065b002ee0802a0876cf300018c80020800bcf0180e8801c095905b00003080088e5440003008a76002a40800409004d28816212837c0074080c311000a24806a0800b930118c8800c0800095080015d02130100500800d130907608006081125d0002a480720800e8f002a10801c4d4108000e080184d000ed4804e0800971b2fa808012328bec002a0fa85800840637000006080de4d00053c808a0a64e004de080015b5c8a4c800e0801e2f0de9e88022214494003c08028d9058dac805a09f5b80008082f2a50003e8801c08031c706d6b0803e0230b4016c081028f0029dc801e01b240001409f293b0000088010,
  0x142950000e03cafc01840809aeb000834807a08000d308001a503051905460802e0700052c80820d8d080060052bd800060802b6d0011f4801e08004fd01506080560868fed00008c8030080597b00301c800601b1a8009c3d1ad0003c03b4e8009a08003b385a8ec81a008601ff00008c801e0800f310019788018080b647000158803a01efcc00600ebecc006e083cfe30000f880040a43a0009e080c15b000154800a080006b0c6ed080960815f53001194801201a9400042080042d003f3c808c05204c001e0800bdd2df638803a343044008c0a775c04a4099aac007208008293f58d0802e080229f0847ec8018a39cd400121bbb80007e05fed4000608002e70273d8801236b7fc001e080022d02149880200804f7b008608804c43ddc0006e081009700080c82fa089227b000110804626d5ac000c08001eb02e494801e0800053080006d0ce1f1006208b942300007c803c,
  0x8006c50dcc408010180000b3cf5a0803c0800223011238801808003730112f8806249798c008805534400240c7e24001a6ec3c80004080b2b7004020801224b7840014080060d003194800a383f40000c0800bb90347e88018080050304df2880180807e05002298804208067e5000234800c164ff40030089f73700002480602defac00260801087005fc080060a691c010004baec000608073c10029b8803c08022090077108018280f8000380800b3f98c0b0817e080163302361c81b008000fb04560c800e080eee1000818801808005ab08006d90027f9001c2c9250001e0804879003444812602902800c20870ac016c0810d3f003744820613de40001c05611800380808b21000728801008002f500d90880b61e20ec003c0742dc001e25917800160802ce1004b9c802c08022210552ec800a026940001408e40a900006880040800f07177ed080142c5ec8004c,
  0x803f79004d50802808002bd00f6c0802c0807e47000958802a081c7710003348072242f5000c60594640058080004f0f26ac80c8080d6310055dc869c080560f02822c801008000ef061794800e08dae79000070802e0803f4100da6480180804e95026c7c81145e6f7400240805293005274803808133bd00085c80e80802231001b84801208020ed000a508012080076d019f2c800608001eb04dd6080120800407034ac480b00801fbb0b0bfc804c08d24c0062080004f080006b17f901002a0801d9901eca480040dd55c009823d3040046090b280008080802300da0880ba1841cc00e2080cb710001e080682395f0003023a11000780800f4303aa80821a08037f1001914802010da0404fe080aa47001bd0805808003ad08004e10051610054023ce8003c08010af16a7c08002082a83900005c806c08008f900280c80820817aa30011a08060136020001810000352d9570804808003c7003f60801e025cd4002c0802b3d01a38c8006,
  0x27b9c009c01c96c02be7709e0003456d3180026220e44000c3a8bec004c08000df0218f4800c39aca4000c08031ed019bfc800e02cb90001639b64c0062080059948c0408052c4343400360802027002e50802401a658002c0800b9b020150801c218e68003c028b6000e4080570b030b88806c02964000f60f1344004a08007b50067408010033120001a080012503091c8036100001f86f000807208853d500001c8172077aa8054605d72c003e2f18900030080169f0016f08022080010f046074806208009850033b880120801db3035bac804c37e4ec00380817e97000d34801e08003fb5482608004a695d8001827b748001a112ffc0072091fd0007c395d18002a08007f7aa084480084f8a64000c06f70400c6080404503e150800608006f1007cf48024075d34006a080003d03a728802c,
  0x80889100d77481360803d6f009d9881e20802ac5003634801e077578033a13f9d4001208005770053d0800c03f7c80032513844001e0e7fb8001c080028d041580802c0808fb3006238801e85f6cc00c677bd2000280800025060db080662557a40030088eb1900003c80140800dfd00544c8016080010d045f30801a0229f4003c08eb03100001c800c0814ad900024481c20800ed537cd7882500800059b2d118825a089723100002c805e8d898800542502f0005001bd70003a0800095080026901890d00620d05c8009c1d1b8000069d7b3c0022c206d0001a08013f900184c80b802502c00c20807f8700434880046cc600000c0812721003738807208000c12f6a54801e0800301024a388144117540002408000e9025068801413b710000c089cef9000028802a0845d790000a485282b5f7c006c0801ad500f33480040ca95c0036080d463002f28801a,
  0x80013701bb34804a080d21f006c08800608009eb05722482e63828c005480800283015d3080407bd4d0004808030fd0005a08036459a2c00720804fa5011f108066080132d030ffc80441142b4005408024d90172848006080026b05ef2880180803119003d88802408018c1002c3080343cf7f8003c053430003c080143300ac08806208001cd19e45480340371040026024c800004080004f034218807a08001150c848c807e0803c0104ac6880040803c6502bf80801a0b2e440048080eb402f40803e0500705485ca080003b080035b1258410072080e203000134803c16fa24003a08096d1005df0801204c5540012080b7c10015a88014080246702ab00800603dbec004c11ad8c003e05dfa0006a1f7574004208b008001e080c06d00267c8074319b740034080f27700642c80d208075a7000378800842ca4800460c6bc400e40800175080021d021b1d00ba08005e7002e808206,
  0x2e95001b8080161b08e8a08054034708001808006a1002368809a8559fc00020b4d300072076684002e0800b5100213080149ba538013c2c9610009e30070400040805455004494801e02c7f000122baa0c0090080007f04692c80081dc804008a08000954215f8801637d844002008001f7080022d04ace500dc030ccc007403bb6400280ef0c4008608052db000f20802808040f700aa7087520802203000f4c8004180474001a080138716b4708042080d37b000d04800a080153701f4e8804a084b149000364825c080011b10cb848020080026b065ecc801c2973fc004408004e10b65e48022080009708001b118b8c9000808007c302027880768c148c00260806e03000f8080164727dc0026a382a8000408009590ae90080480800469473f70803215545c001c69a9d4002608020b9005ca880ac05e11000840877bdb0001388038080e42b0034588046,
  0x8001eb08002a1063871001299c03c000e25d6b0000a04104c00720802ae3006ac88054026a90005608000df2b103c804c083966d000204801a080003dbd44a880720803afd0011148076080038b4d2d2880200800269046cb88012c6d45c00300801181013cf48220bbd2d40014300b5c0168080235900415c857608023290e1400806c09119950000288054080096b00bf808028111c30006c0800175027be8801e0802ec10af68c801e3f1aa000062233ec0002080004f689c508058080ac1b0037e0803208006110068548154024474000c21438c001e10b6c000120946ff500000c803813265c0010087232500012c805402a03c0092080195b0a0640810e12ee7c00640800469c9e3348018080074b05199c80362b02c0000c080003b080014b0d76b9001239797400420800551004e008008080050900ee90801e025e1400340a7838900000c801808000a308529c8174080105108936482b2,
  0x812cf700233481e212e8a80268026e08023a0807beb000bf4800210dfe0008a2ef4b4001c1bdd04000eaee4b8006451ec7001527564e4009a08045f501e1c8804e1e354c00307c815c0018082238b000bc4800e2a8bd0003c5b9fd800100813297000be8805008013bb04e1b88012080293f00207480160804bdf00d7b8802c08e61b900007080180b0080003a080035542ff54803e5706100048080015b00dd00801c08000252ca64880660801a69014d548032080134300d65880b48b59d0024a080018d0735b48594080362300078c807a08001b100a280804e019cf400221981e00024c9cee80018080ee630053588038116438004208d7e40018082285b0012748078bfd1c400540800fad00b7a48034d5c9fc003c0805f77000d74802603cc40003c08682d300003880420800ed517147c807008016070db90c8014b15e540016,
  0x800dc70013088018a53f1800ce453a0c00f60801537016d508076a551b40006080082700349880b0546668009608002870d85cc80f00747ac00342000007ce9bec8006207e28003208006491a1034802e057618004e080103f0087cc805c0a777c00760803eb9004578802405fa90006614baf4007a04dbf0000a02bb54004e0800ec3013380804aa369dc00a008046090004d481622d3b5803ec2a92f0002408000e3080010109135900724a8ad4000c1f514c001c08b3b5b00005480620a019000280800a678338808002080080500496480700d710c008a0844f090002888056080040f005614800c080263f01499c80120802141016660805e080eccf001ca4808a4d02b0002602f2dc0006350e280006080446f0087dc8184080024b00c144806e0a12c05000008802808019db007938804839bd18002008012230932f8809408003ad080046300a8c1002a,
  0x800067585348812233d0ac01300805c3901bffc81760443380058076638001e055104002c0800269023b0c814e398268004a080d34b004dcc81060800bb700286882f6029c2c001008043e7015a8c80d21ec2b8004a080a279000194800a08003350800337008eb1000c08000a70880c880060808f9f00a35c80320827fe3000118801c0800125042b10803c0807bf100064880020851ea700017c80120907cdb000010805408185b70000f880165823540032081fc150000b881aa0816b9b0005b48378080138b000cdc80ac2c22fc00300800bcf005f04805a0815c650001988006080098f003054806c080297502f64c8020081186d000e6c82fe5bdcb8002c03929000b402f7b8008a08417c004e08003b3005a28801c08012290029a08090020e80001e0da2a4002a070650002408010af0047b8804ebea1b4006860cd24013e03e440004e0802db300083c8024141cbc000a,
  0x8008a500292c839c08069170007348022080351d0004688002463124001605b0980006080015b04236c80060845700054081078002408009eb0093c0805a0801ec100c2dc804e08002b3039e1080a8080021d05e920809e081c07900025c80400800b3f1907348066082808d0001f88036080042704db8c801408071db0005e480160805ed9008778800c0801b831f1ac080304a6820000e41956c004e080220f002528805a08008210c9124801008059170009e481a608006bb1c761886e81000029080010709caf90054080085d00345080120803bb70053ac80200a0cf40094080035f023064800c019a94004e08002dd63b910802602c00c00427fee80004602007c006c0a0d1c100000c8062081ae270010b88070019f08001a054db4002803f72c00240804a81000f0c802c0801169005a2c806407f89c000e08024fb076c1080280817b99001e6080020802a0108746c806c3b7c14000a08001750921f0800c,
  0x805047003bb4803c01dabc00160809e4700b3d080180800a31057540805cbd9598005e080006105589c806ccae60c004e422e0800186b4a08004a086a48f000044804208050ed001030801009033000800210d000c0080156b023230808208042050042548036401400000e03d8a4002e0810efb005148806208017cb28400c822816fe8c04ba08005bf1e090080620c86d4000a0808a6d0022c8803c0256b000489dfc200006080594b02d65480320839923000410800c0801105000e18803a080027700765c80960801e170023288008cda558004608002c526d3b48024a4a0840072464cd00146ba0b2c006a2d7cb0006209325c000a080006108001671df599003c0805d65027a80810808008bf0036308008284560002a0802c930bb2bc80c60d9580010203c994037e08005c966e480801c080002f08001012601d9003608535550000fc8006037410006e,
  0x801bc5000aec8018418ca4001e08bdf05000018801e082c9990000848014083776900025c8046028bd800a21eff6c00500230fc00b427be0c00280800abd002e8c801441392400280800b650a2e4c806e083fbcf0001d880280475c8049808054a9021228813a0801697000aac802e333c18006808000ad01625880220803481007854800e0808f5300030880c40893199000060802a080025908003ad00774d003e0807b5f0013f0801204ec8c005434b11c001c17301c006e0806557000c50803c05a27800280857bd10001f8803e080485b004a5c801208012df001e38802a080484700ef14826836e55c003e08015170012c8800a0800a3d35c6c4801208000530800265051bd1000c0be308003808002a50078f88036ccfd34004c3441cc05d815eaac01d208000b5080026903a891006e022c54002a08000bf016e20807e082e3d900013c802204ec6000060807271000204801e0800a75484db880c2,
  0x80686300cd3480240808c39005bcc80904f267c003c082825b00011c80a6084e9a90002d081380806673001c8083ae65003402060800d8d03728881600c1a880014463630001e08075a7005074800608001e7059b28801e080020bd81fe4805e080983b0001b0800808004e1009320806a651264000e083b0030000d08064080048b3a0f688056082ac1900095c800c08000d308000e517569d000a08004450179d08086094a58d00002c8076b660b80006d88acc001e053670000e084805500014c801008006170b382c809286d97001fe1aa434039c0809ba10013b48024ad1944002208015bb083cd08050080551b0051d080461d7dd4002a080062f8353b0803c29dd08007a846f4c0028033f3c00201bbb84000408012c100aa04802408007eb006954803008005930052ec81be023b8801922a7de4001c085cab50000548006080116f000de0800e08024790c5eb480240731fc0004,
  0x19a6e800082794a8001808078770001d8804609d535700000c802635b2d000941a029800a808001a5011fe8825e10f614047a08647f50000788098965278008208022f70779f4801e0e9ce80044080136702dcd0800cb11b28001c052f800098291d700030080089f002b70801208040df0267bc8028080927100117c802c07c28c001c1070ac0086081fdd50000e0805a9ee2a400369a8740009a08349c009c0816a8900126c80980802f570145dc804e080148d008978805208259d9000474811a087fe11000090873a08063c5003af480466d6a10003808323230001c0804202721400040c3aa40002b59c3000460808759000564802a0801c09005850800c0820eb50000a88012081213f0008f4801a3c4960003c080b0470069088034080114501608080ea086ae400120800f59137ef8806c080012500cf30800c08e502b00004880262d75bc0018,
  0x801e13000d548016080001d08000a72b52a1000c0800047078918807808011ef0045a88188077f7801d20289ec0336080828100028882fa8af6b40006080021d0078788026021ed4000c1c2884001e0800c832767a8800c08000a703bf80804e08c29400340801a05001dac809824fe74008208f5c80042080009d4db49480140803a630024f480180854cdf000044801c080eadf0001ec801208019ed0a41f080200800347010970803c930a480034080823f0045f080f008036bb00147081b2082655b0000ec80cc0bedcc05ee055b680016b9a42c000c083e9b9000174800ea5ccf8000608024df0019848042080085147f9c8802208007ed00555c806002d47400b60e75a800120255bc000414c55c00ce08247a3000f508028080549d0003c080480812a99001110803008001f70b973080e408003770367f8812e08034630043e4800a080480b0009d8800e0808cb1001ebc80284917240012,
  0x3fa62c009c080329f01a4b48014080283f00341c8012100001f8bcc4080160800469035b7480cc0684cc0044080156b0039ec80dc08006834eba3c800202e7f8000408034ff005250807a08008530024a48082086cb8000e02733400220808fb900055880380802dc70b8ec88042038cd400460800a312f401881020801cf90009b483e030afac01d408007ed001d3c81680c214c011a086c9910001188052bc45dc001ad9f51000340800d550561a880540800053080041b104e81006008000710477c080322cca04003a08001f30c6e28807e08003e50173c480140804b6d007264801208002ef19baa0801607cfd4001e6b4c18003c080015b0192c08006089fd5700003c800c080214f0051b4800c08004190a05e4809208882170000a0805e080085d1f713c801808001a308001cd00999d000616da18002c9ca51000100598b00132062a840002129a1800303ed208001c08003fb09cf308032,
  0x804613007c8c80c8085f56700002c80f608000a308002e30191190106080235908b6ec80ec52d1dc015608006070fa5c8806c08006b9145e20820a080094d3aff8480964132a0000a08017bf0ae4d4803e04d090007e1cae64005e0800eed00379880140800313007c7080469378b4007e02710800de080055102682c80e0a1f0b400280324e400060512700026088f15300002c80461f0ae801380810da7000168832408448f1000180808c0970d8001040ff38002608003a10434ec800a08021590ae138818c778f5002a806e180000608143400480800955026a1c8016cc0d9800080800ce301f6e8801e60ab5c0012080017b10cc288016084ecd3000054803c08161b3002784804e082e8770007f880081b9f28000619d38c0090080d837001f3484d806aa3400148eefdc00280862d730000548048080001737a424802a04854001fa097a9c00c4,
  0x801d35022ff8803c043a1000c02a05d0003608000e9073d4c804408003a908005a700ca4d002827123c005a086b3e9000048807e080028d00717c8006080154900efd08014023a6800361d4f14000c08021e50030ac8012080041b0067a0807c1588c801740807973000c008080080092f00fd0081fe03bef40102080023b01f90081807d7200007819ff1002ca230804004c09fb8a700000c803645fc48007201b48c0060185034000c01a70c000808019b5000b248016080017b016f808020080594b02be40803a0802363029964806e14a9b000340641e8003008003b904ed68805a0292d4000c437ff40012080045d0679088044080011508002650195d1007c0802e0700dc98807808003290d8e58817a0800257a2590480ea080279d007e0080180800a6712969080560e16440046070728002c0809df10055c080340811cbd0027d8806c080085d1d3100803c98a9d80042,
  0x8001b108002b3032301006c084d0cf000098802a5ef0cc006026fad4000a0801349000f00800210bfa4000c081de8d000994802408009a30442b4814a020dc8016c11d5d000b00802da101ed70839a9acb240038080039700bf5c809c08000ad0789a4800a0899cb300006080900800175009cc08042336d74001208009ef126cd8805c08046e5007d20808208002e301536c814a0800737b94828801402cc20006008082df00212080be0800f5b00425480120805ced000540804a2cadc4004c08250e70005c48042080016106f2d0804230492c00da057a78000601f09c00ee09c57000260822b71000a3c802a0801145134e10801e0c55fc008a588b80010285de6c02d0471e840180085792f00020c803a0810ba9000bb880a4080bab50054e08006224df4004008029e300140480d202bb90005408000df08000f10577c90002033cac022010d3f4006c6d959c0042,
  0x32670000e084cdff0003dc806408006d30200dc80362539e00006095f8f500000c805408000e508001d30a19ad00620800443026098800c0812e77000170805808000352c46608030080993d008f4080b60800f0d1df68c809a5216a0003608005290bc1fc8018080079f572fac823c0813d2f0001b4808808008710bbf44801e8514c0007801fb300032489d240028a0b23400c2027638004c0fc30000c0080008308001390f4f81044406e86800800801ca3003f8880a8080358d0076e8805a08013af00157c800a0804e95003660802008018b3090820800641789c000c02d8fc005a081dbf30011f8800a08000890800119384ec50002080cc2b000490801002f25000842222e800080cb7e800660800647003df4803a913968010e2dd0ec002a0485580044080204700134080962ba7c4018a817b0000300299a00144bbc96800240801025102cf0804a1e9ba4001e,
  0x8002a10188e083a2168ff4000608000951a9a50800c0529a8000608008513005bc81f80b36ec004e0803edb04a9208066083119f0008a48010028e540042,
]

theorem S0 : RSFrame.seg 52065304000000 52065304997780 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114410410414514514514514514114514514414514414514514504114514114514114514514514514104114514514510514414514514504504410414514514504514114514514514514514514514514514514514514514514114515555414514555514555554454511555555554555554515555555515555555555514555555515551555555554555555555555555554554555555555555555514555555551555555555555555555555555555555555555555555555555555555555555555555555554555555555555551555555555555555555555555555555555555555555555555555555555555555555555554555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065303991808 0x0 D0 7654 = true := by decide +kernel

theorem F : RSFrame.finOK 52065304000000 52065305000000 52065304997780 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114410410414514514514514514114514514414514414514514504114514114514114514514514514104114514514510514414514514504504410414514514504514114514514514514514514514514514514514514514514114515555414514555514555554454511555555554555554515555555515555555555514555555515551555555554555555555555555554554555555555555555514555555551555555555555555555555555555555555555555555555555555555555555555555555554555555555555551555555555555555555555555555555555555555555555555555555555555555555555554555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065304 * 1000000 ≤ n → n < 52065305 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065304000000 52065303991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065304 <= b) (hhi : b < 52065305) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065304 52065305 RSData.cov b hb hlo hhi
