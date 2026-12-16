-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065195
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:58.915482+00:00
-- url     : https://prove2.me/submissions/c6d3bd13-3aee-4c9a-b2e6-6bb2fddb42b1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065195. Every even n in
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
  0x3fb10006808002a11b35c0805a0962cc00100301ec0014185bb4009a080031d087f9080502478b0003692f0fc002a05221000402feb9000ba0800713208d34801e080100348af808036067f2c00380801a0500161c80640800329459e94803602b770001e1ec0fc00320806df701e3b080b4232f1800f408009eb002e80802a03753c041a0594480428080035f04a158804e08100c3000b3c800a08000a708005b302a1f9003e05c5dc003c1568d4000a03987000380811129004880800c052e28002a116d34006001b5bc001c08004cd8b1ebc802068db84003c08003c70b426c801208000ad080034703af4100460801613163614801808002b301b57c804e08054eb01d3588084080010f0d1ee0801e0800815003a8c800658a7a8005c0510e0004e026e9c001630211800720809e5f00093c81040801343002104802e08002cf6f8970962c,
  0x32287c00f6292090054a10884c020c3fb584002a0801d5d009f508010080013302e59080127013ac0006080c8930020a080808bbd60001601a85c0024533784008c0800b650bf5f48012080dc490002f0804026835000080809aeb0055a080122c042c00103350c400060814c6f0000f0808c080010139f878809628245400340820c7d0012cc8020080c613000a9c803027d08401e026202400703e83740006080052909bd48808c08162a9001540814e22562403c80806c5500316c803a080003d08001b705da210036080183b00186c801e0289f8007e08000e50596dc80c208011c304892880040800427006930805a06f8f4002a5421a80012080b28b001f8c801a0800409018f70800621ceec00962440280052082445d0002f480440812373000e248052062cb800ce05f774020a01c0e8003c019fa0001c81a488000c,
  0x6987c400526e4ba004260800d8d4ad44481e8400fc4000c08009c7003784804803467c000462904c0056020d88003a080138b0050f4806c08068b10006cc80fc080096b00692480ce08072b3001f28802a08495d1000104800428a4e400860803f3d00f2e0800a2adac4003608007c30055e0806008783b300012080ea9d9f5c00300834b91000294800e08079af001370804208023590e2fcc800c08005b37308f480700ca9d400143ec14400183221140052080a56100c918835a0dd9f4047a08d2d000064e29c40008cf78d401269c19e80006394274000c084887b0001cc80640e8c7400082cafa400280fc2940032080143b08f46880062f6bac004e1317100100080089b0652b080fc080a543000618805002a5f800541bc550000a08587d100026480320800edb0102288040270468001eb5ca040050,
  0x8679330001b0822408004430040d8800a080051514c88c80d436ee34018c14d6ac013c2031840044167a7c00121254d0012a0800da30d8ce480a40271ac00100823dcb00032480060800a9300337880240e20e0000e8218fc0006080028d04c2e8804808000ad08000b31638b9005a0800209080025700979d0166114f18011c3af7900028080046900f420819a043ed402d40800709046d04813808002cf00bf0480ae087828004a08c47c002a375cd0003408109f7004758801e08017a501515c80388d1ad4002a05ebc8003a0427740072080007108001fd0415b1000808087a1010cc080900953e0009c18f128001e0802d61000d34809608001c105ac8080ea080051501391c809a025ba80006b7633c000e0804eaf00a150807206983c020e080146f01107080140805dd7024de8800a058884002c080a0750008ec80280800053080008b02dcb5004802ad2c002c,
  0x8008db02683880140807e0004eac720c000a08040f9002eb0805a0833a0d00006c803c08010790010ec80ec0800dd3125efc82e00813ceb001a6480c2437098000408004190292e0803008004cf85c50080309791a0000e08016eb0c8fd4802e08026dd0037f8800c111930006e23fbcc0004080341b006684801e0804603000390801a0807669001004800a16447800e62bd75c005284fe28008a028b5400200809da50025cc808a08a070005e0807e470006248414080f8a10042e480ae08293bd0001b080320800dab80ad648016080123102b500800e01c984003c0801e070021c4800c081039900277480d0033b3400540802c5900342c8002093298007802a068016208c4acf00001c818c08246a700038c804610bbd000304bcdb0000633ac8c00320800185036b6080d60ad6f400a8080050300882c800e081e3b900018880300800b7b02d638805808000b508001910559390084,
  0xee5f8004c6c01b0002a081f859000d44800c05f1b40054080011901026c803c03cd8c000c0805b2b00387c801e08000e904a3d08012080446f0275f4800e290cb000c607c484007c080470f04b11481be077470002808000073f48008080080101f0f6b008016553b24014acc72c0002608000b30800371019a4500de6441280090081122500014880105958a800085d945800041cf0e0003c213b88009608006a10029dc801a0801b2f00b0f88028231918003208008c300cb9c82ca6ca1c001020ea95c040e13bee0001008004a3024780804e0800a31003c848002080344500052080220806b8700183c803608007090b6bb0806008001c9024ab080360d2ffc001208004c102bf208012080014b0800493017b4500183d302c0120084128b00003c804a0816c37000188800a0803c4300b5448018080addb00572480200336940030131c8c00642f81c40042,
  0x8090370001f8802c080052f027850809c05b028008e080222b01593c82d2067c8801c20c5a1400280800097020424804408ca1770000148004080084104f08c806e08298610002d8800a03c8c4005066596c00820b7b4000240800b1b03b718805a243eac001e08196f3000258808a0b52b4001e54c4980020080319900b60880e808091c9002c5880ba08020b901bf3c80200800b29003afc804e56067802a046dd68022e0806bef0018a480067ef4d0000a0800e8703657c8006cafad0000c9be5a8004807ef78000609044fd00003c80480805e07001ee48006080010f2cb2c08018080020b4c94d0801e08a38f10000cc80480802c4100275481020f8c4000b6708a6c005e159a98001a082a859000094804667b5580078080071f293238806e080072700802c8024656e5402700828c61000a0c82440801ef7000dbc8056025d500016086244003e,
  0x3db8c009a08083a70001f880800800c9d001a1881ea437a9c00261dac3800480803347001298814e08f973f0000248194081d5270003c4808402d9ec00b2315318000c021cf00002080337300eb4c80101016f4007e08009f7757410808008007370067f0822601faac002a080c5950067508054080489b0091688086080035f024d6c802a0243e8005e7be46c000e042ad0001208002f502ff44805e3069900014058d48025c8b26f000ec0b04680292b3bcd4004808250970001748114080da710001a4806231d0780036081500b00014c800608013f3002aa0802808006f70033f0801a080038f1a00e480040805c0f011f7c80380dbe540030d3108c00302bb164002a08005291fd23080c0081c03d000c7080465e4a54004e0800b15014058818208002a568ee2c80c00800eb900193c8244049e6c00121ed2d8003c5f5080003c,
  0xb8cc98010208026ad0173dc814c1a0414057cafcdec001008003df28ac948018083677f000054800e08111df003f388088080011b27e32880260aa4bc00420b1398006a0bcae400420802cb7029220802008007eb0e582080160800e09002fac80560801697002e1880a8138928005e09b27a700000c81a608f15a10000108036662b94002a080040f6431b0801608028d9002ebc801208007b5370320803e3dd0bc000a07b2d000480806bdb0183c080180804e67008490803c08003590108188014039a10000a01cf2c000e080127d01154080962215f400fa08003fd06e160818e079324028c06bba4001423eb1c021069a604000a0b5ef0003e54d99400526cd4100086080640300025c800ab56410004208613210002048096080001dc8772080303072c000060807bef00084c80060801307001e48802c371b70004608006530a644c81f4,
  0x804fdb035ebc8020034b44005204d0e8000e0817b670007cc800608007cd023c008004049608001408002572281d080040800823005a488078cc52f8007a048e0c00d83d6c9c015c080071304b484814a07d8a8036c0802897011fb0807608003ad94566c801e08018c103ab1880ec0d21100162080a1ab0001c480d008003718389d480140801a1101c91c801c935e74000608006797f0ec0805a0800d87094fa480364f27e0005c08001d3080032b01c4f900040829bcd0002a0801a08d07c007c89577c000608014cb1361b8803c7224f0003c0800425005e38807208055e7001b0c80f60800683002e68811605f9b4002826022c00cc0804945000534806cb99f4c004403b044002a29b120004608004c749b894800c080b0530006fc8026035e300004080020b015fd88062098894000c080496903c0a4804c030f0c004a0769a00058019ad0006c,
  0x10b6cc009c3376ec00d40865c1d0001dc8064080c23f0004a48048080015b00b154806c08175db0006e4801205514000305228a000140807939000308804025507800a2080033b01437c80601fe7440072080064d166470803804fa6000a2080211307c65480460800bb90226b08014026cd8003406e400001408f518006a080017bd201a484fa08005990272f0801838c1a0004c59524800324ba48c00e4889c54000c0801bef02ee7c801c08000a70f21cc806e0fa0700082080028302172c801a6d59f8033401b9f000360800455060f9c800690d8a800540817143000c90804eb7c21c00144ed69400160813fbd002ac0800c366b580024080edd90001e080bc047c78001608097d300029480aa0b0c980346043974003e08007d300eba0803405b548001a0803d3f0003dc802203600000de080060d4401fc809c,
  0x13d754006c6134c4007a080013d06a7e0810c080281f0604c8803008004c10156d88078080033d033678800c05f0a0000c08064f7015c78801a080022d010474805a080094d024320812402d258001e0a646400140774ac001e9b6518003608001850800233012845027a0804e4f00d3f884028f268c000e48c05801d811d4380014080a41d000e60803627b24c00a80805dfd028bbc800acac950000c06c708000e15df84009a080065b003078801409ce8000480800da3002f9080ae06562c00e814a3fc009eb5e0380022080163300534c800c082c4d30000548012080b52d0074e88014080795d000fe0801203d8ec00760800fd129163082841039a804f808000c10800175014229001025dc58000c08001f39554a0808008001cf01bee0804608001af2660c480200ab7dc001e0874f69000058801e08002b302dd94800acbef38002012b908000a,
  0xc3df800720801c330d083c807410358c00040802be702e22481462cc848000a0b4984003208001375c9de0804604b68402040ca62c04640c6cceb000004800c0cc4ac0012a440680054263ba000164f59b4005a168fc0004e0800805a13454800259dca000e203e01c000209bf113000008802a080023b00d694803a0801369099ff0803821cb60002221fe64005a048e88006003ca080002081e9cb00010481680801cf908a64c813604a268011a080026b0bb3bc807a080065b0e348080100800d3f0709e0800c0800259011838801a01eebc004808085a30003d4801e0804307000ed8801208094a50002a48034b6f79c000c1ce39c0020080016f0b3ffc806c192c7c006c0800b7b02da3c81ba080d0850009c08048080856f0006f08290080586d0014508190827670004a046f9400a808747eb000074818c0921d270000448004,
  0x8000ef050b8080740801a8900d228801608c6a8100009c80143bd05c00f00230d4006c0801ec1013894801608003a10a7e2080120801b25009f24803c08001b196e75480303c3d44000608029830006a8803608028210029ac801e090d0cb000030804a080179f0145cc80520806241027b58802408000f16feaf0802a080103d0018b4801e7d99a00026080030103dacc803c0540c4006633dc700034080dded0001f880363d251c002c3dd974046c0814021000c0c815832e214018007177400f6081c171000170802404abe8001c0801ef70042f0800c0d6008007808469190002b8804a0275a4002221ced000440804243043328803a0a91adb00000c802a080003508001510a35c1004808003e50fb250805a093b91300000c807405383c00360805d67018a2880100805ced000dc880422c13cc004e08002a50095e8803008049e7000ac880020801f8500208c80480807e61000bb4800608048e50020a88058,
  0x2ba0800720801aad00f38c80043a75bc003008020c30920f4801467710400160801aa700ca3880141ea8e0001c0816147002238801e18eebc00901279bc002c0851f7100014c85aa0800e7d006a20807a080037308009490046b50018082b5670000a4801e958e800010032460003c0886b3f0000788036a77e04010a1e43a8000c0804963009c70806608038cf004cfc80362f9ca800a003b86800547123b000140800bdd012e38801636819c001e16272000f604f6140068cbd17c0010030b4c00183a560c009670c96800380449f8008a0801a93004c0c80a20801e17146fe080720803623040864800a0809e53000468802404d3a001940837bcb0000e882340800755d37830805208001f704ecb484c80805f650002ac800e042080000a080b0410020ac801a0a98807000008802808012fd013fc88044455fe00046080003bd609ec802a,
  0x8002a50800977005c6d000c080a09900dcfc8028080127d00ef7c801ec730680092084d01d00034c824608007c92558c8808e8e7a0c002a0800cf7004e1884882d9f980028080131900136880501b5d380054cf460000f60803d3703fefc807c04461c0002266128001c60d3e0000e08001a30fa10c80120818103000320804608002f915e334801e0afed8000e5f0044005804b1bc001e0800455141030801208039eb0163148054060fe40032027020004c08001a501f9c880020800bb942b52480105044140066084b8ff00007881747713900134080049d012bd880300803401003118803c936c10000c080048b0468988012710be40114100d5c02880813391000d1c80c008002e7070a5481e04b947c00b2185598001208002ab08002bd00a17d00cc081d18b0008f4803802f4a4001e354cb000160802027000b94802a061d70007e081359b0012fc8086,
  0x8050c90070808020128fc0003cd9c6e801d8309228059c095060000a0800ae542642c80260800b11028a80803408021970ec928800c080012501260080020800f5907dc3c80120801a030160888012080848300413c80128f51300018080c3bf001d2080dc15c8e800921d73a4001e01be7800220801d7b037374803c080151f2cc67c8012080061701588880800800a67026af8801801a098001228913c00281b6c3c00c0080d1810001ec803805015c0082176f70003c01aaa8003811a088007c080024129cc708002080009d031664805a733c7800be0800277360bdc83cc0801ca300e1e480269b16f8014805d49800b6126ed400d0bdba24001ea9890000f6080015d2c8d1c8042027510002608019b1005ddc809c0800469013f7c8058037fbc00bc02fbac001c08085a900702c80060806b570052e08008080055d0cd7508012,
  0x80055d067a04800241593002d408bc98007e081c13500009c83921df24801240882c00002222d6c001e08338b9000080806c080187d1534488018216838006a080071308df5480081427bc0048d80d4c0052026b20000208a50a90000c4800626255000be0800059080036d07d9c5001208017b30940508024080019108001cf020749000608037610079a480261415f0000c08003cb05417880220845d1900011482d0080179f009f84813a0824097000d60852c0806f7d00df6880920804d2903ff04800c0806c1900a03c8028273e7c00320320c800341a3e50004e0d212c001284f510002c34aed8001050c658000e0218fc00484c531c00463283800042080010f3a596c804a0802a55065b7880ae022a3c007808011a5005a3480ea16602800c0023ba8009a080033b3984b48138080070901791c80120801e4f00840080540545b8006c,
  0xcf984005c8ad3cc001c0806073002004805622396000901eb800001e080529300952c80160802f2900352880122bc5fc0030080013708001bb012d2d00027cfed0001c080164f000ac8800c080004f08002870582c100080818905000190804008c8275000090839e080094d0ff5b4803c0200e4058c025404004a0804357023cb0802e08013f300b87480020a14a63000010807008075d9002cd08008025d80001e080bc03002e94800a07407000120ece14000245540800520807e05000c3c802c080462700f88c8024080da0500011c80580823cd70002c4800208003370104b08076034764001408716ad0000f48016a3f8f0004a080003b050ffc8046080059504b390809226598400040ad33400420801b550ccf00801a0225ec001c0800cb302f43c8006080828100037880b008027d1003ef880160881f250000cc80329b6b2800be0ab77400140800b1b2e6a3c80fa080025901cb008096,
  0xc6804012c0805e73004fec801e082d6f70000f0803e0807e290086b4804e74e43800a80808b5700080880a0063eb800c256fc14004e01fb08001e08021c100184c80be01f95000124e64ec00240a861bf00000c809e080035f01223884d402146000f622beb4001e06c7a80064794970001808004ff0039c08018c58a10003208001a308006fd008e0500a2080283d002678802212bba40024da90f40090322b54000c080002b2c3364805408637e1000054801e4d6dc0002408033ad045fd88014520fd000a80801b91008a808016080006711718c801208000df02c0d0801a01c8440010080003b04f77c8002081d7bf00078880480807a2d00c488800a2370fc002c080019108001f3030ff5047a08000ef02ff9882c20804091000b04826c08044db001a2c805a310bc800126e4b9c000a080026b008e20800c0802029025878800c0b5530004808000c10177608012,
  0xa4fa6c00420800fef003b10800c4112880030816bb800620800d3d0583e480c0080082300457481ec070c54022605a39000600b22900036081ff1900009c8024979134005c0800a7f1f8ca480300844b4f00005c82521c84c000ee03d2fc01620800ad90127208092080312700114480360817ab9000890802208045ef02dd74801805aeac001e085d6c70002a080620510a4003008974f300004c8022080c3d10004f8802a0805471014fc480360803d97000df8803208006bb012244805a7b866000c008009e37b1e208022080b50f001d1c808a3b49d80062365ac401bc842d5c010051f75c00620800db7001e0886360369dc0034594ad40012080f38b000b10801e0800c2524bba480180401f4000c08191ad00078c801a789448002a080017f08001cd01300d0006080089f336f68803408000a708001010e1ff10090092a67f000030801a08038b700067c80828f5ae8005a,
  0x331abc00303a15fc00820921d8002a08009491a46cc80268cfdc800522b544403660800283014a7880020801a7d0843f485e208005c9126550801e080026501b13c801e10e838002408158b100013080040803df3000738804a0832ea900088c800c079fc4001208040a300a858800a080060d0042b4804217ece0002a0808dad00a44c8012080142100235880600803bb705506880420800a9300704480020a426000480804ad50012d08088035ac000723a29b4001e45f120000e080fcb5000d3c80100839e110001d4808c07d1bc004009aa7c018c081993700039c800608006d30027d8802a11f8440026784df800180804d950029988108080238f01a678804603e25c00741c06e4018a032ac00174080037776cfc880feaec17c00a83f199c002a67776800d80800905002008805406ffa000060800a85003764803c0800bb90187048004,
  0x8036230034a4800203a250000c2f8c88004c035b20004201df1c00da03a17802923b7dec00500819345000cbc8018081089d003784800a0801345002be0803c0800e17444e58805a0801e2f0033fc80680804fdb01f714803408028df002274802c01f904001e248978004e041314001607a9a000921bde74000401dff400380f9fc4005e39fd9800bc08050290008908034080030100ac98805a18536400120800b1b00d71080e40ee8180126085dd2b000054802608009d910e43080ee0818f050007bc822803cdbc0066080061718415882f4020fd0015c09937800560801ebb000c64800a08127070000d8801a36cf2c00309e7f940004624dec00502c9734000608def6b000010807c54bec80026080081500781480660802c59001300806c08001990e6ac88016080e63f001c8c80260377300090080093574a6708042,
  0x80004f080010f03201500540801c991c381c801e0802c41007628804008006f7457ed88002080004707a6fc81360801ae30a23788054021cc0001a0aa794007201d22800c408000c70475e0c018025e30003008030cb000750801e39aadc0014b671cc001e026830033008014b1001b708042046174001e0d3ff000045c2ab8000c93c6f000a20800ce303c36c805a080010701309880ba080346300cf9c808408001f708002930209f5010418b74400dc0800c412f4c0c803613e0900012080119b0f401480d40800b7b16e13c80420804d51039bc0833c08007c9019a4880340816957000d2080c0085cc5f000060806c08001a36f6cd88050095c9cd0000288070080179f03b4188026080040f00e9d4800c9efadc002e1d6bc800061a76fc0026083266f0001308070080b8f9003690808a0800d3d36e154800ca9d424000817d56c022e083f2a10000c8824408038d5018150803e081a4fd0001848010,
  0x80669500096080e602c16402ec2a3aa40014421ffc003408000c102f88c80180a113c003201ed7800ae05e0dc002808015050038c481bc08009f500521481ca180000d681320c05e0800ceb4000a4800e7647e8002e08003cb006d2c80d2080050306ab7880e4080008b0493808008099d9000368ec36400040800f0700183c80323b38e800540803ca7000d9080101e027000b0b8663000400800779004530805008020330014908018041ce0000a0803533000504803202c488003c08025190ab470801e080017b00fe0c808208fc05f000030806c08002398acf78806e080e969000154847e0807eeb0003c0823008007bb15b12080300800259007e80807e0d41dc003c117cec00043d311c00060801e01000c18803008148df0022f8800c080009742df8080ba126c5400122019780056083e47900007c803a0878b2d0000a88030081768900025880a809da241000018812e,
  0x96f8a300001c804208047e1016f188030082824d000b0880c608027e30017d481ae98805000622c497c00a608001eb10b600802c87ee1802940801ab1003680816e0cd57c000a0800e09019ad080ec08049e5000488804808086a7011138803408000b508000fb01d7c1005a145764001208000358ae68880242ef3e0001e088c8eb00008480a2080dd390001e081b20800fa3039d0c818c0800cfb04dc2480b40806113004f9c804e023560003404ee58001808000890800151025369003c04f05000600808e8d002df0800c0a19e800126651fc001e9a70b80030086eecf000138803c080011b015a80803c08004a30a9ea8823c034f3000360800a39001b74801c21ec7c0006080317f01a8208032080277f05773c804808002570180c4807c0b6fdc00300800fb300216c8030080063d00ea24803c0801cc9001c5c801808001e708002a1010ecd00601c46ac004e71aff00018022200001a08031a90015bc8016,
  0x8083ff003b6c829a08019b512916082160800989001774800a082d985000060800c080c17b0009d880aa01ee240192203170008e0805d6d00357c8018080024b080039700984d000608004ff0730f88012080038b00507c807e40c1e80096080d26100075c80b6077ec0000caca1680066086d8e50000bc801c9e130c008a080112d01617081349d3478007c0486f00002150f4c027a08003ad00f04883fe08001cf783d5480ac10c6440026293e48005202e35c0024080115900252c805646ee00001e0874d1100005c80100db27c0054062274001408027b3057874804e9e1848001e166b14002a029438000617df2c001608011c50062d08038080136707f70080e801aa9000c6cee74c0042080613900bb20800e08001bb08002f5048215006a080289f00aa708050082e4b3000530800a0805a8500069c80320804f19017b4881780800de51d5308800e0b939c0018,
  0x802fdb001704853c020aac0036022850008e4ebfc40096459228000808031f7094558803c080004306ea2080d20800347a5185c802235c7d8000808020ef0b9de8802a080510d02d694803a020ee0009608008cb2b6e0c80d4081aac50001dc806c097a7cf00001480701996a40096063a6800b460fa800080080007f2028808040039c0000260837e6100058480880800a7f0c5e5c8074080049d096c64803a080015b0782e8827e0800d3d017b24801608210b30002a0806e35e2340058081c60f001dc48044080550d000b0c829e0801f6702277080480801d21001a40804a080038b01384c80283e89bc001202d1f8008c08002b3030620805a1cd29c0082080090703bbf8804885b7380042084cceb0001a480260800445005f3880820b376c003e17f8b800b408002bd1176a080c008007c9148d6080d810a6b0001603edb4006e081079500020880160805e2d01677c8074,
  0x879bc0180218df4003a56abd0003e065404006c7f5a1c00460803db5000ff080aa266024004001d76c00140806f9b01c43c801863f73c0022027e40006015378000920c64c400ae08098e3000200800a0802141001c7480920801e170c696880100823f7700007881380800fef005a1880140800577480f70801609c59400121d19c000303188a000501d68c00064072d08044008372a90002d882ac01d32001320db82c00063a7bd0001c08004a9073f68803c0813847003300800c08009550116b88086082188f0000d4808208d00d3000018814c08254cf0001408046080312103861c805c1afb04002a08005515b00488030039808001c06045000140800dd3001018805ebedf6400500814c6f0001c4801002d99c002c080083f0225d4800a9b1600013a6a5c1c007cc72e4c005a0425a00066,
  0x48282800120800af11807048022d91760002604cb0400480800185080028304a06d00600800fb3288d7c80661e81b804020800d6901c2c480462cdc7800840803191001c2082c484de780018084bc2900013880080812d87003fe8802208040310004148008084cbbb00029c80243ae49c0046d4fc7001f4084bc1300003880420801cc9000b8c80060802b31014b18803a076a640006080014b08001a501a2f9001e0800683002f4c801a0802c23001748805a0809c9d005884801c0800c0711f19c81ce052f80002007b2c000a07ca70001460764a4005464781c0034080337f026724802c0800ed110b2b4805e08016d3083bb0802a4620cc026a09b39a700001881c8080127d15ab18810839f6a8002a10c44c001408000ef0800241132bd5000a0801bf701b3d8800e17c0fc002a1adf38002a0976ac006002527c00a208006fb1c8a90801c080438d012828805608003fb116b1c8324,
  0x801ec100a5488020036d58002208045530432e480780c5c7c003681a18800ec080064d35cbd08198081d5910002c0804208004b103033480c40c018c003c08013ff00144c8006080e62900087080120802f6f00285c80180802b6f00bc7c80140800b89032e34802e06c94800060246b400301834140038080207d00376c809640db9000fa0802bf90009cc80480800175080018d011545027608005a7b122e08360080085300dc208018080266500741080361374e400380825e430001c480240b66b4003c08055fd00031c80b8080084100b3f4801ab4ac70001004e75000d2080202703aa34809805966c0060080089f123a0c80062d99100036513a3400280800bc302c2d4807a0800e59579f4080480800cf71055308042025a24002a0800eb7002788801e084d67700024480900800137080017517191500b40e468c01a2080061f00b9d0808ab6b5fc001238f6880036088139b00006c8032,
  0x8023c90ab7048028081468d000324805c6c9e54000c0804a41006e54801c080017b26bac4805a543e4000180800b991d0130802401d53804b201f27400522ab64000327938ec02ca04763800d20808f59000af4800a08008270163b0808c0808f1d006f58805204c7ac0012080025f01755080f6d41a140014080c2e3003dac802808b0ea3000054801831f71c000608001f78332b0801a75ee3c00220800d3f0017b880060800445003d2c8066080042d01b0c0801e0801ac9193d348002034c000024bb30780030081c1ef0001a8868a02e06c00820f18c0003e3110cc003c51231400360811d0d001de0801608024af06f144802a0800f4746d0a0801208002f506b544806c2acf3c00660211380032113e2401b00802c3501b8bc80580800185015504808c056c5c0022080138100c8b8801e087c3e70000548054080ac1b001a9480141218c4000a,
  0xd213c007c1e9b4c000c1c86cc008c0802e8500c8e480100fcf6c00480804b590056dc809814717c001e083032b0004a8801c57fa50005c1de62800400ff0a8000e0808d850013b480a80804f49005834806408001150b9a3c81f208085f90002a080fc08007eb0f4a8880fe0802c5907cf04824a080077302ce98809008011a505f4a880800805281000b4880060800c310217c480beb9577000600800be12d3bd0801e88e984003c108ec4004e0800e71001aa0805a08139270000cc804808011f5002c3480560805da901b350801808074ab0131c0804e15d57c0060077c6c0126470b780012080337300085c825808092f300f9c4820208000e301fd4080120800a212d441c813240a658002a08000c7014dfc80440809d1500052480360806bef0002b0804c0800923c4297880cc08023ef000cc080200a4e0000720821deb00070c803408036d10411cc803c58113c00e0021a540018,
  0x8040b103798c8552036ba00104080144d023cf8804808146c5001df8802a03fc5c000a08000d304992080380806673010810800408001bb0501a8806077afd8000e0804325002c6c804001a19c005a0c76f80072080247909435c80024a8d30005408c68930000688052080008b05ed9480b6080100317e1d8808e08051e30004bc800e0a7680013c080026b02bab8800802c6680532042aec01160810c4f002d288292080373f00126c800208225070001408018081b3e90011f0801e0b710c00282038bc0006080058f0032288018086bb670000488062050fa40010180000d75f5dc8050080b9ad00533c8034070ddc00320805a2f01b4b880f4080009d0800407027d51003c0314280014080bc450004f0800408002a501f488816e04ab2c0008080161900467c80d2046aa8010679bb4c02ea0800985012458802808002a101597881ac019f700216080013906a51c80644a2a1c0038,
  0x80012500e73080180804fd90008408006027f3c002a0373200014082c773000988803c08fd4000b414b65800042f673000120800c418ecc44802613d9e00040080894d013f208068b9e07000369d8d3c001209dd000018074c90002e19a244015608010c9010ae8806c08009d91833f0809e0eedb4002a1d4520002a080885100a89480ac0800269006d44802c0820e0d0001ac805e188ca000d8080085917af9082129a60fc03ee080006d08001514da871001a14cd64000c14aca4000a0734d000d8080ad5d000420803e9d768c00d03859ec005c34e694000a2b19e80026080f13d000544804208004ff02b20880060ef72c00223b48280006084811f00030c802008a210f00005c80a850d58400364a221000280825b13000d808060080092fce9dc08062756d9c005e082f6bf000240817c083572b00054880e2,
  0x70d30008208002e7005934808485e21c00cc080013904e98480c80786dc009a080011b018fa8802003161800400800b4713e82880ec56d890001008000ad080018d034ad10086b46d6c007e08024850092188040065ad8060e0536cc011808057b50202448026093b8d700001080a22efd2c007e15fc700030087c5250000d08106080006d08000e3108bdd0008082e20500005c801608eff800140259400012563e1c002808003c702f31c80060802a83048cc0800e08013d50014848016080cf5f0008e8805a085226b00003c804e1e562800cc08e7caf000030802a66837c01400927f4002213b858007a0af65400460800aa9003c78813e08004450092dc80c008016390071ac802c08009f70fc08c8010088daa300003c8002080005305200080600802b6d0257c081621492b400e43edadc04c2197930000a0800a81a7703c80500cc55c000c080229d00931c803a,
  0xa9bac00b8082a96b00095480240822b8f00023480ea0283f8001a0802e370441d4801e03be78003c0803059003230801e4be884006a08045ef02148081020800cb94fcddc81460802db500907080cc08075d900f9e8822277816c0006080dd6900246880520811cf900135c801ec86f580026050cbc002867113c004a0801c5500c74880220434ac0020080025907880c804e32c078000c080007f2d3d408040081aa91000240803004ec6000d2083ae3700009c8080d30e1400e808001b705fed4815608000a72424c0801a08000e503d414807204614800420800949004aec803479967401981b2e5c00681402f4000a9365b80150080091d054b288360080728f0007c880cc0808f4b001ad080020d483c0084080adc3003b448012080011b106580800c3279c8000ab3da140032067df000064048640066256598000c0806b410071008078,
  0x8003374c49c4800e5cf888001e08010f3000fbc80400fb31c00c808032750006648124082ca370001a481100801f5100129485800815dbd0004ec815208016d9118e8080100801625067560802653a0bc00840801a050191448006081efc10019008022474f0c00140801e890016fc80100800c2f00495c804e288cd8001808001f70086b880da5bb2ec00221214d00018c63780002c0845979000038805a08638150001c48058080959b007bfc803c080013d0a97f4800c0262d4006008004939446c48020080031300592480d60808fef0002288050084bcbf00003881e67430ec000415cd1402ba08004a303a1e08340b61360004438d5780046080092bca44cc80123e9b08005a08034bb00102c804a0800edb059360804220155c000401cbfc00320f7f1000060800bb716b7dc8016091fe7b000018805a0800a1f005c4c832a0802f0b06a650807a080091d7b3934801801dfe40024,
  0x489fc801000460f8010205d2c40396807ac800620804e0500a75c8028080386500081c804a08035c30166f0800692a8140024235e8c006a08004c1005898807a2f82a40006180c28000408014cb0054c0804e0a599c004408045c700958c802446a23c00060d5a48001c020eb00090537cf00032afc114004e0819507000370812c080c595003ea8803c02aee0002a080206501f88c80280802485006c248048080138701a06484fa0824ea1001148831c0806c7d001d40806e03c8cc001c0811a13000324801402b60c001001e3cc002a0800ae700cd50807208006bb012c548054081d7f1000f9c8018045924000c0801ab9028aac8012080004f7ad7688060080061194e768800e0800dff19754c804e08035bf0092e0802a2e72fc002e05c1f000ae2bbef4003e6db568007808014e3004798806008000bf0800139016b990016165c3c00e4,
  0x9422890000388010080144d01f4e880380bfa6800468d27b400360c5dc00038d236b001da049054028808059e30237ac8066080160f13a5c0807e0806857011d64804008004fd012d8c80065564280044025af0004c080049d099828800e080020b01e7ac805a60afa8000a09c238f00000c804851c174000c08090fd00033c801a01c38800d2af9bec041e0a2f48000608009770021e4800e080933d0019708028080214913b480805a178d940168163164010406ac54015a24d8c000d8298ef000ba02f3dc000e080328d00080080240800b2d022858805a03ac64009010865c005a081cb430001f080545f8bc80052080024b4a62bc80c2080029500c0a08010029040000c0800da300b2c8801a0e7b74003c083214d00047c80ca081036d002c88805c080040f4f3310803a08019ed04b384809608001c100ef1081da06420c004a,
  0x8003d1080041b00e135001c080629b019f14805a08005db015d38809808d420900005880de08005e700be548054080bfe300a6ac867c19cfd40006080062f0150c0801e080569b006dd4801e2104c800380802e33004858801207d53400180800f07012e5c800a080ddc500033080240801b910227588006086d35b00006c80560807a4b00a2d0800c08001bb016c78801c0800265080030102e0e1002a08017bf0a76f4807408198e500052c819201ff4000c0080169700a840806a08001bb00af2c802a08009350061088032080115f003854801c5ebabc01eeaf05e001360810823003dbc81f40801da50026cc800a080072700a0388012080ed4100380480360802467011c2880c2445bf400100ac3440012034ce000321ca4040148080c88f00102c8104c0cb3c01ba08022250868b0806208005ad0049848046080980b002ee08026084a729000044808808007f701d6f480360803347004848804808204eb0015188014080986f0006e080160800c5b0a200c8056,
  0x80233304eccc804436b86c00ba435290015a079434019403eefc01e037408401d20802c6901a0d08008054700002a19528c001c1f824c006e0b4238001e430d6c002a38822800040800191527700800208107e7002224800c0837ab700004480240e74ac0084a4581c007c15c4a4006c1332cc000808014d5000e9c805802f154005a0811ce30026d08024124b1800d208028df001c2c809e080043f00a598800a080047f00ec1c809c0800c6175e40c802c2e4e6400fa19c470005608003cb08fe3c82e80800223080032b00891501a20809e8700069081920808f2d00054c80062677200182080013702b67c8088080009d291a4481561d86e000080800013080011b2c1911000a0829a9100021c804a0804db3001808803c080aba7001a30806c134c38004c08001b10087c080741da8d8001e0802a890006ec80460800b471309b0801a08007cd0924dc800c,
  0x804f85000f9080140819f6d00060880128cf2b4001c759144000e5e0190000609b8eeb000014800a080017f08002b3011851000ca37b08003c08125db002a60800608392cb0001d48020080028d0557bc801c100001390d5cc801e08001151c986080d4432358005a080222501b904808207620000c60843cc700041481860a627800560804b1f035b6c800a08d9caf000048805629485c0028080f22300021c80860801f910568a0817898b11004e0080085d005430803e0800a57001b44800c10fffc00acd266b400145af0bc006c0802e9300569c801232e6a000180c71b000d0019830003008001d3078c30800859cce0002a0708dc003c080715f0011bc8040039b94001a819520007836295000782d8d4000525df654000605b8f0002c0814dc7000178800a083eb21000594802a0825d11000930803c0800f170786d881280808365003db8805e,
  0x801bd710c42c80340802383002634801208013bb002da8801a4526740004080008308005cf03ce65003eb5dab00012087ffed00001c80ae08020fb0af7b080460bd96c00b002a55c03600bb7cc011806b484001e0800a2100cd98802031af08001e0813bdf000c7480100800b2d017fac807a1b6ab8002808035a10022c8809c0bf640000c1601e8013a08018c7003b8c80120800e2700ea7080c00b1e500060089435700005081f8378da0005a01cb2c001009683400120800277080031d01d5f9001e080089fac5b94807808001af08002dd0320350108096b4c009203caa800540432a0002e0800097080010d02b47d002408008bd0a9d3480360863fad00003080aa0808df70007fc80362ad75000100457b0002c8ebcf8000a1d57ac004808002f500dcd4803602329800480ed468003e080157f01f2bc8292897858016a083302300014c82b8080290300220481d2,
  0xccb70c0026322dc80022acb324001e080026bd8d0f8805a0802d9d0337a4800821b0540052079650004e08005bf128dcc800c080a43b000c84804e4870e00002080da290004b480046ec2d4001a1179a000100800139017340806879d690036a0815fcb00015c806008008271fbf54801808011a5097764800608069f70049e08078080092300aef08012080035f03f4ec805608003972322e080360892b2d00001c804c062d9c005c080013300d5d4803009362c0024080501d004edc80580802419010fec801e08004a303c7b080b00801f97001570807231f5dc032208011ab02d798804401c580003408001670762a8800ea72d3c008446ec7c00dc2dd3a4000e0800d13001fa0801e3e6f6c003a0800f0d0719108062080068500d73c80668ef0a000121a4c940154086989f00003c8444080062b02c0dc8048080810d00171c802698e2b000580672000026,
  0x15903001b008002e3005550805408260810000a8800608000f162712c808c01bb0c003c053c3c001e84b75000760e265c0128080207d0060ac804008111eb0002f4802010744400340a641c00120801b25000d9880441c1f2000520fd2b4004808020c306bebc802003e86c00d0427b54003e081d8e5000170807808056890260608024080a459001108800c093c800076080059f0058d4806e0800043149b28801208ddae300005c805e08000b503700883021df6cc0084086148d0000348114080a6910003ac827016172c0024bf8754001e0800907b6cec0807008411350001208030080f60b001e00804a0801b2302e804803a081169f001368807e0335ac006e080107934406080280abb10003834f9a000360800cc700214c800408012fd000eac8012080015d210048804e9928a4008413ee1c0014a056f403f008047cb02ae3c8046d488900036,
  0xcf4b98004c080042d007200800e0228c400288de2d4003c0e4b9400260800047080040914d9d100a0855ed0002a080cb0900072c807e0d70400002043cc4002241617800084d2208000a081690f0016a480e6b89918005a0822f4001e02d218001c080020b6c20a08036080db55000264808608003fd00a9a880ba177b8c004608005db117738803008000610c98b880120912af500003c801808143e10005f4817c080011901cbac82380800fd300a68c810a081a33b0000988064080280702ed7080b41ff9f8025a019f64001608000ad08004b1024469008ab973b40032a0c8500052027834010408001a305561c800a080004f04c5f0806208002a104f31c801c026004003808107ab000d3c80100800b23148854804808016f900572480b6082223d000068807220a704002a0800029080017b4a795100820801f3903708c8002087a8800ac03b73002fc7ec2a80244,
  0x80067f03b3f483720800e7500d89080180801d5d0009c080f0080011b121020802c08001b12fa548804208002b30650d4802408002e7074d4c801e17bd800018a9c21000040801b6b01fb1880141645a0002a08000b565e7e480a0080296f001374800e02d97000180800a7f00de40802a26839c007c0533c400320801d7d0038b0804ea33a9c0012080006705cb70824411bcc80264080028d3f1680830e080007f220c4c805e3be158000e080608500962c80760ce5e0001408039790175e8800c052d60000a08002a503630c8026080001d091000800c08022f7000ce88052080076d021e34800e08178e7000538804c5668b0000810b280001602df84000813e004017e0800067080041b073db90050080032900a13880060800059080013d0d5945000a1933680078358ab8003008024850166c8809c08020ff001800801402261800825e7484023608109790031d885e608016191c410c8002,
  0xa04b6000120800b99013bd48016080158f00bcd0806c08005a700dfc880485a274800860c9b5c04ba44eae800a41fece0000682012400280ffdbc0018080006d08000c70c68c5001a190220000a080f4c0074080652f00c5548010080018d047004802c0621a4003026252c001c0f40ec00d2a18dd00068088a21b000020812c08028db0006888178080062b47e1b880fe02d29c001c08011a7053dfc80021af7e00018080004304cf70802801abe00060080002f6bcd608170080016101f1c08012095af25000014802a080c6130003388024081ef83000380802e08008595f0afc8054080cd0900014480421b4098001857e058000204469c001c379dc4001e0800407030a5083c608008f942f4ec805a24c8d0001ab9b9b400160800907001f50800208002cf08002d70095bd004208006d9045358801c08000591b9cf080f2110fe4000a08200b30001688012,
  0x1b6600020080bdd10019a0808e080074504f7dc821808a86ef00002c8402081d7a10019d0816c08006fb0f2718811408084a900381080620800a8b046a5c803a543dc800128e5b04000ed49b2800a8080432500c878803c6a9ff00004363d08000e08009496ad50c803c08013ed0d6cac800401ec2400440f4cf400160dd3e800ba01e4a40002080003b0bd100801c08069c1002868800c080795d0013b08002082ec5b000074802802b74c0020082a0730008ec80941c5b94001e08000c50667f880aa080af75007da48190080016f0c788482b4080955d00649480360800125077bd0802ea6473c001a1c2aa0002a080c7a50054f4804e05c170013e0800313034aa48004142b24003c19f5840092022370000a080526d00bafc806008009fdc2bbb4800e772060009a08c8101000054815c06363c000808023f9003f4c81f601c3680002159d54002a,
  0x13830000206a1a4000460e8c140008c03514001e036f38007008127c90014888048d760880024080006108000b307f711004e05f97c005c0800ceb30bbdc843208030bf003e98803c24ce00000a080206900180c8024025224000804f79c007215a330000a0718ec004e080184d0a500080441c1078008205fbec00180ab53400245662d4001e081bddf0000c080020b6b0c001808001752674b4802e08056ad000690802c37f5e80040119418019e080013d09249c845e080009d08002c50281e1035a027d9c0156248b00002803dd1000020780ac00060b47a0000c081a2c90005c88004080004f7f908080080843795000070809c08009a3843958800a08005ad546c54800c080127103ebd4805a08014d50462a88018080061f0269b880360800551084ec4806610bd5000441fee48001605148c0030032994001e,
  0x802b3f00f4ec809e080020b792b20814401e6580052080012503defc800e080250108ca58800a08002f90154a480600f4884001e08021fb014d7880c6080151100b4cc800608002a508005e7006691001a08208790000d480d02ecf2c00ce4a870006220800185067b54802a08008410851888072080efe1001f14801a181af0001e080136d00f6048036094401d00003880060296e400dc378ad400661131a8009819e958004208000c7047cfc80180d68ac001c081e0cb000174801223359800902c9fb800080815c7d001af8808a0847e3d0001f4806c05cffc0196100001160b8b082a808002239895c0800403e088000208ca1590000648012c82ff000a20f4ed4001ecd19500012080074500c334803408069a300030c845e0870b7d000068804608000fb145f44800e0cb4a0000c03b108002408026290026c0800415f22800380823a1d000118800a0804cf100a53c805a,
  0xdabcdc00280802a8b000624803c2e11cc0068079a44002e0800df3001ad0808c0800f53002a888022080089b199c14801e51997800c208ab3c011a06d12000d20800137080017b04238d00f020983c0060058dcc001c0803a6d009c3c80423559e00128080b21300019083180803d1b016d60821c0803623066c288024080351d010de080223180b4000608012c10056d0801e04512c0006122a18000e0a258400340800517027aec801e02389800c6080083f019194802408017f50b3bbc80c608008e119f5d880b4062640023c132718000a08c04c0008c45f4400060801073000f588028080287504f39880fc080038b0467d083b60801ca3065cfc800a91eab000544e9bb8001a0801ff311abfc801208044fb049cd0805a0f43ac007c080016701c0ec80d41091fc006c0387bc0012085dd21000280804008000c5130800805a4a66dc00d8,
  0x80472f000e8880020810b6100277c807e03bfa8007e1bf794005a297088004e08019ab0033bc80060995f530000108036121e2c001c080060704194c80148a9b5c000415429c0018065fdc005c0817735000154805a0802089000fa0801207e75400049202a400840521dc003834d08c00480800f67192cac81ec03f08c007c0d0a64007e509d6000143f20d8009408237890007b0801a08020a10073e480041ad4a40014ae58f4006a3f034800141cc090005408033a3011018806a080a9eb0051b4807e1f3728002c08021970095e08052080016101674c8134083baef0000c48400080877700a0bc80f00a9a25d00000c83320811fc9000190805a03c80c003605c650001208329bd0003ec803a08006ad008e08800e1c75f4000a256fc80054080044300c840801a080131924c4b480540244e400520800dc709d440800e,
  0x8004a301fd6081660800a6f017a548264037a6400140800095080010d0b237d003ca0823c001213fca8003c0ee31000340800949373638802c08007b5861070805470c86800048333a00080238160008a08033cb000a1c80041d1f24001208087dd0009608002080011b08001911d3aed002a2050d8003009377801741dd4c0049008000ad026be0801a20f41c00243cdc9c001008fdd9900003c800c08788a100006c80320800a634f0d68804e080229100157c803a577bd8000e080ed1f00032c803a07465800023f725c00522703c000a80809995008cd081e608004190074c480146e9774002a028d48000a01da24000e0801b4f046b28803a98931c002608001676ce87880900423e80010087ac8000e080c461000454804e080428501dfc0801cb2f36800bc080025700c6b080700636f000180800dcd57db008042225204050a,
  0xbf0b0800180800647111258800e08017bf00203c8048080007112d43c801e7ab8e0009008001911a9e408006080149f2cb3fc80300a7884001609fee8003e08e5740024080cbff0005bc805e301ed800240850f8f0002a0803c080386f005568802a080a585005244802c081ba19000afc806a0800241074b08803c08001b1017250804e0804d59000e7c802433f47400bc481db4004e0b61e8030008041bf00086883ea088431d0000648012062b00009a08006230065dc800838629c00580800cc70b7864808c482fe400042501c400062f442000540847f7d0000d880060801ead023cf4804a080012500c9288084080b07d0060d08030080cf07000130813c08044bf006738804a08001bb08003a100ea45003a10ac70005a04824c001e080127d0a1040801e0800259019bcc806e08a456900002880040802c3505aea08168080159b048510836c0802e7f02b09880187844b80038080549d0005c8803c,
  0x84c8c7000044820808011a7115d3480120801b551400888002081799f001c9c802208001010a6620815851ecb00118080357d05004080600800907004500805c080118d1275c88022b7579c001e080048b0042a8801a080247904a77c804008006070041ac80185610cc002009fe0c003c080060d0027ec811a08001990800397017ac90196093e6f500000c823c6c58f400b408bf3210000148022080f08f003a088006081843100012c802008025cd0006ac8034080044f05ca3c80384908f4001e0545d80112112a04001808003df03c1d4801a8893400028095550009e0a3294000a08000831024e0800c1c70e8006c0800a758465d080c8080329f001ee0801c0806065000708803208006d9039724806c023e5400060801bbf0313a08006080079d0107fc8064080006760eb2c80963ed5a0008c022da800303f6a7801ae08016bd0012e4807443931c069a0801b3b07ecf0805a08050470004a48042,
  0x8b93ab00003c800208003550205a0801608006b90d99bc801e13372800ce080d2f1001b948022080089f0051d880300802dc706cbe8800208088cf00064c80e20abdb0003c080d483000618808003ba28003c0801475001c408054080139d004c88804c10ff800060171cc0007207aa54003c0800c070048b481040723c4008808024cd0c04bc80ce1e91f0021c08004e100a988822608000fb5722a482c40800c5f3ddae4800208000677198a0802a1000029080008329b5150006080082357fdc0800c0803c43001a1880300800f47524a388024080199302b28080607bc140001c9e4168006603b75400180800241022bcc803c08fd6c004e0812a850005e88042087d4f50001148056334498002e08b63ad0000b48080d328b4007e0800e8f0fdc10801004353000201958300082081e36d000ad482fa152d780026080085301179480fc08052c700439c8024092d361000014819e0a2790005a,
  0x80312700990c806c08e1f4001a11f0180090080107b1e1048808e08002ab0497dc80d20bb00800c608001cf0260dc80c2080123106dbf88082080233307386c8014080062f007cf481540827f4d0002dc8032213e60015008087710070c080840276c8003401f0b0002a08047870030b4808c08387950000ec8270080042512627481909fa44c000c4cbd8c000c11519400aa07ace000585aad7000a2080a673000f248200080050b07d02c80be9728d0004a0800347010214802e01a8800008080227500bad080281e43e0000645cb7c0024083f3af0000e480080bbcb4008a080017f021a488022af5084001217ba40003e1ae2ec019e1d69980046024864001a080068500b258824099ea580082080153701e12c8008080bd4f0005d48022080025f00def0804208002813ed504812608002f5233e2083020801b3b00a774818614e8700076,
  0x8006d90090c08024082ce9700010880302a16680002707bac001235d1f000580800eef0189c0801208000bf08008bd018dd5003201c5b8002492d1900270080aa15001030807c03ba18001e081f1ff0002f4808a080047f009df881da0800511003f6c800803233c006a0801a89010170800e122c9c002aa68040009a38a834000e36f3100024084c81d000058800a0800a81001ac48024083659b00036c80bc11a3ec006a26970000a2019c44001e08000650c73808030038be000246c8f280096606d440074080e2c90014b4820a0800d870085108100080118d284850803c0ef598012808231470001e880040827109000ea0803e0199c4000a08001cf08001e7018c91002c7e9f080006d7ea7404d808094b500fe4c808a03f5b80110080384700a118803408206650002a0801a078c7c001e08000590bd4d080340534a8000e03e0a4004c,
  0x81392d0014c081c2514504004e02266002b808069df009710801808023ad04ac80816808033830046908064a8454800bc0823cfb00041080ca0800985554e44806e65aa00001007bc60000c02ce9800022cc83400100800257006e1c80540801b470012e4800808f20c30000148052081ab33001de88012778a94001408009772fe93c800a242e0800de080031d08006f100897d001e01971000260800ef90045ec80523de9000096026e14000680ccb8004801a0b8000c040b60000208018b300c6bc80040a30fcf00000c8060100003d5f403c80c60800eed01f2a88026104014001c1e51240006080033b08c9b88078429a08006c12e250001e0802b130017048030add144005a08110c30005a0804808058a9001cb0804408002ef008cc880c0bf688802a6a147e40334db306c0018085113100006c803806f5a40004080299b027f3c8036,
  0x800089159f10808408024bb0012e8803052cd68002808000c1648f18805c080032b0800359014781006c08014cb040fe880bebc3ebc0002080771d000668800c379af0000a0d1b74005c5d3e84003a075f90005c080144500dee8801c080002b0800175785ee1003c08008e9005ef8806208007c93552dc80165cc3e80098c4a2580492080404500335c820e080017b0800269031e49000c0804d0f000b708066080011908001f7056eed000e0800377012da8801e3eb7e400160925e0003e33d48c004e08634a900002881ea0800a8b003264820a04fe60000c024b28000808000e5080030101d1f9004c085f42f000120802008013af000fa08018080127301f150800408076b70028f88002060bbc007008007d302877c805a093a7a7000030801453c1280016a01dcc00680835e550000448028060a7400deaf6c20004408171bb000328804c08010af021a80808697d4c4009004c28c00d008019b51c320c813a,
  0x32e380002a044964001a0800a7b0a2c28802e02deac000e080021d02db80801802a4700066215e84005814d21c00080a99fc0072089ba310000e080fabe347c015838a5e405280961e4016c080875b00d0a48080080025f0184ac8048c71bb40042024100002e080050b253c5c800608294bf000168808408dcf0008c0800e8700bac8803008678dd0000288022081ec47000c9c8008c95ccc001007bcfc002054806c0058083559f00078c80720800d694c4970802638f5f4001cb43e6400740c7e597000004806c080022d01ac2c80160d062000081026d000340801471000d68801e020bec0036062f40001e080782b003744800208005577e9a00803c081c40f000898805ebb9fec01164080a00364080036d00cdc883bad26954003808002410261c4800408802790000e480ea51caf8000c080006b080009515ae010008,
  0x8038dd02a6908006080718701b14480a408185e900113c8198086532700010483ac08000a308003df06cc3d00ae08336a7000468822407dcf0005808008a50065408030080044f0e00a0804808001fd080021d01cc51000c0804a87001f088042020dcc004a08008590026e0800608005570e13a4802a6fff40001204c664002208038e300ded8801a086d93d0000bc801008071fb00b10c800e36a5c80060063b98000a0800455338544809e0fe2d8008401ac300018080bdbb000ce08006610c7c0036137188014ec09c54028808000b31707b480c6458a90012e020fbc005208012712c4450810e080655f001bcc80a26c89100008088463700008080421d59f40036a4c3300046458304024e080058f02246880340800053179700805008024f700cfe080182d2bf00042080107b002564808a07f40800101e09a80074d3003000460800a49002cac80360800c25003bb8800c,
  0xd618c000a376950000e08160c90002b4802e080019901c45880480d096800080800377014f78802a01cf4c001208001916ca660804606543c001444f41c004608003d70655e080960808d41001d4c8008051b54011482935401cc0802225038c94813a52e3d00354080b4350002f882c4080035500ad00807c080254f0010988006064b9c00180800443012c6c8002318bc800280808e63002cb88014075910008a08013270072ac804ec56020000408123d9001ae880300b99b8004e080760300c33c806608000ef1b4e30800608214c90005f4803808005cb2000a48004cb580c000e49a99000dc71c538009e0801e01000c94802a08003d70053c880c00499d80046086304006c02b794000602f5c8001e08e5e730000548018080430f001764805a08283a3000198801e247224000209ff87100000880540865e63000130803411e428000c,
  0x80004f08000617953a9003e082d5c007c08022310137c480060801cb718bd488090b40d080006059e5c0084c5eddc002a08095f9001c50803873708000460d12a4001210ff50000cafb018002c16f7e0003609170e500001c802e4f9578026a08001c9080033700894d001a080349d00a030813008006cd02b650826a08013f320439c81bc08001d301d7b4807e022128003e03326c000c13a89c0012084fd690000b08100051e10005002b7b0002408005db08007cd0038394042080112700148c800412f54c000e020c20001e04e71c002a080002f2fb5708048081dd5f00008080100801d7b082b60802408002a10f6378806845d53801c803c86801de10161c0060080023b028ca4859008015f70f24748046c8adb000a2080229f00069c801a08600bb0000c880040522300030080003b9d18b0801408004a92b2ff88006080c6650041e480ca123b580032,
  0x4054c008a08002ab008b5880a0cdd32800ba5a11dc019a604c4000180801c3d0c5b1085ce080109311ff64802c02030c000412093c002424e40c003e0f75d000220335940042080add5000258808408006530795008032081c7e30008ec80300e5bdc003a08007e1045af88014080124106776080180490d00016080003504286480240f6d740194081a0b9000254801005f9c40036093c48d000018803208018a700496c8010af080c00620e7200008406407800640800397010ef08018180000b08000251c08010008080062f4164d0823a08cb9406603328e40102086427900014880580800281006a6880120800a61723054806662bf38001e0dfd0400123024180002080018d124bd48030067b440042022190002e080003508002f528f44d0072080051100543080428f2a6400325ac7d800160816475000264800c08030d700081c8036,
  0x353dc0006069b40005c8151b800c601f694029e080015b012fc080080801231413950802a047734000c2eaddc00060802a6b007e58809a09129c003008015650a7904801e080007f08003f106808900260802fd1044f44802ea2ce40000e04922c000a082c7190001508056080410b00153480dc064644001a023d980058080001f306558809008000590d9d888038080050919442880e809ea48021c08016cf02d2d086240edb2800140804c4b0005c080580803f8b0031b080980802acd056ce080468fec8c006c8889840020acbfbc000c0812b870014bc80122cff800024080046900f14880228ef53c0014110c3c004c0800cb900159c80061f79b800085d0c980034080008b01b51080383370c0001cc3b958005619a75c000a08003a12c46a880380808851007828800c08012230214c0804e0809d55000974801e0844bcd0000c88096,
  0x8021730248b8825a0ef9ec001c08799390000fc8002080d0c1000b388042082322500017c80307a9cec0108389b1c011403902c00ae080495500727081d40800fd11eed08809408016e50163208018bba43000505a18d000424a0b84001608002d72824e0802a08473cf00039c802608004eb4ed7c0801c08007db194508809608b02c0084087f69f00012c8036080e6ad0001c880300802b97091608805c08c51000d84877e002562cdf2400200b9bf400be08035ef0071e88320080467f0488c882da0284c400141960cc00120800049047b1880240806d390145708046080211300b85c805a0803b590133b0801e01a90400120823383000450801206d95c00266993200024080015d3d3b38800a2e97c400240800ae508fdcc804a080023b58ade8804008027350006788110110be804509b47a800d602ed940038168f4c002853cc4c0078,
  0x2ad07000dc080048b01bf78800c599160000e08003350109ac802e08002ef080033b01c909000208005cb1e36bc80161de5d80042053034001408006b907a864805208114bb002e988056085d7f100002c8024080ceed00073c803a08000c508e38080627b37ac001e080070901b5808054354f98007e080155f0024a48030088d17f00004c804c02157c00560e0498000c62ef60001c08001a395d558805c02501000703d8090010808050ef01494085160801541042144802a080007f91c8c0815208003710800419007c4d000c08019b51f3084800a08001c1423ed080380806faf00188080280800209022f50800e0620e4000c08005e700be848012093e49f000038800603aabc0016080038b045ba0803c0800c6d0053e8805008017f31768a880660822a2f000274801c08000490d8cfc80080800a3d002f9c802a31a420004e08006a327d76c8016080119b0ac0f880200800c95327ef880480a7517f000008805e1acd2401da,
  0xc39000036081195f0003248024050a9c00180800a1f1488fc803828c69c0004080008b02424c8032080052f009bc08060080095f042280801205480c006023270c009a01a4a8000c100006d77ba1080742855c80216080309100209c85b208004a300501880ba24e684000408a06c3000054808a080037308005cf0075a900120319ec000c08000b505184c800e0c09500012286b2c000609a840008408260c90001b8800a08015290a28dc80a8080d0990001748006071d780014088d2000047acb080090686d18001a0804ec1000f4480160eadf80012081668500039c80e00cac640028082a84d0006b4803c08008f5001efc80c69199200062611b54002248da8800a208022630014f486f8080624b0004e48018036ddc00280829de3000d2c801408007ed004124801edb2ec000240810c330005d8802a080a3d5000a3c809408001fd00f51c80e6,
  0x807f430033f48036028af80024080034701e050804e16d714002e032d78014002a0c8019808002a55faa8880ee080035b0deabc81b0c3a05c004e080017f00ba9080200daff00070080327b00651080600244500158080006d0c1f6080c40800d130254b8800c0c2dc0001a1631e4007808344e300007c8010085803f0001bc800804d54c001608018e5000fc0801401fda800061dc7d4007008006fb018fe4803c051da40002d0abd0009a01ea44010a025018039c0800907015bf080de080e1d1001d7481c00807b37004a6481be08001a50d082880180802fed00ffe88040080091d007368801a08103db000b3c80340de24c003008164e90000e4806e195a90000aca9ddc000c10ca34003e0a49097000008801c08000b308004190267f10020029ab000167bc41400060801e4d004e48801872cfd8007208021dd00327c802a0501900018,
  0x883c51000140801c5f11980014080f2db0011e08016080831b0007bc8068083f1b7000544804e08016b5001498800a0f8acc002408015b500cb4c804208008f5094b78803c0802f8102af90800608003f100b784806210f2a000280800a8142d9b080a4082dd800460800e8f00329480122221f8001e02f9f4004801cddc0006080352d0021008006080006d021a2c800e080035501aa38800408002f50444f0804e0db204001e0800d0f296418803608014e7000ccc801208000fb080017509ee3900f0a141c80020080adf90022a8803a302f04003c080031300adc48008080489701994c806408007cd211ca4820608041090024e882860805209001b3c806c55c97401688be42c002a0839851000210800608005ab0100a4805a01f1d0000208029690014ec800c287adc002401cffc0052ae27180020080026b08002d7026679001808009e301f23880dc5bc380005c080288104ddc88082080007f1de14c8050,
  0xa99048002a0ce0440042080029500c680800607ce04003610d97803c42c6b8000ce02f50401c6081997f0007c880bab1be2c005a74faf000140807b4f003118801808be08003008003fd05e7688040292968006008004a3470dd8803c081794d0003c0802608001f7383c848090097384001c080283d0199ec80020800347093758809608001670283e48010a05594003644bb6000300800cf115cc0080ea0800989001b2482583931ec0062a553180064067a10005c7c55480144080021d0800337006af1010e0800fe9000f7481920869d1f00005081180b8740007808000b5035430800c1e59e800140800ab500805080340800047041928800e01fe5c000a1b6b280024454170013e0800a490127ec800608062e900bd48805608000e90d8094806c131224008203a9200080080006708000c702756102c46ea808029a0793b40312,
  0xdb9a68004a0906fe50000348034080167515dd1c80b604766000b2085f23700003c83f6080094f004d1080ec08065210007588304080085d0351f080300800f47026430802685abf4002808007510a095c8056081999100120880460804ccd00276c801808008db0069e4801808005cb49e00c801a1b3c2800340819bdd000780800808000c508000e90a5ad1005a05418400e8080000d08002398337cd001216be28005a08000ad0151ec80200802159000a6480180b79ac004e07f438004e02ae2c001208327e5000548803608009e34d920480a008024430112bc8062cc32380166aacafc023408010bb012c54832608011591454f8801e0800f7f28b55c802a037078000a01b24c00020811a550004708058080c1e700960080320800119136b7c800a0804d81001ab8800c08002b3006d50802a08305dd00026480f007f08c0008d2c6bc00700302c40198152b2c00240331ec002c08053b9008d8c8012,
  0x7197a800320813ccd0001b48024237f4c01ea0282d8024e6dfdcc01f801d494011e801c30011c2f0588000c022120004c055de800504129b8001e080103f0136b480840f875c003a27231000120851ac001808000a708000b302534500240962449000024801a080210d00416080100802353004b008140060b80003011a0a000400800373c005a08032080116f02192c808e08000f1080027703f7e1023a0800e870f06b484161ac98000160864e4004208050470306f08032080259300164c8028085179900015c803c04b504002008065b9001b44802a08001679836b0802e2e9464001eaa40a80018083514d0002e8811008031f7000808806c33f470006c051ec8001c0e69400006098de1900000c806e0422f8005e0800b570013d480900801c4b1a757c8066c56df00032080a135002014802e475590000c08002e3541d888048,
  0x80df3d005fb08024ca13680004ae56400006095de4000c1e12b4002608011d7017a70803c0800c410ca0a88016080b8070019bc804408000f109ff74805a4ed8b0002802ec20000c08001bb00de1880304eb808000c276cf0001e080020b9cb4b4804e08002f5046668806e0800e4b4a5eac805a1000013732058c058080507101ed08800c05b860000e89313400eaa44790012c328468000c080007103070084420801e95006edc805408004c10090fc82100803bb902d98480200912dbf00004c804054d7dc00b008003fb178bec80d02910fc00027388b00018080009504ff40800a0800abd98625c8066367fe00080080391d00c920807008009eb040b00809e08069170002ec806a080083300fab0803808004fd040880800c0866e29000148802e0806b9f00aecc80600807f3100116480440800305023f0c804603373800020802cb70bad5480420812a87000d70819008014b1110fd0800c,
  0x8000ef0fbd6480120805cbf00e908800a0804d2703a164808a08002779406b08002080071f00b954804608001c12b37a080442089d800700815cb5000be88050080179b0134a8800602f1dc0060080061707b334816e0767f00426930a8400e2080082100e5e0805c02d0c800040520e0000608a263500003c802a08068b10003008074061708005e08067df0048cc80142618d4001008057b5000ffc801e3a372800060801645001434803608014e70013e0810485ebc800ca035bec00aa5c693000583831c0008695482400480805f990029b4802819b90c00080810a41000d64800a0800617003330806e101f9c003a08003f10041a0802a08d7bc038607960000ee0803277009dec800c08237ef0000e480440801ee3000bfc806439d8cc0002031af80030080534b00063880b408007d300bff0805a03a6e402e61798b0022a090bd40006,
  0xb10e000280f0630002c134258006068f528003608ad84000608003e500cec08054132218005e0809b1700020480a2080139f006d0880f6c0f3b4002c0807f8d002cfc800a080022327b040801e080015b032c64809602ff28008c2abec001c0151a40006611a48c0042042db0008c02c3a8054408003290096308038192460002406b55800121276ac001e08013270053a8809608012cd02e11480840805b2b0009c4803601a8e8001c8b7ca000240800cb592b9388020080007f07a1e8800a080033508004fd00657d00b408005275db934802c04543c001c04755c000c1c7fc40056049228000c6566f0001602be3c00083c45ac0066082112b000ad8807e162e0c000c0477f4001208003134fec508052088f191000024804807256400cc0801f510b9b1481c20bc2e0006e03e84c0024,
  0x44f3e0003c08041b700048880464e82d4005c081694900167c80125b39c0000408002f9004a588038384f28007008014bd006648807a08044f900040c805e08006d30045a8801802be480024080006b0381c0812c08021b5002e3880e6057f34041e08027b30e56e0806e080033b03680c802e2efbd80140071c1801c237b49c00100b4cfc0032aaff60005a1ac0ec0004080067f00adc4800e12ff8800340800a931aa2a080960806d2700086480420da250008c032258004e4e8bf40034080078d13f59c806e06dfd80012055c640064c74ba4005408000bf080023b05ecbd002608007bb0020a8803409ae3000380800397008000802a0807c1b0078148028019e24005408003a97011fc809e26922802ce950cf4004e5124c003900800653357960821233b38c002a7d62a800160801dd7004dac80440801d35001e7c802a,
  0x8012bf058eec80700800a3d038f048036080050b008e2080e4035b08001e07c32c004802d45c00060800b9345e3408018080023311f9708060080006d0294f0806c29c058003c38c88000180802e2d00111081e80800aed00f28081de94395c000e0866f970000388042080065502418480341e52bc00320806d730007a8802a546f04001c0800cf7004d1c809e0c0d9000340800313080958802056ab18030a0802a5f030bc48002080db170011f080ee4b7314004a0815835001be080180bfc300028080aa8d000c6080543116580030080019987bbf8808692c474001003a8cc00bc082297900010c8070227acc006609a09800240818eb7000240801e0800ac10380dc8018a598ac005609da980126089ac4b00003482fe080010d1213e080aa080f281001d0c80460800095082800800c08000fb00ef88806e0808885000adc80640815fd30001a481d00805d6700061c8042,
  0x85853b0002e0834e03803c001625df280048080015d147f7880241fd94000600801c4b009f00801408024fb000e18802808003e5dbba4880382bc6180094041f7000920bb49c0240080397d012ebc822e0801237038110801601a2d4003e0803929000fb8802e08035ef00066c800618bee0001e64d1fc001e0d1508001a3c57940028080033b017c6480806d28fc0034080637701fdc4819a08002f50446d8819c080011503d05080a2080156700c144800e080018d0800265022431003c08000c108002810306e9006a0803199001a34815e0805fb300035881800356f80112080039701293c8032080392f00aa20801c0803c010514c8803c3f0570001208445cd000054800e0802467067a90801c080006b080020b02104900a825ebe8002a080652f0211ec800e8c2d4800a608b31f700003c811007766c006c08016452859ec803c728c9c0366055e1000a29e5b14000a01eaf80056,
  0x8043c700757080840804ded00bd88819e08001cf080025703086d03a0029124002039b34400222f6c58001e08001a3778be4809c0801c09014c0480124da750003004c3b000684ac48000f60800cb3002d8c8120080033d0278d48070080065516e1448030506bec0066080294700bec88012080065b003fe4806ebd5338019201d90c00b208022850e79c0802c53a1a80010667ae800182feed80012080141b2f8f1480021ed5500052080071f4062b4804a2b2928001e0d96b400be08000971ce000803c0803fbf0184f8802c0802867004c7083dc01dbc8020c08005c9380ce0801206bd4c0010080a21300183c802492058c00064b93a800020802665001bac803c0d973c000c080a4c50034dc802808652090000fc803c98db64001a0812173000898801801c6780064080021d0078c08012291fcc004e080003b080010108b38100a20810189000144806e,
  0x3f549c001408022b701bd1c800c5effc400120d7218002e752cac007808006ad004d64801a0804bb5003ae88016080166f00a2fc805c920494000a04050000721b4ca4000e0332000052081362500039c805a0813507001b788038080038b0050788070080023900be98805a08019fd0c7a7c80320b0d4000120927ac00c612a7b0002e083a48300018c801a750800001c0800455258d6880560805cd1005e6c80d26b6e78021c25a5c004aa8b99f4009008fe6dd000044804c0a91c40006080055d095b9880b008000fb127f28803007680800049d54200062080a603002134800a0236b800800624680016021354002ab553a8002a0b6b2c00120803e770014d080020824bfb00020c800a142ab800120803aa90118a4808cb575cc0046045450004210ceb40048080049d059f4c800c08005ab218034801a,
  0x21f9c030e01c3100054253f88000615a2640006a02df00040217770001aa3e74c001801a29400120892fbf000058808a515b1c00640800257166494c01e0800d01016e9080263882140054082040d0006ec80600806d610017bc80820805e450003188002081ccd9000244806608003e508009070046890016080080f3d626c8008192d6c003c080049301058c80883a90d4005c080c80300017c80180ccde8b0000048088080211301b9cc80720a56a8001a0823327000dfc8016a00c68000c6afcb0000685aebc004e04c098005008011451daba8804608000650a064480ec080b3930004e4801c08a912900008481a44093bc014003a6ac008e0801fe1050fe8805a0809e0b00017480500802605002b6c81484a81dc04b208000b5022c0080281ab6b0000e0ae61c006a080ca7f000240801eb209a40024023424002608013c32af890800a,
  0x18141000500800337008930802208025b10b9e5c802c08000b5968a6480068fba98000408007e10f1740800e0800b890ab1dc80c408014a107f2cc800208010910e8558803002ef780018080051b0113d88030080292300e67880400438d8001215cd44005a080014b08003fb03a1d1006275e6bc01ea080033b00d27881b801b4b80004a6f8c0004a080254f006904804c388b6c00240807dfb0006cc800e08e6d49000010834c080165500a9f8806827adc800d2c3da8c01aa080062b0ed770802a04fe5c002208023030138d88032080138101286c804e0802a25023ba880c40801273002070805a0800977c6a794800608000d30a26308044081a3d10007d8806003cb08002a0800d8b66f6d4800a080150b1cc8c0801804c7d000300801bd1010350806e1ba7fc002a422000004e08009eb0c132481ea0800a7f00855081140318180180086f1d3000138806c06531000a808004b1d9464082ca,
  0x800239007c2080360800cf71005b4801e036a08003008003f1065b0880480863bdb000048802a099fcc00240800161056bbc804e1cb4b00006080153d16f914801a080026904a650801e0804e53019e7480e80b15f4003808023ad02c74480360a2b7ab00000880c6097cac001808049550019fc82a608bdbdd00002086540b7ce8002e24a1ac00201948e400520213d8003008008bf013d58803206b9a40054081c94005410cf54006408000b50137ac80060811abf0005d08032c878a4001203b6a80082080036d159bdc800c085704000606f360001476d5b8000a52dd84003008050e3001074803e0800c77008d68800a0800bb97f7cf480ea8aa26000380802c9f012d908144027aa8006408004ff01db20803609e6d4b00000c83620800a394b0ef08376080187d018eac812c06f48c008c08079b700ae4c80540815ea7001d8c802808071ef0007d48006,
  0x86ee0000603db6c001e06c5e8019e46d52c00e0a12e7c007c080003504a16c80da08042890014f080acb400d800240827d8b0001b0800608034bb0165b48498080da050003fc8050080648d00049c804e7451c80060080285d014be8806a29df9c000e080095503e528800450e0e0002408024df005f88800808001eb02bfd8804e08b83c3000014800c080faed00239c805a080132700da6080c008026d5007e20801808008dd00281082320800d13001824800c0819fc9000bac80420809397000810800e080526100065c801008030fd082344801e080141b011e0880502da9180060080094d0023d88100080232902a73882f0bc1c980286080028300ac74801a080014b06a4f880300aad680034100004943713080086465a0007008003c7b21400800608040b70024cc8014080221b06926c806407b69c003c0578dc00bc11863400ea08875b300004081ce080028147515480067b1498001c,
  0x80512300699c805608003fd00af18804c02bf200518242170027a17d65400181ca3c4000c080c3e9000204801e0800cbb25d088802c0daea0001008009231d478080083942d0002ec08214008c08016ed012fbc803c082715b000764801608004eb01fe7880e64eca3c000a11dac800de080048b0047ac803e05d94000b831f8900038070ca0000a08015171b47048024080035f047d9c8014034d14000c293084001e8ff4b8009408280450001e0807a083d70f00005c869c0800301014d94803a08a6f510000c0803c1da6180042081ff01000a5c800c0801709047874805a2bac280050080062b0693e88012035a1c002e08abc010000a880e608004ff012694807c08013df00b5d480509a21cc002a08001390db920800408f0880026c07c9c003c23912c00e81ea77c001a0805387013c90807008017a50b9850800608001b100e1e48042,
  0x4fd0ec001c08019c704cdc4802609e15bf00000880180800af102f3f88030083daad0001b880c610e854005e40a250032a080010f1d74a481c4080dd6900799c801806358c0046080221b013a58803c0800e750033c0805408002ef01c66880082029480022080049d097d948018080011b075294805008000ad080043f01f3e5005408091ed0005bc80c6293ec0014808f01150000308284080364d00405880160801a2d01092c804e2ceaa00044080b1f50021988034265ad0000c08000df08007e10179e9001a4c8efc001c35bdac013a08003730061d882f40800515004810815a0359f4000e0800251080036d014d41004608058bd00027c8060080219508eb9c804a08001010405e0804208002d7080032900d8bd00060801fe1002e90804e2b1d140004c9e9dc002a0800125214ab880360803b9f0048fc8020080715d001dec8004080004f080089f03324d000601f51800903a7c88005008139b5000c3880c604da6400b408046b100073c8100,
  0x801ea1018844802a0392480030043d78006c08084af0002f08084080ff070004d881080801a87001b68800408004ffa50090805a0807ce50008c4800e08005cb4167e0808a7d15cc02980822273000d8c82e8080143b1b7d0480480219e4015c0b966400720801c27001620801a0801ad5002764807c080006504362c80260812c1f001ce880661f0b040024080c4400460803f0b050f58820a1b72cc002c2510a4003616fcd0001008006490172b0801a02768c001210000494a0a68800c080110b0047e080160803ae103ab5480084a13d40030080e869000274800606ff9800601e10b8002a080d7a100016c805a03df70005a0805a6700029c810e1667e000c4081405d0013c88050070d480090020338030a041154001213c7a000ae08003df02a45c80080800bc30268548004080edfb002cac803808ff283000014803603aa50001008092ad0059108002,
  0x801c990fefa4804c08030670023dc80200801feb00d6b480480800737001ffc806a0800bfb746490800808398000b408022a306347884bc08013930c56208070081f64f0009c081f2081c579000564807a08004ff1191b88154144fc0000c54f738000e080071f0e3fb4802e0812e9f001cb0801408020fb001e9880e20810c33000b7c80140814e7300062c800a0801a6b02cad8802c0800a3d00fe50800a060fb400267c47d00070383070009e080005362d10480100824f7f000174803808016130050a4801208015f7011c00801c0802fa50071e880680817b5d000128802408399dd000050801808005516426808136080008b63c99c820c0804e3d0002fc81ae08f0b75000060845808009ad016b70808e080c0290047dc800c080013904c3448006080728f00087080b60835c1d000044806c0ce23400340e682c0038084e6170003a4803c08001512eeacc8028064704001e082a0a7000150801808004eb351d2080143fec9800160822b4700006c8038,
  0x8002dd0800305028e69000c01b8500120160f100114893888006008004cf045308803001b7580054203f600066086798b00016c801c23388c000292b94800100804c7f001c98804e02886c0056741b5000180807beb000340804c0482e80108080568005608007e11b7c3c8078024044014a080035b0b4da8801804ff78003c2390c000280800b9b0156f0801e063b34000c08004bd3308c480363047d000c6080cd970003cc83fe0802f410171b8801008005514ab2a8801e080d7cb001dc4802005417c000a080c325000918800c3bb860001e3c2d0c000647ede8002a0958a4003001ae8c005a09cbd0014a25416c000c145be40186080c5510001f8808c08000fb02cae080a808002330552d0801e86f54c005e2d6738000808018d9024e088034082c56700006080261a47ac002a080c9d9002180805a,
  0x8001df30410880548e76e0004c065aa801b23b5e0400520e53800230048da000e808071e101a7908006178434001808586c003804a53c000a066cf0004828000052e4700802c0317a800b4080e4170005c0805408bddd3000058808e0800095037e248186080044901fd108258082abe90003c0804a1a2d840036080e1e5003bc08010130fe0001a0802d1f0918d48036080022d9c74008024080033725afa8803006b07800900800815002db8800a0804787010e2481d408038ff00cc9c81680800c9d008bec83000ba5dc000208003f136bbb8801c0801543003ab0804a080390100050c80700801f510af4dc804a0a77b800540800043052ac080120c0134001221920800060818e4b0003948040077fdc000e0814b790014908060080a597000170801608001bb05283c80501862e4004812976c000a080012509ab60802008002ef22f720808808013af0013b08314,
  0x83219d00006481260818bcb00211080a848f02001f0059340001a768d9400120801675075748803a080fb3f00099c8018081d12b0000e4805a15cd50001807992000f2038c0c007603c270012e022894001e219698006c26ace0002a2f8a14005e1006ee90015f0816e58cadc028a0838f17000320801208092cb001024804c0800d0f066a8c80560800a8165a65880345ed7f001a601f5bc001008013070081248002080254f030ce080580800abdaf18b080180c5b80004a08109b7001ea4802208018b30064f881200806d2b00d18880662bae2c008c05057c003c0801cb50036d480100e8dc400380801b5500140c803608058d300f47080a63353040044080013902879c812a080046900412881440802ce1046da08038080da710004108022080d48d0083ac800e0805a1100283080640841ed50000a880f208033f105a94c825601c428001a080251306c67c801e,
  0x8005570077f880042000003080002ba2c00100149275a8001c08004c1009420802a0806c290040448038244ea4002a08812470000288058085cf800740801609014270810254c9c400dc4f7a840048087d68f00008480cc2b1b5c002a06bd78003209cff6d000014816c080016f08004e100c475007804c4f4014002543c0036080229f0279a083d6080010f35aa5c80440801367001a448016b81640004406e3a8001e0800515051aac801e0db7c0003c0800593009cc88004498fc000420a04bdb00000c80180843fd90000848116081e94d0008208136035dcc005c0800329080044500553500e2145ab8005c081e5b300154080661800007c8635c802e09dcf33000018805408002e70362d08026080021d008fd48004044fdc001e226560000e3ffa9c02520a30a0008208010c9003b348002c42fc8007c2c48a0001e465174003608c77b1000018802a08007b5096d448074,
  0x80020b7cb8588068081393100213880160814c5f0000b4803608008ef0139508056db3904004008e0cb1000054801401c57c00240d0cdc00760807d3900067880d8aec4f801800800a7b00820880de080743f0151bc80200985f4006008605dd0001c4805e034aa000021794dc01e4080fc01001bfc81dc088ea400c40818e710003fc80022016d0002408009a3031d48800c08027af05f2d0805a16759c0070080704f00c9b48012080374506100880b40801b550011d0806e080038b010ff480dc080132d0017ac81f2cf7d88003e0800a85057094801c094851d00000c805460afd40008080076d102c648076080051b37c2008024080107b58cd28808c0891a00150080016106d60081ec04145802a408016f9292aa080900f84c00038a1a9d00018860ea000520801a21026b1480140809167001294803a0800047080024117682100621d4944002208000f10800397036af900183918a80050,
  0x395e80014090fd000300800c910014f08094cdcf98001e80a12c000e080380b000bb0801e08069b500a234805808003e506695480d203ab60005a08062950007bc80780800047080028732a475002a3f5418002410f7a0001e08019b1168234800254272000040801945003fd88006cc5a24007802b1c4004e0800c0b0024c0814c0800d813ca8e8830a086f94001e71749800cc08005290771c081fa0800fb30f433c83040801a7b05eca480320ddea00048080020b0b7f108042098884006608039af001180800408daab90000188006022fec001e0802cef034cb080304cbf9000500b32f0003609f494000c080047f0099f4802e080006d080046303aa71008c08019ab0026488012080c37f001d2c8016088253d000078805408001cd0800295013141001a0d2e9c012a01c038005027c87801c230eadc00b802301c00c0080013305f934801e080023b06e9b88078,
  0xae79dc001e16de1000360fe624004c993c84009808012bf15094c84205f179c02dc051a040004083448300024c8012080009d04c5a8800839519800581349b8001e08006f70136d4800c0802f6f000a8c801292bce0000c0802a250081d88030080a18d0005888020080004f21efa88018088f78001c0800a61615900809e0800f0700f244800a0800071022830803201a75c00ea081285d00065881b6a5163c01240b9184008c0802dc701dc3c80d22f2798000a2b6824002465b7c4000c0801df507e3b480f09fb5a4000c08019b516b5f4801e0803b5f00f8a08018022cb0000c52c99800500800377b4ec688034082ecb5000b108020059d70003c08003a9182ed88004247dd000502d44f0004c08005b30063a8830207e9ec018c1483cc03960801a35000ef080fa081395d001a4c803208038ff004b58801e080032b00802c8022,
  0x88d70001a080348107d7bc802808001a5070e54803c1304ac006208027350a9750801846a4800028cb0910002408001cd23a0d880361e19bc0006080368b03195080180801b5911214080240800449007428807408065b900d0f0801c080006b1a9b98800c968040009008318c50004e0802452801800800801d4b000d28810c08018d7044ac0808a09eb44d00000c816a08018e5002878803499e8b0003225089400be08386c3000450803e6a4be4014401c5bc0354080035f1066fc80ee0eb3c8027608032b7003a2c80020805afb0006b88018020128001208003a912f8d480280917f4001e3c89b8004208003f125f6ec80360527b80014579a60001c08098dd0008e8803c6d5c9000780801d710e1f0080bc0805639007ad88004080006702d4808006097492500000c801808008ef006b34802a080006107f8308012080026b049adc80fc080180703111c801408013910044148060,
  0x5346c00026080099b0a7d34803c0804dcf000854802e0801cf3121e60801e082a3400a408002ef080062f00c695000416f884004e08cdc1300007880a808346ff000108800609932b3000024803801e4c4000408001d300b604803608007eb001cc880b609385fb00001480a2083464f0004a8822802b01802988daed800a201a6940014080050979e9c48034080dcbd0004a4803e0800c410df7188040034ed800e00819d2100012880d208008cb2dd51c800c080008908000a703411500ee0801d3f0061e08030080098f00a500808008005d1002600804008c880003c0801e4d00292880320c44ddf000004801e0803b71003238801c08014d5002c1080d208118cf004d9480120805803007de8802455ede0008a08002874ae92c80f2538418021c0817ad30012d0804c0807673000e88846a08001670e392c80040a5858300000c801223f1d8005c0291e00006080317f009c2c802208001c1008e508026080038b01879c803c0802b6f002464808e,
  0x803b21000ec08046080888500156c808608000ad0158f88006063f34001c0800071060e7c80c823315c0016080481d0410588006651bac004a0316580184123a800218080032b004670819c034e1800da080036d00430c800a01e81000d80824ec500006080540800cc70016c8824808002391544a88070722da8003c0511b00012117384006ea03010001026c31000060a6f5c004a076090001009d4d0000808508010001a0801c080078b00bbf8803208180170001048018031f7c016e90c428005208101bf003b94801a0888ca50000e0808e0800455029acc81220812dc100014081c0080bfa10009c083260eb34c001c0800989003fb48012097c98005405b8f0004e31c08c00140802fab000b9c812c08002091e84d48016b58cd800680fba280004084c7c9000090804e080cbd10001a4802a0278a0008008005275dcfa08190,
  0x3a694000a08004c1004e18800c0e09700030080048b6fa0b0801e08003fd0a1094801804b15c001208003132257e0808604fc840100080ca6900012c801e081a863000528801408046130039d0808e06626400960861d80024169aa00096080098f00d794803c0b50ec002c080092331669480780806c350051ec80c608005d51b2d0881d8080259701d868803c9cb7c0006e14ac8c0034080354106e19c80bc2fc4dc00340960e2500000c800827088c00160adbe0002c080aa4d004ec880a6080729500024c8150343974033c0831f8700027c811c03cb44001c01a4b4000c080ac7f001704801a0818b590003c880540935d8b000040802808001a30201308002030e5400243bfca40012080015105cc0080280803be300063080561076fc00820800f0b001200801a080058f162c2c81c2080215b06f608801608000fb01f88480da080addb000fc88018080074500f4b8803c,
  0x80035b2f956080103c9c00007808007131ea4d0801e081b67d000084801e08042dd01039880bc0803b450572e0810e27e74c000a080a0e500075080248b73e801820801b83008594812c0bbf363000004803a0358c800080800ed10139e8800a068f4c00bc09f73c000a1a7a08000c0803b7b00a0508030a41510001e080010f1deca4803e0819b170000c8826ec4f2cc03ea0800b2932047880060a664400440299540046081c7e30001f8801401d0000022084079300033c8066086010f00003080620800f0b00d0f4803408005fb13f044801a080607301405080640ca96800200800c0718b008801244cdac0022145b6000540800d8d5c36e880203e6ae8004e0802c9300118c801e08016550089208420051f20005a080465d00128c801008ad0e700003c803c03eb5c0314611a0400903c6764002e080067f0378908036081003f0000e48044091b9910000148120,
  0x15acc800c202e65400820aa160001e0803ad5000fcc80846b367c00660800b7b02d030801a03a0b400460800b117176f0802008003b900901080a011715000e01e1a5000180d1de000b45dd1480016080bf87000474804e08002bd08002c500b371004208026b3007614804a1d7398005208ba37700003c800e0ac4bad00000882da01a31c00c808085a5000c3480406fb4e400480801f1b0174e48032080698300046080764cc29c03bc080f1b700124c80be04ef00000608011a5002364802a0821ca300012080380801fff00ed5080a237e8e40040262c5c00c20cec68000acc4464002a04e480002a3d1664001a03d8580006080008b314e3c8004085240f00005480480262140098b5d3ec000a08003df00a8f08050109330022c8eb7380002080229f0040248030082ea8f0002fc80f6298ef8003012d6b80024,
  0x6f7d001902cbcb00098205780005e0800b9300174c82dc08234c70000b480bcd7b18c00160862a5300007880a4080c3cb0025a08022080453100048c80d808017e9093bf4811c02d4fc000c08001c902734480900c04c4003a0482b80008080151f001298803c0800277019640801e1ba6fc00049dc98c003002cbd4001208000ad03b9e8800e08019a90042c48012280e9800be0800bcb00d554814a08016e10352f8826c0801f9700db7081a2080008908000a369b965004a085817b0001588072080bde3000c7c810e4dca9801f80800f1711940880e408000f1279d40801e06feb40040bf8e6c0018080b947001794805a0813a69000ae0800c0802db3006e28800e0800f6b004f3c8076081d61d00018080120802795004c2c80362168700018080085105994080480804bbf009ab080360ab96c00e60838f230001488504242650006a080037100705c803808064210008d4801801fa5c000a,
  0x806f850009f0800e0805a010246c480220df2300008080008b08df4080480d2b50000c3716c8005a080900700301480100800d8b058764802c44ad9c005a027c28000614b784001808d921d00001c801e086107500004080180e09f0002e080ac5b0013148024220ac4003c050e7400de0c16f8020a7dd15c0290080122308276c80460800293080059f00c829001208009050d8984802a08007c303f4808008c36530000c1e255802160802ba502fe9480ee6c1ef000020201bc00ea0aa2d5f00000880d80801d530009c880a8080003b059c48804e2cda94000402ae1c003608000ad08004e1026b09000227df6c00640803e630037148072087f057000048801e080ee49005d9c80420800c77604b1880502aa1980040080006b05af1880260808c17001024803a081231f000bb880d20813b6d0003fc802a0802cff01ea20808008002e33acfa0800a080158f0016bc816251efe800bc,
  0x80e25b000fb881200804a230324b883dc080d01f001d10805a0800089186bf4803cbfb40400180800c2f0335c480060f8ef8006e9f6514005856625c020cb88a4c003408239110001bc800e080078d0039e0800a081484f000144803c104e5c005a588d20006e08009550246048088080359b0067ec810408da81500001c8108daa53c0004133d4c0008080062301c3548022058f8000120808e250012548044080033d6424cc800c08041ef00448c806002bc1c04025ac09800e208003a91c3fa4806c4fce6c003c080015bb68614800e08080a5002a68804201eacc0106080946300877880440dc45000660850fc002a080087103a4508012080430f02d85c801608476dd0000c08008082cf870003708004080033b0051d8805a0fb8d4003c02c814010808013af02ad4480de08006410c981082a00800cb93e1f30829a197b1403560800b9300551080100800df30248708060,
  0x22d4000020061ac0001208001851bfff480a0080144505a0e4804e01af40013427e43804b00865537000038800a08097b70009b4802a09ef70005a080248500a9ec804e0844d9b0000c08054080835300b4a8800207e40400300800a3d13e574802857189c001e080013308001f303832900320443840012557c6000180a59500120095ad000280800fa3040aa080060241a4008408001c10290048020081e63d000574802e068490001e2f874c002a0800b29013ce08014cd11580108080592100f27880820470c4010208008bd27ca2084263af974012015972c00bc08036cd000514803409c30c00081e24f4000a152070004e06cf3c0050080207d00f0f4801e08010390acd48800a0808fb90122f4805c09c3715000014801c660264008c08108f50001648016080258100a410809e019f5401560804937017318808415c46000fc,
  0x3c0dc00b4910f3c0228080047f064cb4837204886801da2d41a4000a08001c10a1c10800c9cb2380008080a1c500257880460800dff0039cc807208001d30193c8801208007cd2bb81c8030081c3730005c480189d773c006e0812805000278806405fe80005c08514e500008880a608060ad00dd048050116bc40022344178003c080013d0800335054de1003c276b28001e080137b1093ec80c609be2000080800119026390802208002690215c4802c0807db700083c80240800209015b0c8022661b48010e08000e50bc4fc841c08005d50039bc83061389c800101d40480078054678000808064db00d288800c06f4f0000a21096c00a436ace4018a0800089030360800201f8c4001c08001390110ac800203ec60000c083a1ad00026880d0046de8003e07cef400460506a0019835601000300800d79135b1080fcaadd68000c,
  0x8324c50000548236080d7d1003098801c0c91b0001414c228000c08047bf01a7708168058e8000406d4400003844f2f000280801b25002940800e0800eb7282acc8010080022d156fe48026047008002e0801433001164805a08de11f00001880080583280006080281f0469dc803c19bf8c003c06af9c00600802239007ba480fad94118004a01bc2c0028c35f94000c08010b1008994802008190fd000284806c08003d1d7c6d480ae080b91b003f58806c2bc220066603abec00160800f430410e880960801807126864805ccfed1c00cc21511c00fa080016f08003fb02c0e9003c551ac00020401c80000408001850c63a8801e080e61b0001ec800803031400420801aad00230880040800869009120804e0886c5f00003c80480801541000b3481200802add00fe4c800e080518f000428805402545000521d1b7c001e0800599003b1080200801087059230813e,
  0x60fac006a0686d0004a0872bdb00004480308e18f401fe0896c001266ea8cc00040800059108ce4800e08f2dbf0000108016080f76300636c805a946b3000ae06923400600801c2d00e99480560801cb7009ad880700812afd00094880080883880052089dd950000248110285d6402e20800119962830801c08005d500d8188012d16e14006608003e5178518800c5ac45000bc5d5cc802640820695000070801c08002a56279d880b40802e3f0008708032950f9c000c09087400c408031d5012204801e080189d012bd081b208039ef00e3fc8082025428002a080aaef008a6c8050119614002808024050049a48062080090508d6e0800a080069d65625c803e08041b7018e508028080001763dc808092083a03300035c803abec0c8000e27b27c00100800257100bcc80060560a0005a08098c9000a74814023f9e400580800a9900f714811446a6dc0330,
  0x31aa480024128a3000c8080055d05a160803a4f21d401680800b5d01a10c806e0805dc10010c0802a08055970082948046084670f0001208092081374d001694800a080058f15781880a408005cb003a6080540753380084080247d0048d0804e0801763000994807281cf70002e0800db71bae3c804a0801ea102edc0806a02e92c02340807f190007ec818e1be60801fc08000a308000b34bbd9100741e3d2800100828480032bff37400361b344800460801df50a97c4801423ecc4005e0806bbd001998819208016d91c03a480140602d400528e08d800020c05d40012081d71f0015b0804c080215b034188800e0801a05027a6480700fb0c4005608015f72ca5b08028d69200000eda44dc019e0897e8006a080076100ae3c826a081df990003008114080a651007998809c04026000620800b2300370480a6080a17d00117080560235cc0004080f7eb0024b4802c,
  0x8023dd000ae88040cbce9800240803059000ae08008048e30007660b3dc00020813d0b0000e080460c486c00c60c93d80018080006b025128803608006f10f9abc808c019c4c001808000e501c0248084364c4c000608000c701d3308202076e2405880800dd502295c8002b9e9780096047864007e8f1d9000de0802737026da480127bbf900004c8a4f80008082be430007a880540834fc300007080040822f2100013880562739dc0022d58b68001a081f03700011c802208002ef0eb80080b04f2da000580681900012083dea10000b48080080511700045480040806bff00ac2c803e0242c8005808034ff01426880242475300074026428018a08013ed04776c81320822b8300063081d608014e302daac804c0806689001374804e0801813001350803eca448c001609e8b2d000018803e0808ac700189480400810dff000174801a5b02880040,
  0x80043f03dc78801e0805dd70007848006070780001e15e0fc005808b7dc001a093057d00002080dc08322d900037884f8048378002a0801a4d003f3c80ba08396ad0003f0806608002f920d99c802a0e62b0006e0877a3100007c808a191ae000340801c450849d88002080128f00263c8006080025100b1f8801808011ef0c4498800a08002570325a4800e0d916800ea081b5ef0008e4800613dc1800360817015000d4c8006080cc9b0004f08028080008b047b20801a0abde40012abeab8003a0210fc002a07a4c0001a0800815002914803c0802ccb00289c81900800bf500525c802034358c006c080052f08ea8cc1004fb354032002f734043e083b1fb000460805267f7f4004e0800761003a20805408011c3003648801a08001a501381c801c08841c001a7eb038001001c728000c08626c5000120800c0806d0d001ed88012c1b84c001a080c6b90053508024,
  0x83d3af0002ec801605d01800240801ff313d76080a8020910000208011e7000dfc808e07d4900092080178d001e4481140804681000e4480940800dc73534cc836808af36f00007c806408d35f70000248008b73fec0010082265b000ffc8054837b04025a0800d3f03aa08800a028f74000808002f9017474805a24af0000b4080401b00120880ee08008c302b6ec803008ee3c002c03e7140076080a2bb005a78805a0800ec3006144801e12496800bc090ae39000010801e0809fe5001dbc80ca140820008630f6f400ee034938004e082b9a500012c800c080040f0352a4806208000df08005c9010181005a1654cc001e085bb0004ebc323c006a4f6020019a086d49500004c826802ae7c00024e515800ac080007f02cdc08056263b1c001e080003508001330553e9003408000b506d230801e080016103198c81ec6c5b5c0006080187d001b30800e080d9510002cc8036,
  0x1ce68001c08007791a1ae080422f9e5c01680800a310364a48086080177b230d80806c0806b0f000a288460084f2c5000078806204e92c00541e955c001608008bd69b67080265a6154002e561588002c088370000a81438c001490dc5400780800b572a73ac800c08012b909d7d481260801ead001e4080ca0801763005fdc803608000710270c080060805701010a7c803e500f18001c0800bcf07bc00805a08044650034bc8026080121d0e770080ba0350740036080545f0345a0802eb2b5640008186b8c002e6ba5b801bc080016f2c1f608240052020003c080028701066880860800449004ab4801e04072000e204fc8c002c0404ec03b8a0ffa400bc0801ad50a0f6c801c033e64002c30d4cc000408091f100042c8060080e675000fe4803808236150004c4805808006b9d166648038083d64b00007c801808202d50002d4800c08043a5006f04800c,
  0x800427003bb8801808018710808c8800e3763cc002409415c002808002e7004c14801a416870038a080010d56df4c817e080b1f5001f80803808083e9000cb08048080475100ed80800c1a1ef800100801ea114c9288086080141b001754804c08088a5001ca482e40223dc005a281968000a0849eaf00006c80960e51e80038190fd8001e15f4e400722f3048001608000ad8a215480a21bca080002d80fbc004603802800120f69fc0372061bf00012080189d0083948006080010f080020b017fa1001a0807e6b00020c80420803b9b0088b8800a06bdb400fc0808ecf00870c80060250500066080d2790002948032080019903fb60806408010af003c7880620800d210843048018082a21d000694804e08004811cdd388018060f58001c080078d01596080c808002b3005ed080c40801dc5006738815808001cf03fb98802a08055390007fc804c1ebc340014085bf850000648036,
  0x8000a3080045d045d990026080881f008e1c800a08001c1ce3bc880840803f41004a70800208077d50009f483c60800bb909dc6082d05a7e4000700806f3d01c9208060068b2000021296ac000c2fdee4006a08002390069908048171f60002c1699a80024080020b0db3808090080017b08006a300f7a1002208011a11b41ac801408006c504c2948142080074b03651080020802acd00091480c6080023b062020805808003013c3bd0800c0800071080016f027859001e228d14000c49f9d4005a05c13000485d91800044403f18026808004b1029d18840208004a9003e0481da0801073004ef080380807019000b00801c0800e57016f988008080a4570002a88036080050301ff9c805a082b98b000248805a082c3090006c4800a081d4170005108008087d4000600800b6f0fca00801e01afe40040080298703128480020a954000460800d4f02979c8122082f2df0002508046080010d080029303540d00063f07c800080802a7309bd388010,
  0x8007610773a8800414ec800024080242902cad8809e07d4140042080946d0006f880120809f6d002cbc80420805585003490830c11f5d800420819d29000304800a0abba000143670d8002208000ad080020b030385001841f2ec00e608007c9006b3880520af0d4007e9898380078081b30d00025880e62db28401a808000df08961c80a80271bc0012080f27700223881b237108c003a084960d0000c083ea0804ac303bf1c8044068144003c20d6dc000a057f180002db458c000a08245c30000c0800e5943ec005413bd1c000a080155f01a178800c19edb0002604bf440028099f34f00000c80aa08087c5002060800a01a90400120804f63000348808a44f604004a0802135000d0080580800dc7015db0806201d194004208003fb026a28815a07fc7402000801655001fdc801212dc70001266f70c00460391800054,
  0x8000c708000fb03fad50062080109300b8a0804c08adea50000188308080008b080015b05318900d2031dbc00120800167576170800408104ad0001c8800807dd98002ab553f40084081967b00034c805e080007fb57580803255af6c000a0804b1f016c68800c0caad00026080267b00b5e4803c0c1cc7500000480a6080fd670008a08182cb148403dc1cd034000c04bb04003c08004d50142bc802a4af94000260f49ac00a8049a6c001601cbd800087f973800340800101d33b00800e080bd61001244802808001fd00c9b4802c0803b59001ef4800aaea4b8002a085ce5700012c812008003cb01182c83604a7f9c000208042730009508018080096b0eefa08024080fc370003288022080006b1899548020082a0fb00062c8046080bd8f000258841c08016e50a1b9080100800053071a90800608027ef01614c8060aacae4004a3655700046080052700878481444d301c005c09b8fc001e,
  0x80041901c800805c0916c4d000038803a0802ff5087b4c808a08002098bc2c080d403074801b408006650071d08006088a81b00008480e4080330700116480920800c7707779881540800f17020b508032043de4031c0356ac006e080156b00ce4880ba7d1e8c004e06e3680036080098500217c801e976fa0001c29ac48000e0800bb938ae5c807e080b08d0048d0808e0802203003a148002080164f000dd0801c082a6af000d0880c60802e1f004efc8032085c2c7000028802a0f4924011e03151804b008006c5b31b88800208013bb04cf7c8018080c1e1007acc805a08008dd007ed0802808009a9002520803c0800c8319762880b408013df1d1cc08006284934005408010af00249c801e3786f0022e0a19ac00260e2a68000c08020ff15cdd0801e25708c002a08006470899008094080002b138a98808c1a53400012ad7a6400300800d1f019e948018083e5b500004c808201b6780012,
  0x591b00006008002410177408102081aba900022c82d618e5f000d8072fa000581ece10002a080fc410056648030972e34001208005f3003d68801241d66c004a08086c500c6a080ee080b8190001a480120808dad0004e0809808074e10018b080580800a8130ce40801808002e75ebed083f20199b4006c0809a2500094c800446c5cc0026080109d13978080100805dd3004320800208004bd083c0c8016080010007802fdc00006032f7c0098049304000a122910000eb20ab4004608006d9160548808c08004cf0319d081c60807c8b00a5548212447880038403dc18002e11dc0c000e08014b10010008054080add500686880c60800d5502777c807c5cfa5400060800d2d0054d8804e1ffbcc00060839f5900012080149830a8005e1801d400140806c3101ad34805a1a4860001e0ccd3c00100801fe100285c80620817fd10016c080a0,
  0x73b58801e81d7e98017e0800d3d0093b4800e0801f0f0021e08052c25c2c008c080139f003df480582c0454005c080360700f35c805814c3ac0056040ca00030080066550f90080060801a2309e98c8036413af800c4027f00005c0510b8005808002333e50c880660ed0e401223cfd4800ca0832a8900006c80e40800c1118359481380ae0cc00f208008bd0045e880600800c5f005de8802808018d903ce88806e08906c70000dc8046080007f021660803c080005308004070424c90048551898010408002bd898790815408000df031d8880c0054ca8015c24ae900020080085100af7080120e8ba4007880fa8c00701e900c000614a690000e08009d901d44c806c080543b00982481f60800a130070b08266138fd4004208001eb056000801808a91000480802485004c4080a008000ad014a00803c8a8478001e080074f003f84800c0800d1f07827c801a,
  0x3429000129d0ddc009e7beed0007808006df82b460800c08042530205a8800a081bae5000384800c08057a100095480b6080010f080033b00eb31004052df1000560be28c00360802fd100fb088034080003b080027706897100180f3a800050044e6000360800623680adc824a03a0e00114080100f009768802a080003b08001eb09138d003e02444800c609c9f4004c08044230464348036617028001208630af0001a480de1229e8005c084af950000408058595590035c08008c3001a48812a01fd4c005c705fec0034024954000e01ab48000609fcbc000408003fb0800685006895000c083b07700029480440813e010003c48060072194011e1083a801700800bb92f045880ea080890b00e864810006779400202c9d7c00466aa74800aa136fdc008ea39c980002080011508001f3037595007e02c8a8002808006530027d881020801d1b0045fc8006,
  0x805ed900bf9480143847fc00420800b2905c8f080d60801ec100075c801a0a8110001e02501c003a08007b500a1a0836008016a902aea0827e08000c70810c4801846af8400420800305014d70818a080035939af2c801408051a3000b8c804e08002ab012178806a0801aab035544829a0871d6100003080060800a61003714801e0372a8001408001f711972080a00809ce30001e0802c0d49c80010080875900052880020807105012514800c395354004e21b9b00024080154900681880a608013370d16f480b0074f54006c71cc74005a08011a10c163081c60492fc0002033b60002415b0f8016c08001b11a7f0082189b8bb00418080089ba958a0802a084381300003c803c08004cf592554802a273d8000443192280046998964000e09ef61900001080100801ba70d06b0802007631000460811d65000c5480303d05540018080263f0c825c800e08012370102288004,
  0x819859000ccc806c080021d0438b480140800e350051a4801e0def08005408148ff000130802808001e740f3e0803208446a50000ac803c08016f912616c80360806c59000dd880d826d18800ea08005950bc644800a082aae5000300803208000bf2a274c80700802a6d0022ec800e084a4cb0003e08094081cd9b0001c8802a0801b37000bdc801ed8a84800120577d400f808037c90024a480341cc4f400240801003554004824808099d70046fc81363f4ea8004213dd0c000c0801d231980848018080010702e6d4806808010f14de634824462f4fc01dc7b011c00f6081450300136080700800e1d21d38080080edcb0004608004bd63ec64806609d84e300001880020800a9f50156c80280800a9900339c801407f694004e50830000940806949000528802a08051170234e4800808004250165bc802a0800377069560809408000b31ba8788054080109300a1d0801a08140d100292c801c372f3c000c019dac0018,
  0x800a6708b3ac802a0823417000488801c08112f900012080320801951003064805408164e900124c804e4e04a8004e4f590400dc60788400f22768c0000cb1ff880010080041900cc1880b6071a5c000c04405400940800bcb01dde480e602bb10027043ca90035a0800f6710b4c4806a0294480054080063d003a80800808a250001608b682b00008480083f6f74009a024c0000060ced9c006e05eb28007c081930f000120807208004cf021a1480380803be10004fc803012e1c4000a9f60480012080043f0d569c801e0800409055a28800c082451b000120808c04647800c408015671242c080900653a0002a2a747c002608004ff008c80800608051f500130c805208000e910b030807208000d303f42c808a4e7f0800de0821b4b000d2c85d0080036d004ee4801a0805e1b016f4880540e0620001201facc0022160bd80012,
  0x8025d9003048800c080029508003b3013711001a04811c00480234ec000a080222b01f338803c0720600072065f4c009c08002e7085df486360800065080008910f06900122bc6ec008c0f9e9c0016080016f00f87080d2080eab300111c802c0b8938d00000480221d6df0002c080139f007e98803c0800ffd0292a0803ca40158000608001017a54d48060080c93700034c807664143000a8196fe000260802221000a4c800c080179b17a6c48048380f440016281280008a08f84400380bb0ae900000480600801c271234f48012127b5800067926f4000c0806fb5000d0c802a08024df033460801e8cb564002a6d46900148081439f0004808222081c88300179484d410f974014a01aa0000bc081393f0039b88012082065100033480220837f7f00006080060802b4f00837c80846f47c4000208133bb0000b8801e08921d70000c48022aec8e80024080102b01c8c0804a,
  0x8dc300012add54c001a034ca80060605f380042305da400300983a4003c0800955002384802a0554d80012645ea4000a08000e501b630807a0800be9025f6c80169597900024080a6990005e8809202aab400180c905c00d276c97000702cd7b0002608010c9042db480060802cdb002c48801e08034bb00bfd48042340288039cb198c0006a080010d0bb74c809008a878b000054806c080064d00302480663d2198015e080045500595c80b806494401dc080047f09e8e48004080d51300255c8032b8c6b8002a5117ec00a8081427f0006ac800c08048130044848064080616f000ec4801e08003d701489880180814ee50000d8803820ab980090080017b04299880460800a7b01ab5c806e0801c1300ab1080060811bc30014b4807008015c11ee19c8032163a20001c080269b0009d8802001dd380034082678b0005408006080238302c5748096,
  0x8000e506a8d4800a0801471106050802a08010a5021c848056080259d001f908016063564006605a828009008000b5069f18819419dc90002e0800af10dc47c8264335d24002c0253fc0082c9ef10001a080a49b00017c805e1da72000060482c400327a75b000cc08095e9003a78803c080307d022c60803a0800d5500384c801208008413c1ab8808c39247003b808022a3038ac080b015fe20001608001a33d7cdc808a080059f3d686080cc26c2c800c808000c109f6688006082654f000b74800c0868ce10000648018087d8f10000c4804c080d661000f3c802056a74c003a08001330cd2a8803208032630015048094263c4c01ce08013370020d081d04c9b100046082225f0002ac800e03f5c8001e84455c0048080044f014ec4807035e674015e08039790245808352aee54401ce0800469a6f74080180800d2b2124f08038089bc6b000020801c08c7ccf000048800c,
  0x8003fd080098f0038e900f21c20440022080013302e530815eb20684003607e2c800be65a21c001408012c1003e5c805a2eb890004808050930009e080401a2c20003c08000e5052578808c080150b28db90804c0490f8001202a50400b4080860900a2cc81985841fc01fe08000e998f1c0822808023bf0027308042080033d775224801a0800287ce987880ae0e2cb40006cccfd0003a0800bf5073a94801a166178005a080a6f100019c802408089390034348010080780700a974802c070ccc002e0422e800f80e1bc800b823d108030e08000a744a59c8198047954000a4e1c380014081a00500049080640801ff3002e38800c08395b300009080800a3a50001c0fb0b8000e084697f0000d481e0190774018408019cf07fcbc800808382330003d4803c45667c000a081d080048ad2db800a205663400561590c8011a,
  0x2b843800066dc614001208014450176e880440800b9b0a46008076080c395001b9c800208025310028f080480839b5d0003808010080353b000ae0800202b8a4005e0239a0002611b76c0006214c480004135540000c0801a87007c988054034680008c080086900297880960fa454020804b8940056180000ba35f808060080240b007e4080fa0805047003cb4814401b474018c08000fb1de5fc810e08077e10004b080ea080151102b3148102081d98011a0875c6d000054804408388930001e4801208005bf028d488036085bc2100016c801205484800841fd840001e1b800c003633c928000a029afc003209d8e000221cce6c001448af84007008016bd152d84818c08008cb00e31c80320800397740f6880760805213034b24806008004a301b6b484dc081060100173c8024080018d01388c8018112774003408000c70cdb5480d408025d901ca9c800a,
  0x254e48005e088d8bd00009c80660801ab900a710802c760b68004608137a100108c80021dfa8800e4080771b00bda0819602e08c00563d6288001e085d48700008c80ea080018d08004cf00a299006c087076300002081ce0810ccd0014a481020ae44002380803ff10004b0806c319d28001803d78801ce0801bd90010448030080201b0022a48002081484f00053880045c91c0003c08000652b0338801801c848001e546ccc003e0c63a00046081cb190002dc8044135224001608056ad0033608024086297700007880321e035c001c0815fd7000204804a080181d001b38807e4b27140048074cd4004860f91c00780497e4019203a46805560800223018f2482460801a2d05a6c0806208073e7003d7c802a0800acf751e68801608003d10266648006080013708001cd04a791003208f4591000014801208015b50f9d78802444a860007c4db008001a1171e4005e,
  0x80021d03f98480060806863004650800c353688002a080360500500482fc2ababc02b2080193305ebf880040800083021d20808a0800bfb24dac4803e0800125080058100c4f1001e0802da1001924801c080017512b9ac80120821535000588800c9a93e0005003a0c0001608006530144cc800689a228002008040f7041b18802808000a3015b58803c0801afb109500803601ec8400180800623123ccc807e2d0738000803ecc800be0f54cc000c0802dc7001d0480780873b8300002480b00804dfb002134800c0b7eab1000004801c0805135001e3c800ea70ed8003cd34dd000e2b7db6c001808031c301385482ba0804109000d1881c008000ad03838882fc080003d20acd0808808000710268e0800c0800b23015ee8806e0800f47076a9c800a4f4118000c0800517019380800608001bb00ff3c802c0804db302f3bc80240800955035e94800409ea5400300c66b40080297dcc0076080062b1ad7808014,
  0x8dd03500006880161585ec00204d5b74001c0800f59052a94800e137728013e9361f4003a1be74801020802ff90089f4802a08421a90001e08026083073d00074c83ae3b175801860916b0300001480fc365ecc00c40802dc503f11480ec08002a1031bd4801838c75c000408066c501b2ac8012085127b000168803208001a3023a64c0280803b1b011f948008086fe9f00004c802809147c0002080300d0477208004080024102c1a8804a08002ef1467a48066048c880052080015d00bbec802409ebdc100000c80420827bdb0000d8809001a9880162b93cf400f008098dd0014f481c43106fc0006049930007002ea1000384836a0017803ab9001820344540294080198108848c804e080014b06fcb8802203e9ac00320800923150380800c02dd88004008007ed0b7fd880960889f39000084801e080260f05ad80803608029e300fabc80083f18940004,
  0x86c0cd000058802e08028670005dc80080f4f9400360803bcb01e5b0803408007c949417880aa05b834000a08001df009b40801e08009711b1efc80120301e000080800137027bf080461113540014920edc004e0800d0f12aa8083e22ee6e40128080701f004c948036080a907000400802e03801c00060800283361518804e0655ec00440800af3003c64809a3d164002180800edb0084d0806606d49c008808000df032274807208001cd01209080020c64dc7000004805a081408300245880365820f4005e08001c10a28d08020073a9000120800a6f0041bc8052279c48005406114000245420e80006129954003c0808b09007f4486560800e21001538809608949e700002c8042080035500d4188028026f28004208001cf01d97c8050081b7bb000f448022080014b01f32080020808a85001a54803a082800d000be880240800607003c6080600801ead0010e080aa080077300a49c8012,
  0x601c6c006c0c5f005000004802a080062b20992080a6080049d014d0c800e08014e31f4f38801c04fbc00020080d5590052008064080004f09cd68c0ba0800a850abe648026080f79d000538800a080038b00426c806008005035f81948012080044f0a5d80802446b1c8005608005ad090b24800608047170179808078023f50008a25fdec00720800db7074a28810c178680021e4fddac005a08009a300355080242f83a802ca0800257011b04813808252110002ec8060080024108005d10062fd01540eee6c0008050644005a01cbf8007008000830800853029569004e4ed62c001a08059d1002a688004080010f08002f501b661002a08018770025bc805a0801e890118c8800c08029ab002040804208000ad08001a301635d001808046cf00071480380800e8f002764801e04dfe000660800f5303d66c804e0800cf105c938828e0b6b9c01900800d81004734808a08019cf017ef8802a080166f00522c802a08001750a3f8080cc09cc2cd0000188380,
  0x80059523e32c807408056b1000e2480220800ac122618880923815e400fc0967fc013ca3ba8c00560927c800042131b0001a02068c000408019c7001c14801a08000bf021a60800a0800acf05220c8024082029f0005dc804e0ffd0804f8080090701ee8881a608050c900fddc80fc05c3240010084fe2b0000b48036082101d0001f880120cab3c00266bf198000408aefcb000030802c0801db700ae28804c158640006e08057e500092c80f60257d80102935dec000a081bb95000de080500804eb5000a4080541328a800640800ae5008cd0801a06ba2c00480807295007864802208036cd07135880f0019ff8005a080260b005a248024080c7190009248032080678100c05881da02a61c01502eca5c001608ea1b1000048804e08008bf042c8480263447e00028080696b009ed086a804860000140807b9b00371880123f58f4000a0c31e0004a,
  0x80433900124480106664a4005c080d9ff000154804642d03800800800fef00ed68802810ba68002c01f6100030080483d03e990806408000839473e8800e0802405000ecc80400de7d400500890d7900002c808803969c0042080391d00043880a40802fed00083083f0db269000100e715003ec083b6e90001a8801633ba3c00241c7244002a080da050007b08032d285e4006a0850dc70001f8801e57567c000c5c40cc00207aad3400c44c0b2400185e6614001208005d50164b8800c0801b2f09fdb0802076019000047a02c8003804a978006a0800335005ab480364f77a8000e08072b300836c8010081f85f0005ac803608018c11dc4908020c01bb0002808019fd0104a080c00803b2100cf60803008010e7001680800e4f9edc002403247400040804903000f0c8042080650b0020d0808a0801a87001134803c2aa77c0060,
  0x80009d654834808014f1d4004201df48005804e978008a0800265080057700bf7d002a0802ab900e4f083e6153ac40148080ee670010ec80380800a7f0015ec802e0807a15008c28800202eb7c00c008137110001dc8004080189d03b274807a0801003014d98807c0801069001a708014080028318d448805a0801b41000a948012064990015608060c008203300000ba17f64c008c0802417004f4c80c0604ff400061651d8005e3527c4001a1704b80004080038b015150803e0ffc8c00880800c950017ac82d20800b3f00e3c0801604268400380a6f54006c0a92ec017e18f33001920807c8100dcd48060247f14028a08394750000e8802808000c51368d8801e7040ac00560404e000420549d4007203b5e8001c03a380000c0f1f08001a0800d0f05452480820c25b00036080016108002cf04631500080802429000b24803c,
  0x8006f10931f880904102c801280800dff0027688148081705300031880740800283028f908004097233100001880240800067026b80802a08000e5bcdb948050bb9b940018080253106100480600b0b1c0106180000da01c10809e080481d03fb7480160814b19000be8803805cc78007008205c3000168800e08087bb0048c480760800cfb1d553080f008000c10c0ed08084115668000e20260c009c4523d401e0080085904c75480242f99b4026a1e4688020a0818125000514801c08001b795ada480b40800e750be02c801809d143100000c800c0bb20c009608002c500921080620800b9b311aec802e08001c9120e70800608039a1000504807e085800d00007880980801ca3035018801077ef38003608006bb67590c8030080073718a2cc81ca0d214800d6738ce4001a080220f00d6e8800c01bbc0007008000670a0c20800c317508004489bdc000060804a89011c14805e08005ad00328880c6,
  0x8038e105a0e88004080006707f7d080080847daf0000a0801c0a6d2800380805d79021328801c080220900138080240804be5000978803e080160927d88c80040827e8d000414800819abe40064020f7c00982647840018080b28b0003f481860804ed7009e30802408018d7000e08804ebd7e040082956a48005c3255d0003009f4100046455ab400aa0806e8100bcf0801c080028708003c70064c900aa94869406e208003fb00894080301af9a000089dee30006008032c90009d08058080033b0080a08006080018538064c803220b8d0002e080122b0264fc81500a76ac00320830257000050801e080112d01384480540dd53c00060ecae000a0080011508004cf0324610030384300003e1ceb84000a0804e35022830803c4d4b5800203f1f48000c08030710083608028084f7470002108050080416b0051708118ca8a8000bc08027ef00eb48811e4c6c2c038a,
  0x8007270021e08070080fe690003c080120804efb0003248024098e83d00000c8008080035f0207d480160804adb024d688054496ad000840801aad0631c880c60457d400840fcabc00140800049042fa4803608009f5013ac0801e01a05c00426c2500009a2c7f8400360808e1f00dc2083a49477f80352379e0c01163355d8000601d834004e0276e00046019d1c003008007d3ae7554800c38cba40024a5363c000e08004b1072f58803c0840ec1000040801008140570019e0800e081ea6f00070c8084080d015000a7c8078c67d240030039fc4008e0426f00024080035502785880a4081cc25000680804e1f25440082080058137962080380803eb9004670813609e394000e968308000a0872cb900009c80745a8b04002805b71c0054080019108001f300cfb5030027fc5401fe080066500f078840808007270061c88020b5bda80018,
  0x800e2100421884281305e8001008001850096788084080006d183150808a08019970747fc831811657400327d4ff8009c148510001e465e1400426912b0007251fba4000c15214c001c157ca4001ead86e000c208001fd040b4c800c07eeec00100800a6300873c80300801e89000894801e0bfc58002a080006102d21c801218d4d0002a080049300ca44803e08039230025c0801008004c7500b20805a0d7a0c0032080cdc1000bd8801e080616f0003c4800a0800a8b00157880f0047598008c3d5d4000de0325dc00580824fe300045c811c14017404de08005b3074ca08048cba750003c04bbb8002603536c008408026ad08cd34801609abd800060802c39000ffc802a4df8c800a408001b10184f0801854f200002202a3fc00121c9ff8008a08001af011ed48024189fe40008a322840006,
  0x750c4007208037070165e8801c1beb8000300800eef001e608002081cded00175c801e08004632402208012184e4c00102c994c00120996aa500001880022052dc003a080023301f800804808022ed0030f0804a01ef2c018008023bf001fb4801002ee6c002a10e7f800145891c0003c35801800dc08f610005a08ae86500003c80661e4e9000500803b9b00125081900801a870bbdd08116075db4042608d41f10000688096215dac001610800000143393080064073bf0000608085b70007448030081d72b00035480020801f7b003020801201e64c001608006f13d7bb080ae096e7c01820800581010c708022065d84000e0804bf70404b0801e0688b4000608006650a68e880580801d0902f53880120801b59000c6c806801decc00060806e77000208801c15d860005408014b1001398808a08005c914d4bc80120800f0d0b4180800c,
  0x82494f0001ec80440804bb302191c802802853c000e08009a303b9e0800451ca08000c08002dd06ae0080020f596c007816bf74009c08b15ff0000448036031dc800100802813074778801a02209400d00800dc902cfac803810bed4003c093694004008012c100d0ec8074021844082608001fd00d3f88006c2f484003e3bab90001e02dd24009c080017b080064d00f91d000c080009d5298ec801c080038b6a413c80180806d5d001bcc800208039e5001fa8809a080096b0035dc80381b390400040217740020416cd400340800c0b99570c802a0804d9b0094b0807e080107901ce6c8032481bb000400dbf30001a02d10400040802c170007d48050081284d000434805e0800869010308802a080014b00acbc805c08f1bc00420319a806c43935a0007201d24400560800407015b3080ac08d20a3000048800c080078d065fa0808a0d626c0038,
  0x8004d50047dc800208015c102057080a608004cf00da34804808407c50000cc80aa100001d46420080dc08095cf0005e8803c0800af30113d08032080636d002e4c803a05c7d8001808af5df00001880e00a01413000008804c0af8f000600800e6b5da4d081765a6de40256051b28002008006f700297883d865d898003408006072d0b40808608023350013fc805e08002b3007578801a5d079c002808006a3002d0c805a0833c010000c0802609409c001008001d300cc6c80020800371005050804008044590238b08026080033d04ccdc80a808021c70229ac801608000e3020718803808511800ba465a940030020564007093413400081ad28c000a080443b002f408006082cba300009c800c02ee3c006c0800445099414800c01f37401020802c770669a880982a1c78068e04835401f4a023ac00c0080df2b000104800a08013eb00b5e0803608889c90000548026080db110010e8800a,
  0x8058dc005406e31400ca0822a750000d88006080001f080069d0b48ad002c06d27400360800a9f0a8a588040080b947001398803299019400301781e4000408001cf00f444800e08001b1044a4080040805053004c388078b94bb800fc528f30017c53cc48013e0800f2911ac0480ca080181d006f48807e08016252bfaac805008005f3008da4822880851c011e0802c2300b6a0807e0b343c00b00800c890d3b1c8082545c40000808000430800329082e710010080782b002250804a049d3c00dc0810aa500017480c80812b990001848022273ab0001e08025e100933c805a080011503f90080060800e2100d26c80380805f7b001a44802e080030119c788803e08018070e7d7c802e0cf51001f40800593228398802467bc20026808000f104e93083b008000a30194f080040800bb7026268807a080848b0003ac807804cc34006c08020ed003dfc801616620000020852dd500004480529431880012,
  0x5eb260000a08016092ccd54803c28ec240008194d94000a08000c52a38708050080219707837080460800517036f24801e08006f7005b6880628021440006080031332b34880060810d0f0001548016080030135394080c604ce3c003c0802a1304fca480080811a23000964802a279548009684a51c000a05de580090083049300049880380800049c2ee58820a082874700049481ec024d0c000608096fb00bef080220804111000c8480180802a8900059480920806e29007108802839b3e8003008004552c4d08811a02dc84004e08013df06e92880200856c870001e8804215cc6401b60466a802c2080033b008ea480540803277045834800e0800eb7034d8080461b62ac002498cc340074083212f000284809070f124004608000c709e928804803b808000c08205ed000570802608005b3002a1c8106080003b0872b8820670ae7c001c08079f7003e7c800e09f1b80042,
  0x472648001c08000972047208068080076d007430801e257ce400601ab094001e3d9898000c08002c50944008048080004f08000df314211000614698c0078080ee210002bc801e0800b658e8e3880280800fad041d48802c286910004e03e77c000a0801c8b000f6080b601aa640006080059f006d88804e08060bf000614802a0249c800540801faf0058f080d009027001c820dba0005c080006759765883e80543a800e6080048b532b2c801607f02000200801e71001120802e080023300b8ec802a08003590044d0804409851e3000028803a0806b59004e24800cad0afc00d408b0c830000a480967a4868001e0805c6f0011a48030080021d080042d00da5d003a02b69801281318d80060080b6a5000ed8812a080394d00165c807e2019d800c80800653011068801c82e210009e081e9bb000244804096c8940036082ae890003a880ce15be94024a0800599a383d8832c,
  0x8002ef00d98c801e08009fd0291f080201021100040080052f3a17f0801e505aac001a08002810071c0800c550e68001608006cd007d94803602a390005408000618d7ff8801408000df08001fd027941003a080050b0031ec812608043b5002b8080360800923433d04804845d044008c085124008a315d480042321b8c011884168c01220ca2a0004008024dd00a4a080140a1af8005e0800ae547ab7c80080803401016954802802612400020800d211b0cb8800c080413b000880804618a7c4034802ce2c00500804c1b001a248012080060700a160803a08001af01bb34802612b260032e0800d8500239481ce08002590cce58802c08009710ec33080420800167080020b00cc5d009c08009eb01e33480280807115011ae4803c08025bd0743c4803e08004ff044350804c08003d714f6e88072080024b04afac802608057010002f88036080be5d00016c802208000c50a8a08800c0800095c12000800e1b634c00c6,
  0x800241030320807808260d700097081740801529003788841a08008dd01001c827c080006b02272c801c7de8fc00141357e400160800a81610ad0801808008db006ba08006023ab40026199198002e0d124400e609f8e000049897d8000c080019908004ff009d81001204676400560bc030002e0de1d4005aa5cc60004a08008530043fc80360800f6b0d6d20818a03114c00500806be1016b6481b40817fd1000144818608fc5bf000018815e0800be90033448222142a680096216ddc001008601e10001a4802a569a18007e05eaf40066080420702e7708018c36de0000e0800d1f65f7c48052104be0003620769c003c080010173b03c80061515300032080611b0027ec805a084a02f0001b8801c050520000c88966800a40828ead00038081000803dc900e88080080800cc70037d080540800c251b630880ee08008bd155d2481a603bfe0033a,
  0x8002652045b4803a08013930025808030af90e0002c0801a2d0030c8805808009e3ceb5a8802a02b4c400780664ec0012080009710ea5080328f10740016080008b08004d501b2a1001a08030710109c480f008019fd1f784c80467c3980005408000b505eae880320d72b4006a0aa520003e4803dc000c168194003a0800b7b015798802c0cb8c0001e08017950a051c803c0800a970d75cc8130080e36900018c804a5e37c801920801d7d001f4c806a080c6910001e0808c08000b501a9c8859a08002e3004d2c80cc020e94002e08068c5018c60808a132f24006002ffc40024080006b2726ac80360802eeb01ad488018080366b0559f880380814e8b000548800408001b702ac3080560800aa900ce5c804c02d7ec003c080082102706c801e0802b130239b8803814e85800185038a8003a08263f30006e4803001c5fc003025d91c001e080015108001f300e659008c08089db0011f08018,
  0x8229cd000c348058080625100039c803e02d5b0000608038b700247c80e46b5c540004a0a124000c0365ac02a202178800a208008e901142c800a0802417020940808401e378001208011d73f9774800c08041930008c48008080058f65929480280811f7d001374800e5f3a8000a80800617004b10804c080175d093858800c0813c25003480801e080901700021c8078080772100666c802c106b1c003c0de07c00720800f95558820804c080108705317880ea0800a6f015dbc8356080076d036ea883c603868400f639ad30002e08417ef00030c806c1788b4001a081cde90000988054479c00002a08000839e62cc805a080078d021778800a0801f67001be4804808007cd26817c8020080015108003d1011835000a080006d3a9e00801e0802bcd0023ac801a08024b5050050802808046cf0189c0801208dd44008402108400620820683000130800a05103c018814ae24034608028bb03db608356,
  0x9120bb000028839031b0b80046080e0b900045c80062dd0e000180803b8900165080060272c4003c0f351c0038,
]

theorem S0 : RSFrame.seg 52065195000000 52065195997424 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000510510515141154541551454555455455555115555551551455455455554415555455555454511551454554555555555515555551555555515555554555551555555551555555515555555555555555555555555555455555555551555554515551555455555555555551555555555555555455455555555555555555555555555555455555555555555555555555551555555555555555555515555555555555415555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065194991808 0x0 D0 7603 = true := by decide +kernel

theorem F : RSFrame.finOK 52065195000000 52065196000000 52065195997424 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000510510515141154541551454555455455555115555551551455455455554415555455555454511551454554555555555515555551555555515555554555551555555551555555515555555555555555555555555555455555555551555554515551555455555555555551555555555555555455455555555555555555555555555555455555555555555555555555551555555555555555555515555555555555415555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065195 * 1000000 ≤ n → n < 52065196 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065195000000 52065194991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065195 <= b) (hhi : b < 52065196) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065195 52065196 RSData.cov b hb hlo hhi
