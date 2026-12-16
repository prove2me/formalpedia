-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999837
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:31.868673+00:00
-- url     : https://prove2.me/submissions/da5d0677-0f83-47bf-a7ff-216b711d3d73

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999837. Every even n in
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
  0x24c440002208023ad015d2c802c37c8f4001208378f1000280801c080007f05c3b880681e795800a80883b37000028801e080021d08002d702d58d003a0292680024080002b06efd080800803925009af0800c08062530003b8805e3f4b3c00200d0bc4001877899c00540261a4004608063c1000a9884f20822a890003cc83d808065210007d4801401d0540006080274d003d708042082ee6100008c801c08005f38ad77c803808002cf008b04807608050b7003258807a0379b4006a0800f25004470803201d09c001e1c4d5000043d0ea800061b7e0c0002080a0f1004af88042093f13500001c8006080280700e368800a0244440038341aac00d0079434000e080009d48621880100800e5701f818800c08000a70f8250802608391c10003bc804608010fd0301088014080015d017050800c3817d800120831e8f0000a480480808c81001f5480360bc34800540800283055df095fc,
  0x84234d000078816a49165400600800b2300e00c800c0801a2d049ffc801e08000950ecc20801c333eb8005424eb80001e18bd9c00240800a7f0037d48006080a355001890801808000bf080010f0fa5c101dc0805e4900aa6881322efe6400586342840020081996100026c807c3aa72401c80829f2f0000b480ae0804b13031d70801e01bcb4004a08002b308002d700e301003c2ffe880010082c8e7000468809608001e701905c81163026f0004c08002a1c6ab78801e58563c0002043418000a0826c810000b4801809c104100000c806e08001cf08004810208e9000608009495896ac802a080028381636880580800443080058100aa2900ea0d29cc004a0804cf1029da0802e520c14003208045f50017e0803a080044500b2ec800808001750b273c809604d990000417812806c0181e78013408008230319c0802801e69000480954600012080e071005ab480800800829032b84802eca23600050,
  0x800bfb017f7c801e08001c1080037300aa590020087bbb9000178804c3195c000aa080471702aae48036080107b005980804632799c003224415000825a94ec00920802af100ac5880ac093388f000030802a08006f10aee4c8012085bbd10001f8801208007bba48b84816a08003a10597a0806c080792b007a0880fa080019108001bb0099fd011008017bf1d672c826a0801d4b000820804e08058a90084a4807c03b64c0102080157d000ca8800e080094305ec6c801e08051df0074f08072080052709d13c800a2af168002a01b51c0018086536b000024804e080016779db0880da2da744003a0805ddd0010b0802a080951700b07c80d4c90754007008569ef00033c8014032434008808000bfb4a5b48054027dd4002401ea8c003008002c5045ef4827c26cdcc02f408004cf011094804e0223b00060381930000e0c2104000c0800c9d0039bc80120800ab5002f18803c0800199198440811408166690007288268,
  0x80bd61001788802405a3300014082a1090000b88024080ec2900410080162ac15c000208241a90001308012b60af4001603eb8000180d9f50013268d00c004a0288c800540691d000340860cdd000048817c08003cb00a7908178080010f03fa20809e0801db7001d5c80666c8e7802829a45640124081e6d900062480aa080247f077728805a0fae440010b07da4001e08006c5002aa8800c0800c91270210812808004fd00bb40807e177c74001008ef2fd00003c801e0800305136de8802a080cbe900050480420801091231d50801a1cb2e400240807169006694809408006fd2aa8fc8018d530fc00380800d8b00d1bc84d48f41c40090265c6c000608005ad2217388076019ee4009e0806647021610800423950801ac55f130001601b11400c6080146f075978805622279400a208009a96fc818818427d740003208001070200a48004,
  0x8003551ba0a880cc08074b7000cb0808206d76400360c3a80001e08018eb013b0c80140800a97507064806a6aca2802600806ca9000298807608007ed00369c80aa08039910022d8837c0c939002960825f1f000c04805e0800709038118800658f2fc004e252e400006080a0bd000204805005d97c00ac091413d00003c800877bcac008808137a1000c9c802c0808a23004d5c801e0d4c6800283748c80002080206300143c804808394030002ec80241414e400a008001a308003b3008d9d003808005b346fa0c807e0a6f9000482ac220001e057b6c00060803a8700069880661390fc0106080016f02e380826a10a4b4054608000ad01cf2081e00801ba7001fe0800808046d30060d080426cd09c001e08002b300c590804208001bb06f25c804808293e900021480060a25900066080c7630057bc80160800335009e5880080801337000c58802a530eb40006045b380028,
  0x8406c90000d8803201d3fc020a08001af00c2b080040801625055218858808006fb09d5a8802003fad8006c08005a702dfa0802a080022d016dbc8034027954001a0800161080030500b9f1008208152bf002cc4814c08f49cd00001c803c02336c00462a9ff0000c028638007e08000d3080011b02c0c5000802bd1400420de838000a080251908354480560800a3905e498803408010a3180e40801e0801edd17b0d4800201f600000a0801f9901b0cc801e2a83d0001e124e6c002c08039bb0006ec800608122f900329080600800013080006d52ea9101c607329c0662080143300f400800408005d50ef9b880440818b53000f50805454a918004208003a1d954cc80180807d3f0036ac8022366b100060080047f04a61080686a0c40006650adfc002a08005770800647002fe100a67a000400380224b400400801247069c54801e037008000c020490006808014e70027408036d6b4340066,
  0x8003df044c64805401dfdc004e08000a710254080200858800060255bc0001c08017a5004a28803c1c7610006e0c2e9f3000004804811e07c0052080004712ba0080d203972c0026080009d08005fb01b6710040080001f08000e538c67100a43487880064055980000e0801741000fc4808a0f39d00012814db4000a5503c800740232900004080645d000eb8808c030af0014408003df0183b880c40800061424e00802004eac00066081b0b90001fc80d0080f773003d2c801403712c01422842f800840b47200108ce6d30044420bf98002008004b100a648801622326c00120800fb53a4e0880801800005a75af880a05676d8000e0561f40022080085300487880200800511019118800c1962800060102bc00132314fbc0010082cd8b00021c809e04cf00002230caa4003e0801ec1046940804e080041b03f484802e,
  0x8001eb00a53c804ea5759000360800b4700225c81380a6eb2300000c80bc08038b70006c482b03babdc00120bd64800140564100024080105102d5f8803006bdf8007e0801ff300815c807008003b307b3548072771af8005611f8dc001caf6254003808001eb00d8ac802eb5e168002c0800a1300644080221279a4016e08002a500ca20800e0801db3021b8c82d0080289f0085dc815a080280d000b1080120803fcd018dec80ba06f7c800901a617802b4082c22b000170801c092274d000018802435b710003e10479400900bb7647000004800408dc4a7000054812808026830014248058021f540008080014b050c44800446a07c00424c0ef0000e0800c61013454806c080132700dc7c80761392f000a2080015d0114fc8056080be07000b008036b04c14004e05c0f8007208644b700011c808a0851a5d000200819c269d48036e0802141008eac8274,
  0x8008ef0176488018d4de48003a024e6400ae0bc11800bc084d09b0002b0803401c7b8000e0350540024080ef45002744806c080017b2c09cc802eb8fef0006e5a5c2c002ab01760001c13fff800720800e0901fee480660feec8008602651c007002c04c004a080124107df38806a08fafc02fcb5816c00362ab80000040807a65001368809626a6e4003c867f6c00783acd64042608a94800fe08085d3007ccc800c9597dc002802c4fc009e08033410163e880220800047080009716fcbd000c67ee940062030718008e08000e301ddb4800e0801541010d2080160800f291b5bd480181fa6dc003201ca600006080b14d00049c80120804a41024110803c054328002a58ddc400720807381002980807e0241e4022e080479902e918811408000bf080012501f101003a0800dfd0094ec806008003d11be06480c0,
  0x65b9d80024080092b24d3c0802e5c138400aea0f78800380800b516fd198804c05988000bc4706d800520800821181794802608009ef046d7880cc080016701a4808076080271902ac9c80140800cb9006374802808011c501f28480080804b0b00622c8022080038f066df8804808005c90060d8801e0800a99907524808608011a71898f0805a0c3acc003c0ba9f4003408208c900012c828208ac82500001885c6054a24003a07a598002c080080f066e0080460800a670eba048038080080507d2dc80361b7048006051d6b8007c08261e3000060804e080003d080023b0e8d6500180805ed90080f48014a7026c0024062d04001e0801ea1001658801608026dd00393c804819bef4002c08008531fe7cc803cd3aefc00243ca0940006080315d037e888040080317f006d088044080032b4a978080ac36d33800420804fcf0014dc83c80806b41000d24833408013f909b8ec80180839dfd000354801a,
  0x80230900243c8002080122307766880226818f4002a0b9fa00086046ebc0060947ce4004805135c001009965cd00000c800608202d50004c880363ef2a4006809015400b40802e25012a7c83840ef10405460804cf300052080100801849000c008024080ad5300103880269ad614001020886c008c08003c70235ac802208009850494708030080003b5e24508008333b80003c0802a8b030158805a2872840016080493d001d88803008008415f0da88092167e540004466344005c0800161020b34802208000a7015ba080440800af1480718801c2059e00018024ed003020801f970045d483340c011401500800e5700c51c80260800161080033d0593c9003408001c13899108008130ee0000c094408002a080191b2148bc802408382ab00011c80040d9284006008000ad1e087c800208002f5027a608012080b90300442c800a081517500202880c20803cbf020524810e,
  0x8187d90001088030080c2d50031988048080247905eea8803c2bf230005408013eb070158801409d6a000167444ec005408065b90002dc80240800853075d8c803618b808001808020e7002b6880540805273003540815203ba4c047801a7cc01fe19ba50001208021491296e480080800049080010d04d47d006c34ccfc001608a13b3000078800e080096b0095b4803a080022d00e6b880243583e000140dfd7800160805c870004ec800c419dfc00560a85080060080115918f5f8802408002ef4bde80803008059f50006a080220800a85002fc4800c29bd1c00da08017770080b08136086f4db00009c85249ec85400068ea5f000300801979011b30802e080326f009e7c80560800f670d9fb882200800e59009b8880c03216a80012321ffc002008000350baf04804608002a1032208802a0545640008245a7c001e080d015005cf88022080d8ad0022448008088baa500001c8064,
  0x8026650961e0833c46a26800380cfb68001219220c002808001e758e78c801a18919000240800ac1001948812c0804f8100629083760800f590ac56c800c1a099400060d5ba0000e0805f0900473c800a0802239017f108042a2846c00480800e8f1d26bc8086080cc1d0002f080104d715000623515bc000408030ef0025ec803e67de48007208001af20e49c80720804a870009a082640802669006a7880120b8eec00100800f4d00726c80f00800653225fe480420800607027f3080120d190400140802f4d028cf4843e0806791004f2882be084e733000064800a08000352071c8800c3d9080001e04443c00029ef6c0001008003b3030de08036260244002c0f5b3c00042c20bc004808040910023f480780800259019a948050435de4003a080bdef000240803e0803a79002c8c80040805f630023c480fe0809e27000740800c0e7818001819efe80010,
  0x76277400080805abb003b9c803a0d4dd8007a0841d9100058c802a022d200012083ff77000064801e36998001d8088bf001e8080042d020300800c08ad58000a0802cff00327c80b4026bbc001a192028005401ccd000102ac1b0006e4afe9c001601b648009e0800517109724813008000e5010b9c82640352a401ac08006f7005a74806c1225dc000408004d5038c9480140808b13001ae4800a075ff0001863dfe0000e080030500ad9c810e0800607005c38800c084a2030003108018076f60002a08007cf2ea8c48148080614b0011348240080201100129c800e0800511022fa0804208008ad037dec80300800805659dec800a15550800b499900000300800481006720813e05f5d40020080003d0731cc801603e0e80038080018d08007e100c279002a280384001208007b59a69d0802808004a36cdc8080e001c9c0008808005bf6916b08048,
  0x41f9400038080015108002bd022971009a080015b349a9484fa05ad28001008009a9006348800e04c934006a020358028a0800e1d001a14801c0800c114200fc80740804e670016548004270e9400aa0800257a09f28804602bfec001e962dc00060080001124de00805a07026c00560800bb9015920802801a250001a01bc4c001e080090503476080280800bcf1a8470801219668c0014053c0c0070033b940356080283105397880a008006170b5ed8801a0800d010acb3480b8080193300192c80062c3058002c080aee3000650804608030a3012954819a446c50031c080a24d0016f8805402ae70005693e48c003a092f88700003080500804c01002a70801808009a305ce608024080277f007f28804608045770003cc8018528114001e0801ecb0bf520808005cc6000488f4130020e08a0081000054816401f6c40172080a60d000a08803003b7a8001e,
  0x3b7b4000c0785dc005c0f419c000a085808d0002e880120801bd900288c802a2b230000f80814345002f308028080018d08004fd00d5c1002608001f3051b248042095446b00001080220805bc9001fbc803808116dd0001ac800a470bc8001a055ce4001c096d1ad00000c809208028c1013fb88012080b32700130480580800ed10121ec808608002ef004c8880364e0094011808006f700534c801a08001cd0115288006170d7c002268f4a800300499c802d2080114700cf8c80586ac6a401ac359fe4042c0805029019d54801e7705580036080e4170006ac803a0800e6b1dba28800c080031300930080480801127006690801829cdc0001e081b3dd000f6c800208008530208008018104450002408002a1010f188022d187f4001e080049d14dbe8806c080ce7b000450804202c0f4001a0c9d58000a06b1cc001e080b8190001388060100000708000f14ddd99003611cbd4001e,
  0x8047710003c4805e0809c970017b88024173a0000120804511002b4480081966940018127a5c001c083d3cd00024c80267769d80022056cdc00120a9f500026029a040004a15d940054080276d001f74802a08003fd0265208030146700002c080032b061628801c0800de500a41081403be9d0001616743c000c16e8f4003808001f300c4cc81061d93d0025a080161b00502c83c67b3130005a0830cfd0003ac80461e285000208071f0007617343c000e1129a8001e0c2a140076080032902f34080260800f0b00251c802249c77000549503e800685575b80010c09588000c0800115ba0900800e4decc40060080a0df000a3c80700508ec00320809017000760803a080059f08008db002e2d004e3854d000860804bdd000d0480ba080f8b30001d0826808100c300288080180800e8f58677080c00802225000870853a,
  0x80ae4900cf9c803808006a13ae194808408001a301bb0c80340800ae702ed1c800602c0a000360800283008a5480480479940024100001d43d60480f20803821000418812c080201b001520809408014e30d5f4880800800b47004528800a08000672d5cdc86bc40acbc00108bc7dc0006080010f035c40804408008cb00936880127108cc0004080177b0170f4806e080327700c430801e135794001008005d5134fac81041dc284003408001a308001f703c93d000208010030909a0804c08023c5005a788030cfc6a800900803071050838800c01cdd000780eff400018080040f639ab0801e08021e500093c802a0800a99039a808072202b84000608002830af7d0802a53b71c002408003b905f124803e0419d8002a02a13c0516080064d93a86881c2139064002808002a5535b848062020b60003c0b1a48002808a978000c8ee48000f008003550128a080c207a884018c,
  0x8001750800281029be100ec24cf8800d6081e967000174800e01ea4001c005eec001d6080d62d0011e4804608005270b416883e608470c005e0804ad5006d808008080403f00f91080529871a40014c103b4000a080082306a5f0801a08031a9003c74800666a810008203b1540056080002b08000971333a10018080462500095080d60827e8d000624802a052ad000a81c6b6000320800c950031f4800608017330026b0803c0689d800422010ac001808004ff482f44801c080118100239480020800fbb06c4b88004100002f5c16c08018464130007e08002690079bc801a165ca000e408011e71beb2880703a0f38017c0801ddb0136c085b008005ad04a2e0817603e02400286b1d7400561b2d58002a08989570000c4800a900930004e1114bc000c0803a150541bc80420867e31000198800e28e304009c0800e2f0f2114802e09a452700001880187213c80036,
  0xa2004063c0801319294c04801608113890009608062915d4c002e516000001808002950c6630802c09c628001608003d701c74c8018cd2cfc004809f63c005a080016f013998800808031f700fb3880340806d0d000d20800227c2a401a408000831047ec801c07065c008652cc3000cc0d853800420800a1324b0cc801018e37c001808231cd000da48006080031308005770070f900ae080064d02ad448042080049d0ea498806c085c60b000060801aa3696c00583908ac004409818b3000014804666e838039610601405165e5150004e08113390022d4801e08016eb01def880320800af301c7548048080440900053c803608001c90c1b088036080025900808c800439a674000208875cf0000208006082ab8d0001f480d208002b300d7f08016080440b01ef0c804e0820741000078800e0805f7b008d648006080001308000df381d01004e08fbe81000034802431f34c002e083794f0003c08030,
  0xe21a00002117de4000c080d0850075f4801e080010d05e408807608007bb22185c800e0802605001600801008002ef364b6080fe3610fc002e080343705e038809805cfd800ca050c640012080427302f1608014080013d010d6880a00814add000198801e080e9e70000fc80020801387015208801c01aac00096080247906095485c00815c790000c4800a080540d01020080260809445003dfc800c30817c00540218bc0010d629240032080206502e4b0806c0800a8b0294f8808e0806d2b002a3c80740d465c003a080007103fea0806806df90015408025e10020288006148a1c0032065e58000a18d3ec003e06920800d20248ec001202cd2000340c56e800080851dc30000f880460800b1b02892c80aa3bb648001e0800223108f4480ae0801a2d021d10802e05a84c000608009e315cee8800e080102b1305bc800a1625e800482328780002,
  0x863d4f000034808808a41e5000054800c080063d6fb364801408e864004608003f100e8088048337f08000808243b30007a8801c32cd90009808154f1001ae080a0086f2330001e0840402de6803664212dc00ae08003353040708102c8b1bc0016080014b0d7040802a07b3e40030080b33f0003cc8012082dfd10009d880540357c0000e0806493003004800c0810843000154801608001cf3bc6a0803c0800b47082e48801201ea8c005421c27c000e080007f08002771b8901001008006fd058860801a08ccaff00008c801c0b0634000e0cc928008e02d3b400540ab1740056080008301b6588040893c88000c10c8900002080120d000d9c801e084630f000070803a0800bc376ec24810e081f9f7000780805a04967401d0080368f01f2a482027744680464080033d6c87e0801202a1ac008e080328d0520e080200802e6f0012e0801008000e90198c080200801b550015808010,
  0x802ab90006e8804c08016f712816080981b7b50005a080179b1ed8a4800c0e071c004208bf99f00002080042eb4380006080e1ad0002c480740d5a6c004627f7c80078083f12100037880aa080801d004d5c81e0080101f00be7c80d80c38fc0144259ad4001008033eb055dac800e080076d087a60802e0800e87063204806c080b5af0076a480660801e3d051720800809e1cdf0000108016080ebdf003e948008b3a3f400161e3c78006c323cd0001e08115f100027c809801f5f400d60804963003a6880fe08000b301c25c802e08003e504242086c255797400760801faf0500d0806c6233880002080183b028774804208049e5012590804242388c009a0800c7309ebf880020651bc0016081073f0005b8802a08025ab024204805a08018d107a5e0806808031190a38d080b41b8108001673a49c001408001150800649017085000a01d4c0001e080004f288c3c801814e05c0008,
  0x801de118cc64802a08ac127000028803c080357d06ef50801601cd34007408001375c758480423fb9d800240801d1b041e10800a025d64003e0800e87038920803008000ef08001fd0125c100ca08058f9010944811a080003d080025f0510d90014080062f002870805a05b97c00940813b8b0009cc8074094484002a0800dc7008bd88018d52db8003c0800fb5001550802e08012cd01db8c805c0800653030f748064024c3c00560803145000db8802203774c0012036f6000b408023a704c42885c001f058000c0800b47007160804e0803259003134802a9cdb700028b2cf20005a0736d400380f367400b2080f193002b0880060824f850006b4805a40ad4800388b15280096083b1d100008c80d01aaf9c0002080007f02055880340f48f0003c0801ad70594a8803e1429b400280805215006b7c80420a3098000e08006bb0139cc80d80800301093db480ac084c90300008482c6,
  0xa950f00048080021d006ea080de023574003c08008f919e8648020081b6970001648022088098002008069b500ca588034169740017c02bd780094080017507f9e0845e0860a7300013c831808010850615448036033988003c080006151fb50803a2ecf8c0044d3093c000a028140000e10483c001c08000e302a8048012080096b0de828801e080078d02414480120801639000af88006265eb40036c0c09000cc02e2780008780398007208000470800089c911150042080264b018ce08076082aa57000084805406368400440802bfd0024a4800a0812ee70000f08008033b6000180416f0007019f530001a080431f00170c804e0803fdd005bc082fe08001d308003a900f175056a08027d1000870801232ff7c004a080259d002c48807808092210009088006080114700ff04801608263470000f0801e08016c302c2a4802a0803b9b05e980803208007eb156874802808042530007148038,
  0x800e9b0015d0823a2a127403b808001859f30e480960800017080002b30c001001208004c14026cc8060080229d0286bc8042080136702e338801e0298ec001218dc08002c0212600070573900014008032ed0051808090071e60002e2de46c0008080041b06219480520800649068490801a0802dc7002d648004aa64e40024081ce190007bc8054054f54000e217978001008070cf00e118801a05323c000c4cd33c0078080038f02494c80be01d8500060825150018808012b92b80e085ac085e319000088804208052e500590c803c081bacf0000bc80340803be3000fb4801208002c55b21808018237db000440800cb901a9788018187a9801f80811821003c08809008e617100003880a0679398002a080184301c53c80120800a1f058fb08002080377f0004dc802e13605000780800ac127ee8080120800593002cf480140ac2ac006a0800fa7001ce0801408012b5037d388004,
  0x803b390035ec80360801c2d01a1e8801c2c51a000d408002d7021a58844821b5c8001808000b588ca28801a7709b4004808006ad0076ac8028080f51700012c800e8cde68004c121a1000504817f000f4219b880014494b40003a084b7f90000fc8042080102b002898807201faac00c61d1bb8000e063b74003c08033a100194c807e080074f12f548800c081fbe50002b080c6d2e9d401f608005b3080062b006c7901f21bb6c4046e080099b0021a880060c0e7c000208029f30092088030c5fc38006c2a4df0002e08009490080648042782a30002008026d5000a308012100002f08000ad157bed0066080061f0044e080420810ff7002b6c808225def8002c08001990dcc408058080eb0700159080505b5d100054170978002201ad3c0048081a4c50001a48050082fc0900085c807601a6880002195b2c006c21d5bc00de03a9d00120,
  0xd77dc000a111e2800260826ad300039480160800cb300aec080602b9f80002a08063ef00114c80320802e010005a880c40800aab520a4084505bcc2000ba01ff8c002040d42c0034bf1c6c00620802ba30cf440803008f3e890000208022606984002027ca24001e07f6a000180a70b0006408003015096b8803c01fcb0005c080062303f188800a07cd1c005081d51c00280802f4d09888c80140811a9500049c8072022478007c04617000ea080314502c6c4818612ab9001220800cf70022e4802a5d00f8003c443980003a4da02400bc080016f0246448160080f277000ccc812808064ab00769c8016080067fbab6e8805c080d16b000220801c080724300c28880020c931400842991ec016c080005308001cf03a9d5003e0800517009f38809a551a0c00fe08018ad10bc68800a0a8179b00000c811a0dbc90000e0800d01038a148018,
  0x8130ff00021080240801ec700208880020bbf1c0022080061708006530027c1007e0800dc70030fc80ae126f4800aa0ed034017208004a900b2b0801a0eb2bc001608014cb032df0804408137e70005c88184681840031236d62c0050054fd40042080146f054178801c0c99c000420564540042080005308000f183e849001256604c001a0eed20005e080283f001b84803813beb4013e080384b00abc88024080e2af000770800610dc3c01f84f589c00a6105828015c391d70002a0ac716900000c809034a34c003e26fc00018608003b3037eec83ae237268004c0801b7f00810080ae06bf4c000c0819b910001ec804e033930001a08005951dcbc4803c081239d001e1c805a080257300071080042cf9880020d175080060080259300f398800a0803f3b000834800c08189290005f4805c08008150022cc804647854800a807e9a803fe,
  0xc20da8002a586b9c003003350400080808357016e1c8048080120d028a3c80ac080f0790021b48056082dc8b00098080221a1234000c08061e10007d48038715b4c027ab5ecc0001408034f10007e8801209ad14006608030b901f67881bcb3a7f000d20861c2100003481b4237bc4000608009e302677880500300e8001e0823dcb00006480280800c0702d384801e075d500012770e4400d208110410022f880a4080062f43c96080780810a7b000890800a080346300204c8102080006708002690263b900b62bdee400be080227f0029d0800c02c928001e1d06340014028ebc049c061284001a080cd9f006388800408001390a82408008080044f01519080120951019000014801e081c17b00019080ae46c27c009c6859fc001c0807cf70001ec80060916d43000018801a17bfc400180e2abc00300b924c003a08042d30003c080aed227e4008a,
  0x8002c50093b4800202d08800c62a0a9c000c08023030069bc8022080c70003eb1a814001c0800a810098dc805a080041900406881082515f8003008007136d6fc880322c810c0072232e7000180801ab9009be0800602000c00cc06e444004c0545ac001a03ead000fa080159b00bff4808c08003050b0f2c800c08174eb000454802416792c0138080305b00eb3c82b608002830635b881be080008b0957a480d608000e30e0b8080080804ea10377b08006326794002e0804c7f000a388006082619d0005dc80f050436c0080080025924061480047c2c9c00080b9e4c00180802c1704d6e480282d25140072080236b01b660819a08018fd002ccc80060b9b60001e080aaef0002fc80d077b9a400801ab2ec015420ca9c00c88221340016081780700222082f61cee2c0090080e8370002d4800a080011910f20080ea082f65d00006c802a,
  0x346a4002c199e1400a81da524003603f2c000040806d5d001ed880840811351000e1080b40a2dc8005c0801f910029f080485b3b8002c208000e306444c807808010b103fad481c40805945000ecc803408853c30000fc836e08028f704c84081c0080112700ce408020080082300ea80800c080a0800043c1b60007e03a92c0012065c400030080157f089760800c340818003c0800b6504e0308026a6a0a4006ccaa23c00780803b5300047c801808014d50044b48066080d6e100134080c608ab73100002c80420c847000400555300044080009d026228804001b40800b0080d67b00048880400805bf30076c8801e6bd864007e0d1d30000867a38000ae08048e500dea480120800269006e0080c00800e6b00238080880327f00132080035b046f5c81d40848eab000114843e01f0f8009008002e70e4be880500809e0b0017c8803c080057708005c9008031000a,
  0x77c8080032080013901292c801e03f1e8000c6409100030080027716ad108034d8aba80032085d2c002a3b30500070184350001e315e4c0006080787900322880180800c2512a24880506f18e800e2044124000e0813fdb000aa885c2080010d05e32c80244573bc021c080049304883481500915b40008022dfc00480bbae4000c1d01d400160805b97000330803808032b7003ca0801808003ad136c10801e080686b00135480302553d400060801ddb00d3588016080010708e1348026030d70003640bdcc00a6100008b0396788038454fb800400805fd50012d8802a0800a57bdb49c8078080085f0f9a7482ee1c93c8000c0b47b0054608023f900930c80de267af8003c08000e9098f7080068dd0ec0026566338002402c1b00004080013d00d428800e0f067400061e112000421a8ffc0004,
  0x801da7002998803a080048b0611ac801808038ff010944802c0c6d425000004800401d724001e4b0c780024081088b002250802c2a3838002a080109d021a3c800408020b1040adc8042283d28006c085709d0000c08026140dac00342882c40044084277900008c801c080024b08006ad00e16d007e0de3900056080018534f9cc85f4080051506c15481fe2f5840000a4ac5ec001e0800d8d5d15308042081ba0f0001a480300a33ec00f60807ef10007e080c2080010d073024800601fc3000884f29000002080303b00863c800a08003a9003f18800c0806f5301e8d080060206ac000c069a2c003008000290800035c2ccad001408088eb002134804e08038e30074f8805e0a4cc400444426f4001e0813ef10004888184080240b010b0084620263f4010801e5ac008c01dc3c00c408009ad0023dc81d0080033703741480040803df301c10480020681a000040809a4f001f088018,
  0x800ec317e20080421e5bbc0096080062b00de908164583d1800d858a45801ec157400024008000e36b3a80800a08098f900023480060800c11128e2080180801e13000f3080140800e2f03a9b880a02d86280084080163900294080360800b89003f548062080ccd10010308088077b800014080522700cde8805e5f3f04002a0802f050954a8801206a0ec00120800c5f3f1b008032cec49400a0080166f002094800c0800fbb2f6fc480c008046a90006e48036057c48007e1ef0fc008605a2f00040029190008008a3c1300005080a20810585002e3c802e080621d0035d08056cbc7ac004003395400320d9a2000160802add008bec8054080005306b8a48024080006d080023304365d03cc263ab4004414b4b4025208096e5000ac080640b02f800320800be103d67c815006069400160800d8b3643f8803cbe707000200382300030d7c7d0012c,
  0x8002f50831608038977650009607387400423e0600000a1e06b40080022a54004808009ad158974828e0813af300074082a01b76000046029a5401a40800c31002ae482c608072fd001d608090080cfd1001e80801e15c314001c0b53bc000216c7980004081b6dd000900801e2800d4002c080002f06e02c804c12282c000c0d436400260800f590019d080220803e09018cfc80420801c2d004db880540204000008027dd0000a03357c0090027da400562d2ad001660800c9d04386c80180dc734005008013370073948226308ad80218410d58007e08085f900757c820ec400e0003e086f2030000bc800a08001b1213b70807a8b80f400ae086e00004608009350117cc8002080062f0054b081c608001a5009c3c800e08036110056a8806008002a100bd68800a91b8ac007808eeb7f000054803c080107b000f2480c6,
  0x1bb200052080a12f004b5480260dfcf0000c0344c800580801d53000ca88044080993100b1a08006109afc004008018b9017c4c80360800779016c6880444245a0003a0b0034005605b70000360800377010e1c81ce080022da2659884501606a800b2110de4005011fcbc001201bcb0001c08065390015d880a20311dc000e0800ae5079b88801c080006502886080480f92d0004a19859c0162063598002a1a0b240040080544100507c802a0d89f00002080124706266c805a1a1e0800a0080b75500a5d8804e08010bb036b64800e15da20006415f618005a0810c670025ec80300800a9708fa3c8012080001d080001f13b5a103ae096f59700000c827e0800cb569b8d8804608049b501467c802a29aca8003edd1524002808001332bf68c806e1fe4c0003a65646c00440fb57c0034080b56f00b1fc8012714cd8000c,
  0x240b8000c03553000420318dc00521460b8000801bce80034583ef0005404d6b800387b4b98001c0803d03000d80802a08000c118f72c801208033cb000fa88054080007f0738608024211788002c080169713afc0803c562e3800523a99440030080033501c38c803c080079d09f534834e087dc77000030810e080b7d300015c8024081058f00162c801a08795d70000c880361a9a0400761aa6c001f27ffcec03f001e54c00200800a21221294802a2cec88002411ce60000608513c005a08015f704af20801e45ce2c000401b204000c080463301f11c8002080892d003c80801e5145ac001e23277800302bd6080036080628d0036ac8090080260b001c54801825622c00341d07840012080022dd4bfe08014080783d00024880600813ab700042880280801c19001cf8834e1eadc400242822c40032,
  0x82a01100021c803c0209f400544483bc0008081b3e90006bc8042082439d0001288004080059f074460801420d908001008003e51db63881d0081fa69000638819c0800043cde000805608001331b5abc80182bb4c4000a080481300d7108078080004708000e30a5361005004bf80014a08005d53d457c805e08066cd01c230802a080003b08000b31da3e500360814ef7000270803217b42c01b68c49e0002a080022d008d5c80580800805055164800608000fb066390803608003fd01a6ac805008e21db00001c803a125070000c08aaf450000a88026045e0c044401f15c02e2158ba0000a080896300fdd480966860a00068023710005e380214001e0c5868000208040b1003cdc80480800935002674804c080015d02e62c800c2f8e9c002a08005f31e3b4080140800191080020903d989005808034bb0019c8801282746c0032070ca0006473e918003c0e8f200018093a500134,
  0x10000136e66ac8006657d680054080c293000c60808a73a54401c408000c706d924813e6a5b1802e208006a15793ec808a01cc3002160835cef00005c80480800e090183f480ba340300001608003fb4d13fc802ab35f8000b408205b1000378801808022ed002dd8803c08004d5030150800e08013d50358e480480ac54c00220806713003a8080600817e310000c08012080496300ae6c806608008bd001dd0803c0800125030468840a080112d003a9c80169665b800360828eef000264807e0800257080061f00bc7101200df470012c034b1800860813b6d0035cc800608000f13e0000819e0800cb50c613c804e52dca800b402bac00018169bb00030136d90005208122d5000114800608118ed002580805a03825c00540800551010a94802408000fb0d23848002048818001e0807ec00300800d2d00247c803472d944007a08000c70f512080e20800d69047acc81707b548c0430,
  0xa080f4002808005fb164c0480722011c8002a04f68c00621ca360001623067c0036ce72b800b024aec801c604b2ac0080835c64009608002f50dc8d0802e16acf4007405fa1c0154a15b54000608005038d2fe8802a08000b50529d4802689cc18000c080855d003800803a1ab29c00500b3b3c001cc467dc002a08086c50005a0803617e98c014a080386f000f60801a0d181c00787a5e0401023d6a4802760c5a2c1000004811a0800dd5359af8802ab2517c004c7b723c004a080051b0284a8804c0800419004500818001ec000156a2564c00f6083b243000258803e4578d4004c0800aab3c414c800202d910005401d55800b8386cb8000e07098400121000089028e3880340802f8303d9b0806231b76c002a86f9180010080a5c10005b8801a080a9930003648028,
  0x35d3c003cb2c3a4002608044450046d8808e096317b00000c801e08b110038c08010f3010118804e0474640046080071f0f3750800e083543b00007c8022080977f004710800c3816480026080048b003644800c0802335000adc8018080bae3000274800a080139f0026d0800e04d05c006a08c9323000060823008200dd000100826808003771fac7081bc03f97800180861eb50000488056080843b00be04800a080157f003bb880261e1cc400060fbfb0003c0434f8002a080c9b5000b54800c08020b9007f9c80d20380d80030080fc29002288806608389ef0001dc802e089c479000060805c080219701b5a8801211558c003408000c10800425019e9d005c0800c5f17a49c824a08103bb000270800c0802c5900d4588032882e6c00120830cad0000708010b6949000080801ca306ce0080dc0800c950a447881322f837400481e81240044080e9030025348252080545f012838823a080082311575c8084,
  0xd7b6c001c008005ab00c6c08276081725b000ce48152292d3000060bacd9f000004801e08010f101cfb8807870bd48001c08015bb001140800c0800acf0022688014a685800010c44be000ae69fffc0096084a0cb0000a8803808000ad02ed388022082225500032480261e3b48002a083ad40024080b93900044c8048080295d000fbc800c08004c11eb6cc80303abe8c001622db68001408003057cf120803c043b68009a080038f01b8f4806608000c56b30288012081bb3b0000fc804208002931080c0804e03cc2401824479200150065f800054081da170000f88004020a9002720800fd9002414809a0803e23004d2883200800ab50a2068803008002a508006fd005f790036021cac000a080220f0054a880742221d0001c08030cb019d2880140800e4b007250804008001330554d0802401cc98000608086b300033c800e3684a001061e378c011a87e220002a,
  0x1b120001e0801da51bab0c800e07ccd8008208005c904ac1c806eb5025802580ac43fb00000880820f7914003803b36c00a0080175d00ae24805a08000e501a6d081160850a77000094805e46f09800064278fc0002080094300c4b88108080a6ff0084b880940800259053460818c080048b08005d50036a9002c08623830000b080420800b033a324c80700800a490025bc8012080292101ae68800c0800c070098d08188108c800096080144d00f8e4807e08058f10008d880d8080191500393882d6114914003408154d50006b48006083b63f0000488050080223106996880640881469000120806008001330167a0800610b9cc001402aea4003c0803103022bdc801e08004fd004c1880a034c998006608209a500039c805005f894024003676c007c0800b1101335c80260800151076868800a08028d9000a14800208003e50b99f0800a043bcc00840800e27001c74805408001af7ff62c8096418e0000e0,
  0x8255130002348098cdf1cc00480800773013ef482622057e8008a0b430c005c1df83c0034223b6c0074080094f002c74801808001f701030c80422d8f980052c3f5340002080125f013610805a181f0c00cc08044fb0015ac81180800175015804848e0801181078428802e08006d90241bc80140d6d44003a080033500b520801a06670c001e03c1300018080078b1c0a008130027120000c08000b506a9388042080010708008c3011bd5001408050b7003fd48028080015b08001c9061c75000c08001b70095048032416ab001d20805a3b001fd4817c168b740064a28d54015e054950005e087b9f500005480f225a630004c080010d031e48802c08001b1a06120804608281c300027c802c1e6a84017e859f800224080737f0185f880060802735005f848024056d740012871b40001e1ae364006a03acb0007e08028bd036f248066c31d5800e4,
  0x137818000a0800a1f00888c80023981e000c00802c57000b2080ba0fb4bc007c7ce144001a079940001008071c3000de0808a09170910000248104478814009c08009a902d874805e080984100b85080a2081ef8b00009c822408364990001ac82dc570614006a0892353000078801e026a0c001e08000170800239ae51010030080741500246080e6081ceb5001c7c806a080002b0c1800810208001bb2e9e84801e0207c00074314758007008006cdb57c28803e04a6bc00120800047080015d400e99001204f14400344ebb14006803c02c024c882c4c00f6081e4d90015388172082116d0010ec800e0811bdf0000e8802e0802d070037d480060b1870004e08003b90c55a481b65ef03800de0968f4020a08eaddb000018805602df64001e08007ed1987f0800c050b88003a030ad400ae080425b0039d8811c329cb0001808027a700dd00803a06741c0030,
  0x800b2d0c1ba8803008021e9000f48804408003b907d050815448bd18026c57bc50005409e1ea700000880401b0f780144080089b001f80805a080e095005c64800c083fbcf0001ec8014498bcc0042080076103ac78807c0814d730002108378080999100192080fc0808cab00019880060803ba500a53c800e08718b7000100809c0800ffd1561e8809a08f39b500002480144fc21c001031d79c000808004bd00d2a480540803e0500084480121e3c5000ae04700c015c0b9a4c00d0080174103de3c815808088670013f4800a093256f000018802c2fcda00010d9e7800006080049d0119f480aa08010a501a86080360a8074012a14f9a001f20809fa3000744815837862c00b20c8da8008c0801ddb0607f080300770b0002208000591f36bc807866fb4c00a80803445002394830011a8dc00720800097080065b018e890086aae61c001801d594015a080010d011fb88050,
  0x800bcb010888800a0b13b400080800e7d0072bc800a540b10002c10df98004c0889b490000c0800202bffc00be08044ad008340801408062830004d881ae16bcb4001e080055d017e8080480e47b0008c0b2b9f700000881fe081d5a9000b14811e02412001920800e17003cb4801402a27400220a9710000e30ab44001608010fd004c688054bd5fa000ba21258c00800289ac0006080061700b06080360815503000934800c04487c008a0802ba30006e8819608408c700020480308efc5c000c083527500006c80aa0a3c80700001080060800d8b0049ac80c61ea59801a40800a3d005d1084c00f6990001208028f702649c8050080061f1215d4800a08254290001988042080353b00e694801e08003a108004630091f9002408063c101449080320801a03003a1c8024892fc4006608091f90007d8801e0801b410030dc802801bedc00300831ec10000b4803e0d427000ac,
  0x2788c00aca7277c017a08002573624d88168789258057205df440012133e40005e034f5c00060802cad00124880360800065080012502b405003003a884002406c0e4001805cdfc007a0811f390020c0803025e9200024080035f059018800c080008939788080780d25f00040074070006808453b300004080520810fd9002e2c802008006d900a8c480840809b17000cac8108034ba4000a08006cd0042f08018080986f000300802011e3c0003c1262f800541498a00034080006108006bb04f5d900440800593012f10802a0800eb900184cc012080083f006b98807c0811fd1000fc0800608005150246848098a0dad4002a4a0b3000700fe6700512081448500016c801c080003504e714801e01a298002c080078d002c20800638ae14005a080f91d000aa080580803373002e5080b0b7dab0000a1d154c004a77e498005406e5c0006c,
  0x228bbc002e0800c310589f8800e08017092114e4803a03eef800120767dc00020815ba50000d080160aefcc00900818ba700132c80420307e0003c0803a1301609880247a99a000080c119000b808005170cee2080f00800d1301410080c008020c300be80803808018a700113080580800be9092b20800e080141b1774dc80280805213000a2c807408015d7004d5c809c0b7694006a141900014056a68005e8063df0000c062e8800220677ac0054080694702379c80482c079c00bc081260d0008cc801c080050b00387c808c951e7400340c84fc000808000d302236c801e0806fbb0092e080700483c0003c080d7830077e880120800053080028726f6c500120800223130800802a023604003c080026b015fcc801e080013329155880360800dcd02232c80180b2af4000208670d5000028800c06b1400084182bd8006a02e0a4003e0800fa10c3c888042,
  0x800d2b10154480303ed0540038080051b0065bc805a08687530000b880120820cb70000a48058080152b08be0c80083477dc002a08024fb0941b080c0058130003c0a224e7000008802408002337b281080460800bb7093c84802a080cff1002fd0811a0c3e9400380800d130e492c8196080005908001378b76a1044608005510082fc813601e5e8005c088f73b000050800c082169b0000e88118da0ce800f6080cdd9003bf4807e0802f5700c0c0802445c888003c0800335aca580803201a234001e021ca0001e0ac3b4001208040db00088080100801021007fe0801a5bb7c40078808c8400282800003d1806cc0268429e00018081c3cf0001f0802e080df3d00057c800c0802275006d74801e080004f0300c0800e080e275000184802e50fd48006613c164001a08017d51eae2881f60801bf7000b04805c086bc1100019481d401cd5402b22765780252aa99ec006c17aa94000c,
  0x36216400520829981000c9080a408043c70005388028080016fa9a14882582246e8037203708c007268e0e00168080259f01afd080680802287004840800c6da3f800a00800d551d45e88062144184004229a760007ec1811c000c0801de1000844803008021f5007f1c8012942cc8008402440000160800139080038b03320500fc080058100656480120c1b18001a0800a9f084bb4802408135230003f4801e160900006a08002e306e85c8084045a8c000208000fb02a9a0806c08002ef00e638804666ac8c012c080052705c85c8186087d1370000a8844a080025108002a101eb050008091a74004808001df030f5c8052080103f3c018080aadc6c9c001e0807d4d000670806c15aa68007207462c001208211870000b08028080197913044080300800dd502a8a08050045c400034051eb800262e83bc0030376484002a080cf9d0003e88028299898001e,
  0x5a5d00048080049335ef80807a098bdc00662209400006281a2c007808012cd0af4ec805a080035b00f55080580801fb5026a6080200ccce00048aef8b000420802719013e7c804c1ec78c001a080a355001540803c0801253004628800c080118124f4d0807601c0d400300801625022374800c08001191242248002080543b000838804223fcb4002a08000470c64d080a2638264002a086c78002e083c7bb00003c8090080014b06a2b4804a0f23380232080274d00f29480ae080b6ed000198820408000a308002a505640104e223396c00040800443dca5448018080091d01785c800e08028ed00065880106a2f180018080303b0348d8800c0801247159a80801408050350007288042080b58d0003ac801c08011a101911c803608b1a3d0000308014080085d143b78801edd0ee40006029d4000160800469003c3c803e0236a8004608001d3080020b01f8b5015219d9f80016306ec40014,
  0x8073c1010b108040080189b1b417080080800e5905de8080640800d8703adb880140d6790000a085a1b50000b4805c3a7204001e0a7094f000008801c0800a9750811080440801d5d034bf8807808005f308006fb0026c901140800047080031d06c17100100267f0006c024dc8002c0800773022820801ca089a8003c08088ed001590808608d2a4002e0803419000528801e7770cc006e0803acd007df0800a53118c00bc080bc77001834851017bfe4011e1276680054273960006c129528000608060850033e4807e08017e1067a40801208da7401464412f00004444b8800623438340072090d8cf0000208030080062302570080602354c0003472c1f8008c081314d0042408016081174f00246c8006027828002408004d54b33c08018248fd0004a080009508000fb29ddc5002a0806139000268805404b080000cd9ded8003a0951cc058202d99000f0,
  0x52405800b6080214f0029a4801e0801d21001bd0801e08000c10a1be480186f56fc0082035b80007803399001ca03608c01d208009f7576ac881e6081ba15000b6482a20809ba1000478800408013bb29a84080026bb41400600800821030d54801608000d3080010d042c91000809b8c000460800871005fdc805c043924001208008410057588078080032929d8a8804e020614000cc3808400642cea34003e272b90002a08011c5013744804c0805437001a0480480d9b240006023418001e2beccc00842e4fdc00d23b2680005a0811db50026ac839c08c8705000084804a0800f17005b00833a6d9af400300e226c01140eae4c01a40cb07c003208c27d900005880042b1a30001408002810097788012080052f004664801e08057d300b068801e0800097080024b0c93750072d0f5b80090068728000c10a950000c08001e701d4288024,
  0x800359020184806e04ace00004080672700307880360861a1b000054802c080090701d5cc800a462180000218ad9c000a01d2f800242dc120001e08814ab0000b480b408004a3004164801e080003d08dcc0802a08040db000e348026982060000a3701f400c803d0540066680f30002e08088f3000264804a03d24000460800bf537be7c8020085564006016cfc400045ae4e4007e080c0bb0031b08138080102500f24087580800107019130806408021af048d68800808049df0275d8800a25f4040012080123706a380804a5cf8c4000a02f928004e0920c7f00003c801801b9fc007209388b7000018801e1bd67400066e076000080801bef014750800ab8ccbc006e080230b00152080060803263009854802412592c001c0801f8502cdfc805a02ef2000564d41c4000a0fe46000b037178000101000029080008309f06100e4,
  0x12bbc400300800dd5003b74802808005a70242ac800c0810df5000234800c080312701a79c800608118db001e78803c0801597032a00804a0806a67020b9480100800e8712b0c4803208009d983fc488046080eaeb0004748002092288002e0fa92c033608001990b1b7081400800ed10025d0802a02509c001e02cf800066080243d00214c810808020e3008f9c80066f1348001208001250348a4802e08001a308001e70205c900060802f0b0059ac804e0800e7d1bfcf0806c086ad270000788008060d58004c080715d0006f0801e0800f47011b1480d808000a3036f9c806e25e338003a55716c000c223b0c002a0289c80008669fb80004bd3330006e0800455019e94803caea9c4095431af6c004e08009490cdd9880282cb488002a08009a301e11480020fedb00030080c19700097080340810ae9000be8802408000ef0800313092d6100260530140006080275f005af880242d3ac00082,
  0xc749d000ae47ce5c000e0802dc703407880a0080d5ef006b88801833e448000202b12c001c08086a7004a7c800c5afb64001403e0b4002215ac68001809ec0f100001880f667d274011a05b518003c0803e7700186080300800209080079d00894100d22ecbcc019a08009a917cb5881f60b14a4012608005570065108042080015b00fa14802a0802b4b04ab68803008000e91869d8800c0800c5b0046e0807a0805aef0128448054080d0810014cc80060800a750020d8802e0804d1b01271480360800859006b10804208004e108007bb0049d50080080064d03910480600800cb569fe14800608322690000a0803c13bb6802940800043316a0082ee025ea401420800071bd1fe082d80800a7f03ecb0802a080607300191c802e437ac0001e039f8400060804fb700856880060800419027dbc80020e708800b4125380000a85191c0032059d68005808001b19001c8801e15cf84005c,
  0x565870056e08024dd002514808a08000a702d000806e080035991b46480300456f40046080af5d007b18807404e3500022080403100996c803c080132708f4cc802c08017bf0011848064041694000c02b71c00f008012c1043c2c8026d8037000240801bc5003e38802e0806fbb003a14801408018070035cc80b40803d970028c48088809db400620c8e18016219e17c019808008bf0a1c8483ea08002c507a1e08076080015d5ceaf4804e101898003606f42c00c608000490a4e20800c4f5528001e0dbc840030963c3c00140b5e8c003a0504f000060801d7d013bcc80bc2f7c740006080327b015d0080100800e9b005e20800608040df005d0c800c080028700d26c803008001910488dc804a21e8480030317bd8005808556ed000258807808041f900115880c606d62c009c2b13f4005a08000e902aed0801808034ff0016208032080159b002ffc8016,
  0x827aa90005ac806208006bb0043a880340800f4d0096c0800c0800b158cce088056098ecc002a01a54800160800ec3678ec4800672f510002cc88e980060072cb8001208023bf00137c805e01a53800300802d61018b28802c080085f0221c08046080245f01a8bc802608003711f9978800a0800b5754d0ec8024549edc0042063be8001811e788001408011a106805081300800bcf00723080140800335014128801c08030e5000c30821c0802d43004b78820a0314f403620800bb90d9de0802a080018501a5048028db4944007a080025702496880ac082ef7f000150815c08006d3079cc880080802a01028b68800a08007c90038f48048b09acc00440802267117e0c801822889c0054080139f1465948060085d0a90000bc800408032a70413c4804a7801a800460800af3014f4c803e080def500034080100800f5b0050a080020dd3b4000c08034d307264c80360868a190001488016080025707dc1c803e,
  0xae0f0000e048adc007007998c00780802653065cac801208002e3032b80802c080328d01ac38802a087427300002c8042080855100181081bc32603801bc7ddfe0000a8016cc002a081b26b00025880023c09dc00460552480008080008b080013d498fb9003a080012542df44802c08004bd1365a48096785de0015c5e02b8005e057d740042679b48001808017bf1a2e18806836e0a800d202aacc00dc0804d270016a4812201ed180414080028107bce080e2087d8c0024258b1c0044053a7c008e811cb0001ebc9304000e08039af009a78801005d468002608039bb00d2c4800a080285b0010f880120800cb901ea8c806c080010d019e0c80d401faa400040800a992090c4804208010a500124880cc08a337f0000308008081dc21000c408028083f10000808011a717336080700cea000062379a24006c56743407fc,
  0x81230d0000fc809c0805d0b0025ec800207f558006c08971a10000e0861c08031a9001818805612bc5c0226083b01b000090819408000fb032c38800c081ab33000d30803a0803a0302c85c80502a81940048080556f0015748022130bd80002029054002a0c4c90001c7665d800086963f800343d9140000208004690067e48010081e07f0006e4801a08003c71175988076080135d0bd144804e0803b890023a080661a208c00440800c9d0031c481720814c23000bb883d80807eb900031880f8036f08014804f308000c0809527003d208014034768001e3c68cc00602e514c00420a1ac8001e080107b02f5dc80ba0804bd90003e880180844ea90000388058080a86d004668803e05ff44003a0d3488001e2fd2ac009c080700f000c0c80180800c5f00d08c80d808f52c00c0410424014c13246c01aa08004cd00ea68809c5220400118,
  0x26c5740042081316f003168807408000c5022580807e0809d3d002d64803a0809127000210805008044c9002650808e08000b51406f48014080af09000b2c805e03285000c20800e7158f0b48234080357b0011cc8124080009d1191cc815808001c900e58480342d01a4005c740ddc00063e302000780803215002fb0800a08000710513cc8006080163d0032d0802c08005990066b88016080181d004704800e01dbd000120819b3d00037480e208e4edd00001880ae07cc740024abe04c010a07ecd001a434812806460801159025a1c800e08000b303b1e0800a075e94005a465408001810000430c06d8807860f2280006cfc03c00860803d75010e20807808020470075b0800413000800060579840074080283106da0c800a0807e670096608080036f2000126434e400480898bdb00007c800610d960000a34ce9c0032080922f0013e88004c787200096,
  0x80224b010c5c8030081523b0008c4801e03c468000e08004cf38828c801007d4cc00a4049064000a08011270280e08008235af000760858e2900009c803c080015d086cac8194080467b001e4c80280800ffb009e6480440b9ec40012081c9c7000188804810dc1800580272e8049e0824fbb000b0480c808001e708002ef00fadd00be45dbc0005c64ba28002804b3a8000c08000a3442da080503eac800030466d200010080363100210080420800277080047f0190a5001403b824002e080018d1d81e8806c0248a0014c0800c773719c88046224bec0032086f3800400318780068476a380006080067f015f64806025466c01c209fad8010e07975c038e9a3bc00036172efc00146661540012080015100b948803a0800fa1019a648018437694005a02a39000500800713006430800405fe98002c0801a891d55708262,
  0x800d4f241950800e080033700bd1c807e08001e7586118801e080552b0226ac804e7faba00100359e200108080153d004b9080a20bd87c00900800ed100432c802c06b0cc007e0c77080024092b10004228dad4011208000b501ec7880ce19ce7c0012080160700f548802e080098f019c74810840cee4000c08001390876cc804e059e68000c08000ad17ba108098080003d0c35808012092847900001480180d30840054080114725195c810808017a50090bc812008066d10002e481080816d1700030480be08009f70030d880141c8e800022026ba4000e0cc52000420820c4b0003a48034080072701a52c80020f251000f0091338d00001081d40811f050020f882c80814021000288801e35fab4000c0821a910000cc804e106398008a080279d02c8bc8080080030152ea0c815a0b3fa0005a08047a500051c80e60d40e0007c1eac980018080035f09dd888012,
  0x10883c01120801ad50043c88060080043f0359288006b1b424008096208c006483127c00080800bcf1bf3dc803a085500009c8b27c80044021dc0001c01c6380018080dcd50021a880901195c800180801a6b0d20d8811603acb4000a02bbd80018080189b0be518804e14f4cc006c7f9c5c008658ca18006408000ef1db2f0806c08638c300013880bc083a4a700028080460ce2d4005cb940bc005a0ae99a900000883de08000c708001f7023d05005a82e1d800a8080098f00bc98821c080157f0050f0803a0a3ead100000c800e02db00005808021f505a2d0800e61a63c006a6541e0002680263c00dc8244cc00062d2e5000d80376e00048dd38b000fc080a33100c618800608008bf2928cc800e080a1750002b0808a638d340046bdc7b000bc08002ab033f68814e0245c4026a202158000c,
  0x81503d00114480a269c1d0015001e0d004aa08001d303421c804c080059f035bd4803809850400780808dd90041fc80c40803055005c1c800c0801fe712329480120800b11430080810e0804d5102969480320801619037a0080162c42f400140803b110245e4806a0835ae900010880240707d0010e0800989028d9480120801f4908ea70800603f21c0086080161301f9888030c959c8003c0805975009e208066080035b690e54800a05a180005008efa000840805dd30005388112035d6c0222081126900063080f603f444003e08a52ab00005880121dbc1c007205d800009408004550043688008080c4910014c880540d06a00168091ec630000108384438aa800580800e2f0011e8801404d330001e086faf300004c801cafe36c003c0803a67001914808a1ba3b000f20800d4f008ad4801c61debc002c08003df1959d48030106bac00042ebe94002c,
  0x8005cb0fc34880c8041bd8000c0826a130001008010223620008c876ba8004845beb800d011a468061283baac00f00800133025fec80180800b89055e6c803808012df000e6c802e080058f03a188804e080081503c114802008453d90001048078080468d0067848084080a76f003274800c08018850009dc803c0c9296d000004804e08009890028e8802e06cc8400b4080045595c10c802a08006a3002580802c080c4d3000128802802fc28001a080010705a3348054d31ffc00100875db70000b4800e080096b0da4408036092e16500001c802a080079d0118008048080218500ba50802e080428300f234803e0801915067778805a200000b1b1f84802a040af00030586b5000a205569c000c0800aab01904c80960588c8003a166f2c00485d8ebc004ad74b90000cc52538001c0804193002340800c02e428004a0800641012adc800a0800ddb048000807e0806ca100173480c8,
  0x3f539401d6705188002e05bbb4001e08003d10f9990800e12e50c001e0803a13000f388070095628001808001f3036eb880a8080025108485880440800373007d508142022d340020080084100bb3c802e0801a170040b080080e6e40006609c34c002a080155f00e8a0804c1b74580272069fbc002808000c708001151219ed03ecb20a6c007e080062b014200801208039250014ec806c08002a1080042d010a55000c0806a87001ffc80647be2440026062278001601d2bc005a08097b1007ed8801e08006076b52fc806e01f6a000100834e1f0000c0801e080243d0e576480ae0800e95261c488008080067f053bd880666ae55c00c407cf8c006e1a82e800280802429017aa8803809a7a8003a080026b0063548012080080f008d90803c0636780030097ea8002408016bd01dcd080180801e2f08e2c08074707618000a5a246c0036083f18b0000488018,
  0x811e1b000848802a19d504001e080009d080057701b179001c07d730003e0800a8500770c808a6d18c0001236722c005208011ab01d44880da080010f08002e70354ed000608024790164a880760802abb00ab6c803c0801a7b0030e4802a0800029184800805608006f7007ae4808220000113f147080f22d78c4005808013ff33e4248108108a2c0446081fe00022801edc000629b410009208030cb046bdc800643bf20001841d6700180069fb0000c038018003a0683c40074b756fc01b603b7700016080fe0300024c8018ca12bc001e0d354800361a4bc40026083e7ad000140805e02ae6400560a47b8003418c4b0006007ef3000320826b7f00100c80047cb51c003822b69401fe0800269050d8880a20829ac10001cc803c080044f5810ec839a11ba88004808036e3082cc8800eb9a8cc00348616540030,
  0x224b800240801981000ea08044ac6978001e082474b0009a480240826fc30000bc80600802cff061204800a08006c50bda80800e0947be100001c803c08005c900412480a2091118005a0e734c043208006475ff99082100436f0000a080095f004554805a5506c8005c0802f830277d080420800281006b6c809601edc000280802975064d7080bc2a80a8008e032ba40036182250001a081948f0002bc801208012b31fe2688048043058008a08003d7011f5c800c0800cb90d9bac800a080001f08002413d0e79002c027bb0002208095750007ec80240800d2b2211e480300703ec0042080085f29a300832a08000b508000ef055ddd0516180001757fa80802c080b501002d08802808001b100e118802c08333250000808004105df8000610e684002c08000fb0800223020f850060081413d00329c8048080058f00b84c80182dd09400060878ffb00002880340802fab0a54e0801a0291a400040802e070027b48026,
  0x59db800109181c80024080189d09aa10804801a64000121021ec00320811359000c08808e0802273001344800c080152b005304801208003970737a0801e9f55a4008a163f50001e02664c0008149d7400060b4178002208819df000084800e08045c7028658804c080bfa1000cc08038815ed0005e080033508003d101023d009008004a34c5534802a2e30e000261f26dc001e026078003408040db0019b0800e08008e90f3754805208033a1013290809038cd300036080051110904488940303e400ba0800e710010688062080010d08006ad01150d0004080022d51876c80080cac4c0004082b20b00027c803228e500002e08023bf00a26c800e0e574800220939e8300000c800e13c2c8004e01d90c0054305eac0030080b0fb003104801208026ef036e20806c08009f700cfb88022080103f01b57c81d46d419c012037863c003c0832c7d0000cc801e,
  0x7cd1cc0020025b640064081c6db0000848050c25bf401840401c4002a2ec140000608937610000b4804808472a300006c8026080247f000c58800c08001c909d9c08060081f0bb00008081966ee6bc00080814f570031dc801c08029e3006c84803e026c30002e097cd7d00000c80860805fb3004ce8801208d89c00ae0e393800ea02ae5c03b89ad90400f225a18000300cf620000408030a3031cc880a808000834e169880261890ac0058080a40f00d29c800c080092513e624805010834400764f0458004a6b4184004c043b9c0024094049d00000c8030080010f080014b062e75003e08866cf0000f8806008007455967f8804836f7d800ca08017b302793c8008080064700b44c804c66e81400740800101070834801e03eb5800240803941000be0804008052c300342080f607b174023008007c301a89c859a06a6600042cdd6240012,
  0x80038b25d3ac803202843801ae0800035657624811a080074b04732880800800af3c9f8d8803408cacd500006080809bdb6001082b357000f008016f703a910814e0808105002f04809c3361a400ba0801ead18e86882f008751800060367dc0010080186700480c802605fb70001263d4cc002a088def9000068800a080033d43539c80e4116d54000c19dd84005a0800083080015b045e110002043fac0054115a3c00403f42cc014c193d74024a036c1801b808027b30222b88034b5b60000aa088c5400160801549016380800624cc3c00e00f057400100d686c00360800b6f043908801e080022d03e03480301bb6f400740368fc00fa080acbd007f50801408000f10320f88004080008b51bb80800208006f704ea9c80120800161012d48803c0c06a000e476545800d602b6a401220b775802ca08017f3056fd481a8,
  0x11d39000202f053000dc1cb94801920801c8b005c7c815003194403440802d4d062e24800a08ef8b5000048801a08000e9037334801c01c5cc000e0249d00058080856d000f00805a0802a8b0005648020c72c1c00066afa0000660a3214001e0339280028080041b00cdc8801808005a76824e880320a2fd4003cb5b784003a080222b03bb68800c1940700036080452b022bcc8162080051534a0a0801a0f2a74002a0344180078037438002a0c07ce900000484560800ac11858488078027e68002e08eac4001808c3c40026080044f052ee081ea0800137012d2c80a208000e9080025705c92900060800409020e5c801a0812fd7002518801808011390013e8802a08000a70f82dc8022080026900678080b443f038003208011fb471664801e0815a69002728807c08020fb04ff80800208001d30bef64803c59df44001819996c002e77bfc8001e,
  0x1c97c00c40801709000c84878e080070906b048801642a0ec0036080195b0c0ab0801e0896dff000054808408002c5064e24806e0800dfd010270801608010f300474c802430a3ec002413917c00382791c4001c0836107000444801a0bd3c8010e216a6c00281349f4003008001c13813fc8006080319f012e4080060800e9b00108c80140e13a4001208007db030cb880fc0800a8b00dc108090d7f8f0023a75a9c40004080962f0006b48032044bf000280800d03028f20811008000ad08000e303cb81010808024cb01bb30826493b098025263b224000408025f90080c48084080023900756c803628dec800d809337800020800679084dfc800c30f934000a080035b0a474880087acf78005208050530257f48018c1fd64002a08069bb00fff0801208019450ecb2c8048828c3c005a080b8af00043880540386a0003008000fb270000808c0543e8022c,
  0x81848d00074480180814f530019bc801808002b369a92c8078080417b00293480480821ea500021c8278083fb4016e0c27e802f22942040038080015b080085900b7dd00460802717000b28808c0ac520006608061390038a48028028bcc01ca0d4f90002a0802cef055bf480c60800125019f308048102e8000043fc888002408001c91839908002081625500122c808e05b830002408009eb9592c8801e02d03c003c1067c40014080010d23620c801204a7f80064080072743f200818614b62c002c1fdb4c00284541940062080002f080003ba9e72900d66149340006080059f09939083c8083c31d00004081f008013f3004b6080420802c0f009204806c160944004a08068b1000a10802a080004908000a3c704bd00180801a2d0145cc8022b58c78005c0800199017bd0805e0804d650342b48032ddeab0001801d660001e0b761c00a0042804003e10c2f8004e,
  0xce4f8000a1c56b400384963cc00460800425026a7881a08c12a8000a0dbdec0068080622700f52c8040080010708001330ab4ed01e2030a60044a08018fd00de7480120800445008f4880040800061080018d06a621001e0803ba70657b4801408015cd01b074809408024f700219c80069172c8005408013ed05f8e08006086b94b000084802a080010104f380802a080611b0002ac80500808c4700adcc801e08107ef005510810c06d3f800c23b6d4400240801d6301480c801608009ef0a7c4080300801f0f003660800801a410000a080065500660c8096080434f0009908104080d069008ac88106080006108000c1242a0d00500800a8111ee14801e0815c8f0006e080ee0800ae52c190c84d0af9eac003008007b543a4ec80060800c731dae38805808003b304eca8803c08047830264908008080146f002a8080d6052f2c001a080513500046080900801147003880804e0812ce5000224806608003590073d8800a08012cd001c74802c080650b00499c8034,
  0x801c0903f090802406cb880002080ddcf00047c801c080014b08001c11658dd00ea08009d91e0288803c0800e09031b60801408033b90035788028080005337c668808c3a8bb000220818d8b00018c8002080155f17d6f8801e08000bf01f9dc802a080264b026918801e08002cf0438c48016080023b02505080a40807087000e9880280800d8d03256880060801da706e37c806204c2c8001008059e3000288800c032eb0002c080052911a53880280809fdf0006d8815008026c3001518803e0806737000aac802e2aff900020086bf0001e058214003008000f10629a480106c594c008608001af014318809c3ebd50036012235002bc08000a73eed28817c080be8b000b60807008688000027cd734005808009fd0085d4803e0310d001ce0800e590a4f84804c3c8d540068039884001ca31d9c003c083525100005480260805ea5001a908082079b6c001408000df080011b01983500520800c070097808014,
  0x39180006608027a70567848014030c14005a0800449003ea88066cafe1c001c1a57ac00541900740068844f6c001005313c002c080071f19eb44801602d1680030080d82b003438800c08000df080017f160bc1004808e311f00003080484a9a60005a080020b01734c80d84ad6fc0062275a280028080c3c70011b886ce0806d2500466480401065b4001e959d3000180800d3d0550e08036d80e040038080050300773c8010080d9d30007d4801a08006a103985080762e9fa4002c16d53400d21539b800600800b7b003f68800a08043c7000a5c801a080099b00a9008004514f98000c080135701da60804408127f70010e88034126510003665343c00324701a0007c08000250db9a88054080172702b3808002080108505977480e217d3d805c00849efb000448828608058f10005c4805408004cd0074ac800208013d9001280800a0804879004f8c801e,
  0x88471900002c801828493c006a630a9800780825bcd0001f880500801597000ec880305112e8000a08017c9008004800608003d700e388800c08153e3001d10806e0801c4f001cfc8034025e9c005c080166f2b22cc815cbea0ec00e408002a1013bdc805a01bbc00022099aec0710080015108006b900d655014808005cb0067d4802c0887b330000c480220800751c4a9d08014082d40f0008d8800c0804337001f90806c08670130000988004132ed00012080092b005064808043263400104934c400080802a6d07d29c80a00848c40092064048001e0873bc002e594b400060951780000c080004f04ffc8802001dd2800040800b4756d8a08182036a0405400883f3500001c816208017f5111fb880a808065e30133a8800a08000891fa07c804808011a501b144804801e42c006008010a51b71dc80320f32f0001c080241700103880182b2df8002008006230044388004,
  0x8122c90033b480260afe38000a74778c0068039694004649618800960804aef000e64800608002e701e2d08008ab9100000c0801b83023f7883de080050b44c03c82ce080329f0006f0805004d1d00046082897300033c8054095a1dd00000c805a0ce208000c08033250019b08024080959b0002588008080006b073f18800408001910afad080b475457800a80804d810016f88018080049300427880320802e9300acac8022080004908003f5051f01003805c6300102043a9c001e082d0e9000250808e0800acf1107548092080385700c350814208001cd29394c80120808ce90006188008077068005e08003a9005094807e092520003611eb9c005006f79406b80817b31001bfc801e2592a8003008006bb7654f880180800ad9002d188008097b88004e0800d0f00c83c801c080d8910009fc8018080051102c46c803c0801c8d003b9480260800755075080801c080023370da18803c03a830001a,
  0x8000b508002650149a5002408018d9006a3c806013b974000a08002390800283023119001e082136100012c800c0808425006804801e080002f0cf798803c08056e700f9008006022314006068d5dc00500a878401120800985005fd0818807436000c0080029535b76080881e68d0022203aaf40102080614b000fa8822442e3c000129468c400106f13d40042080ee09003318801206528c000e3dfbc80078080bd0d000ce88076080003b041d84800e08082b10025c08028204510001a080b86700085c8072c2fff800fa080f3d70014f4806207b0e00088082c5d5000090800e080f8ef002a048012238cf0037067cb90006808057ef004ee0800408a97f5000018803c080082709efa0806e6b192c009c080042d08006410061ad01480d7f0400120a5d9800905196780030080064958f78880e6084996100003480e41e11e400de080632f006e08802e3eb9d40054,
  0x89b2ab0000308032156614002a912398000a08123df0001d4804a4e4870005e02e0440038080020b08005ab00edf501443f285400280de57c01040813f6d002b24813803edec01f8081cd8300016c800408072550036848042060c18000c0801d39021c0080f00800a3d3179a080980807991000d3080de0803b81001d2c8256083d95d0001c8802a18b2d400e6025618002e08000bf022d94801e068790000c08007f7009d988026081cc810000dc802a0807fcd008b28801eb6f5540030039bfc001c0805633000684800c2be594001e08000e308001fd10e2d100120f900c001e5ccfd000cc08003f50809e8803e08001f305ce64804c0801d4b10197c83f20d7f0000120b9e2e1000004802e0802be700c780803c08034ff0014b880360807efb0020f4802a080061f0063d8800e03973c009c08006df049da481fe023cf800720800cb304bd54809a08045ef0011a08140081a5a5000520801e,
  0x6fb8800242a4aa0009008018d90042c08026080025908004490088cd000c3d2b0c0060080d76b00063480160800af1008d9080d40c351800ac080038b004e30803608001fd4bee74807209e5e00024081dc9b0001088032080010f00eb24802808005f320304c802a08004c786e8908032094ecfd00001480fc0802eeb0901c48010080055114da1480ae0c2f58000c0c2ca00026080d0cd000d4c808e0824fd30000a8801e0800f9542c42c8008080179f0027d480840b2cac002ec406f8007821c618003e0507f4019607101001be07a2b401ea0801b41075de081640800ac1017cc8804003b208005471ec500024081bbd50002b88038594db800c67ac8f4005201a1a80104024680012431141800241c9770009c0800277008298809e6962b40030082892d000154804608033eb003cf08080605cb0006408019ed0185288084205bc00228,
  0x1aaf6c000c080058100738c8014048d3c00120838b7300005880160800aab003624806e080001108000f1207ec1007023cca0001421f308007e032a7c00520225d8026408001858ea730811a2ac7d4001a08000e50800371011be900b808039a102c56880060802b5500477c80082b2814002a0800e8707f7d880362cf89c00120200c8003a02763c056c02b2740040080e1f700708c803e231eb0001c02dcd800127e471c00088a65e4000601c378003c08009770d21c080100802f8300726080502de380008208613c000e27faa0002408000c501f2e880165693c4000c0315fc00ec080396b0636dc808203cbb8023a0812f5b00120c80c008146a50011ac8024436a94001802037c003e03c2b000400802e93051c9080380803f9101fc60801c01e3a8011608009a3003afc801e080026b080029300c08104380856d430000508034,
  0x894ffd000060801206ff540014237f4400ae08000fb0800125096719005aaf6984001c50f3c4003c0801b7f00429c801a08002abc4bca0800c19f618000410f5c00018080020909a05080020802f810065a480ac230c7c00240801583009ef48056080b08d0013c0801c40a6b800060806d6100401480de08004eb047f4080020809c23000254801608e1100038080263500e56081180800eed02ed10864a021f5c023438717c004e079d68002a08fd3f100005c80220805f9500414080963bd4ec001408104bf0024d480106f996c002608dd0000a6035dfc0042080142108835080420800599992b2c802604a1e00004a5e7a800080810b610014c8800a080000d08002e360b3dd0078080051b01f554803e080c81d000c988010cf8f88001e08003f501968c804208165f70001c8811c080b1dd000cb08208040860018804e610000a08000590800095159565006608002ab017af08042,
  0x8000e3061cf08088080259f016620801e082211b0000b4807808145630003fc80180800101010884801e01ad18000e080431f0020248018080340f002b6c802e1d87a000ec02b108009c01b490002a021f2c00880800dfd0012b4813208004ff019548839e080169f000c948012084398001608108c100030c80320803bcb02465880ea08030b90115c4822e0801f01022a18801c8d94b0000e3064cc001c08000e3080014b2acbc5001e1cffe000501286c0004808040a900d6d08042081cc03001c348022080472f02ad68800e08045e30022b48088080a83b00417c8012080030116de988012644cf400b6023eb800340803ad50055e08072378f9c0048083a20100056480140bb51c002206e34000a808014e30039f083c808000a30251208432080e4c7006f5c8024034724000414772c001a080136701f65880520800a97206c4c801211d0f000140d54a80022080325900735c8012,
  0x803d790051c0800201ffc4005823fea4003008000956b51ac800808001cd17d6a480180800737019a0c80de0800107cde8f08288102620000c080024b15d4688004080bd170003008098481ed000040ff888000e0809fc005e0800397017730804408004c708005c9003369002a09ea7c0150068e240010080cbb90001ec802408002cf00d1c4800813de3c002802bb6c003c02cf6400c0080020b34acc481f408003fb08005cf00571d0252025ac8003a21de9c000c8d6c0c00500800259512f8c8010025314000c08000c5080027702634d00060944880014092170001008009f70028b0808c0882bcb00003880541a7bf00052080051100792c815c080899b000cb4804a080062f0047c080c4037a8800d40acc1000d2aa0b0400e80801c450a515c80483f281400060800167022380802a8617ec007e080020b0332d08168085b05d0002a0800e02e654002a,
  0x800c730e499c80961a1d680020092578f0000388004080064d423c6080500800f310b1a0080480811fdd0041f0806619cb64001c038cac011c08009eb00884c80be0800cf700fa38800e08056e7003f4c83c620fc50019e033ae400360800cfb00290880160801d890155348042080016108002570cba49007a1fbe1400240b8561f00000480c00800c83023dac80b80824421000a7481940814f47001b748028080d8230011ac803e08003fd0b6648801c08012bf02eaa080ae0803d7b00060c802a0d67700024080010dd155d881d6081270d000244801608011e70c60308092058474000c08004cf0164a480705af354012e064bc801cc137e8001b601b54c003003429c0020068b0400120801ee301f6d0800c06dc48005208001150b553c8036080310901390880b60800a7b19193c80581d3acc02008f6c2c020809a86c006208006a101596880340806209001b30801408060790225888034,
  0x800061080021d04395100c808095cf000380808208032b300a2fc8018080016f170814801e080018d0098708020080052901b95080126e6b24001c0802b8d00056480143eb87c0052080131906da288372081a0c50000fc813a050350002e0800095043d7c804a0801fff003aa0800c0a68880052080079f06e5ec8024054f3c002c028a840066d2cce803be08040bd0008648026309a300036080215f001bf4803001ce04001027b9ac0014078c7c002208002b3340c9880080800a8b009d5880960810f790001548022045a08004e080788b0006fc807e080028115b70081e20abff4001c020ebc00020800595232300803001b22000040804bdf0192d8803c67152000a808140170006908048480cc00032088825f00002c817e0804513003c6081520800329080033b01252d0138d166d4004c01a16c01e00c5a6c013e179fb800540801ab90418508008555dc00016,
  0x97a8e700002880be08e47c003e08217210000d0801608066470003cc805422005c002c0801e3d04b7f4806408000f103d4c482644612140006307488005c0951147000010801e01bf8c0012119f9000720c2d8c004c0800cb500a014802a89bf80002008007e10ca3c0805a094ab4004e16451000b4080169700251882b04d4018000c0800c6d0100b0802a1c0254001a0b1a580064080815f01464080869c937c00f689ca88003c080025701e91080b2070914000608001250a4220801a0a841c004e0809c2b005f908480080028108def0803c0be7a80022c4fc2c006e08001df0cbed88010080044f0070f880780800757001f6880200af27d50000088076080103902ac9c80360264f0001a285b540028080014b00b5a48014083175f0000dc80460c622800120800cb31a38ec80060804b6d0285d8807290b10c01be08086210022e8807c,
  0xe0f20005aa112a40172080557900559880800ae308002a0c48a6f000004804608008213aa9e8803eb36194018c080f3af00071c80643bfb8c004e0806b2301161081225531bc007e09dad97000010804e080427d009c148222054070027a092ca3f00000c8030112f7400120822bd90005e8802c04a200008208052b1005214801a080a7ed000cb88028a062780020358fb800300805e2d007c488016d8a464000e08002c5062ef081a4080cf070021c88004080333500abc0800601bd74001e08007bb5654b8805608000a3080033d032add007008000fb05e32c801219a7a801b656822402ae0800cbb00508080100800959034260800c292d5800260800977ba68b4805a59d698006c08006cd17b1b0813602dcb400fc0800e210111fc811008247a3000494804e331fd0000a0af17c000e06e06000ba080004f0a783c819c080136914865c801a0800abd002240800c,
  0x3a32f4003c0758a4003408019510fb1e4800e080010d08002930315e900d20801f7b00200c802e08005d503e148800810a90800460800dc90071f4801a08604330000688058084ff850001f88002024fac000a02a960008c08108c7000128805a0801b05078a34803a080013303d92080320803833000efc805208002876b6358801e154d1c0006080006b0310b080320800821076b4c80ae0a42d00004b51b08000608003fd03a6bc801a080a693000578814208004a34f145480f20800a49012be081500eeac0015620bd3c0064080060d0060e480600808ee7000204801ed1c55000200802e01097a9083ea0253e40030080005308001250bc1c50040080a3c700027c8026025cf0000a1c167c000c0811851003a1480803d1f3c003c04537c001602ba400012080135702baf480bc0957aef0000148034080051151dd7c802a080032b008d4880060803979002e2c801e080009d036f60800e0800d3d0d66548012,
  0x1f8b90002403cf38011808038530343f8800608028ed001c5c80680800233012b2c808a0801181001a788010080545f0104b88018080c4730058c8800808016690593f882380800b570c0a68801805611800ce08024f5000c2c800408001a50227c4809eac79980018080092f003028800a0c0b7c00ce080404300e30880046c7b600270080a9df000a8080c218edac02c208099c7003f78812808024a1000718802208002ab03a3d4803e08000ad08002690c21c9004608603050000b4800e08061550007c0802810ecf0001811fac000381abe10005a0386b4000a01ea3800600375780044080010100ed408024080353b005c48801808005a7002db88004080052f15174080aa02aa4c002e054f300066080050903a8cc8108199c5c02420619d000c00a525004dea9545c000e0f7048001205e924001c4bb3c4002a08008bd002bc8800807b3b80012,
  0x7fbf20001e081c445001874804e0a9bf8002e080082700d25480807e32e403e4c257d400ea42bdb002a639664c00040c800400325cfa380046038b5c001a10010800126131ec00a60800a13003768804408004c73470e0801c090768002a0800a990481ec800c08b5f5b0000548018081db1f0005f4800648e580003c080064701df28805a37b1a4006008002c506444c810e08000ad08001330599e9000cc8a06000140a54a35000008803403e190009c0800e5700b298802c0865fc5000040803a08010b11e58ec8020081b4fd0001b48078080007f02d70c804c080010f33e3ac803e07c528003a080008908002cf051ded004e08014bd0120a881d003c63805620802a55001eb48068081568b001ffc807208018c70009a0802e21f41400320222a0001e08052c901e90480040e643c002c083b42b00004c8034080c3470015b480260800bc303abd0803006bcb00030,
  0xcc1a3d000004803c080569b00785c80ba0649580036081a32d0006bc802863df8c000208024190751e8801c074760004a0950a1b00003480340803bb9000a5c80740806db1000f14802a08352df00033880280e17680062080333500fc1c803a08003b3252360800c0800427037938805030b99801a80873e550000a8822e0ab474033c01e3fc0234082785700033c800e080055d8ca04080780a0d97300001080ac047478002609bd64008208090850032b8806e0817e40006080485900224080300800c11033160800c05f218000408003cb010140801e0274740020081d30b001144802208154b70019808008572ad0006c01c4a8003a08004bd003b1c803e677cf80046547f2c008c54928c005a0800f250052d080180801ca3002fe0801c08001750a04e8803c0800a6f8e61d080260273bc00fc3f318400240912f6d00004c80180ab4f4006a0803455017d608020,
  0x8022db002148803e2727bc00460b1b10006208013af017c3c800a080e02d00106880fc15ba6001700224c00112080127d00741c82420808b5d00038881860801ad700b92c8066080f6050005c0809a2f373c00f01e42fc0110029dc4008208001b10233e880cc2c5710001436fa18001216414c004c082e6a90002c48038041ddc000626cb9000222394b40090ce5e6c0042080179502b3f8802408022bd0a55a080e64eed140018082c3dd0001248022238620003c4ad04800200805585035138802a25e224002a1a7dc0001c080963b00031880da9f309403f40800acf1d93dc83d43cbadc0016080152b03f558800608000c5bae1cc800c08021fb00069c809e06164800a208053ff01c6e4802e1624380014080d9d3000110804204837c0018410ca400048f4f240008065af400222ed760000e,
  0x80085100c8f4802a08012c11e65b880440c5d2000c4083b2b50000d882420b08cc013e081ec91000b188064080034700b31083e00a18f0013e037c6c00360b12461000008806a08000431babfc800801d1ac000c13fb1400162fafc00006080d4590002dc801e027618005a080675b02019c802a0810399000a508018159840001e080bee5001aac803c80862c014608000b308000c506fb8100040806da5001c38805002d068002ed05da4009e03dc4000e8062430008a0b7b64022a065cf8001c08088a50002d080180800d8d545be0802c080a00d00365880040801df9059040806647f99400141484d4033a08017c9000ac882940804db30393f0802605f1bc00220800b510077a0803c02059800269d12dc003c03f41c0012081e3cd001340800608240fd001154804208013d9052c108036c8384c002e08006fd02d078802a0ec5d4004e,
  0x8082150019bc800c0808cad0034448012082e5b90000a8801e1b5334000c080013d125c648012081263b000630807e080e7f10003cc80bc99ed2c00169087f0002c08054710010e880180812ab7002c9880580803263001608800c080173309d5c08038440fb000280808981000300800c08012b92ca49880980803b23010528800c08039fb0012e080d60800cbb4770b480020812f8f000cd0815c08113b70012288096043acc00cc387c04030c0810e8b0001dc824031f84c009a080006b080032907d7490060080049308004c1004f6900060c165c003c1e4a7c00120805dfd006e40805a08006836caa04800c080acaf003c6c8042080325900069080d2080041b10b51c80180804ea1000edc803c080006b0cce4c805aa95f90001808000a308001850abb410002027efc000c08050e30357ac800a13fc500008a84580001c08012373bcb38804a56000c003a0805cbd0003c0803c080eadf0028c8808c0803029015a90800408002810204a88036,
  0x80063d0186d8800e080238302596c800a080092f0a0338803c086b8000200800905543940802808000d308005f30110d1007a080078b5fb1b48006080f76900199080b4081e2570005488022080052f006e1c80120800f5301ffe08026084f5550000a481120800edb03b43080926c0b8c00221d4ac8006c080030106261081e80e21e000f0d5adc0001e08eb29b00001c806413dd240002077c18003659eb94022e082c35f000a108156081955900176c8018082270b00052c80040800d4f001674803e03cf700078080055732ff6080400800463077ee0806608016ed0a39bc801e0800d85009d0880120809ef9000abc807e0815cb500013880c801fd78025c080143b0e29b08278083436300014080160804273020d24802408000c501df7c802a08003a9724368806208024b50008b480662604f800c01ce02800165f53a4001208031910004c8808020ad780004c466b000eab861ac0122080392f01fe08800a,
  0x83dce50004d080a86cc1a0001e08001df00d54c802a238b70001e0801d99058d2480405fb584005a082660500012080420800071b0ef5c803808008290045748066081f09d0003a0815608394210003f481b401ab44017a033c1801a60809d150010f4808a08058f90245c880240801c4f001fd0805a08008e90800955001f85003a109e780050080a12f0031b8825608002ef0066e480507b52b4006601cdb0000a05af6c0002b23f5800280214c80072080018d01f5e48060816c5400240800e6b06050480080802db302bce4804019293c00020638480004889fe000480801fff035070804e080013908001b10208bd000e21a4d805760801e250018ec812c0800097153ca481d80832e8700024c80420800049575e20803c08139db000888802025d8e8007ccfa290002c0952880010080c59f001038807e080b01500c06c8026029c500010086d9270000308054080122b0bf0e88060,
  0xf0278000a783e6400b6080883d001fb88018020608053a080b7d100016481f6082cbdb0001c880127a88e4000c08021b303a8e4802c08001f70800427011bc50004080018500ad648062094371f000028801c080013704bde0800208002a5c9efb4803c0840ea300017c800a082bf6d0002d08066077514000c01c08c00180859f57000234801e080010f022800809008005d58ba8e080ec080098f0060e8804207de1c00400852331000084800e149438008a6e567c001e08007ed00d1d8805a08001a5015acc806608000b308006cd0179c9001202e16c0028086ce0f00003c80324d4f400030d003600004091a0a7000018879e040fbc0012080052f0072d880e6080007109f4ac800a080016f04774880124875fc00321f2730000c8272d8002a0be36c00060a0b8b5000008800a0804b25003abc802a080010108001cd0176110012080151103b3ac805a080110502416880560802a8b00106c80122b2568000c,
  0x807a59002940800e0800d8d1065f480640b355c004e02fac000321f4fbc004608cc10000c1945c800140242b000240800647006ab8807c027db0013e08021f1020dcc810a3fcd4001b4080144d017808815c080179b1a862080b60800a61009c8c80061fb878001c080df5b003150800c0800061033c48807203c0fc002c080a0d9004bd4802208006f12e7aa880140801a210f5110802a08007f700719c8054b1979c008e27a128004a04e464010203c700001e03f83c0114080181303496c818c80ed740388080b3e1000174816e79c9c800ae04728c002a08002e70267788020081b94700008880100800de5002628802a080139f00558c801401e49c005a086d58000a0800ab577f5ec805404f7ac0014081799f0006448010080096b1f3434802a0800c3109c30080300800223006ae0809e083c1bb000404801608002dd925ab8805c042c80027c,
  0x3a04c0028080030500eb44802a0813d0b0002a0801e0826fb900057c80245e6e2400ae08010bb017dc08050080159b2a6320827004904000280800f430a011081580800665011140803a0804a0f000b7c8002806dc8000cc3df300036944704004c09912c00ae0800cfb336f90802008004930d985080520801f49001044802a08c1739000018802463d1700008080006719b94080b894305000620802da100067c805208049e5041bf8803e0823a8900011c840608000c1023ee08068759a10045c080b2b7000bc8806006bcd8000c080026b00b300801e080ca9d00055c802e082ffd10004c8806015aed8000e0dcf0c003602dfe0000a080a0b700081c8006041d0000500808b0700c56080ac1deea80012ae726c00147fe224000402145c0066153f180012027b7c0008080438d006e14808e080394d009018802408203e700015080380800a13064ae08010,
  0xf57a8000c25ff200012080c979000294800e2a54a0001002d3c000f00385e000500801f750017c08012080015d03275c804c0802dc7002d0c80320803f6704f5e0800a027924001e51db90000e135094006a026be00024080e4c7000708800e1f8df400180cf6040070a9da6c0002077c48011a0808893000b74801c159954047a08001df2bd9e8827c227f7000744e0098003617b804002e080009d128d60800208000470a5304804e0806e3b002e40804801f33000d203eaa40006080e753001e80803654cd6400f00c1144004e1cdc48008e080aceb003cfc8008080074f07fe7c8004080134f0710f48074d2b144004008066b5002de4800e121660001608004cf009a74803008080950004148066b27c58000e0f6de40276080004f059c8082404000002bdcb6cc09445be68003e5ccbdc000c,
  0x1f3814001808001e700efa4806c080085d61975c80ac6e7624000c0a1e8c100000c80063ef940000c0800a31248208808a047784000e080085322e518802808010032d8c88801a0809287003afc8054080006708001af1c013d004c080d23b000474803601e4f8000e04e394011e2bedb002120800d8b001b7c80c4080236b00191483d21ab920009003a8000008080092b009b50805208017b3004044809807208c0042080337300435880400800a390cfe888050b07f680058080059f0348a8801e086a0c001a180548009a0800d3f03c114800c08b53c007e0800a21049890800e0808acb0011a4805a08002c50a79c0802201f86c003e0665800052158b74000c19eb34000e1877f800721daae4007003cb94006c0311f40026043e4001860802a6501f61c81d40804eb50042dc856e08050e30107d08056080a37300757c807c650d0c002a,
  0xd161fc000608043a900ea30802c08018fd0046e8801e081ad71000214802e0801f0d004e0080c2080dde700011c803c071d8c0082056d000020080052f10f940804608000a760b4b4801a080025f046a008082080158304dbd480800804b650037cc8034122b2c0044a61474001008b31c700005480800c3e82100000480580a4484005c083a1b10000c482ce08001b708001fd03f40902ca08006ad54b88c80060897d8002c02abb0006a08008bf0061bc815eb61f2000de08005e7019bc480de0b0c31f000008807e080067f005d5c80900213d400940798cc00061a04180024080146b0077708038080046900e7e080340a73580048acfa2800320800f253edb84808808000e50800251061c7500480804c930046748092038840004c1342f8026c080049d003c70800609f9169000014803a0800b8d055110800c080033d15f798800c08107e7003360800608005fb00813c801e444618040a080cc410070648240,
  0x800dff0525c08272042ecc00040808f23004b24800ed12c780064081f891000810803c26d558001245090c003e16ba28004e09c656700001480180802593043804801c0800e7d4159a481b80804f2d00cc8c82ce0807a57000708801208000b3019ddc80b0080006b0c48348028082382b0004a48104110a4c001caba26c000603e80800d408005ad15ce80807220752c00f60800bb7025fd0803408004c1006cd880620807bef000e74802804d2ec0062080055106fc50800c0800095020c38805808000b50800577021529000ecf1e14000a1b24d8007e08001a5022914801a08008c358404880a01a3958000808019c7243dd8801c01be4000c60826579000b34836c0800281055314859c08000470800167074b6d000a08000c7bb28d08014082c6fb0000c8803406f78000200802e3f003c4080123a7764003403ac5c007408e7db70000148018024c1400460804807000810804a0377140040,
  0x802f7d006b008078028490009a080774b00840c80380c646ad000004804020c3f40018bb2e64007a4929e8004c080146f0829b080aa080058f0069dc80d00802e2d0342548150080e6ab00032483de02d060003c080d3b100136880ec01aef000a8049640008e046f1400360801273000c788038080108735aef8802a0d477c000a08000ad080015d1e56a1008008003f50353e080120ab62c00ea0e67b8002a8c1fdc003a0a0f2000a808001cf06cb108014080035b01af1880660485b400640dd9ac015e526358026a0801aa701651c83b8085cd1d00024c804208006110562b080243215580018271db80092068f0c0018080059302e87c8010337b0c000608001010136c880260c6525f00000480c4be63a400080815ae10002148012080032b0581b080700800cc70016b080b008095270057508010455f7000f80801acf03e0c08024080095903a65880dc,
  0xae8c4003008000e95fb464800801d6ec001e08007c336aa0880160800c2f0302648032081dcf3000118801c08000d308002cf034d41000c36c6a8004e080968f00068481dc03d60c004e2d2ed8000a1a2f74004e1d39b800189edb2800a81f000800b6080738d018e3c837e0800e4b015b2081260529e4018c0bbb2c008203d4e8000c0880e0000e0812aaf0001c4804606bc28001a08024d90d26f480042739fc003202b53800060805eb700067c80a002ef2c00082a8ccc00160800209014eb08030082668f000210802a096c6c004406733400721180900256080421f0005dc802a1dcfd0001e08030bf02f964805c081900900013c810c0800eef002eec808c080c5db0002148124081c73300171c808a080022d0076b080ce81ccbc00ca022380003e0800c730015bc804e89c8a8016608b14c00b6128db00018,
  0x30d8400060802bf900ded0801e08068570004c4800406db540072081399f000d6880cc0800fa100489080bc026cc80490080094d0376088374081328f00319080167ddf9c0014080144d0052548010080439300747c800c0801fd30006fc8138080524500213c80080820a410002a4802e0800c5f3f5f28801aab612400a6aac5f8003c080014b1895708018112fe00006252c5400203963340024b6747c0048080118d07356480120b77b80022080005314c9ac801415713c002a4ea648004cbd6000003c080962f001d888036019eb400600807ead0062ac802c22607c004c822594005a88c9080020080c1db0006c88102021e4401ea1d6460005c07520800b4087c18d00008081381b601000f00555b001500803659019ff080780801343033c20801c080789500148880780b071800840800a39004bf08044285418009a,
  0x800059183c008042080377f03513c800e6795a00006313aa40012b4655000d00ea3300068080028106634080b20aa1fc01382aa16401da08ce03900004880cc0811cf500042083ae08000d302cdfc815c0800a7b012a4480c004fecc00260800dc904cc4080300800a75014d20803002ab00000603a27c001e886bb800120800aa904f99c8060112a5c003408001c108001cd0d2d5d004ea0bf30000c0bcef800320803c5b05fa8c80480abb5c00100805a1f02aa2c803e197558009a08006cd0167048036066c7800e6084575b00025c81140dc4b403840246f4033c080e4490018f4801e02dc98002ec6de6c002408001c92417f4809c2ebd14006c08012bf020d84804227c96000320924bc002e080109d12dfe08084573fa8003e50c11c005808015291ac7fc802a0229c8000601aff4003e0826ccb000470802a,
  0x800bc3422dc0802008004cd008e00802208419950001d480240800463c0a08c801a1ea3c0003c080021d028118803c38ec30003023d4100018187b40001615f4d4003604ff98001a08017e9095ddc801e08002590236d8806a0818883002094801e292ea800180812d2d00172880380cbcc80066080296f0320bc80461c58d000fc08000d39104b88114082a47f0000f0804e080428900aefc80480896a2700003c80500f5bf40052080157f03d32087ec8187d800140555a0004e2e8ecc00224c68c00002518bf4004008088910068ac801a080059f139d988036027604002419c99400180800d1f00171480180658cc00a8283444005a0e371000040800061026d48803868828800900f4688004c0803fbf0495c0800c080486b0054a88030c51228003043c398001e058c74003608031b1003cc080020800ce5292f6c805e,
  0x8003f13a6cbc80620801499035d98800608003e504a444801808112b10001dc80287d888400ec3e64040006081589f0002188028080017b51c5b8801e080041b00c3248096031da000ba04b0b402c6080215f01b76081568984540016066e2802f408003471caca0802c09866800040bb140001a1ff954008aa92da800c0025208008808018670bfb08805c080d82b0004d08048080354103cb608004062dd8000c03de00001401a018004e068da40024087acc00cc0800c7725ffcc802a0298d80034080219505dba08044332548000410adf000362b94c400480800fef00c864803003bc9400060802c2f003d98806ecbc684001c4e873c000c08311f9000234805a0b00580006080202d01889483e60801fd3157bd0860a02514c0012080067f5e6ae8801e0967c8700000c801208008690273a88008357e980004,
  0x80027708003970092e503780809fc100067c8192080292102650080460801ba7047de4803c06cb04008407eb0400c608000f10800167025db90060146a780048045858006e04333c00584fc524001e3d0a1000cc08002410b0e3881380815e0b000228808c08026f50e87f080900801e2b02a9b0803c08222910001d88070080016f00d36880020adf54001015ac44007a08001071b7420801e3447d4001e0801843221708803408001c108004bd01b9c100800562c0008e08003770762548056080188f002de8808808114df000ee88006085600f00003c8044022ab4004808025430017d4805e0484f803b643fdfc01a81a303402c00493fc000a08c3481000018804e0862ba300003c802608f7423000010802a0801df90007e480ac080820900051c801208001df01a400803608063eb001e54801a080022dc765a080120a5cac00280800a61062ea4800e02cd70011805b3e0000613d4b40024,
  0x8005b3005a688058080051b059448800245062c003c1c0654000a3044e8006e3f3d7c000a0800b6f488238802408000172ec9e08038082af1300007080100f2c10008a08008dd34ec9c80140653b401c602ff880030080059f003228800e08299350000d4807809112ad00004c821603d0f002e6080275501f11c80360800b5700a5a880060814e610005dc803eb92db000122d6a0403840800e35004c7c8076080033b04f9f8803c06636000060b69c400060808687000d98806e1819c40022096178300001880360808b57000f6c814408015d70078fc809808009f7002eb4800a080039703d6508026024adc00300802b4b00224c80360819fc100038880e23050340066080a427000d6881fa0804087004f948040462d44006002d00c000210b35000a0080229f00c990801808005770157e08018080f3770001b0808c0800d8b06dbb8809c2c52a0001e13d9e400a8,
  0x81f6090008648014082af5b00043480280800cbb0016ec803032d48c000c082512100024c804403a4540012080016f00a898800405c2200060080107b046320801e0851fcd00030c81220800dff02936083100801025004800802608009a302fe9480a8030aac002a08012970f5450802a080febd00014c80a011127c00060800d3d44ff7080027170c4008403b53400180b43040028050a6c00324c4f8000361bd95400100876f3300002480b00803853000b0c8006079658001c186810000685710c000e080a331009ef880660800ae506854c803608000ad08001cf0184f10054d1eac8004c0251d000600800013080005993db9141520802d07000874846c08068710029f482120804219049bb0801e02c074006c02814400520801529052e18800201cb7c005a08017b90030e0800a03048c0024239fdc000e020048013c08041bd000630801808001a300d7408014,
  0x8001e70080b0802e0800bcf02df54809003bea4002c26a76c004e08000df080020b0287810004081aac50000d885e4245150003c18abe8000c08011c5072ee0807e0ff58c003a0801319045930801a91d57c007c0805077000594801ea6e198004a0cac3990000048006080c12b000328801008335800146b34200024080065300a5288052081692d0004148104080ebb70017b4809408003470e76e480b408039a7007cec80fcd935fc0012080006d043bc0800c0802a4f00130880380800059080017f06fcb900220802f4b01cbcc80140c81440066080059315610080040801ec105da68800e033de4004e08058df002bc081d410cd98034c080004f08000bf03300100f808015d70047908040714cf0002663538c00420802d9d00cac080060800a57019ebc803c59530c0058142f8c00060809df1001080805a080091d004be4807206697800ce0805363001364820208024a1018af8801408013bb008fe0808e,
  0x81794d001e3083e402467800420801aff003804802a72915000201abff0006410de68013e081467b0002f482b88e20b401282fe2f4009c080a3db00422c802a08007cf05c7a0807008000950800199068ac1000e03ef74001e029ea8001862dc580030080715901ae78800c191d4000280800e710a4f708048604ce00036c150cc000e945038002a0801ecb00ad24802e14af78003e29331401fc08032ad0049d482102d7d340038c0440c0030036cac001e080024107c1d880463f4d4c00380a6a14005a08016450edec8800408000c108000e51b93f100020801e4d097cdc804608034970045c0802c0a8b1802b608117ad0001d480745179240010080a70f00048c8042080032b00b130812c08131ed0008e881da03324c002c0b97140052081205b003c78800203292c000cc439e400241d7874001e03c398006c,
  0x8401e300022880124611cc00020267e00036080094f007844800a080ad5d001560803208deeab00001c802212af08015ca29900003e05cb7c0006026798000c0800083080009d29da61003012b0000006080c731000254801c0548ac001a082b9a5000338802a080127900f3ac80660803899000968808a27fd94013606ef280072046a4c01a0080701f01633c858c08028df002094800e0e0db0003a080026bb3990480060800133069b70803c023fe8002008540800540807d030010f0805e0803fad007c2c801a080177b0055c0805a75beac00540a1a44004201ea600054080aed10029a880421a7c74003a0800125080014b1785c100480801543002f70808603ae14002e2364d8000e08f747d00001c8046025e6000420801bef01a85c81260eb29000660805d17005a3c800e05108800640da9a0003c13d598006c08006f11ec5108060,
  0xb64338002808009f73a270881347862600054080df69001688808808003d1357dc8800208016690112248012034f400048043df00028084d5610001e0809851a210004c03e2c800201e11a80022777b040036081f26d0000a88060180108006808162230002c882ca08000fb0aefdc84da0656b0007221562c0168083d861000184803c080059511507c802e0eb4b80050080015b01c4d880040881a000060801337015774805408008e900afd4801e08002230800377011f71002a08122710001a4800c15ad34000208005db19aec0801e08018e50028ac8046bfbba8006208373790006dc8028080028100a1c4808a089490004456e62800340801997005820802a0803bcb00aa94803c0861f4f00009c800821d144004004ec8400da06a91000ee08002b30ceb44858e0802e2d00c4388048080118002401f680017c080474b019f28802243dd6c001e,
  0x3d04140076074958002a3c560400fe0802e9d07c0b8804c29301001b008002830065d0815008000d3066ff082b4845be8009403f4e000028f5994002a3fb6f8002a6b3044002402a9f4003c6bb44400520255f000440802e3900057880280801f0d001ab8800e623044003a08000350800065b5417900bc080052f005f50801605c6dc00800800dc905602c803c8d46f400580800e750031a48006080441701311080cc08002f501090880a208003b303708c80500800373bfdd94801e8383a8000c08008cb003100800c0611d800ae8fe08400e8080770300e7cc808030e95c005a271228000c08002930109f0800c0801bef0029f886a20ef86c02ce5742780014080bd5f0009508004080105100d1e8800c46b99000061151ac002008012df0df60c8010080051502877c804204af40006e08002950085b48004080004f04131c8002,
  0x704220003c08002a10710e88008490df800104c90f80062082147f00098c80c60800115198728805808004c71902188024080088301a9d080560489040028080122907e57c802008023ef0067e4803a08000bf096780800c06b3b801141b5c400072080015b52788c857e08000c501dc60802e3131f400867b8858002a034ef4002208034e10055208062080076d0022cc800a70c4b80026080015140ae34800a0800823003048802c0805f570007708022080bf7b0020ac82c0124dcc003a0800c5f02b81880840a7f70006001ec9000380802fe7001820800408003b306a818809208894ad000124807608032590087a880480801bbf001a8880f80800d130078e881ba0800fa1097efc81d00800b6591cd2c8004100000ba702148002bd36680010064a28002019d4e80174c2c060005a02cd3400307024b4007803f17c003008f5a7100001480280801a6b037e248014,
  0x809409003bb880720805c6f0105b480900971601000024805a080358100cde0800208286f100032c802201bd380078080028d5705b880180800ed50086b8802a0800fbb004b9c80800823939000074807008001670c555c80120800dfd0c1560806c83b4b8002c080150514a8f08042023d34000a0c74e800a4080051505a830805408011c3003dd880100800419017ad8820628b184001009b92d500000c8018080229d007d9480500800b2902929480781bfd54001208028d9027c6882fa05bb6404ae08002b3043698804a58885c00047154f4000c01b1d4002c08214510003948042080102b00c5f8800c16c04000820838cad00006c8012880f68004e2869740006ba4b3000540816abf0002b8810e17a6b400840800065080008b031d95002c144b740096080103f0dd8a0803012e24000e80800f31003330803808006b98f6b008216080207d0033ec80f00634cc004208014a11209d08028,
  0x22e9c0014080003b2160dc80160a0da00024407b0805400d2fa802c408081a7002070806e4a29ac004808aac400181b2fbc0016080224f03d8d8800801ce2800480804261003ef8800c49ef10002408003ad7b19788084080008308000970b4a01001e0732bc006c225904005208009a9001d8880c60801d9512b78480560801cc90278b0800a084c661000054803c0c4ca40008064de400280432e400260819d8f0000c8800c4003c00024325d0800160800c891232ac8104100000dd562cc8022805e0000088aa190003a0801a69023514800803487400400800fd311dd74801a9c49780072080062f5fee048102080cc0d00019080a80871c7100008080420f41cc0012080014b08001c1025749002408da1001da080121d00253c820a026f78025208029050ba7548226081ec7f000468802408154d5000390800e0c354400160da1d80018,
  0x6430f4007c28fc74001e057570000231087c00a808057a901513c806409264c016804cfd40042080163d061320803c235338002409a02000140800e35028628800a080dc490003e4806245c1a0000606014c00224305f000140a74fd500000880160391bc00260268300006036c94001030e5a401860807e290001c8808c01ff6001c60bd7d403a40801a2d004024805208964550000188006c0417c00c80800cc70094cc8006080959f007480802e04c554008008f327500002c8018b7c134003c080115f01db84808e08047230492608086062c24009c0801da7000c04803c094c34006a30000035e16908020082b20b0001f0804c37ca28002c08dae9d000020801e0878a9d00016c808e18ed4800c681155400c0032394006c01ac94001e504b58000205e34c004229cf200016,
  0x17cc4c01b808005d507e1ac813c08212db0002f4802a080006b2f5260801e0800b51600b94804a9296f0004e1738dc00820802c77022e3081ca35528c000a08013190142f880142d776000280805c7501ec30804408006470039288040080cd3d0077b8801a341e2400280806265011a3c807a08009d9003e30803a0800025092db480560800f0b00e6b08096cab52400cc1668ac01aa11cab800e42200d003340db55800420800a49003c548060080e8010046ec8042080061f44c0a080542e1bf8000608002bd11f7248012082c3d1000288800277801c007c087659b00018c8096082f5430004e082185b09f000be5c4b94003608003cb3144d880569206e400480ad0b400240813b6b0009bc802a08011a105bbd0801c03b838000c0818f250005a081a60856abf0001348196080099b098748809208002390b5c7c802408001cd0e331480b414fb7c02620d15b00026,
  0x80006757a53c803808008db00a8d4805e08012b5001fb08024080e3c9000348806802751801e40803419027750809c2fd4c8015c0800a571252e08048080036d007dd0803c092101b000018803221475400061172680022412e0c0054c9cfe4000239645800ea3db0040054080af5d0002248042080032b00af1880305437b8000c0825b310000808012081e94d00016c801008000bf049224801a312db8000408009e33d8000807a0804d5100a154808e08001e700d590800204519c03f6080616f011e008004080121f002178809208040db00ab4c8138081e2650000dc8072080a07500278080780e7c5000b201f3d401e808003ad03f32c80224074d800240800d3f4ee0d0805408000e508003130135190044117e6000060807591002ec48016081e26f0006188012171cb4001e0b2c0800d83258d8008001dc4801f008013f9038598810408000d308000df03b2f101740805480016,
  0x38574000240807c730003488068083b6cb000308801208ad73100002c806652c298061c0800b23033c0080240848f6500004880e608179590000bc805413ae6c0042080a58b0011c08006a3307c005a080061701b800803a081716d000a748032080763f006d2880100800641048b28801808030e5002868800202ecac000a029f400072080f5950015b480066c8e500018080040f018c60812246601c0040c6153c005c0a864c003a080087107b210801e0804561018834814602fd38031c606b70005a0807759000c6c8014081138900035c80a22ddc3000580706200050081b697001540802a1bb1ac00585093940072641e38006e08030590020b4808a080118314478880a0080c49900823880e602c2340100081595b0000fc80c801eb74002a0871939000028807603228c0038080582b0005bc8064080007f0762e480089d9f6c033a085b3000ba,
  0x800bfb032928802a36c7bc003616a4780084de1200008a080013d02651480780cd29c0066c90090029c08000c701c768814208001af013d94806808005a737d32481300800fd9036aa4800e10db58005802ed880008101368000a4b761400a2080013d0ad7f080200812ea7000950802a0800d8730fe74802808019c701e75c801a08034f102406880300255c8005a0800727576f64807e080085901850881000800b7b00dea8800c08010c9000e7080120a4cf4004409e63c028016044c001e0804ec1014628811c0806e15000470806049ad7004b4082158002608008f9022ed480280eba64005cdcb7c40030024f7c0034082bf010000e4803008033c1000924803e0ac270006a080048103c42c80e008049b500317c801608000bf1b4e30803208005ab417574801c45722400bc3d91540078080050b0b368c812a019e48001808038710271688084,
  0x80e32900467480d8080152925f434838008006b900bf5483ca080035f0070f880083d1b780018081101d001e58801e0807825008e3c801e082dc19000850801c1d8b48000c080b82d0006c0801e084263700024c801e0807a2700415880200d31180094080364f002220802008039a10180e0806408019810ac9c8804227e994002034c24c006a080007f0800139041f41001806e430013e08002570200948044083400700004c801803b314001e09b6851000020801c080002b4b8d188050081bf3d0002a880a808002ab0061d880820d4ed403fe08000d30237088318080177b08d058804c080013707ea5080c008003df77b7d0800e69e4dc0046122a48001a071cb400120800f6b022a50801808026c90ad900804202b384005a082f641000098804c08001c90083d0800e049dec000a080029317b5008126080009d08b3a4800c081485b0020ac803008047c3006f0c808a1df178006c97fcb0012808002d7c40000801c,
  0x800ed5051164805a0813a03000c50802e084d16700030c803c0800bb91d00c48068080219503c47c806c08d364005808aa0ab00003c840e080c3cb000828805a0800a6305a33c80020800fd10c78d08040080079f00927080c80830b4d00008080300801ab901c820803c08002f51909e8800608434ff00049480040818da500009c803808000bf6ee364802a08008e1001db0800c0807d8f014468801265390c000c080a5530027ac804808041bf007c64806c08008590318dc804608000a709b298819a08182470000bc83580800ffd001b9c80322e6540002ada9c7400585bb81c002a0801a2101ccc8800e0812d73000a84801e0802cdb08d890800408002a55544788020dbbca80004d272c0002606f1ac001c07bf8400b608001c9074f30801c080080500e8f8806e0800f67004a9c80ee080002f08000f1676621008c0800dc90fe82880f002277800040800b991387e080500803e81010840803008101ff00032080228abfac00c80a78340040,
  0x141bc4000c0998f7d00000c805008078dd0002a480225dc768000c08008f900af50803c3a7b6800302fa5e8003608b39f300009c801208002771515a88014057260005408061c90004a8801214417c000a975840002a08039bb01c92c80cc080035555d58c8014080035f0431ec80180802fc304f29480420598b8007008001eb032d4880a208202d500168c809e0800185014bb8840608001e759e41c80180800f4f21129c806e08003555d38008010080650b00c4e080ea7c5c84006c0800b29016c5c812208141b9000e5080fa08003d7026b2c802a0df698003c080033b01daf080360910ec001808560e900014480021ce4d0004c3499c8000e08002bd06dc94801808b946700009480160801ae302c8808020080010f080017f0119c100341f9e48000e5dfea40034080038b04aed480986707bc003008284ef0001f480d2080006d080042d042d61016008016b503252080c608022750cf6fc820a5a2dc0003e,
  0xb6a0c0042a1ef38001811ad0800ea0800f3101068c808408663250001bc8018a9953c0014439bdc000c035674002a0819e8b0001e8802a050f0c009c081b9050002e480a00806fb500369c855408003cb0330bc804c0802a6d004d94801408007d3011e7c802a0b7a00000a068a0c00029e4278007e184624005a080149900426880461beacc000c0486cc00140801a21007964801e080ca9f000350808204dc34024201bff8005408005cf020b00804e38db84000a0811a1d0001b0800808007cf011440800a080159701b60c8020b0399c001c4fa22c00180800b3f02ff7c801e0800c5b00cca880182d71b8003e0803ee1001aa4807861e554001e08002a10800853008111008e33801c0050080080f3edb6c80fa08002dd023f408012d260cc00262177f000f6080510d00504480240800df30a498480ee0800935019d4082de080065b2963848460,
  0xba7a900036da9284003c08001fd05620480960800989099140806a5561dc00aa0808a6d000248800408000fb2d7230808418aa2800604ceac80296080064d02c89c805219d3e800540cc3f000540a894800265b717400663bac10002808001070b57408080080022d5ddcc0812a0802a9d0020c482ca0809b170006a8802408040b7007770807e08000c1034ee4803806787c000c0fba4400060a5200000c08131630001b8805408949e100004081b401e70800260800c41011ffc80361be8a0002408008510035a8803c080385701b5e0802e022794001808002d7080042701a19d005009107bb00002c806a3f17a000fe6259f4002e080050b013ed88344080586d002f8080165289b4000808008dd001d9c805e08125030001f880500801a7b173d28826885b3a800d41b18b00174082153500008880040801223003780806808016f900dbd080280a09e00042,
  0x8000ef0962e8800604c6a400020801e25001bf88036080d0ab00037c801008017cb000ce480300802eb1034c8c800c0800469003e94801408006d3c129c48054080d535000464802801d784001a6000002a5d89ac03a08000b3080046301c86d00140520f4001805f5cc003c0feef401fe080017508001cd02b7c1022608004c10abbc48020553c4c001c0a5b4c00060800b8984b79080320b8b54d0000048016042720001421e738003c159dc000400808ce30002408062023edc022e0801fa5053a2082580802527000f5080ee082387b0012b48050080010d0800377022e2d00709965c4003c28c74c002a080009d0f5a4880842130c00014111848002e034bfc00261567f00022075ffc000608000672033a08006080227f0018e4807e3230e8019402d6b001720df7ac009e169ab0004808000bf013dc0814401c1f8004c080078b0770a080300805c7700cfc08038,
  0x82c5210001a48020026594000c35a62c00120803d79001ac8800c019ed0004e0801efd002cfc806a083f28f000120806e08bb2c005408080770003ec813203df7804c608d560500003c837208021fb013458803e0800f17016504804c08000f103843c802a080080f00336080320a3954000627a6100024a64a380012b41a3c001208003df064fa0803c080d9430052a880040673200018085b631000210803213e13c00360804c93000920800a01d73c001a0803ba502c61880640811fed003d50801e0806a3d01803c806e0801f9100dbf880520800c4100a7948050080035b00f53c801c1d7e1c00067daed0007208000ad0a434c800e08017f51b0d3080d8080249b0008008024080064d541a08818c08001d3036ce08336645194001c08000bf27d13483d408031d500215c800a080015b276b408066080300d000e1c805a025ec00042080e33b00048c805c08004b1003d04806c4db7840022,
  0x8002570f67c8800e08016e5000d6c80be1656000024143da8065a08023e302004c80260af138002408ed3f700001080060803aeb001a74802808033a3000c24801a080128f0abd60801e08002ab00d804801207bb80001608188750000b480d208000f108001911965910012080e4eb00171c8024081975f0018cc80382a83d4000a080026953ebc08068080443f0004f0801e08068d700127c80101548fc000809fa7c012c08009a9001aec803c0804f8700626c80240802ae30481948010075774009e08006d30044308028080028102cdc080c20bd97c300000483f408f76c0042080295d000ff0842c1000017bd9708805008003e54411b8802a310d6c001e097a18004e2b2ebc008e1ddd5000621ceb44003408006df13df1c805a0854cb50002d0801808020b903858080084a48b0003c226178002e01c08c001a0805a3b000f58806a0801df500210c801208047b10007508054080033b07da488012,
  0x818e45000648800c080030500be50800e8cefdc000a4a70c0008c054f2800420803b39004484806c0c91f401680a5aac006601a3b000be08000e30247d480180836be900035480e603ef9800460800409005ff48056080a2b300118081060800d3d014c34807e08017f3026388803c15e70000380800653002450801208d05f5000044805a081fe59000db8802408056ad0103f0809c0802b6f0ceae880b40812b3b00013080b808035dd063360827c0800377010e1882ba084c28f000194805a0c6440001215f0040012104dc8008e348ce4001e080026b00df20803608150df0018fc8006080a1410015188032080469d020404807c08004bd00e1e480300803e29018594808a0a1ce8002c030b0000180800d550e28d080f0030eb001a86f5be000060800517003114802c0803ad500b174808208000c501a17880440802e8501649080364478ec000495d17400360801145007f50809c,
  0x8005ad8f81208082045ad400a40804043004954800c678404007e081068d0024408082080fcfb00120c802a08043690198d8803c08000c118a8f0800223c00c002e057f30002a08267d100045c803c080035f013764800608003730800773004d2900180800283027258809e1a1ecc007c08000c538991c81f2522570049e0278ac013e0828bb90000a88020081673f002c188036080a76b0049c48048407c5c00180e1b3c004208005d5014398801c080009702bb3080240e4ac8001a04252c007c0801ec10036cc801a558908001e080189d05c1d48028080028708002bd036ead002c1aebd4008a01edd0001c082bef500025880d2080006b08c514803c080172702853c8002080028d7d9f988024080201d05cb1080ba11269c00f608006bb01b490808ed97d0c003c0800ffd004b0c805c084d9a100019c81d40805fc500555481c008018df1043ac80962f67f00012080ceb700014480380800d2d00fdb4809a,
  0x89190300006c806e7e5ff8001608015bb1be0f480085ca34c000a559cc80096080028108005cb00d7f5002a217b1800305e82280042085d8cb000084803c02a234001ea76eb00014080969d000478800a0800e95049d1c807e77ca18001214e38c00200534bc0022080017f03cf9080248f69e8005a0800bcf0dfdf4804408173ed00246482ee66e21000640895c8005408052c90012608026144e5c0040087f237000024801a0393a0003a06753c002a080c205000708802c083883900004080f408006834f46b88048080011b02f5f880187850e8003c6b1f6001be04d04400a826091400c408018e5000954802428c29c00540811f7500216c8006080008305a0f0801414d2780130020b0800120642540002080022301eda0802e0800bb70bac84805a0800e2f00e010800c080038b009b88802608005f30268f480b8b2f044000e,
  0x6ad1400fa082040d0001c8810801c128004a0c9b967000004800c095d4c009ab8f2a801e604fb6c000608000618f688080da97456c000630cec0000408005c9d224d8802421021000500800ceb7c6b50801e08a519100002c804008000e92832cc80c808000171cd794804c0800f3100465c800e083b03f0002b080661d49bc007801f5f40018080654b001b7480366ff718000c085751d0000a080129a29740048080013d033874802a0801ead001d9880c00800b650297c880c4080007109141080c20802ba30915c4800a080089b03994880ec0805f3300032080700800125252000802601eeec000a0ebaa0004e034a3400e601e1a803240810639000890803caf9a18021c08001854399c080e408011c305ade8807c08000c5026280801e039114004263c5400048080333500279080801b6a70001c24cca8002a0302640018a376c40090,
  0x510a40030048f740004080006d0800347022d65002a082af25000270801401cca8003a2765c40024080d3150007748092080183b0010a880a608db1db00003c822e0806b5f00c24081145e87c802940aeff000061fdf4c0014736edc0016080004f2062b0804e080582b01773c801209381000560dd32c0046a3348800140804ec10249708004081a23f0000a88146082d8b700027480107e26c40068081d3410000f48072511178003c028df000540817c570000b8808408001070252a0801211036c0042027508003c08019ab020b40803c024a58019c080082341aff0811008003fb003f10800c0800b1101764880c4098fd0008407918804ac08021130031f0800c0817f090000c8800408017cb004590801ac5ea2c00c6080018d080024b039731002e0806601010adc8018790884003e0801a3f001658802a080085d00329c8070080351d0658bc8026b884780066,
  0x1501d8002e08128e30032f4802c0803a6d0043fc807e061768001e080cf37000284802808004430187148006204270005a08000f1d0f6ec801e0800fa757b16080360801bf701385480621f66900016080041b58b1d4800e0805a2902607880420800b47002a8c80ae0801297000e78800a05438400a21eb6d000180810dc5002700803c0801aab0113e880ce129b0c02b609b8800012080464300165c84d00809007005584803a08067810019f880600800b2d015378806e0299e40018c92fbc001c081fb6d0007bc800201b74000dc0804b490015d88050508a38002408024b50b7ce080ba026054002802a9b4001e080001708002398356e100443f4d98003408005cf420390804a08383c300029c800a08004d5019518801408001f30278e08022080075506d674807a0803979002a28800a09492c00180804ad50283a4800c04b12c002c0e083c02ce080119b031b18810a080014b1114fc800c,
  0x3506e800480808023008688806e0803aa9008df4800c30a4ec00760217c800080819a4d0000b880400816d8000808008ef09c7e8807c50b350003c0800709009108807438383002ec0808d0d0006a88032080017b080017f0176fd01ce0aa668007008053f5000f488044d56a1000480801a2d006160800c144ae8000408017f501050080180886b5700003080c60ccdbc0018080030504218c801e08ef20f00001880781499b8001e071dfc00140383840040080022d0446ac8306bf05f8000202d79c0060ba4e4c00460be578000808004b13c743880063586dc006408001b1056ea4801a0442f000280ea9c000020e6d1c0034080753b0026dc80300219fc00bc20e7d400400800a6112f3e4842e0801145001ca080940800f4f40e1c880d802f5680090080ef93000dc8809e08000b302554482280aa85400060805d65011cf0803c,
  0x6e10002e4137788002a22027c00820800ed5007620800294741400100800c250fe2bc80b011ee4400300824f9b0011a4800c08016cf04f48c801008000951f66d4800e42be48003a0917a3100002480660801c090017288026080008b0529fc8066080a60d0001f0801808004a9126b20800408008690c3198805c08030b9001ba080100804a8f02544080de08039a70008c4801a01dcb00028056a0000020cdc6c000408955250000e480382d5104001808002818961ac8004204ffc001a0804bf1000c888046602d6c00aa06d028001c0800a67015300802076d840001e0ad2f40030081fb0100046c83489cfa0c038a02b18001bc096cc8000a01a81400246ff954002a0800b8d03ce88801408031c7000cd0801850000029e798cc09a08001190bd33c801808011c5098c0480980ba10c0058080116912cb4c809e5525800046088dc4004e,
  0x80010f03196c82080804c7301581c801a3b7c6800f6610d4400d608020ed02c8b0804a0b96fc004c46f32c0024274cec001808092cb00c87c800608000b30b2620800616ed7400681b5a8c0186080715d01dcd8802808000df08002d7074c590006080014b01e21c8032388df80022b9976c004a3c8860010e62680400a008006c500a38c803c08110150000e4853602a46000120800337193d2c80b408eafe9000064800408084cd00f9cc802408020650032dc8012c578a0000224ed5c00400800dc900b57480368011b0000208043cf01070c805208001eb12d0f8803c087092d0000308008080006503868080a298f6a4003a1967e800c008007cd002b68801208009ef1caa0c805a5f57d001080a9da000500839bd700034080249fa62800280805723005e3880082720a80006059adc0006b90000004808009d90a1b10803c080561700083884fc,
  0x80089b0642e4814c086a4c50001648076323700006e0817b4f0003d4803a52707001a40807b5f003198803c4590f0003c0be3f80090631368007ebaf744005007396400460808e510010b0802008001e701e7d080347f6a8800080831080030080098f04ee388024081041b0047f080360823f3f0004848048024bbc002a1adf800232081b4c001a0837709000398804e08005db1f283c8022080ac37004c0880080550780030080aae9000418804c0800223021f00839808013ed13825080040812ac10004c8800208089630107d4801e3118480052092b5c01be08000e5010b28810e07819c017e029e5000261ed5ec00060309e8000a0b1534000e08036cd00cc28800c08003b301045080461b44dc000c30876c00060800577005d00801e080025708afe480061ad828001a0ceeb40054050c5c011407bee40264,
  0x85c79b000088804608002ef2d7b5480020550a8001008008e9006f18800c03d4d00056828cd4007808089b90001dc8052450e7000bc4af738015008051a100fef8816833cbf8039c6cecf0000c7e9a28007c08001e74b642080120d8d4400060801f9905f2b08036785964004804f0a40008080d7b3000134802808007b5135b9480060bb39800180a1e3801384cd838002c032d1000160801459002f94800208062270071e0807e396af4002808020630324e4802a0ec400003c08018a723a8e880849c46800006026814007a27ad800058049d10004a81e1f4001c067c8c00180807cf7007cd4802408065a5005154801208277ed000888801e081d8690005ac80180820c630002c480488d888c00060800bfb0178e0802053dda0002e0802a830c8f4c8038aced3400760805213001008802611137c01cc,
  0xd1d56800040811365001230809e08000651e6acc80ae5134d801144e42b0042608051890003ec80a8080ce470001f4804e080023b3164f8800a080396b004884800c081056700012c803e076b50000605b72c00180800dd50021ec801c08019db001e3c80780c4c5c000c080018507c38c800c08000b3036da4805a080006b0800089155aa9000e080233300149c801e0870f7f0000b0808e09e7b4035001f0e4008808004093cd02c80e0087ebb90001848034032064002693b8d0007c7a28480006080022303fabc80320803b2d000b9880060814cf5001bec800407d0f4003c02688c005002ab3c00220801b591647d8802a5c5a4c008a0869a610001508030080b1e5009c90802605dae400ac080061f009b64808a080500300037880ae080127301e5ac815e080015b2b6b8080dc08022f701513880260932ec00180cb314002208bf71900001880de04b7bc0248070ff40012,
  0x96937c006004571c00180820b9700074c80060800ed563bc90806001fc700046080016100a7948018080052901a214803801b404002208670000c2081b2c500070c801008003f5014bec803208002cf45d568828801e608003c07385001fe080119b00881c80061ad818000c07b7f000180734e00010080035570cb00808c09cbf8007c08000a70264908056080821f0002bc808a036c70022892392000d008007c934f140807e029e4400740800bb713ee6c804008004fd92940c8060080084127bab48036576f900054080493d000e28802a02f5440174080015d028ecc80d86b30f400ba080096b00af3882ac080296f001cb0800c080003d03b9e88008033b98005408003470d9e80803008000c5156da080180800e2f0360d08012089fb9900005c803c07406c003a080015bab6c6080629b695c00960803b710024d08004081cc7b001d58802408005d100e5208014,
  0x80a4e100270c80660800fd30225d88036080e9ef000f54801208002870126788012080006703c6cc800eb2cb9800b808019b50292f8802006fd8800160805df10024b4808c1217e4013c083fb0f00042c8276075f0000364197fc001a0818c2b0000e08036085bcc900020c800c0625e400060800e4b070d50801e080f5030001cc80522d3d50009e06e97402bc0803d4302f90481940a903c00240c996400480a871c0006406f90003432b428000c080035900c0f080840814b4900019880260800493199b7c8094080025103a49480080823a8f0003bc8018080102b005a0480120800565007f308016080017bd90f5c82d2087455b000100809a02e08c008c0401a400364190c8000c1f20b000c408296dd000078803c0806e450002d08192ac8624021c080201101e9b481c21813b0001408005d1362458801c586830000c080022300952880440aedd00012,
  0x804a5700361482bc08060bb0137dc80f29893f0004c037488001808056ff0002b880248f1d80001408000a37396788016080066501194c80061d74e0002076dfe0004820aa70005213fc44029a13459802ee08000a309ae84805c08001a508001c105e9cd00060805281001408805e0800cf100bea4801a8da3a800d80276f8009c0800af32fe40080e80800a3d001e30800c0806f0d012cd8803217dbb40096085b6af000178807208001b701e05c800c08196f300026c800a08084f1001ab880360806b0f0135cc80681efa54002a08012d10279e88004081fcaf0008a08014086e58005a0883ad300013c805ea94cb8004208079f700027c81ee080481d00081881d201a8a4001a080017500d1b08018af60a000b80800335010a708050082204f000130836c3f4a7800780802cef016e88801c055bf00008080001f504c40801c1592e800241284c000183ff210010e,
  0x800e5900160480180801ddb0fb3d480580814f3b00128480a40802a89003434806c13f4e4002e0878d4500012080384395b0002408000b308000fb02c5d900343c5d00004202ab1c002a0811e730001688090080061f02aa988012083efbd0000fc8030080b105002454800e080c17900243880286a6e78001880a34800060800551080ab4804208000e31ee628802c0802593091d0080420800137098d14805808090230030cc80c0086cc170001a48302080307d0007a880b2083404b000174810404e9d401f822bc5c0198080574d031114803c0800d2101f93c801635f50800ce080087100572c801e08033b90004c0802a1eb73400b23e0268006670b4bc000c080580301d82c802a08030e50042f0802c085914f0000b8800c0800c770087a080700801b3b001500801e080076d004d34801e085d86b000228801a9295340016080178d001338809008000ef0d2dc8802608006115c13c480825193d8008a1e3ffc005c,
  0x80b7470029a4801670fce0007408006d3b701b88034080009d04cb30811608010af00148481b40a64c4009e0807f790007408010095520003e09e88b7000014800c080387d0039d48016082eff3000360801a08002f500e1148064080f8b300092480b60388b801b0033058037e18000074596ac8004080363106249c80380bd154002a08003b941e33081d80802983004c20803c21a78800248d08a000ba737064000808001d308002bd06f7f50010080be8b0028bc80060803afd001830802408006659ed2e880320807f1300035c8124080044f003c9c801e0801087018900801a03826401120800115080018d0329e90012080179b1656fc800808246230000a4801602dca800620801aff136ef4809a2608500042080020b028a04800c08023350952a4804833494400126d65000002d7856400660f57500024587de8003402958001400805219008f00842608001e708004cf008fed01de08026810d7da881be,
  0x19be580254057f70009601fdb4015a08011153cbe5080120802b7b00161480840833bdb0006cc8054080590300393c80f608016b5100ef08066080026526aa8c802008004b1013834809c,
]

theorem S0 : RSFrame.seg 52999837000000 52999837997776 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004504410105505101550005145100404144110144501545554140055100045554041145105145154455155100404054451105111441500141115515005154410515511514554555144514145514555455515414554544555505554114515154515555544554515505555554515415515555504555154114514554515505114155554555554515555554515555514554554554555414555554551555514555554555555555551555555555555155515555555515555555555555555555554555555515555555555555554515554555555555555555555555515555555555554555555555555555515555555555555555555555555555555554555555555555555555555555554555545555555555555515555555555555554555555555515555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999836991808 0x0 D0 7655 = true := by decide +kernel

theorem F : RSFrame.finOK 52999837000000 52999838000000 52999837997776 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004504410105505101550005145100404144110144501545554140055100045554041145105145154455155100404054451105111441500141115515005154410515511514554555144514145514555455515414554544555505554114515154515555544554515505555554515415515555504555154114514554515505114155554555554515555554515555514554554554555414555554551555514555554555555555551555555555555155515555555515555555555555555555554555555515555555555555554515554555555555555555555555515555555555554555555555555555515555555555555555555555555555555554555555555555555555555555554555545555555555555515555555555555554555555555515555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999837 * 1000000 ≤ n → n < 52999838 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999837000000 52999836991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999837 <= b) (hhi : b < 52999838) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999837 52999838 RSData.cov b hb hlo hhi
