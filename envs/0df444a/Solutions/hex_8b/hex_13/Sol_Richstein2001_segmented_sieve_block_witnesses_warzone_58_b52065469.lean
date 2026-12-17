-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065469
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:12:01.228484+00:00
-- url     : https://prove2.me/submissions/2f479102-4151-44b3-94bf-5eaa5062e897

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065469. Every even n in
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
  0x5263c8014a08002dd08844c818c08002932a6804802c2ee5cc001008008bf00300c80440802eb10011ec8004175b54005c080006505a874801e3d9930006a08016db2407d4801e0800059029220800208040db000b448030080efc3000e2480960897b0019808035e700baa0838808169fd0001b08008100001d1e8480800a18ea0c0036446a0000362fb95c00861d234800520c981c001e0802c35008e388014452f8000cc0cbe88023e039bc40038080514700594480180800be90bdfac802a02d358003a0800e590064d4804e081127f00160880148884c0004e08a6ed90000d48066d5879800520800e270143dc800201f6f00010080134f001950803008362b100081080b608012b500277480a008034bb044b74804e2a03d8004808000350800119042b59006e3f5e6c00402b2dec0008090ecc0010080bdcd008cc4800608008e10267c0803602db94162e,
  0x1263a0002222d9ac000c08becc00ce3e87a8001c085dea1000030803c032538001408001f70769908426085570f0001cc803a0332d0003608018c1000a5c808a09a830002a1c9164000c0800cb574efd480540236ac0084080328d07b444802608135c50000e880180800c8303c148802a2655f40004afb81c001e183de0000c0803841000bb8806e2e4c6c00e40274dc00881a516400560812235001a6880a805cd3801c208001ebd3149480f008a974700003480160800133065ec88084019b0000260d4a44001c0d48a40096d15110030e08069a30068ec81ce080770500ef68802e080183b0f930c802008009c700260c800a081dd23000348805408000e94353c0808c36a778004608001bb09435c8026109390001e080f0d90000f4804808006a100827c8010080220f0010a4801e080037793e29880a22c762400483c0bac001e,
  0x8351910000fc8050c8fd94004c08180a3002634802c08032770327ec803a0801837210f788020080121d0011c880302743880064157fe0017c117a4802a00672580040080184301d7d880544a034000b40816da1001758805c02f4a001f80804b0d0008f081bc01aff800941634100002080181d02c65c807e0845f0d000170805216c0ec006c08006d90086ac801404d1640016080081507c74080080822aed00031080042695680096080051b035574801e08099cb006b4080ce0815b3300052c802e080018d022878801e0801c73007e9c8014045e6c0004081e29f00024c80600802d3b03606c81dc13301c0316080003d080030103fa99000877b58800100800b2311467880420765fc01ac080fabb003044804808005d5a65d9c807608003e541d8d080329ee44402f4080015d036a948096226d18001008000bfb562d880305e2a98001e2600040060080762100a98c800e,
  0x81012d00024c824212dbe8015001cc88002a0851131000064800a080003d0df2008018a2da10001e080026908003df0257dd4030357b1c0038278c8c0496080163d1314188042086016300006c802c65e7cc002a01b15800368bee84000c08421f90003348090080096b0cd5f4800a0802eb7000ab08078d1f7c0007eb7816c002644d87800040800679004f50801a08044bf002c0c80100836f0d000114801a07ebf8000a08a92f700003c802a9c0780007e5e90ec000c0d677c008408002654d199c807403c2ec0016080bd9b00069080b408008050062e88084080431f00216080da080c0f10004c4803c08011a7011b8480d607eca803ec08046d50006d08048380860021002b18000ca088196d00003c806c696ad400fc08000b569459c80720edb28000e22a6ec00180802b55000a9c800c2809fc004602b7e8001209cd73700000c800c,
  0x8005810b616c84580802ed3001c9c800a0a4478001a0804337000fdc803c2158cc00180807b71002dd48036376d2000720807dbf0051ec808808063c5016fa480320801f9106924880160805b19022bb48030080100f0231fc80480812cd90006cc802010351c00100800503004794802a5b8fd8005c08000e50955c0826e079f7400bc08f6faf00004c800a0b18e800604de878001a08009eb001b4c805a0bf710000408007cd0294a880240818af70007e08014080d745000418809008181810009588010080dc39007548803c02070000fed3319c00520807bf10005a080200801733000c20803c07025803dc080013308005a7020df1000ed68c4400b8080025f1edefc803e08a8edb000028801c08026dd0053d0801e086daf50000548068080134300520c800a45f45000080801139027880808208003f52fc394800c2771ac001a080114501cc30803c09e8d8007008860800500aebc800d6,
  0x7228f0000608116450000ec807208f3c0000a58fadc000c0800043080029509c5f500200800101080017b22ee55003004eb2400040800db7001014805a715878007e080160f005c9480bc0807781007cdc81b408007bb02168480740802b6f00229c816065c52c001a0824445000100804686967c001a0f65c0007c02269800140801ead00d6a08006080dbcd0031048012345bf0001051b6d00126080819d0005ac80aa267e300370075e700030080007f080010f01c2f100c8080009d830720818a080025f0f3c0c8108080005308000c504a61d0018041b5c0002115988002e0801813002f1c8020081fa5f00078480160342c000500801327026360802e080002520f90480500802b4b004754801262dc80002e0802737044484801a081186d000d70807c080006d055d88803608a3f450000cc80540804a8100239482b40801ac000a0800301383d78802c06911000100826a1300039081580befc0018a,
  0x3973800200802e5b00848880c41711e0004208014bd04aa548024058a340032080f517000230805208033f10011c4807403137c00780817f0900226c8252523750017802d720016a07b21401725f3c2800480800623816288805a0fff24016e043f68005602c6bc00360800a1f326d50802e085ca400420802ccb015bd08002080005908000611359f5001601a0a000300ae6c000ba0d062c008c0624d4010807669401aa08046090072708144080068502cc98808a0800b9b00175c800a111de0006e711cf4002208000ef080016701f38103800800dc707c880805405fe78000a08005fb0285548060bde5d4008408043f1008f1c80082440dc00be0805f35001b30800c021fd8003008000b33e9838800ea483940010c51f0c00620821d430000988052080f7a5003b4c808a08000fb1356c0847411f688000c08046030012c08008,
  0x80590300b3a08264080dcd5004cf8800e08025930063d480360707900012055e4c000c0807e79000664801c0800bb7106044803e08011ef007820804244f84c004808531250000dc805406e84c00540801607009c44802e0541e0001ab3ab3c00302311b4001001f6a4004402c954010c08c3ec300003c808a0801a93016338804a0813bd10004b4808e02ec6803f208036590094f48042669fe0002a080034711021c806609314000608fd6800016081e7c00240800655b2f7ac800c0257c4006e0aa25800040b445000fe4fc3ac0052a5d110000801d4e0001e0812c2f000284801e080b1b9001f8880fa220d4c014608008e1048598800a2bb414001e080010108001bb09ceb9001e0823a470001bc800e11cfc00006080100f01b884805a08002c508009d9005901006c0804bbb00c39880069ac7540016080034701d3d0817a1180a4002a,
  0x8023950015188018cca0f8001e761a84001808001b7025cbc809602079001a61581dc004009d17c0006080033b01df88807808007c31d7a68800e080183b18263c80a60817a7d0001e08054cc7d280026055da400960800043241d80803a802b54001e080051500483080260a2bec000408002510088d4815209adf80522080015d080031d02ed8d007e08008c300a988804605f76c002a1b1fc80002b9e78c002e01975800120423fc001408f440900005c802e1294b0006c08007db0034688062080135d1835448028080007f0b3574800e080082308a51880c608007e10026ec80280c25a4000608005650036c080c008015110729c0803cd2ba1801020801e2f0035f480c2a534c0001c0800f9507ea68803e08007bb02f27c8016ac97a00498935c100020c4c8d00006189a04000408077ef000324802698a670001608009d90498fc81c2,
  0x6605c008260cd3800420644040002449080001c080563f001ed880022e3a9c003608035d500662880041b3630000e091bec00524d25f0049205e284004e080a11b000810801a04106c0070080c7bd000a8c8062080084176d03880180800ac100308880c608086ef001cfc8018080bdbb00173c8006080014b0377808052080201b008acc806e082fb190001008058080492b012cf0815cc73db8000e0800713002974807e0f3080001e0426dc000c8c396c0052080028d15373880a80809e6f001428800e0801feb004f0c8046080139d00f6f0803cd456f8002c0818cdf001b4083e40800b9b00599880ae08015830035cc8010049af4000608006a30da7f0801408b425f000028808e08014450b4f0c8080080518900067c811a01a2580102035da4003408044a100080480300800eb10b7174803e1275b000468e64ac002a08005991694108014080037112a8888088,
  0xa1cb4c0046080082300b568803c01cb6000449b8af80084080010103f610806c0804e95009028802a0800139080015100c79d002805562c0072087b175000150801224ab0c007a08008f5023038804c08011fb02cc4080a808005ab04de50843408002ef01331880300800fb500189880e208129730027fc80de1d75b80014080cd810005008028100002bad025080548de178000e0812f1300139480460802c9f0167a0810e023ea400ae0802c5700844881a69d77c40006155f9000fc08026dd0972c8800c0801693000f80802e080048b7d3cdc80320800097080059f031c4100120802029001dcc809acf64c8002a080046907e264832008026ef003ab48018080042d003cf48028080016137be7c80b60197f800120317bc00402d345c00600800139080037701ddb5003c081cfa3000d7480b60f776002aa0800241064c2c80d808193b50000cc81a0080010f32014c8006080c96b0016d08022034d1c006808008db05032c8018,
  0x6bec5c003e058f280064080001d2098e0816e1824fc007a04547004bc080187f014498805a051a3c006408009f51754dc803ecced20001c080045d0375d88066097d1bb00002480680800bb7002ca4800c0800ae7003ee4801c1a4c2400062d0450004e080015b01077c80c08d3e94000802f974002808040b10185ac81ca0847600048180000b8dba50803011297000040f27a80042080080f017f34804a2c5d50003a03bdfc007408102f50046f480340801db3000ce4801e0801327042db08012081b35300009c80840802285003c3c8018080015107b48c803008002ab01c554803c06be74007a58547800b827a0f800b430c6f00362087727300007480100801499006324801e0802197000690804a0812337002cb4809cce95640012080b8c7000b0080880802fdd0027f0800e080090506068c8078080d45f005534809c06c644001801a434000c,
  0x800119080020b01e919004208098f9000d748036080800b008bf8809e080fc4100015481da1e66e8001c0806dc100150080120800dcd032ba480181c42d4009e08001a5117af08060808a50010008000253012f08068080b48b0001a081541975c8002cc4fba000880802bf90bee30802a08000491a520c802a08001611261f880800801159002af8800408eb0750000608032084ebdb000284801c0800a7b25d934803002169c005a080036d441e70800e0bea99d000004801208001d30150d0805808007ed24978084fa02950c02200811d3b00264c8002080aa710013d8801c2caf900024080da150021788050db8cc8007e7ac3e4000a08004c103c8e8804e081cf9f00044480060804fbb0019b08014080201b01caa8803c54239000a80802c87000580800a0816055000c3c801a0800c3105a44880222049e40044075e2c002208006fb013ab8800808057610073b8803c4dbd600046201a14003805e5dc0160,
  0x3a4640006047a000012080aa1500039c803c08b5dff000024802a080328d000d50801e08004812aaa7c800e08012b50021b880240802b27000cb0801808010e7004dc080249e6938005e08007c90038c480661fa130002a080173312fdec80080800e0900b194802808001a3c77e148014209824001e46b838004e083e7f50003bc818a2959f8033e083499300005c80062b7ba0025e2b6b0400ba70d4b0007c895b780026020fa400ac0801633011f4c8062821110001c0606a80002080094f013e8c8030473d9400463bf71800080800f950243b8804608003c70800653009bad000608001a5194f408018077c100006084b6bb000414807866e31c00061de908022412c040000a9cf4ec000e08021b3000bb0820a082684b00016c8036080286702d3508028080210d06abc082460806d5d0039e4808c080017f039544800c1883a400fa0801b9d003870803c,
  0x8000d31aedc4804257919800440ed8200006083854002408003fb007604809a0832d850000a8802006a388005e08004eb0097ec80121e3ca8000803725800040800089032520802c08006f70028b88144080e1f700020080700ad7600012081f9d300114c8038298ea40252031b88044e080e7df005814801e5dced0009c085d19f0000788002089d379000044801e2d4e68002e0803ba70016ec801e098100001e17e7340014b83e34003605f77000dc08002d70c0bb88014080010f01de90801608005d50088d48014080144d001534806008006b9011c74801608008510079b0801e08112f900063c807a0801877059ae0804008013eb016320801a08b43a900002c804608169b1000a208054057b8800f2082508700105481300800b6f41f39480e008009eb1058fc802e01e9a8003c0418e000122e107c038608b1b000420800827001f7c8280a6a70c0030,
  0x807385000d20805049e80000040800fb5006858805416f4100138b513a000961b9054000e08001610800185071ca9009608023e300500c81b435fcdc00de3e6d780024080909b006300809808004632ec250800c1e0788001e94822c008e08021c1000ba0800808269f90005308010080102b10c7d08150080c03b00015080ba080e01d0012fc82ee1a07c0008404e078002608000ad2ebae480540800a9704dc5c8018080c11900376c805431d854001e08906c70000b08006080e58b0004dc8316bc2e1800f008ae941000048801e331ca40014082522f000bfc805a7b8c0000e20800871c156b480180446dc00240801afb00291c80081463cc00060800755008cf880060b5d84000a099bd57000018801a0802f6f0181dc801e08265f9000fc8805a08041650016e4804e20ebb80066080125300e77c805402fd1c0244080484007208003a9080092b00451900020804a03000f8c801c,
  0x108f9400280b343c000c197cc40080080394d024044800413797c0008080003d08007cf06160d000401d064005a04fd88031408011e72ad6d0818c49e6b800220801b83002154800208111e9000a9080220b256c00729b9e080006080152509cef4801e082d1390002a0802a0edfe40072302388000e01c03c002a08020630140c880823f13bc00a2080fbb7000e7083b4080b687000168801208101f50000fc80201163cc00160e6538000c080002f08002c51390e100385ec310000407c668001a08005d500e54c80fc05ea54006627e5d0002e180000b080006b1b47350030119844000208003291bfc108072081230b000164801c0a6cbc006c0800067038c34803208243d7000ed880dc9e84a0000c08003c701f9f8803e2c321c0244080247d00f15c813a0f1ab00054080017503b9d8806c02d4100096081bb830018c4801c5ced7c0066,
  0x8f6abc0018042f94001808047ed0008248142041a9000780800ed104fc8080300e3be0008c039d4801ce0800685c861c4827035485c007ecfadb0000a0962f7700000c8018036a8c00060800d85312b40801a6174d4002a08006fd01caf8802808016db001ed8807a0800ceb001364803a080008b054c0080063f585c000e1a9d08009c026ae000220b18c4007e037c20005a080051b0c6384800e080d50003a08000bf02a3b4800c1b6f54002a08004e10106b0804e59cb2c01046f6b44014a080110527e998803c081c19b00160081f205aba4009423c1cc000c0802dc70ac7c480300801655006a14803c08129e300246c80500bebb9b00000481bc19522c0372081cbcd000128801c08002e302f4f0804208051d30008c480660800047047b8080320802c6900f01480040824d9100006c800608017770701e880140866cad0000a0800c080771d005c1880ba,
  0x340b8c01120812f2b000450827802c920000a08472eb00012c801264357800020a78b4007c080316d0021248044117ba40006140c7800060820c090001fc80b808001d30800455018565005402910c004814363400260364d8004cbf58c000500800551009b20804008004ff046ce080129bf424011a35d828009807fc7802e8044578013c080214103d6b0806203d084006c08015d70500b480a2166e70001e2a5fcc005802808c005408625eb00009c80ec087ba40004080127900ca5c806e5d56e0005e080b5ed00117c805408002a100e514800c067254006c080031d04434c80320800c8904554881ea080008b0499a4814c1a8b3400240800de70018ec803a08000c70f60c0814c08000590312b8833c2fe1f00070026d90002c1ac7880004080028301599080380800c252ca98080584c4b5000120823687000ce4802c,
  0x1f770c002401acdc009613fb180024025440008a035b8c001e9a8450003e245fcc005e0812805001758804a08010c952f6e480180316f4006a080bc1d0002a0805008005bf921b0080c4090d60b00001881ac08015bb0018a0804c0803e810050588032080085949519480461030080200080a321000208821a0466140014136c64003499bde4004a0801ff30ce14080820800233698e14802c080539900064c800408024d70210cc80500801ef700394c81c00800db7179f94804434dfec00040802fb305133c8014080569b013f1c8012330c200084080d9510062f8801c2ce3e0000c18f97800260708dc00463b30d001800b8f5001580810751000700802208014cb001854832c180000d158b54800a02db700024080016f08001a5014e39004e0218c4006805c9240006bd541000241b39e8007e08024190287e4805413d4bc0078,
  0x80078b3d256c802e080025f080036d00e359015e0804b0d00170c800c0830545000a3480a2c4fb70015a0804ac50003fc804e080002506ace0801447e868040c080009501f9e0804e1e1ca4020409b81bf00000c806608095ad00c99080200e4a900066080254f0331f4805a120fb00024386878001c163e90001e31691400b0d7128c0024080002924f6948054100006b0327f48004080134905ec7480a20c9d380014b673d000180800515010a0080220800af317d9cc8036a03d7000020825dc900007c805408c52370000348088080013db86b6c801209327002724f1fd40150081165f0002ec8096084690f000040844a3c15d40064080073703252c80080cee3c0054080340f000b44800a0801e4f0110e8803c08073df002220803608003fd022e9c8066080043f0067988036083770900024c800e08000c1080046304202100060858b050001fc804034935c00180a3644700000c804e2143c800c6,
  0x5149e8003c08097cd00d4c080160e52e4001a0800e3501b260801208061ff012964801e0898d07000080803408000c501b19882d82afa180004209fa0009e072344003680dbc800f6080422f0411f4838e08002950087f0800808068030011e08004306b88002a08016f70aa78480240801d3500369c80300d6b0c0018080026bcb0fc48060080269b02c8ec80c2080d4590001e880a63d1574007e080206500126080eccf7448001c0800061080010160b7f100140800d3d003088800c08024af001090802a074ac4001c0806e8100102c804a0800a931ed7b081d208febc00fe0802a9703397081b4053778017093263800fa08019db0c327c81920494d00032080c59f0001cc8124169bfc00380803e090085048028080e1e500603c8020080762100544c80a001d7cc0008080be93001ed480ae040ac80052086cdc00182e434c00540813195000204800808302fb0003d48054,
  0x80684b002c20801e0563a400067aade800b4080fd310002f0823408004c132555882340806139015aa08066080524b02f7d4803c05e4ec00220804bd90003a880180800251110bc88060080035509ecb8800608005c9052584804208011c512676880a4cba830002808000490ab4808012098eba3000024803e48c0e0006a24ef64009880b9c4011a160c1801fe0456d400c618b92000480199f0000408003011a4c48800633173400780809737002b2c801ac84d5800cc5b18c0032e01cbfc00de086436d000078801802fe08005420ba1000060807fc900630c801a3d5770002a79c1b4003a08008dd218a188080080038bc3eeb881c604235402c408006f73a3fa480680800b1503038c8046051dc800444dd4900042bdb84c00c4399a4400500c3c83b00000480c4080037749eef4800206f41800a60800b3f01abec804a,
  0xbd828000eae3ac4035403f734009a08087dd007c2080420b71d40006080012508002f50690f100360959d3100000c8030080033b005acc80300800175080022300cb350008091e140016041e38001808000b5103428801a09f9d4006408006f14bec7c80500a1e3c00b85ecdf400300806719004c8c800c08006a30021e480ba08001a3020940805c83982800061ab844003431c7ac00020801da5001e7080161bf12c009c0211ec00200805a950003a480763fcf00006608007510040a48006028728001a080420500f254801808002a535012c80d20800c2f26b3a0814e0801021001d1c835008136e500391c80160803ffd0059e880480f95b8001e3120840042080021d205d28844a080098536f5dc801a0800455616120800ad3f8fc000608009ad49bd80806e35276c0054082dddf00041c80221e93d80020080010d23de08800a080120d42ce1c805a08003b900d2f08008,
  0x37aed40074080031d1b4b94827003255400d80807e6b00033481b698188000721d33ec00ba071788000408000e5872520804208005ad00390c800c08000290800067679f45001e07a1480066cb5ecc00ec080adcb008eac81b0080534b00c38c808a042cd0002e8e962c00a80801d390072b4800608259d3000588802408007610c7350800808013ff010520803a01bc9c00300e523c0098b4a0b402b608009eb15bcd081ee02e9ac00f6080644301f37880401278d8000608512ad0002ac80060800083080027701fef1007a0802947004d2c803a0800dc902dbb8800c3c4b9000120c1d7c001e061cb000265f890400f408004eb3f216c803c080023964a79c80aaca28b0024008001cd080034700b751002a025e7c002a020e880046083882700005480300801c2b001c5c800e100009715b740804c01e438000c08038a7003c308080102d90010208004cf0b2ea482da,
  0x436cd4002a0800713004158801e08008a5004134806231d51800421247e400a60889f8003609c2e7d00000c804a153428005808001b103676880780801a69001068807a08001e7888d7c8012080c81d001c70802202b56c0068080326b00427480280800d8702793c8006080013908002a501c4a101b60800cfb0019a4816499644c049208009a3001bb8807e41129c0006089bc000a213376c008808005db02262c801802f6dc001e09c3000048088f50000808032f3003e6080580800269007cb080b64238240034a437cc00060629d0008607403c00420817281000140802a0801a1104664c800a126618004e080062b0fe1b480500800e270dac1480a0080ce1500012c80aa68b6b80184051f000138703410001480ee68005e021aec000808000591da62c801e080b8270006a0801c0800097135d0880360801c8101698c803008000ef0800493019c1500fc,
  0x4f2ca4002a0800e71157e1080107bcff00018262f80001209519c001a080403f005c4880040800239043ce08024081d8130013088050080022d080029501c55900661101ac001c0806be10006e4801a0800e59025000802e080008b024c84800851a804000401ca6400020803feb0007b88010080bd8b0091c880d40803bc30452c08030619d6003eaac636c0042080a3b7005f18807c08004e1111bd0810e038bd400020801813000a3084a408256c70000b880060801dd7003b54804c318f0c003c0992c1d00000c800e34105000782f7b80004c03b898000e0800e5d014f84802201a6e80012080a62500099c803608025cd04960880120801297001d7c800695c8c8004808030590371b880680804255000458805a0800e9b001e04800433fbc4003602bbc002ba08001d31689c4813608157e5001c20801e1f62240018082060f0001d480920800d690e051080c6034f24016c,
  0xe860c0054080d16b0045a480246d1cbc005814ddd4006e23bb38001636de54000e080001f0800095142de1003ca97f78000a06876c003808037f703b024801608004550800599003379003202f2040006080179b00b9688072080300d0034ac8430080114504f8cc81280809275000ab482705c0a2c00a8aedf3401201a6abc00180801d750e9bdc80120805c1d0039b080300821229000550801e0800a85087a64800467c56c00320809c65001468801c0804f070008108020080792b00c7f080220805945009b4c803e080548f01af90803a0801ee301eb34804208094450001c8803c0800f67008dc080300372600030533400000c3c8268001201bfe4006659d8b8003007627800120809c5f00d25481080ae5940048a725cc016208010210104d083c014be9003e408095750018488068218438000411343000aa0803533028f24800c08006bb118aa48030,
  0xa2814801fa080010f014b0480401cdfc400080800b9b04765c805817e40400660813379000b2880440feab000ac0801619018be8829a678bc4003e0847e3d000398800a0800e5d20b1c480080800eed019c8480280804021009e1c80240a9f03300000c8012c938b8005c3dce100006cebfe4003c01ee9c00180808fe100095c8018024aac00b408a870100007c8024084e38300031480422739b8009a080009d080024117edc5003808380d700008c801c0801813005c3480fe0800f310013c0800a08001392bd81480740803217000f1c8028080038f64a01c802a01e5a0000208936cb00002c806c025364000cc8a4f4001008033c100060c80f60802da104f4a080d8156d50062408006d3004968806603330c000e080002b08000710b12c1000a080006706dcd48036665040002080b40000a8032b30000a98607c003809534c900001c803c0801c091ba2bc801e847118002a,
  0xd2346c005813713c002a08009555296f88032080002f093f94804808004a300578c8066080078b3cf4b8801c0800115cca2c0800c080326b02cbf8808a0802eeb0116f4801e092cb80056028ea4007e0862c030000b0801e451574006c0805a9d00346480d0080094fd2cd8c805c0800fa10015ec801208025ab0109a08058b7c150012808047b10043a0859409b3d802100e30a80022080222501a7b4801a08046390073a0801608490030002dc8008072d6c003a0800223080025906a5f10024080469d001c38801ebc11a40072080061f00e5f8805008029a700b408801e12167c0016080011900ce408030066d20000c09a6c800720800599dc0b3c8012080002f392040800c029ad8002c44d730003c28f778003c08000b52c18608010080044f0d8240815c0800191171eb88030272bf800b408000e90297c0801e02682c00e045f55402803b5dac008c4dca2c01ea,
  0x82c20d000144804e08012312285d08002aaf8c40012080013705390880040869e270000c080140c8db80072045f04006608143450002f88054084c4000421e3bec0018d6a5f4001e58eb50003c0800d3f0214d8800a081754900033c80127828e0000c4e454800300974fd90000188182a30a4400c41497fc0054080077900e7fc802c0806d5d001f6c801c080075104ceb480660800101406698805010d6d8000a080163d00e79c8080080082906d574806402fcc400a223d3a8013410d6f0000408001d32a61c8803608270eb00006c8032084908b000218812c0800a49136ac080c4080040700b77880361ca8740014080ac930009648036c8213801f0088d12700004882c00cc4d802a40f975000140584d80040080065b008148803808002c500726880181764c8001c07edb0000e4fa0cc002408007139f518c805208009850613388026,
  0xde2700128083c00004804d3f000d2080010d0800115032015400a3dbaf8001208007bb4199c480720800ed10093f080a80800265014460808614f8cc008208000e92630d0801408001c900df18802808071690004088060080300d00061880c00802ec3009078809c100000b08000d320f221010a08013d9001ef480280a6e54001a4bf758006408000350db6008200085258b0002008490080003b08000c70c7ce100020e9eb400100a400a300000c800c0800b290053ac800e0317a80046082b15300044480260805c4d000e3080761b3834001e0804bb50007088044080009508001390c6e010040219d8000662c7e3400a47136a400480801357045e0c803a0804ed700049881920804e4f0006cc80320800d8b02792080300803637037d808024080352d000aa8807208003f1003ddc815a08005110133e080188709900020053c50001c080037708006110058f9001e080032908003ad0230ad01ec2572a4004a08024dd00e3b085460817fcb0006dc801c,
  0x81003f00021080020800d5502515481ea0803383001fc8801408096ef0008b080040800581019cc880720800373242d84806e1a9eb800701aec98034408001c96c700080164b8b44000608130e1000948805c04213000480d2f800088d4d990011408010fd01e918801a08017ff14ac94803a08136f100042080721050b4000208012b320bcb8801008003a1097c98802a0802681000b948032d7d560003c10ab78004e0809e1700328c803407c194026c1187d4014a28ce38001c01fa40005a18eb74001408007612bb2a480360811f05000ab8807608015c501b8f4800808004430f30d480120b33bed00000880467d4684007a08011830295b8801c080048100ba60802a2e719c002008016970048ec80100802ce1015d5c8036080e749000180807a3a9b4c0010080016102e464806e82cc1000660851fc038a05c11000c004a0b00022080b579002244804e,
  0x25d370000268e00400600800fbb0c374c80a602982000e60a807c0118098f040302080004f08000d3b6f561002e01d5740054149dcc002c9542a4003c01ae6c010e22f2b00220023d3000b00a151a9000010807c08014450020b880140800a99008630801c17e1e8002c088a96500002080066af964000a08001eb167880805a08ec76d00003c810e0800ae7044430800c080107b0194e8806660527400ce0831d00054159808005e08a4bc700009c8020411c34004802a70c00b2080021d08002830082c9003c157020001e0800f4729717481940cf1cc0088bad77c005c5cfa74028c49db8c009e088dacd000020801685da9c000809106c000608023c90eda788040089990b000018807a8422c400043a485c0014259dfc008e08013f324d99881b208012cd1f592c811e02a28800140f18b00250,
  0x24b080046084594f0000b48018182c04002c0800ec3009be480601e685c006a48a71000180800d1f0f93c08126082606300081c84f20804b650015f080123b51ac00200989ec002401bdb400229e11e0001a0cc1b40036083fe7d00020080183943300048080224b0008c0803a08255730000cc80200803023001bbc806c135ee40072080139d0ed91080b20b2ee4004408051cb027f3480b8080876b00414c82b80800ce300183c8084185c7c002008012c1158c448012095d58003c080001d111b60802a88d22400840eadc4000601bb980030080ef4500017880cca5ecc00060d12c0000cc0a80687000008822e0625fc00280db204002a080032bc628c8800208041f301297c8010337ee400ae0800dab002088800e12bc9c0040080077907332c807e0800265008af0803608db05f000024809615a78800200801675005e2880c4,
  0x800641008400810a08005fb00303482e60803e870142208204080004f069f18802001be68004e08005d5004cc480220800d0105d88880440802ce102b7f080180800f95010ac0803c038758001c56f070033c215958003e08036b902345c80100306840002080012505282880222c80ec00325f5970009009a6e9d0000108018031a800030080040f025ee080220487bc0072023268000e0ccddc000c080a223007a54802e0801c4b018fd880200800371004dc8802e080166d00d53c8326080151128fe8080fa08015c100410481460802da900730080e812b550007488e1a8002a08015970768a480a2080a793000170801e091391b00001c801e6e1fe8001604cb9c0072069cd8007e080011b05f9dc800819b7dc003401a19c007808002f90063fc800e04cf28002a08016d906796c803c150c5c006401b8dc006e08001eb2c517882ce01c4640002,
  0x80079d08b590805609a94c00b401c934002e080082762a840803c08006490029b88032125d7c0036094ce800120450d4000c0801a6b16cec4802e08001fd063ba08068083a8890003b08018776ea00028080058f06bf108032068f0c008273f4b800a4080673701cba08052051bdc000640a970002c08002e3004e5880100c0eb8009e58d3bc00780804d33003ff485320b086803f2080dea10033dc8022085b00000208002090ee0c4801c080008b0637bc804808a106b00002480125d46b0000808001cd48bc00803c081bd9300020880366b278c001e0f6620007c0800859017b088024133b6000680800b231c1ed08016080cff7004fec802a16617000062ff9c40020080bbf90004c4805a08009fd0023508004080038f08008e900553900380970099000028801c062d600078080040708005b300a5310018020880002008021e90007c080420828bd30001cc805e,
  0x75da4034a0809247000de88064100025f1282208062080363b002dd4802e452a00002c0805dc70090e8800c022e70002a080259700543480a83108bc003a8ddf68000cacf260000201db84000c10003f500be4c80c408021730cd79480480800a7b004a94803e0800269c3b350802e4c4b2c0020121edc00280802363056b2c8062080161b054b0081a4080dc31001838835208000fb4383fc813431094c016c140f7c008008960e9000064800a85c8c000800587c000ea0801ee3030704803a08024fb0017e8809ebfed9c000447127c005c05669c002208001bb02bc9880320806cc70017bc800c094fe4900001480a20801127007b6880280842f0b00037880300800ac1083ce88018050fe8008a08002f5025efc800625b7f8004a080091d0bab5c807008000f108009c700ef3500740801a35000e748406294870000c739db8009c0800a99005c4080de08024d7006c0c826a,
  0x80134900102c814007d1f4005a08031db000848800401aaf0000809e600000c08004630a4108804e4af42c0102080064737359880121c877c0004530e14005a213048004e080091d65c9948012080281301d1a8802408018e5025020810a08dd3f900001482d0a0eb14000481d80c00360816ab900121880600800e71005688801804b1c801769c622c0012022e980070034428003c0b9160003808026ef020fb0800a35f1840020206a34003a02ce08000c02d0f0004a0247f403000813e0d0002cc801608000a708008210156f1001856742000321d065c009a084db810002288014080188527cb60805808000b30357f080122832e4001e04a370002a081412f000474801e0b61c0003608068d70009fc803c099ce8500000c801e09546000180804b1f02679080188adec0004e080084100a80c80720800f6b0075c08162,
  0x80c91900321c810a470770007806338000287f8a50002c080060d9635188010080006d12e7d8800218b3ec0016069048004208002ab007b84810e080143b016a58802a20f0f4007a23fae003a808032c901d510824c1a84380052080023317ebfc8098080025900b6fc801c0811cff0001a4804815347400c02c949c001e05a120000604e78c0018042e7c002c0cc7e400224636680048087dfb1000048803c080ca7f001980802408000d30253c8800e01f06c000a08007eda11948805a08000e5019b6c803c0801f7b023a8480a408152b7001c6c80540800a75031a8c801608000491d5440806c080074b297f18806608007550047ac803608001ebba1950801e0800175080046300ba6d00740d9a8c006a1f71d800140800ceb15d010800a080cc4d0006cc80301a1624000c08012cd0030fc802043b4c400340802ccb0b0fac817c0800655007dcc804e08188330003f883be,
  0x633be8000c08050e30140d0808c01c3e8015008006df031e88803c080037327c820804808000c108001b1026e31001608008e1093e348056082fc5d000278801008002573252d8809c0800047080042d064321001e6023f4000e509f08000a080029507a5ec81640847bc700049c803602fe000018190d50015a4d8cd401800808acd00588c802a08000a35c63b880aa5eb6f4037c080006d022e24801a088ed590000b8800405bec0005c02afe800dc08509d70000908008080004f0716c0804c0670c80050330de801900827239000cd880480801a17026868800e08097d9000d4c804eaa392001200211600070080028d0498008060081556b0006c081a60800dfd2f09a4817e6e9b08005c3fdc4000360881d81000034820808000ef3cbd6c80f20807a0500bea0807c06058800440850d8b00016080820c287400ce08010c9014540802e0805f5700026480a47d2e14001e0800dc90477a0802e,
  0x81282d0013e4801601b5e800080800469010358801602bfbc002613f66000580800239008250807a0801c2d0062bc804e0831cf30006e0805a0e36d4000c0a2244000a081182100048080260d8e14001c09cfe4007e08001c93b91008024a933c80048080458f0007c8827e0c713c012c10859c0162344e30004c08001e708001fd016b4901c444855001b608018670543bc801c509d3c002408008dd5cc364801e09a8d9b00001880e4080024b04a40080ec0b3dc8001608007796b4c0c800c0804b8500072c8020053cd4000a0800a61120e7080068f253c00200803c4302e7cc802e77fdd8002aba0c840026663e7800529fa7f4004467a92c03ac7adf6c00540835473000084801a064fb8000a095e66b00000c80e003e7ac01c00300840086080906d007da880240800115020440801c293688003e080566b0081c48172,
  0x6a8d4c002e0800dd500f2d080f81787e00048080163d006ef08244080169f02410880fc01b8d0029c45107800300806e33002d58822208004e1b5097c808a0800fd3022ca080060bea9c001008139690003e4807234ea50002a08008a5002274800e72982000d008000894e00008006032a84000e080524b004c8882f40800047042df0800601ff340010027b64000208002ab013940800a1acde4001e063bd000480800ac108e3e080622db65c007643f8f00012080958f0004a4803208b8d2f000068800c0850977000050811205c484028a08006a3008f68814e0803b8101ee7c832c080022d3ca0dc80040f6b4c002c08dcd45000044804608001370bf328800e2aa46c00b208030fb04f998803208078bf0004248082022dd0002008001330107f08034080078b0eb0f8801806bd180066081309f00155480620800a6f1cd2a880a00804d1b00b148803208005a708007c3003c7d0018,
  0x570998008e02754c00860801fb50c415081480803b59006fc0851e083e3bf0005cc806408069490044c4807408014bd00527c8004023c4c00060801a2f002ac0807205772c007a08000d3080020b02b0d9006401f7a0003808008230e4610807c08011d703f0a880e6080050b2c5e8c80040803a1f0006248002080804b000320802a2dbc2c000c08021b509376c8004080004f051e34802a08011d10a723880022cf5f4002e01e378002416c77000ce08029ed00382c80160fbe3802062ee3ac001608ca95d000030803e343864003a08013af003900804e453ef4017c0816987000334857a099a3801980a20a8001882b228001e1f4784000821d444001e0800059948410800a08880c000808363af0000648028080aae900b70c801249ca88001a080010f08002ab0189c5006c4ea79c0058bed03400260800f6b068b308006080d0cd00198480220800ddb014ee0801a,
  0x635d0002c0801fa50832588048285848019206680c013e080095571e7d8807c080028143d610808c1450e801200800eb900254880de080285d002bb482700201dc00360622100046080513503a80c80120201c0001239b8140018405edc003208003df01a8288042080009501fb14800a649d70000c2454780036668d54001808017b90013d4804a08007cd78e6a8823801f428031808006a322fa5880420805c2f00194480600801a3f008eec800801df5400600c9a2400060a2fa89000008804c0803b2300087080360286bc00680a42c4004c08001f700849c8036189a500054080019102c9b8805c080003d3c0b308030b7659001600800c89010c50800e0757e4001076278c001208000ad0245d08008080552700082080300901a7f000040807208fbc3f00002c805208ef645000018802c080972b008120800a149f64002013b974008a,
  0xd7b50002a1648140044080052711393c803c14533c0064185eec0008087291300008c802208002dd0089a08006080033507e414804a080a5770002c080b808000431ef270802c06f578001c080dfb70003c0801271d44401384a487c0080084b74300013c805e262fb003a208000df0280ec801a059c78000a19ad9c000e66a298002e086f94000215de98007808140db00237880300e8f1800060811aa10001ac803a1e9c780014080148d000c50804c08009ef002fb8800617b76400367565a00002080107900bd4c802a080069d2fecd8806c08000a70800137450f11032a04aa7400ea080193300c8a88082080fd510002c480120800233007b60802054e1a000b808004a306c27080a20800b15034cec80a8082261b00039c804810c0d4005cc036c40042075bf00006057dac004008000df06e04c80900812ee70001148014aa683c0016,
  0x8001c10193e08030314b80002a0802e0300b19c804e08022a30155d0804e0800377004efc81f20800a495871f080740800f0d0024e880be49a4cc00248fc6f40050080295d000e2480ac02a27c0032086dfb700003880120801f0f00283c805208225910000c0833638de4c029408150e90006e4802608016191a6ba080420804165000764807e08025f9003be080420801edd001144801c08002d73a416c80325cf1400010080025703a860800847e5b00024d7b9d80046911d5400f003b58c002c0800199008b34811a6bfbd000122468540042441bd801240800a8100e2e0802c08016e5001708800608002f5c1cab4802208006856308b8803008019ab008718801e082bdb100048c805608016a9004210800a0592d400d40819fd5000d84819c080078d518e1480b0084d3a100009483a802983400a006b64c02669665c0002833f4b000202c73b0001e084cb6b0003ac8052,
  0x8087c500d614801e08001e70077d0800611a99c000c0800d8d00c6fc80120210780018080175d01acb880480800755002bc880240805d170111c080300801c33005b208014721e9802bc133d40002a080003dcbbf74819203b8c801ce0a83e401da0800ac16893888108739518008a08034af003624800e1b1b68000608126d70006f48004092e84500000c808c080203300334480240800e090a756c800c08009eb1f1d44801e08007c30134b0801e316684001c08069d3013ac4803c0fb69400aa0800595014e1081ba08000e508006490269c5014005ce2400a8be6bbc001e54c59000520800e6b003324805c328864045008004eb027eec801808308ab00014c8070080006b1ee63480240215340044589a0c000608843bf0000588028266e38004408002690060b0812408c380500001880128324dc006ed45798001c0803d91002df0803608081310001ec80140c00a8100000480be,
  0x890fc700007c839a2f4cf0001208000b5080035f01db750014088654000aca88100002774af4002251a218006608454a50001a4806c38a5dc00246afd7c00e6041570004e174adc00100805b19003144805c080399b0024a4802859847c00021098c80028029d18001a0845c55000034802e08002590c3858801a0802e8500d82c80046f34ec00560802225000fa0803ad6b8dc005c08000c7080014b19f745001e6bc308054010000595c0ee8807201db24039c0cb6d31000004804c1cd54400141495dc0024080682d0151fc80040802e5b032ebc8018080406d001c14804801a04c00784ed17c00320800167014bd880043055b00002024cd4003c035d2c007208004c10a1ff0803a080042714eb54800205348800880800ec34d2998803c08021c10e0b50800202ab240006116a80002e08006df011fc4801408073e70004048058,
  0x800c25005fb48046080006505e218805019697800180800c830086a8807c080164f001740800c1ffd8800028255fc0042081f9630000e0801e1f162c00f60801ae3000c688090093f88018a08010690432fc819208000fb1cabe0806245cd84002e02c40000020391fc00228a9f18001e080152b043e24804416396c00300831ee900024480d208007d311b6108052080430700d98c824c01e3fc033651ca0801140801f0f00d62080066ee6ec000808064f70002ec8030080010f01fbbc807c08002dd011064801e0801c4b0081908038bd1f00003008033c1042ce0800c04157800727b31cc008a4dfef0007808009f70c99e0800a080005902d7a480e6084a905000040800c09d569f00000880300802a130d7c4880700fec58006e0801ef70700fc803a080052941c6288038084c111000088802a39ac24000c080080f005684801e19400000282ccdf003b6,
  0x497be0003c03694800123b00f400380589c4000606f298002a0800b7b015334807e08185d1000c88803c08000ef01564081141cdde8042c080345500044080f008009c7121c6081d47411480022314a6c00120204f0000c0b5b1800a8080bacb0002888048080051b0149588044080135d002e108070656b5000380811a5f00050080283477900026042b8c00900bb4740046080062f55edc88038080010d6889d8804009d458001e08000950df314804e080121f08c7308054080174100310880600801db7184bd880c00801af3004a28803e73359400963c36a0040c0779e8011c128c50021a080019101488c800202ee88001c080055d028860800201ef44000408000bf39087c803e08220e50000c88058b7c4f8001a0800773038f6c80b208116f3000210804808004cf003540801e081f9210000fc801808002b307e5ac801e019a580002,
  0xd82980030028c28000408a198900003080320806fb50120a48012081c9af0006b88018022a18000608002590069dc80ee87b5b000c0080570b009330827609746401b0903264008008006f10083548078649dbc001680d3780006087b2e3000024800e0cf34000065e8ee400400800d0100237c80800804d0f03604c801e146d380054080154902791080100803ba504b69080666c9d440008080151f0ad5348030084ffdf0003c480040dcfbc00200802e1f01501c8006080a8b500ad20804008000ef080065b01eae1004a3b8e5c005408d6db900005c80de8d89c80040248328010e08004e11978d481bc0c5c3401ac0f95ec000c0800bb76e146c80a6082fe6900088883d40802b130231508010085f91d0001b0801a0800a970083cc8084080565d01733c811e035dd800480804ffd00106880300805903006c78800c2a4ef0001e374c7c0054023fc40006,
  0x80025100b9088016027e1c001408041ef00050c804214f87000160de1a4004e081385f000348803c01f1d000360a3fa400361147c8000608003fd009834805a0811ca70002b8801a08002dd08002ef01a4150040082748b0005f4801e080006d080017b064ab9007ec7d97c004e08001b7018090807e0505ec003c38d8340006080008b0456f0804808003f100dfe08006080f1fd000324800c082c00900021c80180a1e44003628fda0004ac3a19c0010777dd400180825d3f0005ac80483eedf40054080020901b564800e026fa8002e087144d0000e48072080080f02fc28802008198650000e880040803a670007e08060793860013a098f8c03520801f9d0ced7881927f3a64020c01f0340010069fb40036095b8000901de6e0000628d01c008a080f9610011408020080102b017300807e092cd40048081afa7001dd480420808c1d000fb0800c,
  0x80036d6aeebc80960806193003ec8801002a91800120809f8900750c800e0814cfb000458801614a5c4009006a704001808001eb05516480aa089d34f0000588010389fb8009c0805261024d808018090f9000360804fd901e5f4803c080107b005b5c801e01ab5001ac08002a1037078841212b8a4000c0801307000bc48044074d5c000c0804dc9001d6c8010080049d08005e70050dd008002d1b4001e096335b000020838408086b70063e8802409fbb4500001080b8164fa0006608412c9000564801208000830800139021e11000c1ecaf80012020b74001a0305800046080065301727480380800449024784806609f7653000008801005542800183774d80008080033d026728801601ef0c000802d67c002808008ef089c4c8008486f2c00cc081000700169c86960d488800220801a9307695c800608006850033a8802408008277217a080140800d01022b58802408014990013108084,
  0xbac68400483e7c9c00624435d8005a080042d00d05480240800a6f0495a4800c080a3af002ecc8022169530003c080357b017bf8801e081aa730002dc800e0b5f000024083728002e0800dd334d0648102080102b0e365880ba02159402fc2bc6940010a5dcbc00422639280044080002f080008b30f74100061170340006212618000c02069000120de10c004817167c00a8080006d20581480663d4ec00058add81004b008061390011d0800c4418b800020803fdd0044148042080b7050048d0803408004d50112088014082ebe500098080300800119055d20803ad2ad6400900804b3b00f504803808000b53eb5a480b80800551002a0c806c083acbd0004ec807a0801e4f188420804e0203140366080058f00a6188040080035b057bb8801a080139330a00c8012080ce210008608060b97d6000ba1541cc009a0815ea70005b88134080016f08001f30532d101ce,
  0x3421000a00801c99008430805c0800df300ae98801208d262f000014808a0800115027fa0802e08024cb004fa48050126e8c00120800de507244080780269b000a0070fb0007a08028f7000bb4800a0821ab50009a880081336b8008a080cee70046dc800c38ca7400ac08178bb0001d480d81dc694013a4a06b000640c478801e80491980060080a6e700da18805a48949c00cc01f5ec00ee261150008008008271531908018277d2000700813e3700084080302510a0000682f6140050080597500167c80fa0800167070a40802a08000a7036bdc81400811939000104801eb9fff0005a08003f5063e5c80ac0ba26401980855c7f0000b480a2069ed0045c08000b31b55c880061c428c000e440ad0007e142b0400c617055800ac08498f7000030800808000c1080038b0324e1005a080201d015e9c805a080006b03a238803a080028301df4c8084,
  0x80363100310c800a08000df06c870809c3c42a80026032d2c0222c84e780174080011b15130082a608018550072a480100800e5d0db5f4808a080000d132480803e2ada5400220800c890cb0408018080085d18d7d080140800af30034888010080011901c428802a32f7e4001408007c9d3fa2c802808816d100003c800208010690fbb2880661cb3ac004608005ad28d460801e124e840012080050b080060d003b41000c08004eb0ab7c8803c0800c9108d3f08024084e91d00007880140d55c0003a0af98c002a0b89980212038374004001c5b4001474f18c02620802ee70087a8822e08082df001d7c8006109b0003fc0800199582678801403d0a0001808077e1015110800c080093504bc888006080060da8bd44807008bd917000024800c07cb6c0026080009504cd9880480807e7d0007188012083555b0000a480527853d0003226554c001c08036d10263c4802a3b07000038,
  0xd0ffec0014080136d02a34c80603c6a9c004c08016750c02c4801808001c1445b6c80960801e01000ba080ba08195170015cc806608031f7025f208024080098533d0c880d4032c30001c083219d000048810e08009ef0541ec80b608011690b92d080160800095080015b023e8d003c2aafec001e081f6f9000210805cae965801cc082924b0006c080560801147002a1c802a080037702dd40804826cdd0019e0801c810cb77c80065d29f8000a080260b02add4808a080010101314080300800f67018ba0800e081adc7000164801208002a11b6da08120075da00210080a4d1000ec0805e08021e501e954808408051070004a480cc0a6c7bf00000c818606a278002c08004fd01a200806a080075700a7ac801a08001c168db18804c080016f7b3ea0801eadbe0c00080c161c00700f0a8c006608000e90591a88008080008308003f1040e9901540b44b001e808005c93dde608054082eb31000188800a080153706b5ec806c080247f0884dc8044,
  0x8006072e366c8046176eb000d2080413500d77c838c16e3f4001605a1f802101d5818017a050b2c00481b9a14000802df140022687c300038514fa00018086350005a05b154006a0b6328001201c92c004a08930910000b0800a080166901e0fc806e023540004c224bc8004a0ff38c000a080121d009c00806e0677e40024080051b074074809c05e0ac022e0803d03004378815410000892072a08080c382a0001e9b3f5c02d0080356500049c817a06e350004c0809af30007688054080008308bd10800c08002870176888018080082100d068801a080f4a3000104819e0804159003668801808030fb02d368805e29dc9c00260800f310029e08022d27b6c00140801ff31057c4801c105474000608013070135f0800e08998c001c08013af006b1c804e097b0000ae5f5524029a5ca090005a,
  0xc3c614000c08dcca5000014807c08002c508003fb009a8d004a222bc8001608002f90800649004e85008647a970005a93892c002e021480002a347184000808000e90dc3ac802a1f14e800940800377055320803202759c00162fead0002a080093503fe7c80a47ec554003c01a9fc003c080169300474481d20806b110002a081520801da500c01480662e501000883fe76000900a6d4001b603c75c00b68b91080018080092f01ec38837608001d308002b302613d003817393c0022027dc8001a044764001e0800bcb002788801e08004a3323ee4803a085bb29000108802a0803cf7048bac80680e5e1c001008000530fe31c8014be5b2c00b40800c8304bcbc8016080003508000c108fbc94008becc8800962b7884004e0800c95023f20807009aec0010408035ef0040d8800c07c3a00078080051100431080100801b3101ed508084032f280086,
  0x8336e30000b480a4080080f01355c80b2080010dc9fcf080300dd310005cb387a800760237e4013a08224e90010288004029970003e08001eb00ee0c8040080027734f9bc801e04efd800240800a7b0098d08096a4dbac000c1341fc01e8080011b080058f01fe6504600592a40012080074b05c718800c080003b08002691ce301000e0b75a400181b6f4c007c084d8e70000e4806e0800161023fe0815012e7400006061574005e08046d50010988038a33a78002221bc3400480803d9702781c80360800df31ae1588008080da05005df880660803c8501a08c80dc080491f00fdec805608023510a4f38801c08002330151508006080258100914480a8080139304ca9480981dd6640024080051110e62c8502067338014008005d5020d688042513a0c004c08196bb0001748006080002907f710802c08017a5003b48802e2aa134008003239c01124b9198013ea324ec0008,
  0x1a10cc006610932000020474a400241ad1340036108398006c0801d6300f73080340b4f18005c080d5f5004fd08076080363700432c803c964f8c008c0800d69002f5c81480820d7100012c81b2029f0000ae08023ef00641c8160080010d10c8cc824204d06001120800fe9002e5c80080818e21000974805808004fd007c44800e0c8660004e08e5d0b00006480220804553001c808038083770003a080007108001a5090c85003c099773100000c801e080c64f00916880720800c6d002f04803819196c00f6255fe8001208009f73d6e94813c3f9bc40024157314015036ff24003208112cf0008c0801808002690896f08078100002fbc3f20843236f14c005a1d67b80040080224f11d6d8802639cfc4001c1ed0a400420803bb7000600809e55ed34004eb2c3480028080244d02cbc8801877de2800140e4b8000dc01ff380006,
  0xbc9ddc00587ca64c00560803a87003850801e78547c002e1407a8000c020820009c0d1328000608039bf006a5c801208053db030858809c08008bd429cc08060359b8000143e91c8021c0803c650296608562080492b0203f480b43a2e04007a025a00000408000f101714880140805f470143b08022131f9400500cdabc005208d0c13000048809003682800b6b4c63400048feca400f60800c911c2438803e0801a6b019bec800c08527ff00022c8042b00bd0000c020b28005842a9c80026080266f000b8480b808013270e94248006056b20005c5d0458000c08004490c13f0804e08029bf00224c81f667c338067e04251c003c07188c001a08004c1566c60800a16775400260601c0000c08013c3002828801808023f30183688088069ac8007a081b10f0011fc80a208a95fd000070801008012cd0024908012,
  0x251040024645b7c004808007570f82d4802a7ae818000624ec94002c3d9ebc001201d4e000480800bdd5d0b308120214250021a0800b7b0176c4830208ac4fb0000288160081d8af001308800c080ee190026408006080425500288c804e3fa158000c0800035300c00802c08064010180b88064561f60015e09e504004608005d516c2d8804a0804c610007cc81140805245000e8c8022080115f0030a8804212a71c000e0800d4f012aa88024082ec6f000a30802e080001d0c3f3c803e08c2a61000058802808328d50006a8806c0802363000690808c08e64800580553680054205ec002d82021f000fc15e51800160802fc30017648060081ca150000b48062080913d0029f880d20800f250099dc8276085305f0001e880fc63772000d209f704006408002f51db80c80120383d0002c03f398000c236320001cd33c38001208002d701944c808c,
  0x30fb3400440801fbb001a54800a9f88c8002a341634001a080094f3e25808082080682d023b44801408066410006c4803c08001c1159394805a757f18007e08001d35982ac803c08001f7007e4c801c052d1c0012878868002c0800455b672008094079038022e080142100ec7c800238c5b8001605f8bc000e039b9000180800a610044008030644f600012080025717debc807e080321700068080240800e2f077d58803608501ad00009481d44453e40318080d261001dbc801c0801607001ca480140809c2f00122c803a080397d0018608050b8c18000d606357c0018080545f021774801e08163f70006788006080010f046bfc8072080160f0017288048080052f0b85d8808c0800cfb0081108126080015102a2bc8324cbb8c40114092790700003480240801bef11b35482c408794f900002c8016085bd800a8d0b6d8000c0800d550022b08018080543500468080500808a230022a08046,
  0x8007bb0172a880343ee0e0000e5e1c8c0054078fec009616405000280801cc90031e0800676f55400da01d260008263389401a00f88fc001e1d31a00082084ff4b00008485ae03fd00003a08a951300003c8018080007f080044f03c1d50032112f58001e0801147045274802208002c50800463007279001a081451b0002cc802e0805dfd0074b8800c4c2e10006cbdc97800261d954c00e840860c0062032eb8000c0801763003700800a0800773017cdc80bc02ba54000a26a06000060800cf700282c800e07e308007008021dd0a77d88032080013308ee7c804608002ef2914688018081598f001ff8801e0800cc7001e9c806008014b706defc802040ea1c01ce080046902036080460347ac033cbb464c04d405f97c003c0859df500006c80182d9f6c00260800337070e40801e416284001e080063d513308800c080096b0030d08046,
  0x2eec0002a081b0250000fc801a08079cd0055288040080c2cf00916881a00802fc3038518808a134dac0046080114700184880d4080f7730055f0800a0e5434002a03367800d26dd3940032080025f09d0c0804c1198c8028a03e3fc016c08043f902b224800c0198cc008c11a5b401541392840044020a5c000c0205cc002e0800f170538688020080adcb0004e880120be24400a0077c7c003e101f780070194aa8001408010af0ebc4081c825b89002460806e45001c94800676c0a80046258bdc000c0803901016c74801e0800f29020d78800c08005db18ebe080240800e7103ae78805a080017b0ab06c842824ba0401480800071a5b34c80268ed5b800480806f79000e3880841f262000160801bc5015b7c80120814e870009908006080f2bf0031d4800625d4a8003c03a380000808014e3004e5080a0899d900074,
  0x8003d101669c80643414b4006e0801ebb007cb8800601c234001e0800fd100755080663bf3bc000493900c000e0800067081640800a08005cb0751bc80720836013000048801a080187d00218c802206141001162c01140256185b980402056cf4016801c02c0072640a4000900800751003f608038080e1b50002f0801e082f13100029c801e03296800040801c55002250803001eff0005c1547680030080043f009f88801c14dd800024080849500100880180808ba90003d880920800e751658fc807c6614f4003808009fd0039ec80240800cc786abb4801e08098c900f93881ea41049c025a4765f0026808001a503d3e08032080b82d00a2dc805a05df38002a080094f04e034801209ccfab000010800672bcec007e065248000c0819e8b001030800a085fe990000cc8020a17134006408041b703c0e4800e083a8370002c88034080838f0039308048,
  0x818569001df4805a08002d70059b880063d314c0072080f8d1003708807e1f91ac00660366000018081237f000270807408003d11000b88094080018d08004e100dbc10042090d70100002480780813b2b0036cc80260766000042080267b02239c802a108268025008003fd04c99883981ea198003c228920012c2ee5d8007e132b14000c1bf83c003a080ea2f0021008018087a173000090805a08005ad015624802a080148d029bc8800e080043f01a5e4801010ad84006825e6340016080023302a0308012080065500da1c8020022d4400340800e270c56c480f8365eac00460846d47000078800e080aa15004874805e112050023008018fd149ff0801e08018eb0036d4847e058ed800140800be10436f080640800b990207188060080022d026298800623d0840044020af400407d50bc008c0813ae300146c80580c7d94001403dacc00700f6d140014,
  0x2cf7cc000806d85c004c01ea4400260800313007b88812c0231d003180800d4f00986081cc08004a30104e8801e54c084008c459a4c0006080005312dbf8800a08072b3000ec4800c080013d70d8ec800608018b3009090800c2c6208004e080022d01e9cc801804187400420af338000e0800dc92b083480480b7ff4900000480540800d811ba214802210959000240837180054080095f0138c0812233e7dc01b6080452b0005f081264ceb0c000a080035910767080540800151080020901294900020803b1b04e0ac806608072e30029a8800a62cd240114080029501b66c81d0545f0c007601b3f003e60804dfb00b83c8004080006d08004a904ca3500380805f6300b2648004170d9c000811a74c006601b7180028080181300bda8803e0803e290038e4800a081219f000138801ea1ce5c001a3145e8000408017bf007d10802408001e7047928808a0800905012c6c8054,
  0x20a79c02c80802b3300159c80da02a418002a0e2b14002a6d661000b8080023b2cdfc081040803ec50090f8819e0826a3500016c8198080a65d000244800a08000432599c8802a4d2be400660847f110000d880240800035080011506243100080800359206140800a08079570043ec80060800a97008760805008950000640996d5900001880080813c1b0001a8801c01a6d0006625a91c000c6f9ad40072753e28016e0801bf70059348258087fce100015c802c06fba4000c1ca174001c080193119221c801a0816d3900214080c40372a800540800a75959eb080e60817b0f001484811e13ec78019a0802911005cbc80184c01d400100806f9d0004ec802ccf9904004e0800cf115c4f080300787d0001e080004908004fd031935000a0a6860000ea6685c007c0802173006e04800c080136d00ea24802c0802777007664801e01a4e0002e0800d3f1df13c800e0801279000c3880a6,
  0x80351d0004a0804c0803d6f001f088030080023357ec2880260802089084bfc8030226a84000401cb6c0008080380b013b14800a0805e9f00ab90800808001b70ab8008042530b04003076646c00660800029080042d096c710018088b1710000208024080110b49acf88024080042557ebd0807044f9700174051bb800c24a5b7c009c4f873c017a0808fab00dbc8801e086a97f00021484fc04ce6c00421a826000061a25fc0026511d48000c08002f51885308012810e9c0064080cfd100033c801a96a4f0009a0805441010efc8036260970001e027c6c006c01e12c000c08015cd00cbf4803e08078bf0024c8802e653c0400084728bc00220805bc90093788078050ad8003e092d60700003480589354b400243ec3c400360804b6500466880440804fa9001180807c08062d50239b880060800ef90c1df480980802e85001544804e0216b0014a,
  0x266b8005a9f752401140819ff7000ec480960801ec1015090801406e0c80040080006108000e5129319000e08111b3000c7c802205293800aa076c0400b40801fff001954800c08094e70012448018080102500de04805e081d413000108810403560000ee081133300189c828ab71c90028e03bcfc0054d1e1a40066081f819000280802815ad100030080064d0084f080181e26a0001a080860f003c34800a08043a5002568800e03449c003413695c005604b84800cc0807c6900161080121abc6c00340ce97c00420802dc70007808032051a04003a03dbd8000c0807d8d002a30806c0800115441dc880b40804b3b000630805008001bb3087b0800408c5027000018809c5e5d500006080015d080017b015cb5007e0802da900223880f0080008b08002dd05935902820809da5000bdc827c081085f00026481500800ab519fdc48014081ab3300038c803a08000df0f82b0801a18fafc001e,
  0x80585b00ef1c80b0bb61ec00b208000f15ca8d082360801b4f000ed4801cc9d224003208457cf0002d880122ae89c00be08024cd004f388020080786d0016b88016218de4000608001330a5c308012080049300aa04801474411c001608000b308002f505d0490086080431f04663c804c0a32b403d409ab397000014802221ded8024e02944c0030bf3714008808267110005ac806e0801c7300134080f0308020008e33282c00a80800c6d175dc4800623f178002c3e75f00016075e7c00080800151080028301c9f5001e08007c9001c888028081563d000b28800c17f61000120283a400ec080349d00739c8006081104d002d28805e7657a4000808000ef0c205c802a1304080042081816d0002e4806c077fcc003653adc000460d239c039808004a90e76f48066cba058005a09836c00240800139077bb4825611fe500066080099b43aea48036,
  0x2b30c004c0787d4001e0800c5f04903880380c75b80004bb4280004808001df01d5b0803603b2d4003008007db060e94801a0808a790004d0803c0803aa900306880dc2447400006080021d01d4b480b0092414003a0cbb20000e0800425b9d31c819031b6b40164080067f0478fc844e023dc000900804ee9007f20806c080033b0095e8800c0800425028b30800e19e83c004821541c003c481f3400580813e770037bc8024081b6dd00039c80ce08067130003e8810608003d107af64801a0804973002e88802408006cd14c4d0802807572000180828e71000210801a07f0b400103e9ff4003e08011690120a080240804807002b5880660802597019d5c801e411d1000be080eadf000ce481ac080c72d0004b480ae080d1870013a082c27d019c001a85104800040805d410002a0809c16279800900815265002ce8802008004cf0069c8802208005111566e48078,
  0xa4fcf801e41bed3003a8097200001408003290220188034055b9000260804be90013e4801026dc5400141aeebc0022034bd8003e080e4a9000424809008024f50d7d0480900801cf90126dc805a0842c770000f8805208001614a10b480360800071be47d880300800e170c2bf8803808039e5056d68800628df8c0012080062b01a7b8801e0800ddb0128448010056ea4002a0807a11007e1880f00800a7500a938803608007d310805480f0080078d001ecc806e0801ce10012e081da08000c102f8cc861e080013901d570800a08018131fdb44805002845c001c0800455009fe480305dadf40008080ff4900202c802a080006503cdc0808405d838001c0800097019c808014087b509000028801c08001bb00dda080480c9f90000e0802ee70019e4800410299c00540296f4000210000b31450c08022387d14002c18f2d4000608000bf0800827014a590016081895500029480de080e4230030f08032,
  0x13c0e4005408018670122a4802e274320005008133e700368080062335fc02c808053ff0002f480ce08005150491488018c55b0800b2080078bc1794c802a08000e90101a0807a0814cff00163c8036080353b00080080160800049a68ccc800e08025b102a808801e08009c7a0055c800a08003fd080049d00eb69001e892bcc00060221a0002a1f413c006c12887400a40198dc028e0684d000a286dbfc003c03b90c001c9e76b4003c0d688400c02fe554011c08006d902e1148196080fb75004ec0803001a52000360804c7f0045fc812e080b37700461881d410add000060800dc70025fc8066044908000c08026cb0ae280802e60b874001e08005930576d88060675288001e0fd9140036067f8000a2151224000e08003e5a8d760801c08052c90005888084080074500912080ce0804ed101354c815608001eb1b5df880760b7ffc01ca,
  0x8018b30ddce0801008005db0f0b40806c080ed5b000b288018082d40f000678801e03cc0c002a08090310003188054029d0000148f32a8000a080049d00708c803e080013704adf8804603fb4c00180802849000b1c8024104d0c005a080016f03435080a27325ac001e069090001a019f7c001e080055d0c04a0800c069b68003408172e5000ae083500800a7b249280813607b78c001e0805c750016088018080041b010c68801a092f523000014807c08000ef23721c8008052afc014a0816025000838824c08cb4002e8080e4af0021b0801c081359b0026b8800cd29960001a08011a50e1514803003f13c003c080263b00881c800aabe100006008012470063c0801e0800f4300bf6480d2086577700006080320eb18c005e319a4000b4080134300382880420803f67001164800608005fb031128800c065550008a080263502a68481223ad518016c080024b00c900806e,
  0xc607c4002a080296f033d8880343c33300240061a700014061ac800060800355005e0c8018025ccc00d80414d400960815a990005b0801caeb1780038047df8005ea4da14001e08000d301e510803812c160011a5bc87c048a080399500dd28806c0801c3d09330080545329f8000e0806253000eb480060e3a5000240e6b180076080397d0037d4802c080062300307c80300808233014cbc800a08003cb2cb5f080144b2008000c080022d08006fb008d110048029420003625906c007e080348b004028803a0819b1700048c801a080a7150010d0808409132ed00002880367613a40060082719f0003348078080b6a50006a4800a196518005408000c1363ab0806008021730013b0801e08009850022ec80d40e75140498080046301cb04803408257710001a480a43d622c04020800cb330af48806608007130f2b4c806a687dc80072080501b00564c8002,
  0x800a61081e9880580801d9f0013f88104d69df0000609101c002e08001d30dc0c8800e71aa040022080c24b006738800c0800eb71079d080622b219400ea54bb780076080071f0240cc809010700400f034e92401c2264e58003605b14c022803fbc4012608000dfbc24a08126162054007a19d2a0000c0801517000da8812a02f634002c0800b9b0077a4801e0ad96000365c5384002808018b90149dc803208023f3001c408006daeed400240800c250039bc802a080036d00e078800a0801dd719245c801a1480100024129da8009c0800dbd003250806c7dd1e801d208fe30f00005481bc0802921000684803e080050b0a2ee08036080d50b0009bc80120f6d900052165b64002608007f7001e20800c23f7c800180800b297e239880a203d5a4007c088254700009c803802551c0054080127108f92c804613e6480086,
  0x8007f705f68c804826b6dc00181b040c004c08013671d74148026377470007c080038f019608806208000a34b4204805228bab0004e080833500029480ea08040bd00a80085ae03e7a400788541dc005a01bb0000042b20a8001e08003df016a6480140e725400ca080018508001a3031501004e09cfbf500000c80a8296a6c0048b1dd64006e105f38001608007bb0399fc807e53d180009645699c006e081cb070000c880300801b4f007b5880060bc204000a4741f800320d955c00a60803bcb01bbe880783bbcf800b6080093501aecc804e07571002821c8ba4054607f7c00010080741b00036081040b66c8000634cf04004c01d4fc003081fd2c0042080202d06dd70801a01afa400040802e2d061cbc80381e9a4c000a253410000e04068400401c51a400ae08023c500a5488008,
  0xaf770000608b3bbb0000848044080127d01ec2c801c080058106f1bc80e60801a1100ea888040093fd80044080043f0319d08096735214010208000e32225e080be08005d50a9ac487280c448cb000004804208972f50000d0800a03c5f4000c04bc6c00140802e0d05bdec802ac88988002801de08000608002f50800409005fad000208005a70121888072086f3df0000c48010080c9df003d2c80320365600058080177b062850806608a96c00140800e0934ba348004029b1401020800101ce025080260566e4001606d1880074c4f9d00060087850005408011a5045db8805208002a5c3e48480183a90140074091bf401a8083355100005480f004bc540522042d0800ce08006a106346cc04c08029d50041dc802c08025130022548018080550d000d3c80ae0801ff3000fe0800602ec6c0004080115900696c8060080a3af00303c800608009230cd380801218246c0074,
  0x61208000408011ef0614d080660802185087a8c8054080017b011dcc80120802e250006d8801e0801af320b35c807e0804445013e00804294fe2400124ae3f802ae4e40f400400803f0b000d74800634ee10003c08015c1201ac8804a08000df2490a4806402472c006e087f4000c4080015b00bef8800c0812b3f0001e08068023830005a080335f004afc804201f6a800302c90180006081cbdf0000f4802206a93800380800acf002608801c080051b005f40806c0800a8509b02880c0031758000202f9d4001e321328004007dcb8001e64eb4c000c080001714175c80361db038024e085117f000284856222f9c8005c08052970060b0801c031578002008142810008c8800a080035b057ffc801208001150b526081500800da301fc808032815764002e0800b5702b440803805d6b0001620b08c0066243438003c08005cf00de608018,
  0x80056502df788012069a2c003802401400060800089080010d0398c900221e74c400080d91bc001c0818c7f000c6c80de092f70005008aed6f000070802a5c7b6c00888d561c003c080771d00396c806e080576d0002a88030080132d040748805a0824ab50000a480cc080026b0e487485140e2f44003208e510b0000208046019824000208041cb0301308010080024b03def0802a080076d02b16481fa01b6f8010e0802f4b001e1c80400320f4007a1831a800060ed2240028080004f032f6480ea077b680054080230b02b680801e0800eb7060bdc80481fdb8c00c203cc50001e0a9ef4006408060ad022a7c801a083097f000118801c0815a5b000fc0814008043e101024080660801d95003c1480160800edb0519a88024080017508001a500d501001e0800c07009c9c80680800d2108a1cc8084080a3fd005fbc81c808121a500085c83000803fbf00169c800608043ed0003508010131730002c,
  0xc765800460805ebb002484813e080074b031dd080360838d4002c5da45400520803ebd007b48800c2bcfb0003c080091d5b1658803212dd3c0066080010d04ec888006080e2d30014148018080065500308c8006080183b000aa0810e08029d70033a480b208006791f9920813208027c50021b480e00801df506c04c834c47afb4001e0735a80056080006108001330514c5005e08000a30651008066092751100000c815208004b1008fb0824608001c10df1e4804c08008a5001d4c80260800527006aa080360800241019f84801223e8d0005a083fdd900044c800a08006ad00700880120a3f6cf00000c803e08004930075588018af1138002231c08c0168080006b080023b02634d001e0803661045648802429fa60000608008710231cc802a0a86000026547d9c00a0080178d01c76483980801b5901a144839a12fd50001a03e924000a0777d8000e6b929c00580c330c001408304130005b480be,
  0x800de70206a0801a05a72400d60800061080010d0ed00100840800c25001f98800e86d5cc009c080030100cd9480be0802777006e5880140825357000400880a080235109b2cc8060086f10700005c802e08001df0800241010fb1001261a28c000c0800685004e248038080f80500283c800c04189400280800bc300e37c80ba080018508001f7012ee900240800eef00480080125ea07c00265b24300046080005308002230b5465001208086ef0085e0805a12f32400d80584dc00360800089078f9080689760400012072de40046080018d00a7d08018080004f4986608008152a500096759ba4002a24d2b000060860ec001c08014b706558c800699b280006cb213b800144a8280006c0800125026d6880480800463016bf880160804a410170c4809008057d100216c800c080007103bc7c81e00804109000384800c024a1403a81d1e04017c083ca9d0001c480dc034eb400680800d3f003de4805a,
  0x80177b01fbcc818c08028130379bc80de18a92000c808061790016d0852c08095f90024d88006080340f0490d48086080047f0045e0803a0822ad70008dc80c001bb94002408004c1074bbc803205ec40001202e87c002e08001fd08004c701a4c1005008008f90e3ae0801008002ef53fe8080020800d1f002524801c080013301782c800e6df6e80018080169305cba8800a080668b01db44804a08008ef056c508064080269b0019688078080b8f7000798803e0cd8c3900000480be080038b0223e080140807e4100099881b40801e01037f5082fc021f2802d00801511094c4880e403dab0000a1232c4003002f4cc000c3be974001e07cf68001408003290077c0803008017230096a080460800955003264806c02febc00062eee700030bff61000241c141800847aa6c00018080aeb9003db0800e0805707001b74808e37d3b80026c3347c0046080014b065d00805c0800aa90679a88034,
  0x15ce480030293348002819cc98005c0802fdd00fd00804c08020470056b88122d8eb54001c080e7490000fc801408083530055e4802202ef8000d408010691b1468807208003b903191c82ac2f2924000a0b062800fc0800aa9002af080563cd034004e1eebd800160800b990cab848012181a58003608001910800287046f450002a5677800765ce7dc0014ce1c2c000a08003373538208020080144d190de0800a02bfa4004a0808119000aa88100080038f0499988030080629b0002b88098131f38009c5d1e7001cc4b1ab8021e051cf401860d55b003e4080090503b57880060800cbb1c5d2480a0081ebc900009c804e080092f0341a080240803a5105ad38802a0800d2b27252c800808091f3002894801808042b5028bac80300800fbb17587c800408004a9005904801208006832f82188030080006b08001f32c37d9004e0803b2300069c80021804e8004808000ad08003d70228c900fa,
  0x804fbb001680800e0800dbd00f7b4816e1a952800be0800c770124bc8068037b940028085373500011480420b3cb8003677ac3c0008a993fc002a09bc78004208017e1010d9c8036084da070002388012080ee2100101c801608227c90000d880ba0800af301a5a4809e080321703696881b40801e170678c085c687d88c001e05eac80028023b9800260835ebd00049c80041aa804001408002a5032fec802e040fb0000e14a134004c080017bade83c8078047d9c015e062ed000dc0800655ba50b88012080184d004f8c8018082e5fd00033c80262b617800340800281047d30801408063eb001cd880460800bcb01794c806e04a7a00058080378d0121b08180080454100033080d80813a990003c0800e08017a5003274805413c9940108080075100796480d0080ade7002c4c802c0801471002e84801c8b8ec4001e0832581000300801a0df3c400d60804679023160805c,
  0x800071052350803071ebf0002408000291c3e1880061df8440002080e417000958803404dd90001a0400c4004808001850b238480ee080006d24603080300801349037a10801a0d463c0028080c69100081c8074740d4c008a5fd370050208001e700fa1480321110e8000c08058a90181d080a21467c401d217b1280026080062f054d9c802e08a50dd000060800e2fc4a400a6080dd0f001308804208019ab0008ac805a080191505c940802a083383f0001ec803c0800943d0503c80503ce82400e2054b1000181252e0003c272aa80038061f1800100803a130215b8806021e328000c0800047337f808032080170f0030ec80702dbd0c006201c6b8004e0ca63400645618dc004a0800251657f8080b2086fcaf00002480980800e4b580774836408001b706bb44836e080044950a6b880340235200006080033d0417fc801e08003f5851e08800c,
  0x800b6f007344806601b558006e2bbc7c02820801aad00698881500871c8d0000b8801608006df12186c804a0800b570d1d2880b23c16ec00b61d95d800040800125a15080805a080025703a1f48014032f74002801b7d400920802867013910809c0800a9f0166e880b80cc0a80014af4660004c08037ab0062e8802a10f0bc00d408066c02ac5ef18401603a98b4008408009ad0c798c81a66321a0000a160af400060803f79017340801e079a040026034bb800060310dc002411e1e4001c01b36c000208051a7001a68806608033f10189c4806a0801273016ed8803e0802dc701d09c800a0c5058000c09dfe000065e947c003e0801f9901245880ca68f16c039e08001af129cb8841a9e79a401186bd5340092966a00003a0800be124ed9c80020813b790000f881148acfa0002218a4040006,
  0x800b7b00683081c8081e2570007a082047f3a48028e0aaccc028c074ff4000208088850002e08012083b6c005201d0e8004208000e3029724803c0800fe9066f24802454c174004e02a5b8000c0e05e0007808001b1227c10807808124ab003240800e37e01c00ae08060370073a8800c08109e7000490800a0809b2f008f048050776c0c00f0061f4c009c08016331f3c548016081a1e30000a8805a29e89c00ba08014750b0cd08042144e64000608056ad001680806201edf40022d367e800bc080078b9d6c0081ce0bd2b402f803840c003013ee1c000e4f8c68002e0803367077b14804802ffc4005608009ad54a8e0800a0809fa300a38c806808061e1002c548088080091d001bcc811058b13c0018080949f00d0cc802e080003bb3934080a43828e800ae0d4e9c0070300444003c08007090137f4800e1575c80022,
  0x385340064082c611000c0c8042081de4b00070880082c11a8002e048a8c003c4e279c00600800e2f4a2194802c094a22300002c815a203c5800c808125a10003e880400801d7106922880240801393000e10806c0801bd100d0f8802c080a0c9008e00800a3c96cc001a07a098001eb6cb1c00d8080ca4001c0719c4000808005bf01ae6480220801fbb00f0c080ba08080bd00047480b608046df0032e0803c08008bf02a6c8802a08026c3004dfc80040800dff009ffc8438154464033608007e1026d90800c0804f7b0026b8803e0ccff400220800a852c08c8801408314fb00013080420917d40010024b940054399bf4009c08000df15336c801802490c00600426e4010408654c00360800d8100d618801002e7e8006228266400a210bb20006c08196bb000da880060801e8f00286c804e384260000a0967c1100000c80626b6a98000c,
  0x90834003e080032b015f6880d20803b7b00d9e48064a91ab40036080009706576080180800e75529bf080060802861006264801e0804a23000738801e08003d7003aec802632b460001e02983c000608011e7040fa8802e4fca64001808207af0001d483860801237242d40829e0800293100cd480b6080109d1e735881606fee08001ebb884c006c08014210061d4803c08000fb0d2f6c808a62ab8800980ab8180078083297b00015880340800df3068c10804208002e702dc6c8002a53f3800104e5508002c0800dcd002270804e2ce46c0018080dfb500013c80240810c81001324805204bc780008acb5980054081333d000f408030080094d0018a08196164e4400200800097025634807c98b28400ba0805c09000e88806e0800e27028ec48382080195b000f48837a0821d49000acc80060802d3b002ca88018591248002827c13800240800277059460806208020a1000f2c800c,
  0x8002510147008024052398000c0800d2d0045608050080000b3d400080540804b65005978801c08025f90017a0805008039bf00148080a208087f7003c4c80ea081b451000188809a05478c00309f1d34004a0800f7f1607c082020801d7b00143480ba080004f080038b060f79002c0800cf10dbc1080040816d3f000198806c1378b000120597e400320f84e800ea0800bc300c04c802e0206b803723552b401980801cf30d662c802c0800a6f007444800c08003b300f1fc803a080002f0f8e20806e25400c0078080050b43e58480420800a61002bf0801e1e7f9c00640807be90039548006080722f001380801e08044530019ec805603a7c8003c08081df013a6080340fe988030c08004cd52b8a0814a0800dd324eb44805c0802e3f00927480ba143de00030276e8000840492280018080457f00054880b4154e2001c80800ed536899080486c6f40004c075a3800200800c5b017638803a,
  0x801e0b0c2dd8800608000ad1c8bc48032054ce8001208040a9001d0c811e1bb3e80092b5bd6c003a01cb3004b20819fbb000b6c802e080266f005cd0803e529c3c003a0af8c000140801159170ae8800c09a48000280829b07000330806203a96c0018175dec001204721800581e65b8003c080cd510015908030080166901587081ce3f1d1c00267b287801600316c800de08e0d7d000024816a0801f4b014138801880e108002e0801a6917c784800e855e900046080086900539480c00800be166786c80860d0c88005808000a7080019914d379008c04eaf001fe1f705402402de444006a1000071460680801a05b43c00300801c090a754c804608001f34c002080ae0a2b7c0024039e34001804116c001292c95801a40800239118e60832c83a788003016d7080012db52dc000aa71c900018,
  0x802653000ef4804208114890018c080320804f19001e5c800a080050b004cf880181ec4c8010a0802e57000f9480c40993a5100000c82040800f5b06f0cc81340820a290012ec805408000c102ca8c800c0f4ebc00360817e5b0022a080e8080011b00fe1080d4132418002e5c0f0401a4243f6c027008111eb000504801e0c1ff80044320d20001e027394004e0802f8301ba8880360808cc5000194800cd6ea6c0022081032b00138080600800119082ec0809e0b9496d000004803a080004f0800161106cb100e604955c032e0804c570011b88050080f82d000ec8804002026800186a1c28005603ef8c007e080003b0661108010080038b00735080080827ccd000bc080480801279001810800494594800b01e101800120668e402ee08081bb004b38815a3bda2c0030080280d038f1c801208006833529b0801e037d340080080076d01127c8036495808004c342390003c,
  0x1b0ca000160bcc64008a08028d5003ae0814608001370800529022d2d02865db1780158509c980072081f6ed0000c48010080164f05d1d4803625a268001a0802e7f000a04801208005ad067f9080ac08177c7000408806c3871e00024080161b04b7c88018080009d049a28800832dd18001e3a717c020a1002c8000c08011d102cf5080b80800aa9268140802a0800269039d8c808a080006d024678800c8648400012b620d400920658b80028083941f0000488024162ba000d408062a500171880a2080109d0064f480ba0801b55011a80822808003cb0178f0800a04dc7c006c029784000e0800a93017c38802808001c902c418801809c58800660808153004344801808184e700129c801e7644f000900800cfb0c129080720800e7546ff4480780880837000114800c080112d05403c80a40801549000fc4800a080023b01df288056069f0400ea0802e25009bf8800a1ed9ec0018,
  0x1e0a78006408388370000f080deaadc2400b4080185501d19c803e0879ca9000110805808001a301b9c080666c15cc000e0801763010808820a080022308003a9016275000a0802527000690802a08042290004448006085622d000090800c0800e270ac69880680a74bc100000881200c3b9802680c6348008c0cc64000be236fdc005c16aecc034c13e27c00501276640006394838003c0801b3b008cf0804008003d705463080120800c2f00e4b4810e0800265080055100c811002608245ff0003d48004055a1c001e0802d4d000c008030080074f0038a0815e6e0a5c001c87c774004812f93c001a04235800607f9a48002403bf60001608015670366fc803008019ed2250248068085923300023c806c2a8b2401fe07d9f0000c1b60c8000a1670340026bca6e8000a080067f293b2c80a8080180700111c805a0800373b893e080180802f090418b08068,
  0x8001c900ebe0801a03223c002a0801993002d2880582e0308000ed8469c003a0807b1700124880504e3b08001e080018501e97480040804c73003b94800e652ce8004c0808c5300ed00806c08002cf011718802403e2e0002a0819783001554803c04c11c000c08024cd000d4480202bc90c00221b0b28005c08048ef0067c08166080b8c10017f481320800c832370f080e608009c76bf0fc80460800dab0051d882a6080010704ee04802a0a591800560801c27005104802808008ad6158dc816808b5c6f0000b480680801ec1087f1c806a08003550d83d880a20804b6d00a3bc81fa082f53700013080c08c3750001e08019970671ec801e0cb098001c0801d950c3240800e3ecc74013208005290036408136080bbed000174803619eb58003c2baaf0000c081239d00310880aa327dfc004e08003970b4bc8812448552000621fee2c004808054110119848024080037102ebbc8096,
  0x803b590011d080de2c7c24003c35e17c008a1e7f08001e08137c3000fb4801840e294000e1e75e0000c0801357004da8801e080035508003d101de0d0070080008302610cc0120800fd30088688096755ae4008c0829c2d00017c80285b64f400260420e80046148c7400540800761009d148096a1695802fa09ba46900000c80c63fcd6800560aa3240036096250005808036370012c0801823f49000380b9aa00012080042d00abbc80280800d4f0070ec80180805d550060b4802a0f0dc8001a02740c0012256db0002e0ce5d4003208ac7002160804c7f000754803c080166f01bd048600095354002e0cb7f0001e0801c4f1d3cc480300805bf3002a3c802a080065b60b3a08098095756700001080120803571001cfc80b808070ab0044dc8008080046901abf4800a08001670f64f8801205d714002a080183b07e240808c2419d80064,
  0x804f87001e9c8062519da800283d3ae80050019b0800760802fdb000d5c803e08012c12d08b080d808009430194c08018088cb1f00007080060a5cd4003c084939d00013c802202a25800204e2ea800060800f4d0cbc8c80a00bcdcc003201f10800a008002f51f3d5881a608006cd05676480886ea48c00cc0db06c00a2ce65200006080a0bd001d4c8002080006b0b02f08012080078d00260c800c04ad8c013602275800c6296ae402be080110b003120803009c54000126892740050080f86300184480242186ec00240800b1b03cbcc803a1b35b8005608085b70005a48024044cb401260800761005b4880220800d0100cd74801801ebdc004408146f500017c8058693894007e08002cf008d3080420800c5f24e604808008005654031b480720816f13000c988288081093d003fe880900ce2a8021c3b4a40023a0800f0d4f2adc802e,
  0x140f000096582ba400049c2de4004a08006f11f7df880040800e2f0c02d0812008149ef000c30805a033414015802bf2404960800595003060803808020b90164b0801e03b4040028049d1c002408564310000b48050080006b080011b08b40d00960806d0d005a50814a080065b1f92bc8096080009d01ddd08040dbe6700042080658d02001c8002080b0690005d8802408376790004c080065cc75c002845705c0074080085326a7b480521c3d28000c080060d0069c08056081801100134c803c08000c7080015b011d15004e0826a97000080801608b361100003c80140803f0b00053c818a02aee8007e0800eb921393c80840820c0900141c801a023da0008208008e900968480f20800d01341f9882ec28a3a000b4026ec8000c08000fbd7262080780e187000de574ac40152383290004603807c006203ce00000608015d7006e548058acf3bc02cc0607e40010,
  0x800269080071300a7110032080136d0a538c800c08d1fd1000014801208122f9002410801808215cb0004408154081978043422e730002246875c003213bbf8001c42b490002c936e9800044d6b50002008001f700c2b080c60341ec000408028c10006b48006080062b087810811a465fb4001e0b18a00050080028303d90080723af7d4018c02af4401d80807baf0002f4808c0c7d2400529a66f8001208027c50d9c2c80b40818da500174c8006080018522680080740aefa510000088040080022d33748881e208000710b458c80460c56e8001eb8f0ec004e080011b03747080864ed3cc003c326b640052080201d08c298809e09405b100002c813c081227b0000fc80c24e2bd00010080004f039ab0801a0807277000874803a08e48800020809343001bd480a6080048b06b418804a0ae424004e080020900abc880581abc380026080361100bbdc8066,
  0x80085f05cd208004197a7801280e0de8002408003a103ae80801c080118301243880500802ec1000c38803c080d0850007908016080008b02349c80303ab14400780800e8f019b6c800c24a19402a008028ed0013a4821c080041902f55c8062080142100686080cc080009708001df0bcde900be080545500048c822a080e25b0009c880fa248d84007a0800265080033b00acd1000c271f88003a028e9c00b48d129c000222aa080012073f64002a080358d005c608064080002508000591178b900380804505001238807808002810135f880a09c8ce80038082d0c5000458804c080035f4f1730802a077ebc00080e090c005e080006d082d1081f4801338001c0800c910a9710822209984bb00000c802a0314e800081b7fe80006116cfc001203d0d80016700344007e7968f0005a079f2c02a864bd9c00120eef8800283ab7f80032424bdc0082,
  0x100006b23699c805a03d330002e1c568400180804897006a1480061e6828000c0800125080016701e5a100a808004bd1e09f080600801a4d002d30818603dc74013a6057500280082395d00009081b8030ce0001e0d39ac0078084adc0022080d17d000390803035fbb000321f1ddc007807de2400b80800469009c3c801207c4b800080801fa500eb2880d206ba1c000c01a164001e08000670276e0805203066c002c3d67b400361ef958002808f47b9000018801e77942400120ca78800a80804b0703223880baa0dde400320838a0b0000e0807e51fa54002a080038b0440f081c008002e33afc50818808022e50013408226084237f000084804208031f702e05080e0027ad0016e0320fc00245447440010080163d01a9dc8098080828100efcc80f6118fd0001608041bf00d50c8068080dcd300034480101e0294004a,
  0x80259700b5808072a2f6cc0006080031d00ff908014383a28004c080096b238c50803e056a140010025fa400661a00b8012e08113e30001648030080103d001ff480044ab0bc008c02644c004008002870605dc8018080007108002dd03d405006c130254000e08082250005d8809408005174e12c0803876dad0016e0800b1b01eefc809a0806b270002408036080033709e4cc8084081b2e90003548024106cec004808a05400560801a11000f3884b6617954001c080eb6f000cfc804e08000d3080037306934900120803e2f01e7d4805c86d65c004851aa440028080073757dcec803e08000890800133154271000a080149f2eac04807208324cb0002e8801803eb38002408261fd00012080500801c2701e5c08192080009508000e548a5bd011a101f98000a082695f00006c8012080057700627080448f943800280800eed045cd8802c08019b5008f00817205d6b400060801d09000ed080742200480012,
  0x8002832704c880b60cd85c005e080a021000360801e3dd10c008c08920ad00010c801008006ad0160bc805a087bab70000788044283db000228b1f1c0128960dc400ba0801b37000e68824002573804000930145000018805008172490004488004080035f00f600800c03a9f800080a43a09000008802208001cf03099c800808192af00010480b40801835002cec81981cf10c010e033d900010086273d000030804e97b18c004e08000891fd5388020083d08000a0806917019c14805a084f5d9000030802a08139f10000cc801e081fbb30002a080440803c01002e88801e3318ec000a06ef580014039d60001cce812800180b5db801024c5a4402240800e8f091b7c83cc081916900010c82a608051890012e8804004ef7800140800bfb0051a0801e25e6640028080094300351c806003ca8c000e037058008808030fd06b7d88044080110516d9e08010,
  0x44015c0112afe8e801fa080280d0009bc80040800115022f2c87ce6acb6000020800e2f008a2c802a080205f011b28806a8250b400320203f0001e0802395000d0c8018080224b000694801c20868c0042080063d105528800c0807c1b003390800e080227508781480060808cdd004df8801c0fe9100054029b3800743365e000047fb10800083000e80030397b9800160801bef04f704803210c228000c548f00002e0503f40068acdb64000c08098b1006a9c8018082c683000284809a08004e1036438801e02679c00240800241015e34806802c13400be0800599125da88080080036d09873880ae04857400f439bcc4002008004eb02455484f63b8698003008006bb09e3e880182bd7780002b9446400420974000058080033d0dee1080842325a8003264f294007c0e6b74006e0817100004,
  0x800265006e40808a08002c542e94c8044020aa4002a08001fd02e450800a08003dfc476c481581b316400060800133050c8080700e98200030080137b04bb408002080336b02f764800c19287400400806c7d00033c80060b07a800083ca5880006080045d6ec6cc80fabf482800140800b15002aa0808208005db046164801876c2cc00320801229396988817208005fb0eeca4806c080002b08000830c2cf5003238e16800be0c9b1c06e402d81c00560800449171da8801c222480001e080177b0098c4800208020270035c0801c08000c701ae08801a07351c00b420bbac000a1dfdd8001412f4f0001c080f7f1000108802401e75000360802dd30441cc800809ac540048080c71900124c804e08000c5251d68803c080a1ad004150801608005ad002cdc80560800a63005048802255e8ac00201b71cc006ca6820c0006080de6d0001f0800c1eb338004e,
  0x8000590a53c08062a95314002208007cf03418880aa0aa9d400060806947001138802808645dd000108802408001010dbfc08096080ca0100042c80260802f2900cfe8800c0801273011950800608002cf01106c80820802303018420832c080349d0028d8850805c4180018080f3c10063488006040ac4002a0bf9880020027338004e087a3400660800dfd0fc70080640800059031ba8801e08024c50221f4801a0809ac30101a8800c08031db009df080a65c1834002a0d3950000801c600002e2419ec002c1c88bc0016080268301de2080fc03f55800da08000670debfc808e084503b0004c880380ffab8002a080a1ab001d74800c090b24001e080064d0070c08058080223900861080080823e57000380804808518ad00005080466bc1b400360401b8007e06faa40368035bfc04309096e4002c08060df022414802208006d31a76f0800c08000ad08001eb0337c9006c,
  0x104d9003ec494f78001c0811563000780828801d2b0003e68fbdc001e080074501a2e8801c01ed80003e050654003c08008a5727e64805e08002ef0081308006910e9c002a45e490001408000b5018a48806a080b1e5005634801a080788b00a7c0801208030a9000efc8048080025f00c89c8060080055102f684800483292c00860f9058007e1478d40006090736f00005080180821451000380802e089a07f00003c800c02993400080a9a740054ba47fc0004081fc1f000984800603aec0002602fa64004e239d0800fc02dee0002e0276fc002a08000f108002570a2031003008003a916b210800608002a5007164804e08002f901e97880b43786c001fa080050b03b9bc8016080008901b120838c03c5d80208240cd80138082d7c700007880b4080035903e760806c09384bb000018800e8b6abc00063d832000603721600010,
  0x1f294c007e0801d8900a4b0806401bcd8011c0800f4d087ad08012080027709dcb480580801a2f0b7c3c806e08450e30000a08012080224f009874800a01cc680036a0cd940096080f3d7004ef0819808002590367e080440a7fd8003c211de000424a005c004608005b3016b3080500a4227f000010802e0296940002033bb0006a080146b00ac74800c2e9bcc00541f77fc001a3c093801420802cff00eff481be0800e5d011d08823417d7a0019c08002411e730881641e86600004029d780014080010d02557080283209a0009628110c000e059f78003408012410b3970802680c614001008003730073d48026100058003a5a837c001e08ef0800fe0823d91000224801e08017e900e990800a02f6f4003c08000e513484480180800f0b04aab4801a080013300e660810c080191b081918808c08001a302bd50800a1af90401e6,
  0x800d2d00c6788012080173301845c80082da68400cc719af4006c082941f00008c802a0800119016c70801c08001a3080025100bb09009691c83c00120800e2109feb8800e080201102eb5c80d2080125f039d1881e008008a51a45a8812c1626b004a808001d3008be0805608006070194248022212430001402db38000408000ad0be98080540800f310064f8804e080071f00c4a4801e348f00007214fc6400440800d3d024454803a080038b014820801408001b713d008803c08174a9000280800a080288109da94802a0279780030037b180014080cb65000190803a5eedbc005c0810bbb001e1480360efd6800d608007ed534834814a08005ad008238803e0800f6b19bcd480827d1f18004e2d5cac0014080d2b300037c800615dac800240800cc70042e08028208410008a08029030063e4804808016ed07e48c803e0802bf3001010803a08008e103cdd4803c06b364008a080089f07e3f08632,
  0xd5d38003c04b1800174ad4738009e02b5140016104eb000440efcd8008e080db110016bc80443dd99c05400803acd03f0ec8012119ea0008ed08804002608001016d5f8880220fdf44002408018c700693c80b608024cd0fbf00817415d52800040261f0003208003470293e48010080043f0bdc6c80300800fbb203394800c0800b11007434803010effc001e02d5e80044083a31900005080540816a0b00027880880813c9700016880d2924fb4003eb1e008064249719400580800ed500207c8006080312d0073f8806622eda4002a81d728009c06a980002c0807b4f001ca880a608001bb8e89fc803c0805b0101f1ac80d408054df00553c802808024df0f2cc4804e048f9000020801bd902c4ac80124d3108001822a79800780227380024080121f00214080180800cfb02c2d0801e088df910000a4800608010730355888040,
  0x250e40034048384005c0a6d84000608003ad00bef080842600c8004c080008908000978039d1002a08007db1109048036089070700003080180828dff000ba081c819bff0003808038050123e08058080a27d0001b080fc59afd801260802d6106324c83d4284f8c007208002e317f4a080100808281000fc080060800aa9018c548050080a04f000f8c80720802a73072af0809433fbb8005a08000a3080037308f7cd00600844cbf00017480502e7a7400160800f5b001c988020049ca80024080044900a940805a0f16340082088bc3f0000a8801a0800dc700bf5c80f60802717001dd880ca62d474009e03e9180246080354103031c803a0e3b9800080801655001b98804611840403620802737077a088030080d4a5002c488058ceae280014083ca99000500801608015bb009dd4801408029e300e8cc802405f734002e08000490b7918801808011a7054dc8805008006f700240880180a56e610000088088,
  0x8367eb0006b4800208015670259588082b76e7c00080809f6100079c805a48866000a60807ced017f1c802c022ec40076088e95b0000f0815808003df2f7f20805a0bfca400769912c0004e7a7894012c080135d1f33bc809008005a707767c80260682a000fc0ae034f00000884003f92e800a408004eb8cfea080100800e2f0864008024a50e58003c080002f08000350c1441002608118db00089c80460844beb0002288050080144d0112a8809408020ed000d2080260800e7d0cd91c801008001af080041901d64d003801fc340078085675b0002e4802208010e728eed0800608024410723e48014085eb8900010480461279b0016208002a169a3bc80ea08005cb026208826c0800125048ca080fa0801ae303291c80684c99ac018408007f701505481e80802287007ab4811827a89c007408030bf00253c806008003df01e2e4803c08003fb0735148052080044f006390804201d94c005c0326cc00280e5e0c0014,
  0x800fbb02cb5080147af5a8000a08025f7000f3c80020803b03000710800a0801ef704cf7480200800481005ef4800a0816ed900049880180804c73020118814ccb3680000a083ff8b00003c80ea074fe800b00b943800c008054410057e8806a26a75c00c0080d55f000474821e27407804b6553154007c21db3c000c080025100c09c8062bfe018002a113d2c005e02c898002c0804e9b00058080580828c25000a50803607ee1c002c221a7c000a080092f002b38801e0cdd64007a08083650023788016034bb400b69f4a30004608032a7003e34804e92f538001e08004d5423354818608001c10aa040826a3a0494000e08000970cb23080960800cbb00313481d2080000d080008b41a00100d4080191520a208813c019fe00200097d60000a08036e3008b74801803efdc000e8084800024080151f001328803642cf040082084668500004880ae,
  0xc5a05801de0899f1f00002482cc084ed5500037c801c08000490800059089125402008011d1023044803002041c003c51455c00160895c050000a8804208021b503159c808c3e8474003a021bb80098080f6350020a8801608002a100b2ec806c08003cb0060cc801e08128d5002d78813428ccc0000c993fb8003a356bd40032080157f000ad08072080fa13000614801608125d10000c0803c085637100004880bc0803ae1023ab0803a137c34019285e5e8006008158ad00013880c208002770a8c7c801001a01c002467c5e4000808000b3957494800626d9d0014a0983bdd00001c86100805029004524803e08020e30358c0800a10f2cc001e0800edb03d1108008024fe00048085a0070001d0803a08007c9002f94804428ea1c000408a0f1f0000848026080059f26de0080580802b8d002af0802c01c9e800243eb4f000be0702e4000e14fd58005208031ed02016c8042,
  0x8004a90055ec80120804a5d014520806225349c002a08005c9007528810e081a8cf00011c810e083dec700011081f208004eb169c0c8102233158009c08e0717000010802209b673300000c803e080094d247cf08072080738d000374809401eabc002a192f9000a4080089f001e88813803ecd8000408005f300e9d08006081f1bf00030c80020647000010442b600090080016f00aec0806606c2340014080028301819c804203d29802807e7908002a04038c009cad8884003c08001cf0f21cc807e1b388801820800abd22cdec815c2186b4019c709af400c205a97001a80806949003180802a7a16240002080044f12ee8880060ecb0c00100800b15024c548018080016101e1ec8014080a0f1006e2c803608000a708002b30335d9000a1d6c34007e366af80002080c09b00053c8048bf92fc000a07218000e6080263500140c80e808001010113c48236,
  0x5d46800300803ee7000a08801e248a3c009e02f6c0003a075e34003c0801af3003c6c802a0cf300001808021a1000ab08054080298309e1a88014080040f00e200803408003b9005f28800201e9bc015c08002a506b4a480d208021590139e880de080a98500211c82ce080005908000fb037e6100080200f00016080b2f900846c80a842ff0c000c0801a35046bcc808a08000f108005a70190f9005a0812d9d003bdc800e46adf80070080146f001b18808c1d692001321929f400280800443014c1c801803c69c0036080018d08001b1019711014c0804bb300d2c8802208029d5005cac81f2029a300030080e14f002c108020c65cb0001208044450184fc80224f7b980068080f9a3000178805e05f6c4037208017c900af38804403379000c40716b8002a080018d02fdb4805c02d91c0012096b68005408026f501b230801c08008230138d8810a0807187009fa4800a0809c01002a908006,
  0x809509004950804a08000a30800427031ec5003c93aa9c005e080015100b328806c0816f930002d0801202928c001a5fce4800f602df640154080181d04fd948014086810d00015487c8080283f048e14804e08013f9003f70800c03fd780010080044515f768800e15f0bc00100814f4d0011ac800216cdf8001627dc14003e08412f100025080100800757011670806231966c002201f008001e080006b0286bc80660803a31004200801a3c6cd4000a080564d010ab8800e25f2dc0022091ba9500001880a408044c901a710803a08105bb001374801808000592987ac801a0809589006478802a080cd9f003e548030311bf40082308b8001620800493003684827e0ea940034e0bc209b0000048018080550d016f848016a48c08000608010252b97c4808c080138703a5ac801608001c90cf01880ba01aa84003e080b58d003ea8803c080b807001c7080125b1d7c000c081b389001004805e,
  0x816c43000b88800e0edac4003a06961800c603324c0050520e1c00b4080282107bc7480547cc39400b2080061f05395883420808c27000e6483b4080005308004cd099bf5005a0802e0100ae1880d822f1b800066cf744000808017e1001d44809408051a7014c94800808091bd0001dc804208005cb1370608010055c80000808000bf033890800c080022d774598801e01aa7c007808065570002bc8054191d2c00222b56c0000e076aec000c08353c001c080835d01314c8044080233300116c80042a7314004410001516e29c480068bf210007e03b28401260b47880276084d7eb00023c80cc39d4fc025608029a702bae88278061bf800c4021540009608166990000cc801e08016071d89f88020029b58001cba492000180803bc3002610803808000ef08006b90182c100040800d8108db2880080d44b8000c080768b004ff0804608023c5085c74802a,
  0x1efba0000c080005303fa98800c08074b9002370803c080359b001db88044908cb0001c08008830080b8805cda5340003a01f35c002a157db80078d550e80084080010f5d150083483927300092080637d00068c800a0802fed000b28802c4a602000c60805a1f00af3c80480ff4f4002a5b0f70011e044bec01708055ec011809f8f401ee080078b2d7d18804e08001b1502864801e080332b045f10803609e0a4003c0d25bc00060e3a80003a0946e0100000c80060add00000614751c003c01da24002c0227ec003a08001f7b65f508026080023b0119a4816c080137b009b3484d605dd6000dc08069d300529880f008001fda03938804489cec000460800329080036d00a08d023009af0b7000014800a0828df50003c0800815ca3000060839a250002ec802e08015f7000e88802c0abd30004608145c700060c80140800a39006f948022,
  0x8065a1000e648018082420900006c8014368c2c008209179d7000018800808ae991000028802a01972c003408e31190000248026054f700034080a09d003b58801a03e5e40030445c4c00e80800095080044f049b25015e0802f7d01245884d20800e5d00126c803c0800e75004f44801e0800d3d39cdb080060800fb50066e480480801d230008c4803e0805a110242788036082021b0002d480102ec134000e080014b0800151060f11000c08210590002f8809005af98000a08001e708004b100a74d0044080094f0067cc800a1649b800080199d8008a080033d10a6fc80520800083130560802613be8400c4080094900333c80a4ca744c012c08165bf0012148214080082700b1e48014080075700f1f48028080ab050052bc80d408030e5001f6c805a0271d0004e08008db0f30ac826a08000e9010e4080f60303dc0004080363b008c04802409ae93700000c80560800a571c26b8805a1235cc016cce805c00240804751001f2c8012,
  0xfcc44006a08000ef014820802c080020902a448809c08000f10a235080180803b39001420801c08036370098e8803c080005303f990800c1d6ad80012023f7c006e0257c8001c2e69e005485638f0026a081230d0002bc815c080063d27e36c809c1695740058027bac002a08002d7011b38804201f4640014080020908003290145b5001204ea1800220800773006b6480420800c07018f30801e02e14c0014070a14004cd7cf4c0024795dec0032080020b05dfe8800a087261300003c8012d291b000380803c5b0023e080120808ce3004bc48240082b3c300011c86f60ccdd0001e0800af1199a24803a080080f0031e080540d3ed8001a080a24d00130c800404efcc00a2055ba800060f50dc000c080025105ecec800c080da9f00015c8006080060703fcf08044080016100a478813808025cf00fe3880187e4bf8008a0802d3b02e3b48058080299b0087b48030,
  0x5dd438004609645cf00000c80660800d55053520803602f61c01680800025080010f65201504dc0b6b9c0016080003d0a9ec081040800fef0084588142287154003808000bf08000c1090ea5000408186d900014480140801e0b00343c801609e35800ecb6fad0013805ca20000a6f7704004e0803899053f70800e080993b0005e480220c0e10000c40de680044080166f002050802a1beaf40048162bcc00fc0806377004f84802e01dda801560804453000d8c802605dac000400800e0900594080e0080010f01e68084423626dc00c20802cef001528806a0804ad500138c805c0242fc001208093d7000418807c080034710ef3080f821e62001ae08067cd006c8481e20801e2f059fc08012965a6400282019e400124c99f800321dae8c00221a148000140809133000238801c08dae0009e06a58c00640812a510000e4805c08001fd00f3348018,
  0x807e7100034881a608001b701003c81069d1cd003962dd1dc0006080121f06cdc88048080017f1a7e5880200802ed30474f8800c08002e700daf0806c08027e30009e8800c0800dd3128440800a080595700042c80624ac3c800520802875009e648026080056543b51880103529980020201598009602f774001c327bf400360800515024a0881e01711680024037d40000e083aeef00022c802a165f70001e508d74008a0a3180004c09db19b00001880b616876c01360828d95000e10806e0801f990e1fdc82ee08034c9059d088036080efb3005ee48030080b7910002ec8010080094f01187480320800de70014f8804c08029d700b730800808ae73d000020802e08001d3021b6480c2a046800064100c68000208009f705de8c80640a9e6cf00000c8060080509300d1c4800ed3ed3000640800a579160f8809e364b6400460427800020064f40003608016250cff8c810e,
  0x1d38bc006c080011504236c850a29f35802c40800269034da0811c080108700152880100804bf700061880503411880046c8a30c00722e2f780008129688003c027d7000060800755c32f54800408032b300309c80023288280060080236b00aa78803c0294a0000c0454b800480857b03000038800a0731ac006201a7a0004808026690102b0802e0801fd3042a2c806e08000b301d0d8802a0800b8904012c808e0800dd50260b88038019f2800520369cc003008012cd05a0b4815e0df408023a080014b08001cd053585048ab63850007a0822b6700007c80100801e4d0d69d4804402602c00040807271000abc8020c35cd4009a0801c2700a038800c0800137022ec0803203b4ac00400800617022bfc80ba08013f3015018805408251e90000c08056081ee110008d48004082aeed0000848008085f23700013c801e080010700ebc080160800425045d8c80a4080c5d70036148052,
  0x84d19b00005480bc69d3f40034021abc002002052400223346b0001a0800ae530f92c80120814ced000968804c08030fd0065a0802401c968003009f3480012a4112c0002080601100cd10806405338800380800c910878788028080024b017268802425d1c000261d45bc000a080ae4d00162080664e7cd4005091ba8400241be9b4002a021508007e081500d0003c4824449146c007e19de68001a0801db30008fc811a0800b8d009d9082fa583124021c04634c004c08007c300d944802608045ad0183a0800407d328001a257a1400482cd5bc000a3be20000200226400034345d380006354e7c00180804289003d4480ea0806f1f010f3880720802f4d0143dc800c08c34c008c08068c500172c809c0eda6c0046080364f01ec30800e324d0c00123b83300016098cf890000248078,
  0x78d5ac0004063abc006c02d0540012080006d083b08800e153a6c001c08016eb07764c800801e7e40018080029508f12c80040801afb002e5c805015edf400060801ad71671e0801008004930120c0801e08006470031ec817411dc9c009e0801a3501b9e08282791444053a0800e1d173f68805408002b3080071f006441002e095c7c001e08009ef003d68801e0800257080032903d375002a03dcf80012187fa400b408001cf0c6ffc80022a83c80016041e2c0086080085d075610802208008bf00abfc805608052db0054e080700800029080005907ff810044080246703c8a880220b7dec002408355b5000084802c3ebeec00060805d13002078802e0800bfb3bada480564800002d5190cc016052a4c001208023a7007e9080800af6300040080092f13e990802a09241e900002480240800c5f6e56a48018235fbc004208046010005a0800e4e853c0082080183701d64088120e3b340034,
  0x800dbd0387548018080c7d500423c801e080c25d0006a8800c0800edb000f00801e0803df3009b648032087de250000a080220932cef00000c80866c919000240817e57002488802208e82a9000024803838bbc4001c08003f19f569480da0ed8c801020c59a73000004801676ba38001e080008902a0e4801208000c108000d301a98900743e24b0005e23f30400f20804253001310816603d29c042605af78012202e9dc0028037cbc008c080130701e2bc80e801d73c001a080015b08001cd01f4d90004b20bc0003e08016d3006f8c8078080393d0011ec8004080023b9d7d54802408137110001d480720803821000ae080325ff15c00420a538800040a3290015e080026908c1dc807008001cd009bdc813a093e7b7000020808a0b9e1c02d04d999c03dc080800f002724801870d484000e08013d90041d88046235fec001808002a102b7ac800608000490800115034e61006628000031800005d067e50014,
  0x2335001ea0963bd700000c813a0801dd700215881ce3a3b9400ee0804f8500417080e008078ad0013f0802e080010701155c804244475000300e37f00038082f2450001a0800a0803bad068bbc80420800a99001548809c033810013a080221b052e3480300c647c00a00800067080055d03cabd000242b8b80028080d7800540802b4b02ac00804a40772c00780817a1d000d04806008010873f9e5c8016080510d003390806e080091d004c7c803a03e7c00104081b089000ea88130080017b2a010880fc73a6a0003c02a1f800ae02f34c00420800af311e728807e85005c00cc08df4c500006c8086080c18b00350882f2a00a7c016a080037100d27080180813f49000100808208030ef0014ac800e081942f0010a080460800e8f00d4f4801407160c00e4080006508001a32dbb6d000408008ad37c3bc801a085efe100002880780800aab008728801208005c9c52e74816ca21ecc02a808003e5a72d2c8034,
  0x97bb5c016c080138b13b17481be0800515265958829453606001cc0d6218004e08008830e8efc8006080044909ba608018292230000208d00df00001480341df67c0006080044f5cc6b8802c0689600030080052f01cac0800c02ebc8004603593400140acf5401000801b4f019914804208001990304b080240800827058ea880260a511c002e49f080005a08132af0008c4815808003970048648004bf8bfc041c080102110347480360d93100034080015d09ed188020084043b000038808e01a1fc00361b8ac0021808008cb02293080640810b9500433880900807f8d017928807e08024dd0e9de4802cb86f9c000404b3b4006c080059f012a5c8072080151f03cc9080540800751010f08807a26fb9c0018ac975400a809e39c0076434838000247e894006023561c0072080630500c16080b23fa764009e21a3c000d8,
  0x8001a5013a648126086c16d00004880242ced700066089f4fd00003c830e08038cf00167880420801723002a348010025434006886da04005a18bf800154213348002cb14a800010080ce510016208036025254001e050d18006c0838baf0001e0800c100001d52cd88802008030d701004880100802285000bb8805c0a0510006624d654006a06e73000680419c001500802e6f00212082d408001f32e4dd884ac0801fb50433a080a223437c000c06eccc002e080011508001bb01ba090098080789700a678801c0800259079680802a0761040044080025104d7ec80120802501001780803408008330029b88012080416b003a74800208002a103e17080300f0f7000726cc74c004c561264001a08001335ec06080e2080113920e3ec803e01fde000a008e6d3100006080ce067b5c00040803833007b5480b04fdd4400040839db70000fc803801b28c0084,
  0x2bb1b403f6072d88025c0e93d00092107dd400360ad9e000a001dca000246c41b800140625d0004e49df8c004cbaaf5c0032080a6cd000b38801ed2c584002e032400003c0800f2501681880120815fc500075c804e0206e8003608001af027e4c801e080008308005270209a1003006a44000740814b390025d8803469e1f000180800dc9001440804e088360b000054801a080425b00a07081800fc89000e8080125300426082120802b69001cb48244080561502aa8c80623cd990002e0802f6f0018b480180800283016e9c80441e332c003ad96c3800aa0802f57063f948190204f84003e080006b27b5788028080062b69b0b8814a371ff40008511ec4001e0801537006f0880401661b8002a62f58c004408069470016c4818c08783cb00004c80900f901c00300800ac143428481200801f0f12cc3481126c36f00006,
  0x80036d016df8807208006df0022cc802a0837e8b0002c0801012552000140c07880154080061f02be3080020800409004ba4800a03f918005a08008a55169fc80140eb9e400e40800871002a1c8052080006d1c2d50800808010a3000e6080120b77540010087830500002480601594ec000808007f70746a4808408009eb02da3c84720803ae1039ea0805a0ac55401da2894b801a0080064d0051988034036c90000e057d0400cc08a894f00007c800a08119a7000f1880481ddfa80134037f100034080574d0246a8800e0dc204006a7f3a280008080340103e5488006043b44000403011400146411a400480805ddd0012ac80220802c17020ad8804a129c7c00340800a9f009024802062a9dc004208000c10f9458800a0800d2104b864808421a9bc005c08233c300074c802a6f0d7000400808ab30009308038080062b01084081b60bede9f0000048120,
  0x2cf34400b20ab31800fc077880009008118db00036080180809395006d50801e08013c30063fc808c0c3612300000480100801c3d1d77a480540899ac001408186970009ac8006080055dcafde0804e08016f7072a6c814a08000d307b470800a74f45400962754f00020080b0ed000df0815408120e900055881580e9e2801620de34c00ee0800907004218823a080943f0001a4803e1365b800c0068ed8001c0884307000030801a0804cf3005dbc80c008044bd0016e480940800b23826d7c8002141ef000040809a2501003880a808001c900ec2880740800239026170806685f87c0070082803d000084814a02583000240805f47018c48803c0775500018084cc00008021c50009608000d3040c048184080021d45264c81f424aba4003608014bd02414880840802c8101af20802854a11000140804561002678802e08012df01d39481220a3c78021408521e90000608074,
  0x1062a8002c0caac0004c0800c11001d5880420803b11000654800e0810b9b0009f880600800b110883d8803608372d100050c80a888f514000608017e120f900806423ce98001805374800240806c9b00084080660802b4f07326c80502565d4002208023ad0007b0803603fa2c000e03e7e800c408000b5080a008092080013d0f9e2488880806f17000494807c0803fe900fc0c802a08004d5181080800e578264000c25e69400160827ccb000ba080301c494000360802f0b07d094801843983c000e7068e8006c08001070166708004193578002c11045000040800dfd0028688038164df800360924bc00100a74e400420770e800440801d7b010b40803cbcaed8000a0433d4004e08002573af818804e080363701ad3c80740803ca70029bc80942b182c01702b7a8c01ce081294700173080340694f801ca084f397000034824c,
  0x80768b0002e8810802d288001e41838c002a5588b8002a083152500015c800c22f2fc00429bd6d8000804a5180024080470f0306808036142dfc001e080062f00b488801608031f70473c48032080085f031268801203a9f4006008031390083ec801c01b234001e8d2cd0005a11dc3c0146789d70069606ec2c01f219a360008e080561703051c802c0c52005000004803408017d503ac14804808346c900018c80320800f67190b10802e0e2ac4000c033a2c004408008a500a844802a051b8000161327ec00060803fdd000588802408332a100030080060c885c0048a86fb400320800611d53200802808000e5010c5080321ca3ec0136c281a00020080749b000260807e491e0c05320800557003fc080300d06e0005a0800b8d001cbc806e080f7090003108064080157d000d38814c5dbc90004e05d68c011e,
  0x7d73c00320815bb10001a080060807f430083bc801e08018070012c8803663d4b4000c08000d3156bfc80361ecdb80058311d7800260800281007f6c814e0802d430544b0801202571c0020065534002408002397ec64c80ae08009ad00431880dc08000f10260108242080570b0017748006a0a480000402c778002608020e30040c4800c1585840006081bfef0000b88028080007104507880d8953718009202103400e80bba7c011004882c016208017ff0061f080e808003356caf2081a4080006d0800125086089008023eb58008408008335285f080281d8440001808000dfac1c1080120544bc001a0826875000188800a08001190293f4801e08b2f4b00001880060807885000774801408010f3032eb480b23000003b42cd081100800b154ea67080e4080e8db006c5885ca4788c40042080139f00faf080160344dc001a0807cdb0002f0801008013430010b080320801e01006f5c8082,
  0x64c3e8001005c508000c052680005a08083350018e480140878715000034809c08025e101084480463856200002080486d009b8c800a0f39a8007807dc5800120339e4000c08000fb01181480da0b1f25b000008802808021b500dba8801e0803c6b00204c80c208144ad000338829e0208a402d8221dac005801ca9400240808441000ccc80441c9de4002408281d50002a480fa4c90b001ce0ad55c000e0800281022618803009a9180012080055d00652c80300800d01002a64800a0800449059280800e180ddc000c1236c4009605d2e000dc08002e30ae4088014c20bc000101825e0001e27d314000e082b7e7000068806402880002ee080079f00a47c81e00804bad00042c801a080051b35abb08084080018501aca88154200280034ec313bc0036100cc8006c01d2e000020800c9d060fbc803c6e1eec0010,
  0x808105003a0c805e08000350800209085381000608002a5037884804e08022e500da888084080283f000c30812008002cf00873081680824b650000c082a80d8df00072081880500010c80461ce900000c080006705f5388044082af41000220804808021850200b080100800ad90200d08008089868f0000e080221d68a40032080114703e9a8805208f8140024087b43d00003c80e408005fb00a584820c0800b1b29e60c800a0800329060d08801a0f9db40004080134f02ba94807412cb7400704eb40c005ccd6c4c01b60c23300126080202d000b6c829a026a70006c0804d81001988800a24cfcc002a0237300098080015d14e40080d221742c0012080303b082e38800a08315730001a4802613acd8001008001df03bfb8803007daa8002a080022d009834801ea5a3380012786a440128086ba7900019c801e8a9898005201f19400e40c40d401760805f0901fac08084,
  0x8017090009c880ac08040df0366f08294170e0800d40839cc10000e0801e0802d4d0016b4804e0800185054e98808208095e9007134802a080076d0105308404080028100c418801c0800ae506657080c80800c074504a08048020e9000040800239007fc8804a080028301342c800406972c0012080095900b478802633fbb401182c1b4c013a452938000a5ad40400021c7a8000d608000ad0b7a8c82840805c8900649c80cabfa5280008031aa80030080177b07fb98819e02bf9401aa23ac08006c080102b0014e0814208001671060bc80260800e5716b2b08016db8f94003e08007b50066688052080008313fa7c80260273c80010547e48001e0800239007914802c0801e71001b5c820808897610000e4806c080189d02432481400274fc007088aed4001e0381c000840806871005c28811c0800cb34844808072081e2e30008cc80060816069000590801e080571300bda4800c,
  0x801421001ae881c208018b300291c812051e1e400bc08003f102d2bc80461509000018080273700b2508092083a32100026c80305f75cc00246b33b4001808445cd00032c800402430c001e100002f82b570802626960c00723c7720004008003d703cf6083081f537000ee0bf82c0026929578001c0802e03000bd08018080022300c9c0803c080026b14c2f8801a86d8e40054865c3400522cf2f8001408051890032208010080072703c00080a40800137029d2880c64aeb6400de1e18d000540800233515938805a13c54c0442080051b0119d080240682f8001408033a30011e0801e7f62bc00780805e8b00f89c801240bcb00006081e3050001b4806a0801f99000ed08056080103d02ec0c804e4082f800460800043080007105fc0500020d3dd80064080009d13227080de081f5af0001ec8012081d59f0000f080840800e95113d18800296ccac00ae,
  0x80103900d480801808003d717f15080400630f000482a774000c201ca8c0064ce7ec4001213bcf00002080205f00ecd480cc0836bef0000748024043384015c2910dc004c08009a901d814807e05376001f408985750000f8801c03dc800008080006b08002ef0a77b1009604969c00580e6a6c04b20801231029d10807207e214007208005930145a880100800e57010908801e08027d1077a0c8008080f193003bd48070080098900c5348030049b3c012c04d5a4001e0804a0f007ab8801e08005d1008c04802420765400aa080652f000670800403bfe800020435d400240282440004086038b00009c801e06769800780808eaf003c18801a0808e6900067c805a0de9e00048080023b00ab7080c00812f350012d08028080004308000650eb681011c080336b0032a88190979c38000e080ab11000ff4813808803c0042080041b00a168814a0801d7b0fc92c805e,
  0x43be800482dfd1801c2509b1c000c0800dc729c954803a0834ac9000648800c0800fbb0deed0802408006df048af8801208001331dc9f4800605d198004e0814f5d002124801e0800fa1008f4080743307a801cc080005908000650c26410390080010d080011503516100120800f0b09ffcc804a091c70100003880064d2964001608057d10020d0806e0836a9f00035c8048080026914105c80100eb404004a70b41000300a7530002a07996c020808006650068ac801208006ad944e688014080189b016300801c08000f159f4d8808408003b902bd40802a07a67c002a2d69180008c2fb580006c2fe94011a081ae03000de881f20812e390003dc80d621dd28048e080c0d300038c8016080244d0006908002062464002a080af8b0080f8802e0800de506732c803c030cb4003c080071f003ffc805a08399730001688054080055d0586508018080003d0849c0800c0802507058cc8800e08010c1000e548006,
  0x1a6808001474cd70002e0800f6700102c80260800649021578803608022910847f480b2080003508002810ca69900c6080151f001224801e114ab000327457b4006005f084004c080050b014424802c33871c00601622cc01a40a0e13b0000148040080538f0245648096080052744d9188018080931f000228801e0800ed1000f9c80245bddfc001e01b1c8001e17f1cc000e63e36000480dc0f0007c08002833e8ab8804a08027350017a48024d98be400120801df513fb38809c08006a112ae20801808001f7026b9080280800419004c2080480800139033e70815806722001d215b96401bc081f7ab0014f482180800059080010702abed007c0803c350003b480cc08000e305f904801a08097b100f61080ae19cdbc005a080014b016d80801601b5ac009e080293f083eb8800c080025f012e0080100441600020c4f2e0000a0241d4000c08034af00807c803808001a3a9b974801e,
  0x3333240006080003d054600808c080007f0da63880160426b400140e158400061a8a080004080003b222a808080080775900028080540802c2f0038088042080217d000b2c802a080009d10fa0081c202a9bc01cc39d3bc009206394000060800125080017f09c215007e08323270000c8800408043af0124b0806c080c3ef001398807804525800380803835000e18804c1615e0026c080038f01edb881bc02fd70000401c6c8007e01cbb4000ebd4670006c080049333d2b8801e0802a55002ecc80220802831005958808a0ab72c006c08015f7003e94805435b5fc001a0983f0001617e104000808797bd000154807c088b43300009c804e02f880000c081fc030002288032080f59500516480180559fc005a080103d5821a080100800061074d00801a08332ab00006480c603a4c0004c055e18004267776c029408017cb003714840e08373eb0000608024,
  0x80028700bee4802406743c004c36c48c001203ecb8002c0800277154940800c17f828002808004d500b62880ba080676f002ae480500802659001b44812c031c04001c08016f90053c48078080a279004cbc802a080181d000a50802c08000e508001cd0cae0900b80d33f8002408058c10156608014093da80082080071f008cf480a808001cf044fc481864e697800300859b6d000258800208075b500614c802a4fa020002808008410323d0809e30b38c000a08005b3014e808024080083301e8b8803808020650315988042026b9c003a08013373d305080c20801b47002584804808e516500004c823e01ecc00452c5a46c00241cad040022089b8f30000308008871f00006a030b04002a626088001408c58bb000050805451eba801de0801dd700951c80380803bf50019cc8066147350005201e5f400060e1120004a0816cc700022c813c080d58b0001748024,
  0x80028d022978801c08044a5000780805a08005950051cc803e2980f0001008000e90a143080141000097183478802a35b66400307a88bc005a0873883000020806415ec88003602a024009608001a500f540803c080184d0208f8801e0802fab0256a480483bc394022208006d900985883aa0ba2ecb0000048220080137b000e04804808023dd003a8c800608001bb080047f00c9190020a7c6a8001608006110040d480bc0929ec00607da43c002e0c2e6800367a223c0002080399500d6d8803408006df008490803c082d853000198804e080d7b300021c803e08167ef000d60800a081534d000ccc80b4080018d05cd2480123000003537c8080083cec500018087940002808016ed0755108026d39424000c0801acf08ddb48064080178d00dc2c80b6080066500884880f03f72b803b40800e1d0973f0810c518178004808f92802f610d1dc001c0800137055434800e08009e3018dd88006,
  0x191d2800120800c890520548016080afbb003348801208d3175000054800608049b5013758800c081c6930000f0805057d55000ca08002a535af9c8024080006d08001079706a500060807f31004428801408f240031e0800f4d2ff164813c080004f0800853031f45007acbad1801ce03058c025e084213d000440817408040bd004718805e2e814400089af49c0064080b0e9004b6c803c0800be901e3e48012d2d5480036080016700ff848006596cd000180804d1b008880801401dc980006080010d08001990584bd0052aa4d3800028437fc00120808065002780801c1d1ca8001808e188000608005f3044c6480680d5db4005e080013301368080cc18e6280012966c84001e082e32d00070880a408002bd0478c08114a2ed88025c08054f70017a0804408033f1010678842c080040f023c8081a4080035b0782a8805402267000400807cf700d23080180800859001e60801208000ef0206348002,
  0x80046901a16c807a0800f7f0510808106080067f2e976480f80800d2b0076b482d60b171800f40cc0f0001a08058270040dc81542a14dc023c0c286c001231e878000a08027c100356480020801d7100c760807008000f101698080083b5790001e082e43500008c80300805a950008148046351978000674ab0400a84033d4003e08010a315b63080a0080a099000810804e02123400b40800259076cbc800201ad5800300ad3c1d000008801201db3c001c4ba1ac003c2b4424003e080067f006ab881ce4d1e5c006610000530fc310800a0cf294001e0802e33000e4080aaa06a4400605e4084012a0825001000d0881940803c3500aa308064d23378000c03513000600449d0004808000d32982008002080848b00c0c4800408083330002ac804a08010850045e0801003744000e60801a3f04842480a05422ec001e091c98f0000188038,
  0x8b0eab000018809c212ee000ae6a7a24003e0254d8001c0800b2d02c6d0802608008e9c5803c80180c68ec001008039eb0007bc802018d75c002a08096d30007a0805408030c7073b28801808055e70009c880301b4478003408015f70564c080e608022850012048082026670025402d3880010080f4210017b8801a1c73fc005204e990005608152bf000ca4804208006c539bba0802202627400b6080009701ccf080045ba53800180803d850014b881a408175e1000630811c05325800120801bd7137e3c801e08002cf48eab8803c08c07bd0000a08012097dbc005a03866800fab8c5840212088028b00011081d20e8884004e0207900008080189d0105e0803608024bb01496c8004d4df24004a122ae800463d1124003208243f7000c88806c081245b00023080d0080835d012db0800e080020980e1cc801c0805dd7004fec8066080016f74f3d0804e,
  0x8131cb000f1880060800989028a64803e0801319001150800605c074001655be28001e08018c1001554813e1b55e0001808007eb27bc70802a0800a3900600c805431e3e4000c194cf40026080de0b000a10805461f9a8025003c7380186080384b001e0c804a311968005a08013d5000be4804c080064900a9bc8036080006d080010f95d571005017279000162df474004a08007b507e170800416477800e61ecaac0054ba7f240058056acc01760834f1b000068804e08016d900182c81921d67c800d808001f70148e8801e08ff9a700001480a00b1f6c000806f2e4020401ba64006008004d50a7ecc807c06c11401dc0818a310001048058262c740002080094971ef30803432a828000c440c70001208003290ac44c804e0809557002fd0806c08090af000558802427aad00030033f30022808017cb01f0808198080009d04c0b0803c,
  0x800257008b548246193040002e080095900855c8012081fc4f0000c0801a1ea204000624ef00002a08002e3080035f0124b5004c080125f359e5c802401f56c003808037d5047b9480160a1c10000808000ef09cd60801c08001d30994c8802008063c5001a1880d6af6ee400900800d2b02021481a6080800b0027b081201313f000f602a16c0046,
]

theorem S0 : RSFrame.seg 52065469000000 52065469998122 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500414555545541415554455510555514554545555555555455554514555555515555551555515555555515555555555555555555515455555555555455555555554555514554555515555555555555555555555515551555555555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555554555555555555554555555515555555555555555555555555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065468991808 0x0 D0 7615 = true := by decide +kernel

theorem F : RSFrame.finOK 52065469000000 52065470000000 52065469998122 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500414555545541415554455510555514554545555555555455554514555555515555551555515555555515555555555555555555515455555555555455555555554555514554555515555555555555555555555515551555555555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555554555555555555554555555515555555555555555555555555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065469 * 1000000 ≤ n → n < 52065470 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065469000000 52065468991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065469 <= b) (hhi : b < 52065470) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065469 52065470 RSData.cov b hb hlo hhi
