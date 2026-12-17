-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065368
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:46.219329+00:00
-- url     : https://prove2.me/submissions/166700b8-267e-4a97-a99c-7dd9e438ced2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065368. Every even n in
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
  0x1004c4009c0806a3d00cbf4818208002590cfc58803a0b0ba40026080017f010dd8801c08001610216f08002061a6c00520851e7100013880440803ec3000a00809008009d9006f20804618297c0026080e869000238803074f7e800ac0921fdb000030800608001f71ca0f4807208006550031e0802a08000292e5f3c80120801c130e8ea8804408008bf00262080e475f808001808000893396c884840800259121b6080b6093c9c1000014805e3d2a080012019be40030080194500fec4800801d4a4003408001390685ec8068080274d001454800608006a3003ca0801608003c700bd84801a0803df3000d008018a9c99000280800ceb00a380806c08000df0800409054b29001290bb44002c0800fa73e10a48100609c24000e080008b03f01080640311b80030080002b6a8768806e080166d0623cc8004080160f0030b4803008003d7003dbc8098259f1c001839bddc00667802a8006623bc0415da,
  0x8071ad001704802a080a2d7002058807208039b3001cbc8042080006108001c924ea01002a02c12400260800a3d064be0804008038cf000c60800609ba3c000e5b06e800100f3318001e21c474000e080183b0bc3c0800a0801b9d005dcc800808001f322ae64801e05d2e0000627dedc007273f3f000c05145d000c6080f155000a24802a84e150002208000fb080015102193d000c0806ac100029480e4096cfc028a686d08000c3055c0000a05d0fc00120800d3d0089e88006080210d01bcfc8060080002f31158c8036080366b00add08008a2fa40001c054fd800660f6684007a080112d011ab8800a1832640024062a84000e2673b0006a025b0c00b608005570b13b08274080006714af78803608001a51af81480ec08000b3130f2480126a87c001120800e5d002e8c8012080962f00589880128bebdc009c0cd46400d208006170044b8808a,
  0x12baa4002a0a4f60001c5e8f7803fc01e150002c01e6c805321c8eac000807545400120498800010080269f002460804e0803029054ec480020af940001e0801517353f44801807ab64003c02fa5c00101bdc5c0006080031302ad508020080050900b330804e09cd35d000014805a0803c1f0253a08040088ba41000120800ea1c31400100896aa9000084809208007e13244c080c60801d4b0007f4802808008a50060e480068992c8004a080a427005374800607059800280803f91000558801a03ff5c002a080142f0675e0805225ccbc000608345e30000f08014080074bbef25880d65e580400262196500016080015100b27480180ab2ee100000c808c6773440018c67c2400780805c1d00286c83a87d95340606302e60000a6f354c0036b32aa000180800b57052230805002b15000040274680006,
  0x8002870e6cf8821c080077316990080d602b3ec0032021d70001809eb40002a04e4e4001c081ce7f00039c801a1822000004069858006e089cc4900001c805408016070cea4c804c76530c00660805e1b0004b0801e085637d00003c803e7905f800c078dca800100800265104028800c08027370007e080840800595003c18803c080444500336080060800d2b001e3c800c080013700f1d484b6024e7003ce107eac0006c26f6800420807b8b0004e48022080150b006a2080f6080077316944c801e080337f0064688038100006d2b60d880660b45540028080076d01218c80d4082841100034c801e0803f3700332880120341740058080046304464c808408025bd00143480241a631c002a02139000020802cad012724803c0803ae1018b0c8058080a9c10085d4803c0a6a04002008174eb000124800c4cf9f40028080045515ee8c800e0807d3f00da18800608008f5043c7c8054,
  0x80146f00171480900bb6eff000004863c2308cc01f0080eabb0052bc803e080e639004228804604af6400f20805f0900120880300a4fb11000008802808003fb0243488012080007f08000970787bd000c080042d0083c4800c5a53dc002c142fac004008008cb027dec8006080069d00e220802c08000c5080016f0e5ac9002a08000ef080021d0298ad003a080002f3c7140802637c95400222a789000360800301011a3c800e105688002808003ad058f68807a082d0cb0001848100080503f02d38481e0090870f00003c848642f5e800180a66380006019a0400020808f8d0002f8800c0619c0007e882cec000c0800ae50102ac800a39a87800a8080c655000288808408001b1017ac0808a0800067080017506144d006e14e87000a2080dbad00015480040804ecd0029dc802c58a75c001008fd2400742f1dcc0064041ab4000eb139400030093c20001e0250b40402080220f0399208174,
  0x80033b055c2c8036caaf10004825c4a00024080060d002508802c08000a7213d008030660820000a080006b40e2ac803e0751900040080064d069bd0814c082b9450000c88040080a7b1000198807e080741b00030c80d20263b800720d16c4000801e0ec004243af2000640800067057348808408000a7a8bf10815c0800a491c13b88368087178500002881d8080663b022c3880020915ab100002c805a22a660002405a1b80084b2f550007808034ff0036208024080013900cb08802808000fb017f288054065fa000300800259034bc0804a91df740012578bd8002a08008a503d39480f008497ad0000748012b7eb90004e9720340016168df800145f1740000a0293f4000c01a3f4006e0c2648001c08003d1006480804e46e27c002a080834100585080020802fa500865480300456f4001c08015d70166d4809808017bf0016ac800c,
  0x783280034034440000e34207c00400bf994001a3ca6f0003a2809140006080097704701080920816ff900012480d80d4e0400460458d00002080319100065c80460b340000480800b65004050800e3c5d4400060b3c08b00000880b20819be900009c81ce08101a5004488808c744e3001da08969410000c4841208013670470b8801455ac30009a0800565074214808a042dc8006202c7a400340252fc00240800cfb148794804808003730150cc800e086483b0000b88040054fa8001806a098002a376e0c00260801a9300db0880b40801855004130812c39e4b800840a0db000728f3b34009ab40288004808007db03ded880383e2bc804c2023344018c082b6f900011c800408028db05a6e4805a1c0bc0000c08002cf05a0788012028074001408016132ae854800428c94400060262380096,
  0x34b7c004008046390219cc8084080123700806481d408083ff00ffcc80240800dc7009fe4803608000a72448d881144f140002be080079d2a501c807a08070c7000dd0833a0804c0d015ffc8002109708001803c808002401ebe0001e080043f45f31c801802cf140054c3767c00240808a5b010e7480060804d1b002a08802a0e9ec4004608000ad01a3b880480800101080032900f4090026677e04001e3c23c0002808039e5001650805a08006c534a2a4800808006bbcea07c804808006d30a7a04808e080013701cf80806c15f8b8003818dac80036201d24001e080972b00103080280c4bc000060800a63005f04800608000b308000df02cec9002408227d5000960800e081cd290000f4809a0812f9100099081b8084520028e029b0c01e001db5400a008021f100851480080803e290087dc8094245c64002a0802c9f064ed880d2080274d03e01c808c0d02140034d179240056,
  0x80bfe10007b48004c3a38c00242787b4001424b84c002e081d70100043880c0080041901cf08804201c95c003608003b300757880260967615000014802a07aac8003008006416a96b8805208000bf06630c80a802466c0062080015101a47080040802be7044928822e08034570006548008091e5f500002c800a083de430003a88020ad621800401c6818000608005cf00a71c803e0862c0001cdc0b18005408001250800407032ca100080802359000d308064098509b00001880746219a005d40804859000528802a08001250544bc802008000fb08007e100e285005e3b5188002063a358001e0800c5f03c3ac800a080044f1afce880e00a265130000088054085fddd00017081aa59c5e400d2080d3eb001ad8804c080280d0c9360801808000c701f890801270ecb40026052300001805a470001c08149cf00028880a8080fcfb000ac880205597c8000a0fbae4003842a574003c,
  0x3b0bc00241ab9640010797904009ec8e8e8003a86f22c00c0213fe4003e081aa29000388801802c828002408001f3165a40805e08059b10055ec8014080350904c9e4806a0fcc18045e080227f090224815a15b088000c080079f4c608080da08002b30354ec80828f1318033013d808000608005c95d6e3480260713f0001622ddb4001403841400120806d990059f8804608031a900b2448020164824001e08090530007308064285ca8002c08005b301ac30800a6a6aac000640f2900072080137b0301a480060803e57001fe080980489b0015a19bf3c003208001bb08001df02bb5900ba023fbc02160801229024968807c764e80008008006d3004880800a08000950a31c4803c08023c9005b2c808c0800d3f03820c851c01bc3400162eb918006c058fe0001804f5f00024041268005408054e9009780807a,
  0x80285b0065d0804e4748ac001208fb78b0000308002080031d00797c800c77426c003a8e2240004e21669c001a2d2390004c080006b034e1880cc0807c0007208000df08001c905f2d5002a08012b31278488284080006502c68082a60422cc03ae0c93f800f0035ca8001e0806c6500866c80060e1af0003c11078800040800463020bb0801270bf6c002489406c00986b759c001c08001fd0e8524803c080153d0079bc807a0807e35006c7080340803d970121f88012080da5f000384802c080099b11b7d4800690d3000040080062b021180803805eb50013608022630060cc808c93628c00045acb940060805df400ea47049000300268b0001e01e45c039608005ab4981f8801408001df01b800803091d26001f80a5c10017262e2fc00c001b0cc004a0802ea50005d8800630f02c00040431f4002c,
  0x18c5b80020080a65100a88880a008003550148f8802408037c90210908006080011b0f717c80300c045c010aaa7e3001ce080037300d4e4806c5e744c00280c09840002080003d69fa78803a09ad2f300000c81040801cf3109b1c803c0802b4f009ba4809a4dce8004b2080229f001fc480720805455002db8808808020a100346880500883b370000b8802e08004450f4efc803c080035b08005e7006ded0062048b500018089c0a100004080060814ced000314801015f83400d2328dd000320803daf000d9480240e4cdc0016063618003e01c9fc002812db840018080292303e9c48006080017f2394f0805008110930002b0800a0800fd109f8648090080558500e6f48002081e2c90000c880be391764006607f95000c8510da001f208011d1064744848608003730a79f080102396d000320800bcf01807c802e080005908007cd03c2d10026020ac40024369a0400220800713003ee88054,
  0x27505800180828093000ee8802625cb64004e08002b30095c080be25fbcc006808000df08001a51335dd000aa68d20005008035990005c080100808e69000720800608003e5691e248012080016f0166508060a921b00054080051102b0c8803002b18800080804bbb00894880060801e0704b59c800a0800ffb1776a8801e872844002484885c002a0800ce504bba0802a0ccb1c009c0800b896646448030111e6400480804e3d012cb4849408062fb00115c8028080c3d10041f480920800209080042d01fda90034318120004836c7b0004808000a30b8800804a8510cc00048c223c001e08002b39ad568804408002e3096aa0800a081aa5500030c835c2512b4010e080002b39587880160981b400380800089038e548010080013d0531848042b1b2c8002008858800960800c2f1cf24c8006080052f00790080100803bc30013e0806810f190000457acc80060074da80048,
  0x803f7901c6a480420801145028b9080080800a49003c40802e2a34d4001e08047390393d8801e0800c0b107a54803208008f509d108800408001853e70008078080c55f002e5080200800565011e908028364980006608003cb01a0c4801e08226f10000d880620800599004894805a080a24300140081ec0824a33000068803a0802ea30004ec8002060a7000ba01eb14037205502801ce0800e210116748120049a84003a1adca8002408064c7004bc08030080c88f000a20803c08003373377e880787dbf08001a0838f6b0000a48016080346d0007f8804e08009497d57ac80662fe1d00068080031d026420800a08013c30020348018424614002408001bb0c8d9c80240844c3500029480620800f47005e58801e080061100a664807ccd5ef40006320e680056082badb0001948010080045d1b9d74807a08008bd75a7c882be0804a57002adc827c11ff4402e2080005908000b54ac7b10070080014b7b5430806608001f309e5448006,
  0x59803800183461e8000c3a91a000560d7794005a2b0fc0003a721fec009008000e508000fb036e1d02460876c310000608036085009300011480b62c0c6800184a487800223af44c0014080065b03d774807033408c005c2d3694029408431c900013480de8a905001c008018ad1c48b0814608278400a20597e00016081f9d3000354807a08006c50adcc0801008001bb3c2b208008081097500133080780800241155b60806403c4f8007e21db2401b208308a1000278804c08012cd003420807e08010870d0ee480144f405c001c080106900d554802408003a1405d2c801a080021d0782a88004080004f080025902fe8100720800bb9002784800c0842c4014c0803fbf0005a481d451c0ac00280800bcb00ea9c801e08001b70b49d880362c60ac000e08040a300413080360818d1500009481720800cc7047fa081b80323900246080230300d01c818001ebfc0088,
  0x801b4f0066b4803808000e31f69cc801e24c980005e097b9af00000c803608026d500ef288006080233500126c808a080154301bd9880e60cb9d401aa08010af00410880bab8826c01f211a8c0001008011fb0a25a0800204c4140028080022303314482d2095e18010e1fb8e4005a18bcd8000c03bd400004083b00f000378804828af280054080d28b00318080180803d030099f080188fa120009c304c6800600cbe98002c08016090080308004080061f0157c8800c0813c01000510801e0ca5cc004e01fb18000c0800745001ec0801e08016ed07790481580944cc012c080be5b0075d4827c041804001c0c834c000c1a970c007408b48b7000014804e08008230051d0802a0817321000fdc802808019970331bc80141be2ac01ae08000a301a748811c17d5f0001821b0e000101c7100006c3a8f78000c086e4bb0000308054,
  0x17d7780060080137b0fd9b8839610c4ec02263af350000808000c5287080801e0856d43000064803ab3fdf0003c0801f4900db4880063f4944003c080015b216a8c8012050b5000062569740092aa1f80002e21834c006e0800e21020198838e080322900065480080805453000a1c801e38a8e0006601bf1c007c253be4000e7a84000088026910004e08036ad00642c82720d7e300028080160f31b8a0801808017cb25b690803e08457eb00007c8042cbe7b000280929a00090080050b078180800e022954002e08008bf007cf88044080022d387080801c14bd880008241f180046b035d40066080009d0a82a080620c4ec400060800e9b028f90802808003fd005ac081ac080091db23da881860813b2b00019480ba08001afb4cfb881d2080141b0a2a74815c11043c00f22f1bf8006a080e44003c097c5c0018,
  0x800773009320806a08030bf02079c81e208006a101449881ba0820a01000a5c800608011a728a988807a080238f001544817e08064090011888044d082f0001007f7700020080217300569080121725a400220867d75000048810e3fa80c00062a3060012c080729b003be8801808002dd06a848801a08709f10000ac80520803f670003c0806201b4b400107a681401047523d4002e01a568001408052ff0005f0804608001cd0151bc806e080275300cc88806cbe907002f408014b1001058801008006238b8fa883a20800527481ee48050080023b00ab2c80040809c1100d5e480c2080664100af4880540f7630000c0800377006f58802e0bc3f4004e0800be1375de0800c056fb800306a6338007a080cd0900887c808e08000a71404a880020807d3b00f4dc803a0d04a0004221c9b40002080050b007468808e0806bbf00953480320807187009ff8812408097370001b0801203e52c0092,
  0x8087bb0005548010080ebfd000984800e08027e30029c880ac08006a1008b5080d8080005308001c909bfa1021e08204670016048184080c499000f3c80e0080044f0205348054477bfc000a62a060001e080332b00063c823a292d7002e808002391fafa0800208001df12392c803609c3ce100001080486d2fe00004080028d00f4f88006a03b2400503f6c04000c4481a400880800a6f779eec80c0d699bc0026229718004073738800503cf63801000800cbb0250988144082f9a1000090815cd7ef38002001d428004209bcdab00001c800405385c000811adb400300807b190011ec80425876f8000402f9100032645db4003643ed00004e0927201000014802a181570000a08003e500a07480022a3928003c08244bd000080801c0800d8b3cce58803208001853ba4dc801e513598006008004eb0132e881b008012d100ea88802208004fd2ae4548212,
  0x80207d000b6480ec67d5f40034096b4c000808000df02914480180801df5002e0c81bc4465cc000440e4a4008a08003c7004e48803e0804b430013348034320c4c001411d47c0006080008908000c76248010016080085f0dba44807e103f08001402cc50004808004270b91e0810208122d500266c807e0806f85000c2083de0fd0b4022e0804cf301a048803412eca000182047b0006008044590017d080242641980008080015d08002330928790040408138001a084034500004c808208118a300012080180809e8f002a90800c081451f0008b880240f8610001e08024170010a4800c081de7900008480241e9a44000c0800305016a1c801829d3cc0014ac2a34002207554000480800655003390803028d85000320b28ac015608000c1080028306d241010215c53c0036080d825004d90802808004c10651008006080247f0a0cec802a0800f0b020b2080360800509012bf48008,
  0x8008150232d0802808fac000121d475c00540823ab30002f4800601bfd80006080876b0022a48012132be8002a026dfc003ca1a5ac00261994600028080089f15e070817008032b70016d08076023e5c0006090708000812aca8010008004b106f70880021c3acc003a6dee7000a41f770800420803e09000cac802a03b6f000ac082692f0000a88102204aa401ee080bd170003088328080df13000228800c08058b50198f0800e080428500653c800616ff78007e979514001ea96cd0001e080041b0068748030092f84000a080064705b1a0803604686c001208001190766b0805c1433a8028c08000e91422c082100802cdb0025e0811408035dd002c58805608015050f69ec801c254f64000206ebd000180801c2d00e8a0814207e7d401d6024770001606d0a40038082ab530000c480ca080010f01c20080ea,
  0x2037c000601c48800606c7c680030080b3c5002718802a0819051001e54805a08002dd0129c080120801039001d7c8066080035f033ff080380800017123fe080ca082c43500035481fa08e2680010080042d06c8e88050080008b0255c8802e0cc45c01100806ae7003754801c08075bb0050dc80320802875008980813e08527ed00005c8060c88c8402e808000ad0243dc807208160090008b0804c0803af300da28803c080010108005e7015a8100840800a810dc1b88036069e940006080004f08000d304fb010008080289701477080220801ab900153c801208005f3017fe880c608016c301d2bc800c08f3f400d465f744009c081b1c300019480425aa880013e080625f0002a48012080055d003020801c0801885000dc88018082d07900058880140f8bd00078965660002e080149f02799c804a0794b000880918600036080099b025be4808c05eaa402760812eed00011080fa0800b5700494481fa01b56800fc,
  0x20bb78000c0ca5f0001e15b3ac00380800067080013304e46d0040080024b00bcf4829a08016eb00d4d0813e089a97900005482a0080195100882c80360801d99003a0880c608006bb1c9c14800608016d921b550803e036344001c08f674f000024802008004250d35f4804e0572e00042409d44000a548e980050080655700b2788012081bcb300009480245353fc0018040c6c00063c6080000636c4fc002408003a10370dc8084080127d03b6fc806c065c0c00122c42480024084d89900022080240801bd90031d880121a59c40022422df00062080293f00c4f4821c0802b2700503c80540800f59229eec80b208039fb00112880b0080b43500210881f80802e070030c882d609420400280804a2300320480f07d46fc000602451000268f7f7400340802755007014802608000f1370bb0801608009851c197c806c06170400148a19e4002406952c0004,
  0x8001fd1a312084b00800107136400815a080c6cb00129c8026080022308003a9006b010064080033b009a088024080028702f4f0803c08009f50020b88048082715b00052880540824055000e40802c1c263800063e3cd40010080014b0104dc802c18b69c006a024db0000e4c1c5c0010080045db04a148020073c84002408020e700eda480100392dc00e625eda002d013744000720ad5f40028040adc009209e8ce700000881660804e8503a47c8048087929b000024802c351584004808011690042f4838e32f5c8000e17534c001e204f10001c08000fb2752c8804408004cd138e90802808000652387a0808a021fe4005c0818271002134800a0201c0004e08021dd066ec480c002135404640800b518dfac480780388e4004c080121f0ba4148002682cf000120866ee900010480162185800050080018d12bfe080661487fc00240245cc0052,
  0x339640072119c800114080102b005438802a08004cf090424805a5b8ad0000a08004c1004aac80a2080035505e7288012080170f003c0c80a8a4c61c0098a39c6c00be108fa80030080142100aa2880120800f59175a64802a349e0000480806ccb000210802601eba403700800565002e2c812608018d904ad7880f60802ff90005648138b626bc003804e524007e2d9310004e05441c0052a64c10002408006110035e8803203b0ec0072080199919a0e08018080ca9d006f50806603463400f40805d6702aedc803c0d194c001a0804bdd00e15080361c91e400c6158ed800b20801fd3003bc4802a02dba000080800095020b70801808000c706b5a0809c901d9801f2087d65f00016480220824197001080808a085d04008001a524001823644400520800679007b78809c089ee0000214b514005808010730051548026,
  0x80a03900a6088068064eb80022080020930b25c80024fb110001c0810e7f0005e8801e079764001e06f780009608007e10df7948042080d44b0088508002082504f000154803a4d36e800020842ec00ee08003ad00d96880660803db5000a148008084ab4f0001dc805e0801d89003ae080382eb3d001500841f8100049084e6401df400164d2f38002a08010510016d4800808032f900058c80220800e6b00705080e008022090a6f3080f408001eb034a8880e608002a5597cc4801c04d79c003c080127d00fe4c8080084f59d0000ec802808081af011fc4800e0800f2902ea60801c08033ad006c48804a321814002402501c008a080146b247f288040080f2ff0040c88024080008b0327f0801e05c394003608009ef007c9882cc080076d05dd108376081484f00057c8080680354001223ee20005e080194500ca8c804a0801541003cb0810e080377f02404c8004080159b01a154800c08019b10019a48038,
  0x1a2fe400240a77ec00160492c0002a0800377006fe480120812eb300166880600801cc9012af880660803e6301cee4800808104cb0007c4801028c824001e649170000808001c108001eb03dc41001c08022f701fab880b608055d9002854812c5fb1d400f68e6e9800b80b1a38000208009350026cc80ba04691000220550a4001a0808eeb0003e881ce038a5c0214080a7450019d48018080139d08a7ec810a08019db03a910801c08214ed0000d8819a0247b4001008003a1008d3c80660801b55002238805426a4b00038080b0bf00488080462f879400a4080052701b524802208018ad00db1880720ac0ec004208000bf11ca0080de06c2dc011c080018535a13480100807e050003848062096308000c023b900036bbfe9400ba1328b001260800407003bfc81bc2798e40408059e0c013815abdc00160861c00018091d3d10000308024,
  0x801a7d11ba80803c08022db003448801208006410044ec827c0cb81b900000482a0080ba550092a4847e0802c930022b0807812ad40005408054b300139880268b0dfc008e0816a5f0008d080248b5ee80048080366b000f18802a12a734000eb3c07800460805f4700ca74801a0802f270041a88058080003508003132d67390048080007f0e98f8805408013af1ac640801a8dbda40024080885100d55c8070080074502af54801e0a59a800800800139010bf88004086a56b00006080260800dd301c9f48058581ed40044087ea490000bc8018080334100179c80ba0800ceb0077188046080098f09e9f4801834bb9400208be87400240802d1f05a76c814a08006c5004e20805408f1e80168097328003c08025b10193908310084d92d000030814009701000188b41e000600800115038f2080041000013833388805a01ecb4004e080b0fb001068803c0800049080012504cd11002676e64c000a0808021005f70839e,
  0x2b7820011008026dd01e2c082260393e4005608000c1080023901a6c9000c080325d005a50801805c600004001f08000180927c330000308044080c02f000578800a08005b367b54c807a081cac3000f40815a0852e4005c080025f1721cc8022cef5500060080004f03b7908054b75118000e76787c000c0807673004eac805a94a840001619b9fc0002bfde90007e08002590b96cc803c08028d90072ec807836ef5c009a438768008c080049d00346080f40efe08001a1611440652080013792c820803c08041e702b068801408000e9059c80802a0801df900136c8078080d745000364804c08007bb029964802608536c5000218800a080009503e934803c080ba4100966c8126062280003802ba90006648ec8400220800c0b002700801e2228dc002c0801acf171104800c080016703f55c800c248b1c001008011e71d1cb4806008008ef08a8c480563fecb00018,
  0x800bdd033090802a492a2c002608000c10a6a90807008001eb051f30801208002690ebadc81261595400008a8be10002aaead8c001008003f10049d480020abf880012080062f002864804002688c006008000830350ac804a75cbc001da02d5ec002e08324b90000908044080fe05002818837208001cf72b5ac824a0cbd90003c08001610d82e8809606f0cc001e0800191029e508036080041b034af4800e080263f044588800408008f50048c0802408041b7008f88803609c3b4002605d5c0007608004bd006ce480380444f4002408008c303067480040a2ec4f00000c813a08026c906bc2080040802b9708548881e008841790000488030d9c4e800080801a87038698801e0801d4100168480d608001c9146100802a0802a890719dc803c01be64000e8726180006090794001e081e7630005b08006025d3c005e081066100040880ba3e4e64018017cebc029a,
  0x844bcf000190808a089528d0000bc8402b0dc3802d00833ffb00008880300381e8007608002dd41a12c80c6081036d000120801802b2900024086958000e08fcf7900002c808208014b1000f188006258d74002427f9e4001e098a37300001880542eb870002c08009ad4bd078801c08000e934620081220441ec000a081c0d500061880260803bd70090a4802e080458f024f008026021ea4008415c13c001208004cf004e288016bf4a4400920865a67000028801c080016f14b80080cc0806ff501e2e88062906f6401560820ee70006f880780803e41012208879662e884003c5972c40030080187100f1bc800208003df00d6008024996bc8001e08a0d400040803d0300ce94803283cd10002e0805453000c6c8032322df000120803121000efc80340800a132444c48012080017f046620802a0801f6715767480480b7294000c08345c50002f480a8080094d025eb48012,
  0x80af8b00025882b4080172700106080460801ec703957c8056080345507917880064af644001c8d62dc005008007ed99943c8010080243d0447248002030b60005ecdb6840018080107309a644802a01f8600014080197900c23880460800d690313bc806e08335d7000410800432ffe80104056d800010068a6000da08004fd08138c80ba03b1380030087392700008887b4080ba29007c5080cc0802969084c78802a44cd0c004408028750d71c480067b54b0005e393abc002ca3d8fc001c0535d4000c080493d00036c80562664e0003c3ff48800180550d800ca081359b00048c8008049eac00420801a2f0473308034080001d0f3408801239bb2c003e294c08002a080101f00f9a4802a0800833005560801c0819f4f001908801e04cf44008001c0ac004e1560b000de0256ac00160800dc9001f98804e08000a3025d64806e,
  0x1c9d4c003e080d17d003638800a0b4654002608048190115d88036073f5400100800293014d2480560800f7f00197080e20801d5304ade4825a08014e716c4188024064df000643c44b8004808008c308e008808cb44240004808023f905ca1080880807033000f60803202ccfc002e15a020001a0888c79000064802801bb3403e60c1c90010003d830006e195ff4001e0807c67006088801c4edec00044081c66900165880660802ce300173c801c01f0a401220d561000040e719800264b3bcc000a6c5058001e080048b54ed3c821e090fdf3000010821607fab400d60800e6b021df8801e080052f00ffe48038290f3c00108af9840024080038b00d6ec805011fc9c00a8087270100002c838a080026b31496081004363e000c80800a7f002530806408005114b0168800c115050006012b4300038082acad000080813c,
  0xafa2f8003c0197d000182c610000a461d36800b8080397d01e97881040803a6d000ac081d4082fa9d0000c884f8080155f04b8c8804659bfec003c01cfa400de17146800301a9178004e08029d70a710c803603dc800006080550700074480320307f00034080201b00b598804e08003cb4066a4801811649c001208000c70521288038080091d8e18288054080d34b000b60804808599950001f080400d1f700050080b5870003d0803408105e9001158800c081a30500015080066d8ad4008464f1f4000808031ff01718c803406596400204d053c0060082ac6b0000ec80dc01cc5c01400a7504002808002dd00750c803c214fa4000e020948001001bf18002c67ee30003a1000025080006b2237c5016a0802e03000ba88166080047f00d7648242080083f0084b88082080374500faec80de06907800b408004e10078f0801215854400b4,
  0x4e10ec002008598f90002d480164e0f180024080f2230002d0801e1a21c4005a8b2ae0000e093f5c0064080022d011c7c801e0823ec3000180804e08001f7016af480322c918000c40800151213cd880aacdbe74014a0801f3900467080220811a55002004804205209800ce2a2054017a16b6c8000c0e3f200006080e6210014b480043af53c00a8080599900033c80200801253035144800408769c000c3a5f0c0036080016f08002bd04d43100120bc874006008016392b182c802c08018c70124cc869a0a080000260806bbf019fdc8016080098f002fe88092087aa1d000124804206fca0006a0800abd40bb7c801815a9740024080311900c68480300a373d300000c800612b59800320565ac000608000a712e2d880480893efb000038804608dc54006003903c002c04273c00a005d414003001bd1400120802ce10069c0800c,
  0x800581028dc0801e0809257009de4801603d2780012080398b024c84803013893c000e0801ad5005068804808234c10001a8803c119a10003a080399506e34c803807ee0c0040080457f003b948204129174012821ab1c00be08c3289000018828e03f7a403260801459005170801008016550593d0800208075250003648042080b6590005488034080002b11238080202672c000340801727003798801a0801997009a248064080357b0749dc8030080328d00162c804a04b8d800280802665018918800208009ef008374804e1181c800460e47440006494d60000209586c000c35e6c400de0b2d0801d4080b179000ce08288137630009a5d6bf4005a08002a523a5b880560802f2905e8448016046e9000060800053080013d048edd00180800185209bd481ca67c3c003d80abcd00006bfe3fc0034080138b0143048024081721b0005c4801808027e3099c0c8030,
  0x80134900684c803e0802abb0c44d8803a08000834172c4806e313c880066080082135df4c804e080040f3fa48080c60808ddf00ecbc805e0805a1f009078800808099f1005de8809603fb9c0016140c10008c0332d800e80800347277ea8808a08005f3025efc879e08023d500cfd88024080013d79b570805a080003b079944803e0830b410000a0801201cc8400cc67d5dc0048b8d6bc00720805803012910803c1c4428006a4a996400140800cb500bf24800a0800013080010f1163590006091296f00003c804e080644300054080200802da9000c80801808006fd17d41080060803bd104b794803408006236c408c8002a35f68004208001c116eeb480f408015d7000a5c804e08003f11f425083d2084062b00038480e60886da10000a084260800dab004b74800a03420000aa450bfc001c0803bf500083480900813ea10005ac8042d2a410000260d7d4001608317c5000060802c08001df013c7880820867b40002,
  0x8004a300a21c80720802d1f012f2880ea0821c4f0000c4800a08046790138c0804808006c505ca30805c08003b3857d688114080166d00b57084a80807e0100d9808050080ebab00046080346967f80002085d9c0010080007f093f6c801208000890431d0815608010930034bc805c1ef43c004c540a44001e0804db3000b88802002dc58001c512580000e16897c000c08061c90009bc815c0806a2b0011b4802806387c00c610ab08000c08000490889e0806c04f308003e08bad400100807ce5004a7c800e0833a75000310800c660938001c3afec000fc09284290000188062080085d0603dc8030142b5c007602e2d8012e08023c9010e8c800a0800943345be881d0084137d00005880d602d06c04280800f1714804c801c084157f00003c806801ea0c006408053fb00303c80b408000c108006fb0196450012831cf0000c0ad3580006120264000e12b530002e,
  0x25c9c00ac095a3c051e02cfa80196080022d00e34c809c02c4b4001a080002b8fca50c01e1650bc00820822b2b0004b080260815c650002d480cc0801d5d003e3c8028080102b0071f480060800d0f00e6d080180c6d800014080014b080016f19026900342bd0d0004e080ac8b000fcc80200800b3f20f77c801c0aa46c000c04454400140883339000044808a09c458004208005f3007304802405a31400f4080f8e700068481ee08570b500021881ae0800c7700591c82cc0725840006080006104b6c8c01c08450950000c0802608004cf00ad0c804066f8040032080aea70003b080400804d2f0008d0802403a6f80096099dd5500000c801aca61d8015408002e70092408018082b23b00015082420a8f74008a11e10800163444fc005a08107fb0015488024080346d0142b0801403371800280739f8006008000d30156d8806e40f3dc00880655a40050,
  0x2d5f40062080e14f000190804039b55001a00802047003a7081c60e367c008c08092ab001894824c08394670000748006069fb800c4080c59f001f2080082ce0100010086730004a08001df028cfc800c447ff4001c054edc00201ccfcc004e0803533059b70807073da900014069248000a0853e570002ac8074088b94001608021850abf0080c6080011906660c80020ce4b000dc08088210040f880965f4f840222082cfd70001c883ae08039af00189c800ec36d7000dc0800dd307e3a8800616eedc004e08035ef013ad080680ab920004602bf7400a2031350006801e10000ac089e389000078800c50b47000420b68a400380804a81001da4801e081516d000560803c0b5e9800900af94800220801c5505214c8024ab03840038093e4400c6a0034000100804eaf01722080b6080095900f014812c,
  0x2b86400960519e801c034dc28027c92e9e0004a0588ac0042080697100aaa8805408b034500002080c0080010d08001610212e1001008023350189c0803e0800f3100b4c4809408000bf080029507bc3d004a486938000a1dd71400e008006cd00437c800a08063e90007208038448f70001008032f303dd10801208071950008c4806e08011d11ee2f0807e080024b17ea0c80ae0b3d2803f62d05cc009c08031b1053f7481ce08000c504959880de0896f59000094801008000291cf74c80360804e05039b1080240584b8000c08123bf0004b080300880e45000030802008001f7080038f018791005e3a3ddc00a408037f7002c5c8024081f7ad000284802e6c4698005408005db0028e08032080a65d00872c80d683a5d0002a08006fba4def4815e1492400058da78d0002a081156f004bb480363f5a30000610046400020801367085b408016080064d01de8c807808003c701115480e00808e1500393480b8,
  0x805a8502428880321a84a4002e01c188005a08b3bc000c0a34ac00420802d43003288800e08004d502ea0c80100800b650097d4807a080009d0d8ce8800445fc0001200800a57013a4080420806b4101515c80500a4a1c00400804dfb014784811014719c016e18dee00018041ed000040800269111fd8800201fc340016080009501cd5880c82baf1800c40800abd031f20801e0ee2cc00c00800b1b00ae2481400cf814022608052c9004218805c317960008e0802c77001a94805608028db039d78801208077e100061c805a07d240006408002230a6908800608000df080013d0159fd006c0800293c9b6dc80b60c4528003608012710bf35480420801997012128802e9f7af4001408005c90f2ecc80520800ab500f3f0806e097fc403d611d138001808000d3080016707ccf900061682ac000e022810009a08001cf08007eb007b3d0012d6bf7800120803a4b0119348038,
  0x39d5c005c05a85c004e082f28b0000e0800c0802b9700075880360be17400c60370d0002e11bb0c002434ac04001e0800a9700e4f0802408000178509f8808c080003d24fe5080ae0800dc912c734802208004077f3ad0830e080035f639fac83fc08009070076ac80ac619044004408007370077ec807c663aec003c0800be10097bc8008074f8c001001d2ec000608016ed06ebb08006037f1400120802dd30029a0802a08000e308005a701854d0018049b84001208003fb047718805c022a800040080ba55002100800e0209b400700823de9000cfc800609157800660877dc50000548012080052908005cb004f39003e080179b001c24803412a3bc000e0580a8006608ea5e100001480041660bc008a0802add002e20804e080042d34821c8098767984013208003050e4950818a4e3e9401dc0801a89004f1c80467f6de8009215510402e8853dd4002e,
  0x801085006a0080f40452580024069cf000740ecf68004e0e5dcc0024080c39d00082c8036b5350800060805cbd0002ec80cc080153d02806c8046081bceb0000d880380809c6500585881180809b2f001578813e01e57c03982e46d4003a1a9e3800c20b71d77000004807cc7d994003808003712ba02c8022172ae800500807d8d00b19880e8029298003e28e06400e20e0688000c0800065185f10801808006d3002e80802c0800d3d01bcb88066080295d0832fc8034a8bea400440800e3b1d6a8c8154080048102e4dc8044c3b69c0052115698017008006b9044df882ac01d960044808067190230d08038080078b0252a08046691d040072b475f000201105d00016142e8400082f95f400120813301002c908028080003506a5008014081e007000418805ed18f8c00a871190c000c0862503000054805a0800251acf2008006,
  0x31dafc00240d33ec003c02d834008c15edd40018894c2c006c0800f6709eb3480b4099adc06d852cc84000404f884005c08002cf0b4e9c802a080d3970008f8801203ca3c005a05a5000016080475d00777c806c08013ed0428c4806640377000f837d0c0007608055f30112bc800c080c2b300137480189cb394003807e28400280299dc002a4640b80032926a2c0006093338001008004d503826880140473c000946b62f8003008021b3039828801808007bb8938c8801e08023330f590480e0082afc0106080025f0ef88082100802bf300192083ae08001392533d4808048715c0090080007108001df07837500340d9734006c0805f6500072c80020eb52000365cbd24006405738400564b8e400064080048b088cf881141c9530002c080143b00167880120867b35000044801c14cdb4000e,
  0x25158c008a08013af0081f0801408005cb01f94880780813b0b0013e8809c080351d004ac0803692875c00ac082efcf00026483c808108a70003ec809409abb4017c080011900f5b4801c08090c5003a44800208013eb02a350800c07c52800422971fc00460803457001cf8800e02ad6c000c08029a703c724801cd75134004e024ae0000c080556302b8a8809808155f30001888046987624000608020270025808014042b0800220813b6b001e5480b4080941300b55c80aa081761d000bd882ac6dd20004d2080571f00087c80da080032b2d8ae8803c0802f090007d080b40808dcb002878803c08b76df000050800c3f3848003a08025f7001c5c80260805297001e68800a080401b00060c800208002dd8c67208028753e1000180800281139e60801808275b10001b0801e79cc44000c081626b000b04801201fa580018027a0800aa030554001c084735d00003c801e08033b9003fc080ae,
  0x6fa40000a03762c001808114df002dfc801a0366c8001c08000e5080013910f5f100020aaec400480421c4001e08006df5c254080522c9f0400b408845e700008480241beff4012e01db90001c080015d080033702032900022dda5400341e7c5c000e080156708f27080a0084293500021080060800be9405414808092f624001202d320000c088bb800100801085000df880020a1c08f000014806c0800d3f0da66c806608001c118a88080280880e730000f082fc0802e0d019fb883be0800097080010711c635002a0800cfb0b5968802408011d14aef2080206a4660000c31691800be080098900363c82d6b6d960000e080101f09efb4801808079690007fc804c26f3dc003608010910fab30804887d5c000140da138001e02ad3c003408029e304c65c802002cb6c0012080e0d50026308034083b3800380800017c01c7880b4081159d000370808401b0c80052,
  0xb44734003208008c30108a080400802bf9047ee08026771b540166036b88016e28b894002c080003d0800281120d6d0034085944000e139190002e08001758037fc806c0efb44003208016bd001ac884300cd8480252bb61f4000606b5f8005c59e5b000486a89e0006c456128008e080499700c714800eccdf900024bbee38002e08001cd08004270288fd0050256084001c080030100e67c8048080048b00e754801208002510284a080540ed048000203f4dc00b445bb84003adc0b4800664b7be400ea080074f030108803c0800a3d0dc5c0802c0805fe3004d98801e080d1590012ec800c0eeedc002406a52c002a105fc8000c08211490004a0801808003553824508006210c2c00940b6fdc068c08003a908006230097950066080018d0f2be8800c08008530332008010025e60002c080016708001bb01d27900600800a7b006e088084,
  0x5a366c00500803ec50022dc8054bc9dc400400e4f540006107d48005c145e100040080069d0196508006083c78d00021c8008080f6dd000164802208009ef00d95080980800eef18806080041dc6b80086080091d06c9348006080dc750010c080660f143c002a5b6fa000c608071c9004a9c80401d030400240801051121ac4802608001b702b000801e08a34c0036081542b000548801208000a30259048028089515b00003c80120820f050000c0804a13ea04004e0801a89000af080180827600018317170000a080496d0010748020087762100017c80161dab70019a162e4400c608015d7000d708142357f8403086956240022080410b007638801409c3d0900001081c00808ddf000c308270080016f3323d0805002aaf000066167b400223c2a60001e1e507c000e0800a6791d8e8800a0c981c001e08b46910000188014080010708002dd012a110046,
  0x80010f06cfc4840c03e1e400560800751079a6080780800d1f176110801e0800e1706b714803c080077909da548010080259f000924801e080bb1f009f6080840806377000828800c026c4001d408000df06fa98810e09d1dc003e5000002799358c010080011b2338e0803e0807a7d00052c802408010c9001864800c08d284007208002a108003ad0183a1006c080065b00a978802a0800b030147748094226b6c00060471c0005604ecbc001c053604001e080085f002ca081c42cc5a8007c080285b0cff60817c345e48002208002ef0177fc803208018c10012808060313cc000460801efd005f1c800e7140c80052080043f012edc803c08015c1002424802408160090017348062080025917a7308052080089b001cd4803c08001fd29232c805a05b8600014080042700d4f8801201b53c0088080025112014480080babaf700000480580805b67002a6c80a844c8bc01fa0cbec005ec080036d00eda88036,
  0x802519000e5c804e46a4980070063e580008285bd800420801d7b00fd6c8084080010708001bb109c6d004e1a6a700036484dcc001008005d1008a248002d2b2c000040800137015ac880240801843006270802608001670311fc801e082b0f1000b48813c248a9003a80800b930aa0a0800208007ed07b5ec8078080235913620480de080014b637eb0813208000ef080010f029be5015408008056eed94801e505ed800c201bc2c00363c0ff8000c084e28f00032080904c8c80005e8ac984002408010a30035f480301fd6ac00a231b1f800367e83ac001a0aeb6800460879e4001e0800eb932cf70805401ddd800d4080f7b10029e080a008002959a1460821e0800829021974809608007cf010ef8802a17e3cc003a080055d09d7d08006102054001e08074b900ac38800e0826ffb0000a4801e020c9000280802db500324080ba08003a93053ac80f22b70c800a2,
  0x9b3e24002e080569b0002e8800e081b4150009dc808202614802120800955333e6c80241125f4000608002d7014a8080060800fb30852dc80406a8594028408019930025c4822c080026900b184801408044170003c480040608340024083207500045c8350295e7c00de285940004608141a300090c801e08134810000d88030275d1800240818b4d000270808c021d280010080071301f758800605ce2c000c08002514ba65cc080040024000a7cd3a0006e08029ab029dec805408000e308000ef015365005e0800641004fe08042022d34000e08000671ca900803c23acb800223a748400380813c39000e2c8216081fdb900087885140803d0d009180800c080015102d138801831bf180048444558008a2abed401748d8e5c003625c440002c763d480022080037102bbfc802a0bec500068090680000408083510009a8800618489c0074,
  0x52e450005c03e078000630d67c0036080f4db001240805a12bd040628d4f87401821e6178001c0800035080016716b601003c09e9c050000188008080067900426880ae08124b50022f48012394c28004c0800b6f245ca0801405fb280064080040900675080c00801951027330804407fdf8001e0809bb10005e4805202bae8006e080116313db848028080452b0006cc80bc080079f0139dc801608014a116a32880268a018400ae081402100017081363462240030439c5c005c28f22c000c080007103a3e4800408000e508001151340dd004a0802e5700807880280801b5508fe98801a086753d0000448160080f599001b6c83420800a8b14b89080ec0800943065ba882080800e270107e880480801777001ae8803803a8e8002208236f3000ef4808a080d4f5000870802a08169e1000eac8026032ff0003c139e580018b26f2800180813ef10000b8800a080011b026e8c8024b262240044,
  0x80c81d0001f0801c08001af73f488803c647d00003033cea000200804fa50017208012080043f10c7ec800610925001f2080062b3c0b3c81ec08002870c09748058080060714a0e481d60e6af8001e3f13b4000c0cb6e4004c0800dc7008c64803c08039a103e454804804500c000208679270000e080040800aab00dc98801e1fa3dc004244d8b8001e08006fb002b14801a050668011802113800440209f00132083f1402382b605c018e0800907bb4a4081b072f0a0010c08006f118f0d8817c0804aef005e10801c494598001e080a9fd002fac800e21c440001008039af040fe0806e040c84000c0ffe740130080d1e300075c80ae080052f022c5080541ad1680012080a373000ce480f807e26c00100800af1005c4c81f44276b40046080349104b4e08030030240004e29bd64001e0802f5700f258802c01cd500010,
  0x199b3c001e166d400050034c6000180800977126b30802e07182c000c82ec84002a0226f80032080ca01000694800a08026b305b53080120805e07018744807eda73f000389177e002e00800355140be0801e0800955cebe54800e0802d49003178803c3daad000ae080112d007cdc803c08e268100002c8024083ce77000044804608e9e6100004880960802e93001bcc803c080463d00071480260800a130045e8836c080124703aae080041130880030080b173001c988030085cca700004880720825fbb0003e48008080002513408480540a73d4002208b5343000018803608008236be85480a8a1fff4006c0800ffb001a1c81be491368010008000e919507880840baf60003ca05f1800f608002230394bc800e0234e0009c712688002a03cd0c005a08009eb7e66208022080080500324c803024a35c0038080064900272c81a8080151f0dfe2481c401a38c0102,
  0x1a6a68072a4f6e84001a0817ae50006a0802e31cca4001a080022d01405080820fcc9c000e7772f000280800fa1128760804a6c98bc0006080d343002b408012080c59f000364804208033c1028268800408016db027210801a080f319000644801608001bb0087f0805c451f58005208012b51f2204801a080015b0c8960800a10505400180820e1500117c80ce0800a990026c0802a08020a100091c805808000f101e21c800208001df018b18804e08004ff0069dc801608077d5000990800c01af580038589468000a08000898816ac800e05f01800060801a2d00c634809a5a4578004405c630008808014bd1117e083e04c9820042c0800647616748800408003f1116dc0803e08034bb015c64801e088868b0000388006080013911a79c805208001a584ecb88056080285d0c1ae48022621dc8005a0814d790015e4801a08004cd051f80806a080071f005cac80320837f7500044880947804e00012,
  0x8017ff00112c803c080a55300065c800a0588d8000c08032c90667b080149094a8007608001eb014994802a06d6c800660802c1700078c809e1589c00028081b0770004b0805008143210016308028080001108000df13ce010030080199907ad60801e08008db003294805008003d7011cb4817e0e17f8000810a0f80004080a17d0001b0801e0dbc6c006208012970084d080520bdb94001e0497d00128080094306028080040804eb3000af8802608003b3621fec80dc080201b00099c801e15736801b2025bbc014e1549f801d00802cad048cf8822e0801eef051fa48096369d90002a07ea8400603e701c0004082190b00024c800c01ad3c003c180003511c214806c1f76f40062119108002208052810045548014080099b010b5c801804ced40004622a04007e3238f800c00801a11012f488110080023b0196e8803a150054008408196b700057c8092,
  0x928350004a15a814005a8d21f8004274bc040514067a4c001e080a0570016208024081d98d0000a8809221d0040058019704001e08004a3080065b003fd9000623433c0008b3b8c400480dcc7c002e1c110003d207aa0c0038080dded0012dc8058080483d0039fc803805359400183186bc002a0800a6f06b5b88046080298f0012e4801202a168002408009eb0131d0800208001eb225efc800410704c01080856fd7000324802a0816e71001fe080184b61b0001a066634001e0805701027ec08030100003d08000890566e100e80800233089670800e08157190001dc805a08013870287c0810e080022d01426482101c498405a00859101000034800a0805cc300abf08030080a625004650806605dec400620319c0001608058f9002a24802a5f0c4000604fe480000e08082450045d4804008002c504a7fc8042b41e6000443eed180042,
  0x8339610004d88084080f5cf000ef08046029b5c001403cc7c00a008007b50800871001ca500b6b07cb0005e08001a56dfdc480ec01dad4009479301401320801e8f000db0805037e230002e082042900009c80123b9490001a60067c00900800a630017b4800a4b21a8000613665c0050022aa4018c08010f32e8c44850a1e6fb0005408009ad001cd8802a02033c00b20849f0000c080010110c728801408001a3058ed0800a11c04c0032082f76d000208805a05495c003a08001d30145b080183fa2c0006008002cf00b70080f681fef400a8080aeb9000354800608057af011e08801a0ce654001208079f30014208012080179f08f53480760800065080007f9138310006022fa400360220080018080d4e7000d08800264174c00125b1c80003a081f9fd00119480ae0800c7301407080420dcdac000c01a214002a080391d01f8c08018,
  0x8003ad0533dc82760800a6701d490815004e570002640f8a40070080119b00fdd480201c2664005a02d1f000824262ac0002043958003a816dbc00209354ac0006080144501d6788016099b2cb00000c8062bcd0b802c4080b9e700227081181b37200036088cbcd000024806208006551b79708018080166d02a740801810f21000340800c77727e7880d4080947b00070081600800e9508a6c0818c02767801da01adcc0038080303700247c801611da080030115008000c08016f9024ba0800c08097b7007428808a3b77bc0020965284001203d51000120f553c00181b832400940800b8d001c8c826408005c903fd5c82b8085918900003c809e080481d0179e0801e0afa8400061b65a8001808000bf080059f02b29900180809ef50018c8803c08013812332c0802e0660cc00020800419107660801c08257090001c88114072c000074,
  0x8017c9009924800608093dd00061880120d93a4000e080062f00e61880060800ce5004c24802e08003df018030803802c600008e080041b01218c80140802627058d3c80120804b59000578800c0802a2500308080e20803d7b00f084800c0807edf0100a48062080229d0007608006082384f00084480cc4fe34c0010080107b07866c803008021b5002b14820a080281b001e4881504885c804e20800a39007c24802a081e8cb001730801e0800b3f0043ac802a080074f089fe0801c0b8ff8004208193e10011f4805a08e3b99000030803e083779300042481301aefa4006810a2dc008404e994000a080279b04c7e8800e08000d3031054801e01c97000101f9f50000205614c00240801b5907eefc802e1e9978009c08012b5433410812008011d7002b5080aa0801d95000cd4809a08003e501186880b004524800100825a470003788024080e6630003c0800833a85000ae081d11100124c80de0800af3986c3881ae,
  0x809c49001b40809a01b89400120800071020f58805c0891b8f0000708076080fd9f003b4c80e092195c00a61ac2c8003205eccc005211bef00182080024b00a39c818a020a4800060807f4300036c801a08664030000b8802206d8fc006e3d72880054080074b0b25d080280806863000cc080020482e40030080595d00fe54807002442c018e08055e70002e0828c18cee801ac0800151019750802808001af037c20806e02744c0082966240001a084de40004a845840026081cb8b0000c8802208093e50003cc8060080b33f0008ac800e05abc8005e03f42c00b0ba60ac02040802cb30005b480cc0804bcb002944802e080091d546780801208052c007e08001194cc9e0804a82db34007008013690f693c806208333890000b88034080838f0111c0806208003770dca9c82bc3c8cc402720804d9b001820803a080024100f6fc8048091e0c003c,
  0x80006d08000831571d100120800841016344803008002cf00b784802a0804ab100091880c61d7fcc00660800277168240801407b9e8004609a6ec00c608020fb005a00801e05ccc4005a085e2cb0000f0801808036d1002e208008044590006c057148000402bd10001808002ef31dc40805c01e6b8004808016eb0e92d880a2080159125c36480c6080151f000db880a60804541000bc4800e08064a3002cc0830407d7d8016404cbd000160800ef900498c807408003f108caa4802803b694002a02a73800020802a2f01b7e480825ff9d000b6083ef6500010c812a08001bbb8269080929af16c00d63cbca001160801c99001fcc8018353884008a080007f1349f080100800ddb001110801e084152500006c801a080bcb700976080a00800aed00d620803618e5ec002a08000a3619860806e111ee40072238820006008006cd400a60811208045af01587c82cc03a3f40012,
  0x81345d0006cc813e0a57b000180800dc90040e080385cecf0002e084a94b00018c800e0800e8f005fa8800a4c8c0c0104080526100236c800609c8985000010803a0388440030080059f085e6c805a056658002c08009eb03d07080ae29fce4038e08080c9001b78827807feb8008201a9640026081ed3f000b78813c080016708003d1014e810032080446f00047c80ba0800269018358801807233800460d9fa4004a2c33680024025cf0008a01b574006608004550d3730800a0815bfb00026480ba08003f5aa8278800c01a1f00008080102b040d80804005a90000427cef840002080811d000238804c08006a1007aa0801a080065b014f44803a0d30c800980800b7b0aea58805e0812ac007e1cc110001a08000c708001cf0318bd007208006f7257eb881da215fb400ba0800599012d70807c02782803560802fcf01806480640800fa71135bc8014077dec0106,
  0x7f701c001202cef8000c02d33000420801871003a5c8020088452900001c8082081937b0005588008081f4d50008488030080d1870004e88054cdaed000dc12148801a666886c019e08028bd000710818a08016c301fadc80240801a0301c0ec807e8b35d800600405d8030e0800fbb000eb480e80801b590017c48006a505a00054642678001a0801583076c6480220800427006f0080740801c8d056c4880124fd81c000c080275300067c801278e468003c08007d31af14080220800c3139a644800801ec94008ac7392800784807a8000c084441300037080340802ae3034818800c080033501d310805641c47c00341f736400660824d750001b08008080006d08000a75fd0e1013e0800e090386bc804e12fe3802460c414405dc041dd4002808009f5009984800c49c464002a0803ae105b2788014ac6820001033ea00004e082aedd0000cc800c,
  0x80046948cbb480720803fe9002ec08042080060d2562dc800402abdc00860801a7d000908800c23f870001208079d900334c80060811d310007608006080c28f005d3480306a59ec006003cd6c003a0a41c0000820aa30001e080055d003dcc81263da46804669aaf4c00f2aba468004608034910730bc81aa095f5800180813115000138804e08002093f35f4807823de940014104d5c001202a7f0001e0802c41003cf480600eaeec0018654e5c000408001256dbccc8032b0df080094080011b01167080143a05e8004008066b50012a8817c0806da500d19080a80805da90079a080840d2838001c0803daf000c6080240806467003918807e4a68a4000e0802d71001340807c080280d0c15d881dc0800bc3001eb08318184ca0012c4cf568017a03d4a4002e06db18000e0801edd0036448034b62d940030080125f00aa7c8024,
  0x4d3c8800420837ceb0000b483360e9dd800de080793f0002f480440a6b04006602fdb8003cc9dc70002404887800e408035710358c0807008229c90001e08102080055d01d814820c08002591a5d3c80882df57c002a08001e70319208054080095f002478800e0800f0751f73c8046d879500104d2a8c8001608002235de184801227b388003808025f7002c4880c6080011509ad2c800c69e89c000a080006b07c71080aa084c07b00003481b6080125f000e5080e8021780002608086d100046480466bddf800029f394c00100284c4005408013ff0ef4e480a41255540022080010141e77082c40807a1501231882a60804c5700d9a481440c4bfc0042097ad0005a05c9dc0014092c8c9000034802e08021130092888026080b7050085f4800c080018510b67c805a2c89a0001291f69c001c080038b0096b48030083747b000144800208001a30087a0801e,
  0x23760c000201c9100010044a90007a0d528c01360267f000deb07a1400480800b7b0087cc8012080002506b880803808007730c4390811402c318001e083cd8100016c80120800a4900a048803a0784ec00ea29e2c0001a022d44001e3854500018080021d034ea0806002bde0000a08004a30223bc808402586c0044080561700097482b208005db0042b8826a0802a13004684803c5d8abc004004f9740006575400004a98e6f400a8aadfd4006608058150004d08288080032940f2408040089040001e08042cb000f6c801e0801a1700f4f880085107780064083df0001a0240d4005408046c90003f48084081d2cf0001e4803a081e16700157880060800dc90a5f24807e08003130177308024a88bf8001808002ab014778803c0800e75011d608060960d200048080006508000ad13c171000208023dd00511c806a0800029197e688018,
  0x830253000064803402f13c0032050f38000a08020b1022eb4803c38652c0096080169f2d54308014071c680058266bc8001805a8b8000878b2d80010033c18002003da180034080141b061fb080080c21a0001808101ff0058f0801261081c002e080026508004a301089100848181480048080003d2ad038800c08005030bd3c0808607f024002e08026590b0e68810e08124ab000abc802c081514f001534814a10369000060f23540042080015b35f5c0811801fef002b207301402280809cf1009e1c81ac2ce2dc00820800509307c8080180461100008080e9830032c0803c082b9f9000098807e0800833258c04800a08170650000a8807408162070020f080d8080032b701020805801c230001e080293f0899ac800c897c540026080049d0415d0806608003a9008a5c80300809887001bf481a808095b100057c8332ad5b10001208091d9000b1480ac,
  0x800043080006b25c38d000e0800617017d80805202fbd400660200700062080022300f53c803c0628f400408979b4001804940400b60352780102c5fbb40082091b8df000030808608001bb1280b483fc13682c03ea042a780022a5a23c003243c1b000160e48f40036071c88002405a2d0002a019a04000c0801b6505682c805a084bd13000090801408001c108002f90117e900100804c93000f7880fc081436f0001b080d80800107024b40807a6a895c001217b5c800220b0cdc003c08051c100045c803e08002bd0ce390801e07c304005a080002f061600806a080026506221480723a4dd8008001c3580094080092f024ae0817c0800bb9003c288034080017506864080d21886dc0020d25fec00280810223004374802c08001a505da5480520800223397650810408004270377a8859a08010fd4ec19c8030080060d00e3b48016080683b0132a8801a,
  0x80042702b8b0801808004ff21fd0080b8370dd0002604739c0030080b3e3001574802a080005384611080360800ce30a50f4806421d52400ae080002908001af099001034a09c11c000c24072400580800cb52c2cd4801209d680001a0b88f4000a1878a8008c0800e8f0068e0807808006490a4bd08184080b45b000648800c080003b08000673d0bf101b603a20c01e608020ef009648801e020874004a06e1c8001608000350cfaec801e1d2ce000260c197c007e08003fb1cee4880b408003d704f0f08054acc47800580800a7b0b29f880020803d7b021b2c801602110800320800f0b1436e480360803f8b001468800a08076850010ec802a08070a5001d10808c080006507b4a880120b03fc00ac080428900065481400801c27000f14826437fbbc022c1b882c0032038708015a0c9a740102080003b08000d343ed21003e3a5b54001008004bd5e64c4802601df68002e,
  0x125f8800080eb71800580800c5f53770880d408003fd0c448081ea080030137fe3c802494cb0c0002080069d12d360807008001df194280800c080067f142d588054323940002c0805e0d0008088016072684003208036e9004898803608027ef007ce480540800035c9f6ec80de08013071602588118080010f08002690190f901b80bd7e800280d2b580078040668024c07011000060238ec005408005cb07db4480060d4550003e0fa744001c0800fd31ad384801a0803209036c8880066faf04000403b9f400b060872c002a0809283000c20803008008590a0b408030c95d200028288c9000ba080085f01571481b828232c01726622c800180801a87000ee880f005266800020804b0b022a9c800a080004f0800071207f61008008000bf2ad660809601f00c008ed540f8017063ca28019008003e500445881e60ac8540062080076d041f18800c,
  0x8000894ae32880944e2010001e0fdb3c003c0b379c009608031c7020bb0802a06891c008a080e25700028880920801ad7005d7c8246030b380004080023b045b1080326a16a4004c0213cc00120894f000900800bc311df3080081720a000223d062c001e0804b590008a0803c0a2c18007212cf5400680802dc70017b4801008128a500045c801e0b5938000c0800761002940803e021f64026e42d608003008332590000d8801e0a0d6400328d8ed8002808009ef1a0aa8802a3509340012061f2000600da220000c0804297000708808408006a30204c080380804e0b00a150805e0de45c01280800599004654813827a6b400b208000c5027750801808bbc000120263f4000c080b8eb00048c807808028d500069c80440808c9f000e248028031e0c011c0677a401a20234c00104082065d00009880e8,
  0x1e5ac003214990000220800577055aac801806caec00f208a9235000098801841b70800780ada5800045332800008080059901be908070080394100cdb0800235a0dc0030050e5400ee080ab0b000a50800e0341ec0006030188004e0fa7a40006207280001e08001b708002ef0164e50006231ce8005a080642b000eec8066080005912a3a8801008005b308007db0037f9008c0b75800180080183700178083f00800c4103e2608016080042700ab3c80320800481aa88108084089148f000068800a080002f63c5948014048d4c003c0afc7c0022080010f0349b08060080026508003fd01c7710006080007f03e5bc808405dcfc009e080321708840080480823da900083080f008008c31216908246091f19100001c800671e5f8000408001334cccb08012080037702096480020812943002fd8805e0800d8b32970c800c080346903db6c8030bf855400384c5e5c03600207940006,
  0x80023b080029500dd4100140800269044e58800a0608c4003208007730064a0800449a508001e74a63c006805cf7400e80f57e401ee080061f02e8e08286081ea9d00030c804a0800dc70041c0802e0800f2909e7b4806c0805ae50202a4800e0c115000520aeb4c00b41bb6940030d2069c036e0a4678000408024cb0008a0802608056d500223c803a080fb2d000960808008006f1003d6080a267190c00160801e4f0bb590800c8ee58800080802c170007788024080002b12fe00805247a9b4003607b51000c208013d900254c80040800f2500186c8006080521f0391388038080468104a878801211ded404ea142e900012081643f0001d480365caf6000020a143400400804db102def48002d58d38003608007eb04a4048054286c9c0010537e7c007408008bf005bcc801e02788000762c9d24018c080089b01f314818c080021d0d4bd48180,
  0x2e1c88001801c998002464d25000360455f4001292fe2000320c72b2f000004801e080952d0004c0801e08026cb0005cc807e0350f800e2080595d00662481b2080dd170043a080c404e88803ec0806f2f014e008070080002b08001df07a761003008011ab042fc080381d27b0016c08005112249288018083f6bb0001f881be080065b003ab48004080ab9d000a44802003f2a400120880add000020802a08b77a900002c801e0734300022056a9c001408027370b2edc80160800089033c488044080246b001c1080882d7560008c67458801ea073734011c02405c008e0956a000c22f07a400b4080041b0d62d48022080062b0075f080682b7a20000c185198007e08003ad005e24809a0219d80006081d3770000b4807852f7c40086774850015008011d1001db0803009b909b000010804608002a108002f90069cd000e083b18003408009550036008060,
  0x80e3c500012c857c02b3d4004a08081af000238803412b100001208000890399fc8098087becf000064800c09cfec00120c2bf00030d85830002402b568001c79c0b001e20808db5010cc4812608817b7000080802a0b110c003a238ed800606be30800241b30f0004ab404840012080010f017f08803a374fc400020809883003680808808003f5061b30804a7b676c00e208007e102aca880060c174c00240804603025a94811008021d70014cc816e0800665015c0883126ada640012087eddb00008080581da150002a0800bf5460ac480065dda700020080025900767080283be7a0005a081d7470003fc801e08044ad018510805c3507f8015c6dee8002e80e8f700112052b5400060800517117a808050030aa000be5ed57400120800f6722cd40801a0800133015014800408003fb018bac801e08026270104b88030,
  0x80018504caf480320807cf7009088804e08002ef4117dc807e080016f339e80806a080230b00210c80d20803541012228805c0802239011090800a35dbc4008016b6740022076a580014080021d011750803c08055b70006c880120801b6b000acc806c09e7dc019804ab9c00360800199080059f0182c1003ab6ca9c005c06d28c00c00801a170031e480ea0800655224ec08054080448301b09880700801f990013c8801e08000c7027744805a080025f098598802410c980009602d03c00fe0808d370031e8837e0f953c00640805999006a14809034c194004e0800683a275d88048087a3ef0000d880a208007f70d42d482180800e1d0185ec8028080096b23df8480080800fe900697480885ddc2c00ba2f0fd00030024870003608e1239000024801e01c3380066084ad290002c480080801bef084bcc803c080bcff00013480300801a6901e49c802a08001c101e26080160800089080044f05e5b5005616ce98000a,
  0x2aa64000a083ba590002b880b008000d311e198803a080017f068f1c804e08000a308001670aba69003c08016cf0014a08014143f98004e0c9164003609a4a9300001080e27bd70400140809c2300019c802e080158f01cab88036080001f0f4f148108043fd40032041f38004c344730002c40425801b40811aaf00261083e0080023b0a89d08016080029302d93c8042080bf7b00030080549e7d68009e080043f0036ec803416aa840008080083f03b3e4813808003710496cc8006d7e2c80034080080f013ec0802001ac80003008000a3080048b036ce1003c197a58000c397450001008003294afeb0801a09776c000a0809d610004c880f608226c017a081c4bd00037882e808008cb1ae428801a08005cb0067dc802208000ef0231008074080280d014318803c080edc50001608006080028701f444804235fb10003c0802ae300c238801e0803533000f8c81a8d41a2c001e080064d003bd081aa,
  0xceed8001e080176301d5f4801e037040010e0c3b8c000a08002d701f6b0802a0800a8b0022748296095fb41000010828c080009501ebe880124d80a40038080068501159c80541df954000a05929800068d51fc003e0800b7b0434e0803008300050007c08390080142f02de6080cc22a108000609077ad000014805e0800047080062f03774100120f7b9c000602f97000ce02fc3c001c11bd64001a1561a8005a03af64001008000f10ceb14807802e0ec007407ebe4005e080076d5566e08146332944000a052f8000542017f80018420258006e0801a5107d36c80ea08000a30280a882800365280422089ee7900008c8012080132d26bfd080160812ce500012c8030086bba30000e4803818d83400760803eb9040b488014080094905be80806408003a91b80b880300a3188001e02f6ac001e080074f1d7ae0803c081d3890001688026,
  0x41fa800480aca3d1000008802e080026503f2dc80320804ac30100b88018080277700b7f8801c01dc70001207cac4003008001f76ed75c80200864ac00540800ed5012184804c08022db0cf86480501a8204005408125f500011c807c0800dbd003f54800e02fc50011808011d100b2808002033754003610a690002e080184904646480a4080cb710020ec805a9d04380036189c44000a08000e30a8738806e037bd401a2080008908001190c6409012210001f7025d148552029c3000dc75ce58002608034010045c4801608004cf082e0080b0142a20004608084f1000954800c080048b4b5a3c80e40803c1100171c800c26675400300d26b400180804c0d02c0dc805a065c880006318d440002086f6af000028801c416df00032080052f0451ac80d6051d8000300805a1f010fe0802606c7f400180800b2daad47c802401c0b400068792f000cc,
  0x800c73039c3080140a396ef000008800631b374002408001010800397025635004e080034700d478807008015c5008598808a08040db00dd94805c0800e590052e48018080004923b22c80a6080083f004a1080080804c93000e80804c08c882100004884043a13e000946fc9a800b60800d0f103d248052084281b0000488122457c3c000a02c7300024080009704f99880180802983001f38805a08476d10002ac80c84236c4004e09eb280066099a6c001075d1f400480802b97051ad48026081034f000af0805e04557c001208010930c0870802a29e2240012080035f00a8188080309c8800ea0591c4001008040b700c60c805408009e300e15480240800ec300a1f4804807d28c0042040c20004808005bf0078f08062081b6230002fc837008008ad1646048042080113900175880500a28dfd00000882f80f3d98013209dc74006e08277ed0002f8803c0802807003f20800a08084f7004e848002,
  0x33ff40001c080065508b098801819ecd8001a080013904885c8004082925d0000cc801e8b44600042b7a1040024080059f0035f480a80800841006eac80ce1193680268080092f09550880240802291002df0802007b95000420800047ca6424800408010851c60148008080b915000244807c81a134007815d31400600d6704000c21fd8c002a49d6a0000e3010cc000c030c140036020c80001c080c7cf002b68800608000e5799a04802a080205f01f24880780e797800020573c400585c54f4008a13095001088948a003cc080808d000378802c08007550042d0802408003a101e338804208013bb018344802a501bb0005808028ed000d20802001cbe0000c0810b8300029880402eecd8008408000290eda8083fc2b2168002a080001d080023b17fb8d00d40809f77000c64800a08003ad02fb68802c0802b8d009220801006c3000018,
  0x914eb00030026670001a0805d67000efc80720b2358d000008801203e8b40004159d1400240800713b6d2948044695e3c00520358680048099558006c12c6900002080016108002590841e5002e0796b00002080b501009484803c08196e1000244802a019cc00034080a8050051a880180800fe90cbc5880200803a87007cd88016081091b00510c806608000d35e7cd0800602dc6c001e0ee27800e6834334001c080d96d001b0c814a078210047004e73000d65efc7400067fa2980006080161304851c80f208059e30005f8803420886001be8b5c7c008e34bca8000206ae2c0072080065b05b5a08036171d5400ee998dd800081b4bb80048080336b0546c88030459bf800160dd96400900802513000c0c80260800ceb00c5c081480808a0b006810805c251a58000a0801b83000fcc807a080009d216a308498,
  0x6d8774003c9c741c002621dad800281d191800680801c09046328806c06ed70016c080180700f9a880600800e17003e58802c0800d0f0071008012080071f018c64801c7c347c001203e8800054080095fb29248804208015f72c7a8c805a08000ad01b360806e04840c0054095c3c00101c80b4001e221040002a08000297663448018080024105844c803c023d3c004a0801d35008ad0801006a5f000380554600598081bfef000510816e080397900e34c8006486558001408030710025608088081bda90000f0800e0807b710130f48030081b03100011c8012847330003c0800e210e805880280800443003d688008080026941757880060826dbf0000ac800a088de8009c08007572b728080f81e33700048b36000003a08003130bb86c80c008003b928cfbc80f20802c8702d9088358a13c88057208000f1080017f02a8cd001e0800b6f16bd28802a04138c000a,
  0xb421300032080175d015214800608042dd0006a08030081268b00098081420819289000abc80d8148f5c0168080008b0ee32c8014080004908001331548d5005e08000e3080013704d539002c08006ad003c4080240800fb30066688028080457f003f78802601d8340028080006b08001d32e8e6500144b31f400640801d5d002f34801a084a023000248828c080010f096c30864a080031d08008290053fd00160adb50000649371c004208000a308000ef0d6981005a03f33c000822d65400520e0fb8006e080767300263c80ae023fe0000a04fb840014b5e364006008002c5007a8c800408003e50384fc809003ffe4002a0800509003ca8800e03944c002e11c91000060801f990651e4802008018eb001024806c0439f400181e6fd4001e0ed160000a080116f145ee4801e045030002c080f863000178810608000e30800209018ead013408008db0212cc85d60810ff7000148802e089620f000054803c696984000c,
  0x80357d012150834a0813b8b00094c8106080527300057080209dfbd0005806e3400008053750002808038470010e08090080233300ad4081085f9bb000143a4578000c0c1cf000120800de52651fc805a02d99800360a4a94000a411bb800ce08004cf00398c80b802559c002a0801e2b01915880f60d35cc04fe08000b303d650818c041148005005de78001c080027708003c70151e1005c15fcf8001eb88fc4004e09b4c2d0000108030080028d016a3080541c2628004c054ab0007a080036d854e34807e080eb5b0001c080340603d8006208013430a61a48010108954001a2bbc40009a082925500068480080222bc002408004936b3cec806408005ad553d4c80560804c0d0007c0801c06c8880056318d24009a08006d3002688818e21d7d40520081930f001104801a08028310012f8800a080222b06087c8050ae24d4000a,
  0x32d77802c8080011900d5a88182170a94004804702c0004080040f014f7c8026cd7e0000124f3864000a08001b700acf8808c45d5d000a21d80ac013208008e111b97880400804a0301744880b6026d64008808009fd007ddc8048080c95f000774800880f5ac003008009ef098704801006a71c001808003b900dfec80248c8044005a082cd190000c0814a094c6b300000c81220a3f28002408000f1080025911b8e100fc08001c9079d4880100801433000eb8800204adbc001e0e1de8004e973b94006465b62c000e3b3bd8010c080139d02eef08014062f9804aa02b2ec001244fa10000a080ba55001a9480740802f4b00244c80289a18140020080059304b3d4807c03ac7400440abeec000c080033b080059f00d0cd00220319080054080277701fb0080082750b000280800827140fa0803c080009708004bd06e3e9004e08014a1025d4c801e,
  0x49520001c10ab38003c08000a708003f1025a71001aaf44ec0076139b30003808008690022a080dc9dfab8038008001f37d5138804c0849a210000f080ae08000e301e8f4800e065dc800163dbabc002a080090500cbb88032089220d00001c80d00965dc009001fddc0122068ad0018c0801421018178808a028f7c003c30f47c0016075c6000900804fff00e34080120807d4d01608c807a0a0178000407002000180800b573c207080986abac000042c03b800960ca8e4014c08000ad08000e50164a5043267d830004c095448008411bd1000800801d3f012610800c080014b05957880de089aaef000074801c6b541c0012080097700e4c080080800a93014f9080040301680042080052911c0dc80c20377e0012a0808f9900369c80a241b2d8003c08027c5008f10803089ba700158080090706008080d6046d7c012e,
  0x2000fc00d20687a00006019d74002207ec30002408cf95f000018800208002f9005294800c08047ed002444806a08156c70015d8812216018c0096080332f001d68824a10851c002608002cf04794881b6246ae4022808529570001c4801c17901c001e1fc098001e08b009300003c8036d3c05000600800137044f7080620807a1b01603c80100801ac902dc3c80bc6e25d4007e0805a4d00035880160802ce304d18480803f4f3c00180810f070003dc801008018d909bdb480420800be903f0a8803c080dc9f00012080300800acf0139808002080586f0029fc8040111d44013a29e288010083c7a8003634212c0048468e04031461c5f40430d2ba0c003821111400a0080052f079a7c80086e383c004c080010d05f904806008244c000e0800cb3005090803abc3034005c03883400120800089035a808006080024b022384802a,
  0x8001f7008fdc804426488c001e080003b08000c1057581000c3e4f08005a29fe540028080065300480c80600d55c4000e126cc8000a06b6dc0038080b04700059c80042d6654011a08004d509ee38801a097f5400901e476c000602fdc8001208069df00cc1c802408006bb003644802e808860002a080002928effc8038080374f0116cc803605279003fc04d158017a41bf040034bd56ac000c04bf6c00b008148af00017c80725726c00088080018508001f700a9b100fe02e8d40064060f0c000e743d70001e15d7840034083d53d00003c8030038e5c00960364e0003e08002ef018c048012080ba2900040080401b528000446b7218016002e008006c029d60012c0a5bb802c60437ec0012080052905a688806a0f1d940056080159706a0188142080045d0625a480a2083eb00026,
  0xc292e8004801a4c8020a370d5400a2083220f0003808042080276d00229c808e08006470076e08014d0a668008a0803e77001d9c809a596310003658aea40018080057700816c80329639b00028c394e0002a0898a2f000084802408091f9001374800e2851780096081895f0000f4806a01b468012203b254010208002e70050e085981de2f0015c08121430000d8800e14c2b4004208207410003b8800c080028179d38080780834525000730800c083d249000298804208040eb0248d480420801c4501a030800a0f0a44000eda1940002e171d740006080d40f000438803608011274002e480a849bcb40012080021d3586f8801e05f51400500d1c5400c008040b7000c8c801e0802669000620804c0800a8100dde880240800de703918080aa0804b43002e24805e0902b9f0000308870080336b000ed0804803ed00002612dccc00960877cf50000b88022,
  0x803b5f005498800a0803bf500e82c807408010fd067ad48064080039729322c803c3178740026201b90004c080079f0025c8804e080031d08005e7009415005a0209280042134fdc003c0801e6d0053f4800c0800e59663e4c813408026d500770c8034762dd4000c01af1c000208016070052b8801c1532700066080019902f37c835608003050800397007569001e0311240018080a1c30018d480480800b650536848222080038b338768801e081551b00175c8034080001f112554804867b1ec00c20800611091f6080dc0805cd70012d8817418f24000cc0804db1005388801e0832e6d0004448012080003d26179880020808e510009ac8004c5247c001e08001334d6b80805608003a901d9b4812a04c38000a803291001bc080721900fdf8805608000434aa0c4806c1c444c001e081490f0002d8808208002830873e481ce0800dd3012f48805c081b9a70018e0800c08017e10322888006080011b01a57c807877009c0012,
  0x8007c9005fb8805c039880000608c826300001480180cef74003626dcf800823b28b400503f9f5c020408006a345280c8388080280d000a74800cc2e9bc0018037254004aa28e40004808000b37e5f90805e01cadc00320a3bbdd00001080060605cc001c0826f8f0002048066082959d000780802008001191d974082b20808a0b00032c803c080549d00a27c803a0800b65001ef080440836115000298808408004a91d97a0805a081721b001414800a0818ee9000618807208775c10000fc801808024f70020ac801e08015d7002ef88066080102501a34c80480802add0046ec80429301f8000e3eedbc01ce019f300402047dc400340800e8700135c809607b3480012081d9cb00189c800c080082300df44801a1d5d98003c0800293080031d0119510004080051b002f28800c06e1f0001e0a032c00a80849f09000174800608116db0038e880f2109f3c010808040f70019248186,
  0x801d950bfdc8802acd2b0c003a251b200032080023301b8e4802a080063d0067e8803cc37c100018080058f082d00808a083bc2d00005c81982bd9b40490cd1274003c0804df900390c80240800047088d0480cc077fac001a08054b3010250809c1839b8003009dad4f00000880486b7308000a0888baf00003c8066a7680800320af2f4006408032e9002b148062080009508001df0411b9023e0800b5100c12c80180803e33023e2c801e08031ed044d308042080e35f0034ec8030080038b0a6a6480562af6e0000a71a9cc00c20384f8006a080cb65000144806008037f300d0148360080230b008634804a020060002a0802275001b2c8060080862f0004c48064080098500a014801e080011b1bb1d88078a74e28002649d6540072080035b004318804c02efb0001807a8e0001a928a4400b44e503c002a02b25001729b0f6401b608064ab000ae08054,
  0x761e64041803f17400080a9e7c0006a4ad88002216be64004291b120001809501d900003080180801807001ec0808a08000f10e3f94800e080169708b31080220800aed0139bc800c080018504f77c8044045cbc007e2459b0011208177e9000624810a07ddc80012091f9c009c080254f02fd1c80240801b050039d4804202f170001c08003fb5b2618803608000bf0ce1fc80260800233c97520805408015410033e8801e080390100f45480b82919fc001870905c0048080214f0520a48468080082901527c820421b67c000e01eb08001c0800fad0010e08026086a0490001dc803c3b09ec0006293ed000300811339000430800a0800cf716c35c801a08078770001e8807e08001c9039c2c80420a10680036080ba7d0017548022080024b007278807e4c43f4005608011c525837080fa100002b162024803c01a25c002a44aa50006e3dbd9c0006,
  0x3eab000065b553c008254e820004e0827f7100036c807e1bd098005a08001a308001b703a4ad014c7c3e7c000c106e3400060800a7f0057e8802eac66a4037e0201000200080164f2ef900800c6693f800060492bc007cb4bfdc001e2c30b80012095e5c002a080025700b0d08032087e2cb00001c807608068d100b22080b608256e10008b4805a080028719f9c0801c08000b32c8f0880089b0038004c0800925004da08008cba91000161b144c01280801b3b0846d480c668d42800cc0affd0001602300400a40804c210114ac801605f19000181355a0004e08002592b79ac801406877400760b22f000143d29f801200262b800780804dc9000d18808408388db000050804608199370008ac80140806c290089bc8160022b0c00145834740082093388f00003080600d7010011a5cd5dc01c4,
  0x8004cf0b0c3c81f89ba7dc00660717380090863438004c0806f79000cf0801a029dc4004e04b34001260801e6d03652c805a027940003a3eba34000e05adf0000a03ec1c00ba08005cb002b988018511b780024080103f007170805445223800420425f4002a02b7d001680c4ce0026a080f1e700201c80842b415400020800049271d008030024b60001c080b8130085988018080011b010f08802c96a160001e0c1e6401f6080033b7d9538813408e5b0006a839fc4001e13fa40001208003f11845cc80560801999004730800a0806c3500cf0c81922347680104056bd0000ca6883800124643e4001608022bd0634c8801a08001e708001fd0254ed0036085b10b00021880303f810800040800cbb3ca5c08042028d34009808006bb00437c806c0be3840192031db0001619950c013a,
  0x8006b943ca88801e081e8cb00047480180845a75000414805402b8b400021f57c0007c080cf65000df8804a0810e1700166482622fd93000ae080392900090c80f008007550044f4807a0800c6106db4080b8a81cb0001a08071cb00052480060800f0707d050800408023c50ed4f8800e506cbc003408099910024548032080011b01f720802208162170002ac801208116a500094880327dbe94004e08020c500e218805a1f160c008e0806d3f0004c8802608103bb003fac80401c1c94009c08000ef01f02c81620805d0b0039608224080107b003a7881560800a9900250c8378080035b03b9bc80240c9d6e100000480040802b6d0045e4802a0800101daa438800608003ad433e2480a2031ea8003808005ab3d34d8800c0801de103f5c0801208baab10000348040080314b00699c802408516a700006c8024081c733000bac8006d54080008a0278ac01860800095091da080f008002dd0fc48080200d37c002980801bd70b0d308086,
  0x80016f01fb34821a0801981005b8080081274b00030080166915c5908070080009508000c7091d71004e0801871006a74805c08003cb0077ec802a0813f030001d8804c022410000c080102103301880268c3ac4001021a8e4001808008f5560c1c802a069078003c080017f08001c10096f100960809a0f0006cc803c08073ab0004ec803c0803b9b02277c8002838db0004e0800851137c0c80ac438b4c02c40802033015fcc80900801949000b3480240800e4b05baf4801803aa6400080888ae100001c800608087590087e0807e0800989001904806c0612a403d6021c600014065ff8000638557c003a083a199000048803e0359e4000408008531cd334801a080024b0490c0801e080432700071c803ac4b810001e42c3e400d20800a61010410802c0802ccb003658800681b7c4003603152000e408000c702dde8803008010a300d52881bc08002f92441c0822e7165c4000408442850001148042,
  0x1780280064223bf0004201a4fc002a08058ab002aa88098569798010c0803c85066210801408008e9719468804e02084c00a608154d5002160800853d730031c02a9a80002080026978634c8012801610000a075f540090080737f000f548084080667d0007ec803602fb380038159c6800280800e5d14ad388078084dab9000378803c082ea3f0000608018080007f027d5081100803b7b0037f0805808010f10d2ba080ea08005db0b0d3c80f6080009d8f8ce080660e568c0020021e2c0066103918000608000e301048c804e081ed150018a08006022cb400460800a7b00a4288030081bc61000138804408005990136a080460800eed00f12c804a02b7c000b20808c4700a65c803e3500e000307016800258080d6af000130802e08001c91019948014095ad400be01bf900098022060031808044090005308052ae695400300801d9900867c805c,
  0x80006708001f7030be50042b82cc80126080040f008dec80d20801337006f0880fc01c90000824729a40036029430002a0800fd300227480684ff06c004c0588cc00020802a970af5b0802e0800355093c848092080036d00d670805e100006b4502dc801a3e0fe0001008000b30549c0805c0e61c80118080001d0be5a882420802a1d00193c801608596c50002e88002883e44002e0800281080045d012e590084080016f0363c0804e080a56d00030c800808047b1011bb480520816b170004b0801802ff4000ae162fe400a20801bef15c2a0821c832f9801ee058c2400880804723001f2c802c207e2c001014067c006e055988000a87201c0032080052707fc10802206b5ec004a081ec31001058802e706ddc00060802e3308697080629a229c00060803d43027ee0800a080016f1cd67c802c0963a40010080341300057c818e65b77800f6225e1401da,
  0x517c800fe50492c00160d161000360800c91196ddc805c08014b7048d3c8034ad39c4005608001190800199016c29044e08002a5010f2c8002111118003408012af002bb080320860317000034801e06ef3000be3ef4840030080397d007aac80080caa6c002808000b3c7af4c803608001d32b81c8803006a578006c041cd0003e09d304002429aa4c005a08012c1000bf880420804e9100293c80220801b83000b7083c0cdc7d000140805db9000478803408075e50092408018029010003c08ec29700001884d4206250000c08090af000558800238d82400ae586898008e08090850032dc800e0800067080034706d7c1000608afac002812323400080c54ec00b8080013303561c80567caa68003c080a5c50095c0802408237430006c88018080089b00e068803c08047fb00085080180363a000106b880000064a06c4000e304ee80036,
  0x80290505fa8080240800565110698802201acc40054717b64001a08005150458d8804c0800943353b8080203af94000460800d81473f7c8006323388007e080510b000aec8092172a78005208356050001d4801208000c71a25c08026082423500020c8042080296906abb0813208232630004c481ae08005b317a93080b4080003d6d3a5880801ebae8007c495270001a080357b00043480040c3024003008000594338fc808608006d3002c68801826c9a800dc0803e230033c081380800e095a159082a808051f5002a80814e159f0c002c08009e30036bc8006123f80003c1699b801000800851047748800cd06950006008017f30185d08018080a0e5000300801e080014b1401248008066f940034080042704e6fc801a30d5c8001e35eaec004662d7500048080015b0198c080da08708950001b48046080026500be80809c79fa58004a080082101ab0c80de19eda801c0,
  0x800ce300451080220a6cbc00320801f4b0068488006081d011000244803408010c1000d2c803e08008bd00206880d00801faf002b38802a0806e330076a48078080d2a7001cbc802401ebf4001808001d3080024b01038d00800808a7700249484380da414041a082c6a7000278800608090fd001184805a9ba7e80004080071f045210805c0800593083048803a0803f0d04323c801a2c369000280800053083760802408125d7002ec8800e080f67f002bcc80be05b8c0000e11acf4002a0804a89000a1080042bc368000608008210726e4801208056ad006d988066080154100672c80361dbfe00158102af0010c0805bd50091c8800c08004452b4b808002080004f08002810b56fd001e34e74000ee0800e5d00c5dc832a080326f050430818cac2b8801dc164240004008000ad014f4080ce0c4844000408007f7023b74802c55f00c000608130ff001dc8802a03b59c000a0719d000500845a610000508018,
  0x800035248e9880120e91cc002a0802e85001a40800e080396b002bdc80c408002bd06048c80d208003353b4e58812208003773e36cc81d8083abcb0002ac817054831400540be994005a27a048001208002950afd24800c0808fb3000d54802808a5fd900006c803c080205f006384801a08011d7095150800a359bd4001208000ad01c5d880560825f1f0000a4812608074ab0030e0800a0819cc00545c454c009808003cb08004fd00437d00100802089043a1c826c0514dc001808036110062a480100804a0303f624805408024290010d4800e0817a7d0006e881e406282000f004494000b6080e21900369480360b6af630000088022c6ddac0002b5eee000960374b4000a1b11a000300801549012d8080840834d65000858805004b688004e08004cf00a4d4833c7c23c400be08700e1000078800e05af34001e08b910001008002936ed1b0800e08282b3000214802e03be980014,
  0x12ea30000e03304c00040d898400140863d5100018480e806b1fc044c46c5bc01ce19dcc00006082f447000374800408048130202d480b6081533b0001c080280840cc90002108006080222105e4ac80020801f01147f20800602527c0004080f0f100086480960256e00030033cc0005408005510118f8801e0802e0707a6dc806802b4fc00460806e9f00ae0082363e3fec001e08002a10343a8803608008db17d4ac802208000470583c88062c9b9cc00040800133080015112a92d001e08021af149be0806c32173800020821ab5000134800a0804c93000330800e9451e4002a0e2040001608c694003008000a708003a1032dfd0062080021d031bb080ea082313d00011c81aa080157d0025b8802809ea5ad000018800e3343f400be7d7ea0002403523800246bded000540da9b800540228000024206f88006669f03c0054080c3d10002348006,
  0x8004cf080076d003c61008408008a5019938800803c9b8001e02032c008e6ae8700014097e2800780801fe701e988821415213001ced14d5c006e7ae3280082125184004ac73ba0002404f4d8013c08016152c2fe0801e080136900ea9c80b408014750b520c80bc3959ec005e6270a8004408010a3003200800c8873480048080384b00537880d6082982d0008f480200806e75000adc81da7098f800180800eb71ca9188006080017f010f0c805e080154302dcc0810a05863403ca06e538004e7d709c00144ca08c00345462dc009650bec000120802363010a348254081dfcb0003f480100802f05007be480a808019c707053c803815f8bc009c080025f05ed24800424c4d4000208003c7014410805a0800295006c5c800c0809397005cb48016080c149000138805a044ff40024080259d00074480842599bc024e0aabd6b0000088094,
  0x8a6f2b0000b8806a082cbcf0001748018031f44000c0a4c7c001808000f1080016703ee15002477165400720ccae00006080315d0046148036131ec8001463f2800040458a0001b208056ff012d3c8058081d3e7000ec480840a0515900000c800820425c0004080010f0861848036275ca000240802d9d0012d880fe1582dc013808000e902b80482ac08001c9007ccc807e08002233c8b88801e08078e500d96c803408005155692ec809208002f501201080100802a0101f65080060cebbc001e0801c130830b8806c0820f75000f3080660491c40012031860000c9e7168002608002d700674c80160801a03000a5083022b57640138238a9c01960836c350003908006bcd89400180800c6d04caac81ce0250f800cc0804eb50006c080620c7ba40006080065500365080b8080166f28ba808056080042700d30c802e0810a7b00076880383424480054539fe00040,
  0x5e393c007008138a7000b7c80aa10ebe000d001d3400090080025132d8a0801e080000d4862048044080013706127480540801e9504576c8028081702d002b8c803c7b73a40032083ff4700003880ba08148c300024480be08406a300007880840801a8704365080060800fd301fdac80027049000022428124004208001bb0f57a8828808800800d40c7d80000c0ef258000609f814000a08015bb264ac88038085f3dd000178805e0800a9301d0dc820a01ba080026086389b000224802413465c001c08c724003e387ec0009c39c3f8008e09738c006017beb4003e08000c1da1a1080f008008bd0b3470837e081907b00110c80222d3330003808019c7002020805808000431aa210800608039a100156c800e6f158800060805c2900217c8052080069d003c7880804b1d98000c03070000520808b93001014816408019970efcd481da3c05200024,
  0x1583a0003c080072702afd8800842978800de07e6ec006a15bd780054080017b0127e0802c02706800100a4d78001408a61c30000408078081e9170005b0801c081b101000b2880500e24480030496b28005408000adbce8108090080011b20c8108004095cd9d00001881a00258b801ba08006fdc2ba648320431e6c000a080f1ed004740800808005fb0197b08042a473940004080b08d000174806861e5fc00c608017a52951a880540232a0000a0800d850f3234802407adb400320800d4f1630a080f0054380008a704794002e0806db700c45080da0808af5006ca480dc092de4000c3ee5b4006c0804dd700969c8020080690d000434800a08013f922866080960800ae500681c80720800029126a5080a207388400c0027714025408b2fe500005c805a0800a3100c65081260800d8b3b14dc81320800029080003d09bf81025c08025f9023c288008080004310a4c88012,
  0x470a4030c02e61c005e080151708f2e080180802875002130800e39ea34006a08001c1075cc0802008009a3b3c180801602fb44000c0359c400260806b590015108070080cb8700021080129ef2a4000603b22000560804a3900291481a48fd29c047e080017f018930800e08695ad00002c8004135c0c0014155b4c00dc2bd85c00de6f7bf000120800185009b34803e01acf0000a72327c000e39ad20002808007eb095370803c0800755002a78803e080518f0072c4815611cff0002a0800fef001fb4804ea20b80003a080006b0745a4800c3f941400480801b551eb754813a024a7000f60bb27c001208002dd006ca080100802c0f0006c0800e080195106611c805a09fe21100001080102e51b000b645d97c02ce0803a4b01b2b882a8b616e8004c086aa150000608042084b3850003fc80729089580060ac078800cc,
  0x8026f5001428801e1f692c0020746564004208019db1796788040114d080038080110b271cd8800c0ba9a00064080501b002418800e080201b012cac801c08010f151b8ec803008008f5150e6480a20800493428460801a08003f508f7ec804808006ad007f6c81de73aee002481080d000f61534c40270384a7c00700804133058fbc80e0080019901c594807008080a5011f1c8138087c0c003e0800cb562ef7880120890e270000c4800608c828000c0802ff500091080d208bfca1000014803a0801475001e18802a40c824000c9a0374000c040fbc00600801e89009894801e810948000c10b960016e32c49c0086083173500015885500688680032080a91b001c04803404b75c001808021850041c48072080013919b198801a0800943055fc48006058ee8001808001d302ce28802a080491900143c806c080004f6692e480a2277e28009a080c27d0021548038,
  0x80701f001e60806c0800c31001518805408006a11f18e0806e25a0fc00040a068c00180810a8300078c803e0d5a100040021e1000b62410e401360809409001c98824e0800f950d5a0c80700800e591990bc849a08010fd008098802a086d76f0000348046cfb028009612bebc0012080078d77a1c880260813a690011cc809c0817edb00248c802402f29c00ca080a0df005aa88056476dac000a098868000c08028df000d20803e080768b007b9480160800265008928800608003730052bc80300eace4000e08129070002b080a60802a830010d480184f9c440014080385301a86c801e0800d3f032d50800608101f5005d04805a046630006a44b404005a0800593038bc88036080144d00441c81223e1568015a0800d21079e54833e51ac8803c408000b502ffa080420835cfb000054800e0800083791b00c0040804729027618802a194c1c000806187c003c080164f005e04803a,
  0x1c8a2c002c08005572db0e4803609f31090000088016c89d6c00bc0800a85025eac80a6096d48b000018805012d2c80018545818000cc16c4003fc14b38800700826ab9000be880ec080e63900011080460b121c0024082e8cd00042c80061169d000262e7ecc00b4079834008408096fb0022c480842d874400340803d37016764801e01ecd800620abb2c001c0800251c9992483b408003470121d4800604c63800080800c41530528800a11831400ec0802b7b021974808e08186250003c080a408194e3000698845008016070025d88006616244007802b8d4001c080098f06ffe4803c130734005008127c9000214803008000a308005cb01d075002879f914000c060114001e5ee0a800142822e0002a3f2f84003008037c9000644801033abcc00b00803b45003754801c080850900051c800208003c706aff080d00326d00078,
  0x8063f500e184806e02d070003c900fe8001c080135701e0008008b9a610000c0bf978001c080047f009c60811c144ce8006008016b50fb5488042085bd450000ac810e0800d0f0243e880c408000d305f280846a08002c50e908480be0dcf50002a27f3b400840b127c0152a7a250004c0802921000768806008000c1080015b04b9a9008677885c00100ac3bc001e1a58f0001408001151222b88022080011b01338c802008db05f000014800c1720cc0010084d519000234802408011590046a48032080359b009c20802806d230001a01d7f400ae080078b736c0080d06f486000b4d56e280002082231900013c80720b3a5000182c0660002a080058f4c33c4804e392990009620f94400ba33a25001180c56a00072080536300f8c4809e08000ad080044501b80100ac0800c9500826881f210703400a4c9b35c000408d49fb000054800c,
  0x1e48980016080000d33642c8036080085d002010804e088f351000084802026bc2400405db184002c074614002a0396c800c4766ce001580f1790013e080033d01433c806608275d10002d880040f8220000217fc1401120e3ec8000608002cf6eb2fc8012080b8eb0041588048080028708008c30061f9001e0556a4008a08014991b070880063bcf9400060d11f0003002bdd000360805d310130d4804208070ab0006c0808c08002ef0082a8812c080300102a6d081961bc4bc021c0418ec001208003f57ccae8808cd226f0002a082b3730001dc801c08001e7007a64800208347450001a080040212b800740a1fd7f00001080f403037800f6081f3cf0005ac8030080106901d1cc80aa080382102c4388048026d58005862a34800240801ca50b87a0801a0c875c02202886fc0036ad0040004e06363c000808003592a1ef48004,
  0x806ca9001f18803c080b9cb0061d0823208000fb74c24480de9eb350000e081a81b000494802e080385301d92880900805a7700cf1880d413c090000a0800233006b94806e02e360000c0982180028080ca550062b881200800a8b004a8881bc6cdb00024e5515dc007802afd4000608011d100e76880365e16e4007e080003b0f5000c0300df5a000660332d40046b32ab8004e51f63c003e0800a8500d250802a0807cd5000bd4804203ddf803ae0806c5b0026fc802206d93800540889461000030800208563210000648016080011b02dde0800c0804cf301bdf880ae0349ec0020080017f04fccc804608000c508002930fea61012c089e20700007880c81c62b8005e080534102c42480c2c0caa8000408140e900015080380800035b7c700801e0ebffc007c08000970701dc80f00cc8dc006005631c00ec080043f00653c81020908c2300001082c4337e080120,
  0x8009590067808086ab91b401aa1d5a2003de081cd2d00040c804c0801dd70111e480680a5b140108041dec00160820cbd0014408030080006d0ba2a080240804f670247f880185fd0a8003c0759f0000805e420000c0810b89002fc88016080afbb002acc80240800d3d048f6c801e08038d700fca880020ade4c00520800815003330804408015670027e8805220451c002414f1cc00680808eaf000c8c80183aea4c016c2e0bcc00120808867000780801e0800f31032c94810e08018b9208848812215d84400ca0801db30051f08032029a4400521cb4c8053c08002cf010430804c1e81d8007208001390f19a48018a58f040014085ed1100002c801e626d40005e096ffc000208000f102db0080108b3620001e080042503e184805c081bcf5000fa4800a080fe75002778803c08000650eac60800601dfdc000c539904003e0d4ec0006c,
  0x225e18047208141d3002154806c53217c007a4aec48007808027c50009288012088069f00008c805e080005308000ad145ff9001408043c7002d70806a17a7140020080356f034b2c800a080a5610079c88024080145901ede0805a082bf6d00014480141dd3ac0034119a5400144a612c0078a2b8f4002a080032b022fd0802e273384005416f434007e0800e3b0c2430826408000fb080010d069709019a35519c0028080c7670001a4802007c2d4009408005cf002cc480080801e8f0343c481540800c9d01d49c818809cd24016608004cf0fd96880320709b4003606de68001602889c00680804a870003bc80063e9c90006402e75800080349d8009408007571be6d0805c4a22f8001c300a2000e60c8bf403e252bc90006c5f63e800080909f8d000028801c481b30002a08001e701638c801e0828a1d0001e080020dc96c002e,
  0x5353e0002608b2d40042082a70f000130800a01b96c00060800fd3030750800c30ea180066082b4950000cc806231f5f800ba2d725c00041c77fc00c60808b5700f000802c0ba4180028030198000e02e90c0036a92830006c0800745054088808e080a0b5000e7c8128080087100200c804605160000487f70100384251ef8023a18c9b40002080009d08000a302885100100808c0b000f308086420db40196406458020c416380002a080311907d8b4803003bcfc00100241d4001a826e680022080139d004d04800e08055f3002d5880160805999004224806e08ed56300001080640802e0d05d5b8803801bc88005808016130e5de8804208111ad001f448012d0068000020f1b74001e0806b570160408006080094f0197bc8016079188000c01daf000ae080526d00294c803208021c71030308028028c200074,
  0x801f0f003ff8801e080048100ecbc801209387800ea13c3dc00cc080083f006d7c80186341140064080036d05c9ac80c84ce754001002d7d401320820d6b0007b08008087e8000702d0c60008c080316d000a5880240804643004c40805e080089f011e74803836757c007c14a1bc001a034a0800846b69e0002864e9f000140ca9d800e808019b5000dc88014081948f000130813c080001d08000a317d3d903aa080fda9000e8c801e0cbe88009602deb4000408021fb09c86480260801df90165f8802206137400380815ef90006f4801e4e4418000a0800e870035ac837a0800259c113308018080a4ff00a6c08006080109d2bbb3c800408021c1000f84802c0802ba500073c8028091b0c002c862a8c00c4685e6c008608051f7000b78806008058d5004aa8800a080b2c7001bfc807e0c56b8001407d86002c2adf3f4017415d71c008a,
  0x8002e700ac9880e0080629b005a5880d202603c000c02554400400800df3012ccc804e080b0cf00165080660802b6f00ae8480060800047080017510beb900180dd5f8004e0800edb075144801408003d7003b5c8028081227500042c80627733f003ea0800a1f0115ac844a05dea8000a0804a81028e9c802a08003c708007130073810084080010f9f7e48805a0807669000714802c08020c5027fbc8070d52c1c0068bd1c240040080127908f1fc803806f44c0036080040f015aa0807214c704001e0804ab1034340805808000e512381080362142540032a129c000280c26d00018080121f4173c0803c08018d7052218803c080006d0909f080741dd5d8008a0800097071f6c81780800fbb0395c482e8135d2c00120801073002490803242863c000a06d5d80078118488018e080082323c7bc81907768bc000e080051b0934708124081f0a3000468804a91def4001608005270800821003e590020,
  0x80748d000220800a0803d0d008a5480061585800036080a6c000209d25f10000108132bb1f5c04a84a931c023c0801bf7006424816c73e84c00320d2dd80052080276d0005dc806e0800a93002f08801c08000a317163080680714e0000a08388c004e3d9b90003c0800f59249168809e03e554001008116c30025a4806045e5d400685a9b6c002201c788004201ed44002408011ef1236e4802608002ef68bbd0801801dc8000300807e730096a0810208301ed0003f4800a0800617079038802a0a9d1c00e602861800ac01a9d0050a753b9401ac05111c000c08008db176b7c80160800ae5004aa0802cc492880022531ad4001e080033d01b1c880020806439009d8480ba08000ef080037307b4d100160818c2b0014ac806e080279d0e71d88016080201d10f494807e080010108001cf05f8210098181f300006085ad5d000194801601e6180018,
  0x10a8f8003c0826c93000ed0808c0672b80018100001d1423b88022096e41500000c800c902484006007b0fc00b6326f2000480825033000710801c0e872800780800ffd0426488006080875b0002c480180801a111f212c800608000f1a23ba08018080557900ccf08002056f8400e204a448008a03dee400380801b4f0030a480460948c45000018803208008051c837c80100dcc440050ba2da400220800097018cf080120800b2d050d3c800626bbc000240855c6f000048801406cc100006091ea7d00001480b2039420005a08017090ee38c81460800a21004d6084a20667ec00365ea07000ea085a64002c08079d9000be480600cc55400100881cb500002481c21470600044079c7800ac08008ef079f80808668c314000c080011b080028300e36d004e08048070014c0801808004bd01033080120bfaa4004008004ff004734801802823c000e,
  0xa6b8bf00000c801a0a4e515000010815a0804bb3003e9480fecd982000d6052f5c0222080009d575550801e919c74004a442420007e0555a400ae09c988001ebbd48c00182a4d8c00c4082a95f000054800e080179500ba28808e75bcc4001208270bb0005b88032086669100016c80120804bb503b8d0804008e86c1000030806e63a354005808249950005948006080007f0a6968802a49bd44008608008f939779884560801945000ae4822c02af6c01265e2ca800064d39c4006203f448002a65890c00041a058c00622454b8000628d074001e0a139001120a6c48f00000c8012080cc19002508804804def80060218b68005408003e50068d0802619814c00b41b0db4002a0803a670006e8804606da94006c080008308000e9041425006e081f8190001b880a208005ad008b34856a080a15300caf08174080455300ce688040,
  0x633280024081b42b001f70806a08001af00c714801a080024b038e2880360e27cc00040803d1f00906c801a020320006a38e17c004e305130005408000ad6fc5b880e40800a9f004380803208015d70193348048122ca400be026cd00014163aa8004c080115f00bd3080023a523c000a08005c90d3ab8804a031f34004c08007f74a3544806208c3c430000988192080186703050c8118080037100f6cc84dc080630d0072bc80d001dd9c01820823ec30004b8802a080f971000ab48022025e00001a0800c5f0562fc8012080013d00ec7880040235e0000c0436c8004e0810e530013d480560c5cc0002e08009a3006e4c80602e22dc002a080003d546510804807a340001e08013af000cb480140acb1c006a080159103aea880300800af300247880240800d0f02c0a080440c53480016085094d00008480da08024f7006d78804808001f368a66881729bcb140180,
  0x100794000278f02800640800097070cb08012080061f003684800ed68410001c0f70f8004e080210d03f15c805608001e70800293008d5100a81945c0000c080909500e918802e08046a9011814804a01c078042c10c3a0026a08003d103f91c8046080009d06630080c8086977900005080d644cde401d60811351000f88801208032a7006f4c803a0801d87025080803c08000251a48e8806602913c00060807cd50005108018080003dc1e000800208032e90009dc805e080881f0005408018022d70001208000350800295154885000e080045d01de3080060aae9c0036025e38007c0801f9d024a20801e67ffa400321256c00028080055710bb10820a080c1c3003cb4806e0814bf3000280801e080214100e2f484c66ac1b80026080a837000a64805411075c0030080b23f006f1480420806d270006a080040801a2f00eb388014252610001008073e500ce10800608000e312297c80ae080dac30001c88068,
  0x1015f8005a22c194008a08034370008408084080ef9b000528802a097da8d00002480021b4d2000540493e800060802beb0132c480180802eeb0007c480ac0800209012da4801e4028880032252254005417359400a008000ef0148a4827e01e9200070197340000e6d3f8400520802bf3012480804e6fb6940032080147538ff80802e09b71db00000c8018156dec003c0800989003fe481269c53d0002a8ac00c00f80800529002f5c80c40800823a401e480660800509011b98803e080010f0144a482080800acf0d935c80200ad65c004008706a3000024802c08004a90df064800650d478001808006072adf58809c063c80013808026690022108340022a70005c0c3568003c08000b30800101035ce101900caec000ae1977fc002402690400ae0825d7b0000c0802aae9804004a0611c8004608005fb0cce4c8014082c71f0000f48004,
  0x803feb02cdd08012080276d03ca34802408002f903fa9c8010080047f08005d50052bd003c15e85c002a08004630090488030057af8005c047c600042026cd40016080026b2177d080121412c40090098fac001a0c76a8008e080480700be8c80802d783400040800b11007854803008339cb0000b4800c08004450defb480380808945000b44811a0804723000a78817a62313401f808ecffb00003480ba08031d50652a08016080012538bc7480180801a0500216c800e2485a8000419f92000d8080130700a2f08054080040f005808804408094a5002800834608001af050db4817c0c125c002a080007f08001fd0386a900182af688001004e4f80012054e9400062f3c88005a0f27cc005612590800122b29dc01540800a8102b40480fc0801e4d0c4914804a080b58d000bf0804603f894006808113e300145c81ce61ce98026a080134f008e64802a0800c77011ad08064,
  0x310bfc002a5cc0a0006803c65001902de91003060800139018b7c800868ea5c00a0b71d1c008c08023b101122480180802849036f6480600800eef001a54802a4eb348004c080125f027ea0807408004cd010958801208020770d74f4807e08abb11000068820201ca64013e0cbc28003208c705d00006480400800137a6c29c800e6acc58002e8458ec0008080509f0088b4803408180bb00009c800608022bd0092b88002075304002a03a220001e040bd400fa1ecc30009c080024b0c1bd88002080082700520c816e941018025e0805a0d00a784809a3758880066021534000208015b5018f08807e0844fcb00004c8034080017f0174e4803044c184007a080004348602081a808f2b002a8714880003a08027e30283748012085eca3000078804e080116318419480200845c8300026c8034081b09d000084802408009590022448158674dac040e,
  0x31e03c00300cc1bc009808108eb00082c800a080169707764080e008171e5000100802a2a44b4000c080416b00a39480240270ac006455b354001808874c001e08001a346e8b880d4bde290007c08423ad000138800c0736e00008085355b000350804c080a099005d18804412367000c002a430023e0800dab02ea1c802c0800a31006434817208ffc8b00001880500800b290b57088196080018500ff9c80020772180004220e600030101ac0004e10647c02f00807e430001fc80c0053344007880f51c00600805579010cac802808001b108001df00b0f5000ca5adc4003eb92970002202154c00860800e214b2ea0807e20d944027c12d064004026f5bc00c2075758001c080038f3464d0802a0802f4d00a05c80062e3410005c1487c800340be8f0001e0806c590004d480c008006a308008bf002fad00320800907007f7080ee,
  0x9eb38020c94ed400094080462704c818817c08672002c80ac2300024044ef8000c080006d080026506def1001208000c5080011b02e735005a5a124800204cad58003a081008d00021c80364dfda800540800445c69150802c0800e5d0e5c48809c08009d9003b8081720c219c009808005a7080ad4803408007ed00aaf4801a03e4b0000c404228002a0817c570004cc804618178800560803491057c6480660805dd7011da080d20800c0b00169480fc08593c5000074803a0800071049110805c0801e4900542880240800a6103c7708066152e6c000a04dc1000120800049080022d04971d002a1f15f8001872e6580024ad4a8004ec1f222802de02350400404b597c00140c1a3c0028080011901dbbc800c0336e400540802c3500fe04800e08e71800360802fc3000524801008059f50009b4800208003d10229e880520801ead000edc8044670a84007c,
  0x8198eb0000d080ba08205390000ec80789b93ec013868b924054a0800aa9015b2880500800ed5018478802208000830c0d2c80380345dc0036042b4800040805deb008640805a080026b131b8c80303cca440054081ef40056080def5003688801608003b909885c809e2b7e1000706edc9000380817551000560800a8ee8340048080004708001013791dd006233158800f4094e1cf00003080c808008510f964080480800623004810802294ce6c000c249bf400264e46d8002208052c3005bd480480926f400bc080033501e98c836c08005cb01837481ba080207703d1d08090081c2770003308014047a8800b8082069b000e5880140888d0005e0796d400620345d0002808002cf0378c081d408c7f55000048807a08031f7000a64800c0803d2100178c807e1186100006080049d0548d4803008011050cc9c4804e0800af3003ae880221ca48400a80bcfdc004e,
  0x82237f000928804e08000fb0800257037ef500162e65f000248e01e800180800dab661d58802c2b89e0001613563c00300805d0501104c8006080049db16c1880180810d1b00136880f27abbc402080802135068c04808a0b637000200800025094570804608001b70ff384800e022b68004c0812e230000f08044026e88004243250c004c1000371078dd480500801d2306683c808a080074b008848800a6d542c004208014bd0076e0804a08021490015dc8010080034701116c80ec27b8ac013e0260f800d80a1cc1d00000881ea080a9fd000d8c80300800959141f0c80620800b7b3fd9f0808e0a64a6900000c84985b13340014087e8c0004269f4c004e0801ebb0f86888048080120d002a18800208e4d1b00001c8036595238000406ed900020080454100035080ba069c44007608d170b00003080660845b9f00012c803c58fee4001e116250000e55db340012,
  0x80006d0c8c188072038c8c001c25a45400360800463aa1e70804a08007576fd6c4802813b36c0084087602700012c80801aeebc00600284b4001055a85c000c218c7c011408010b1002e448036080245f0a1aa88066085257d0000cc801e08002cf3885f0801e190d7c00d808051f5001e3c800c064314002a084b75b00004880ce080f7a50026fc814208a13e10000188254080038f1159f081780800329005880821c17b188003820771800123faedc00041d64e4002a4dfd180056089e4bf0000dc8034023f1c00aa08002ab0c7b10801c08004090065b880120805f650168e4806e028498009603a3640132d32928006c08055970008b0800c01c438002208078bf0045fc803c08007c00ea0829011000288801e080006d042a4480aa34b448004c08001af009780810406d1d802529bc21c0394124e24000c08032cb0013ec800e,
  0x802849000dec80207066f4000a13044000aa0800b158a527c805a03e30800300804a57001d48805a04055c001c08406e50000b4802a080e07b000378806c0806e3b001a40808a1fb8ac02283026f400080bd46c04389c5d64009030b32c005208001a50139388096080e7cd0051fc80440c74ec011802b80c004213c4d0000643ee34000e08080d700071880520af80c0084087b947000024800c0aac4c00a41af27c0048080238f0b3614801603e4c0002408000c503ab18802003d478004884d97800b208002cf08006d300639d00fc08000fb08001251fa1fd0188bfb07c00105f18c4003e01aba000ba08011c300acb4800c08052eb000974803a0801591035a60803ec3c5bc0210c21cd404320a29200120080dcd5000820800a08000e5080023b0b13b5001808020650303b4801e08001330142e080260fc52c00760527880008,
  0x80050902e05480040803c0101149c81340d1a3403ae088d90011808035c3000ea0801819a13000360801efd0f74ac8020080e4530001648010085494000c13376400c6080002b14e380808c05769800b20855df300005482d011b68c008c080821f000554800642b240003009922000303d79800090045f200028080b2f90012908006b43f0c01b008008e133092480380862dd7000074803408f9a3700003c80e4083bf530001d4829008011f50aa9e4800601b5a8002208006a100441c80740254cc001e2697b000a808048b902c260806a0800cb570e20480860807cf70002c0809a08016db00141c801216ab980008080127319a3c8802a71e2ec0052080ff5b003d20829c06a5b800540805a1f01a20080060809e230005b480180ac61c003c020cd4007e08009ef0b1fd08208d08540002a23eee400060800fb503cc608038080007108006d902845100ee,
  0x8003292e40c480963f06900258081b3ef00084080e4080541300ea78800808000ad08000df0359f9005a08019b1000d0c808a3ecc6001b008028db0035c0807608080e100033c8054080115f007e0c805c08006bb2f9114812a234ea000809ec9600072088a6e30000748126019d3000c01191d0005e02fa9c004408038d504a86480760800e1d00c6c0801e0376a4004808002c50069e480b60800d8b02333880d0080009702d49881200800c5b00a938807208000c708001a503243d0042080032b0684c0800e081ff190000748004080038b9909cc80ae0800d2b002040829a868704007e080463d044d3080500800d3f14179080ae0717340036082c611000188802a4f7e3400061e7cd800dc080094f0a3110805038437000721213c401781d7edc0012080023955d2f8800e057dac00160815ed100171080080807d4d0005e0801ca3540800020815e4500011c802e080aa3900cdf8802c0815515000250808a,
  0x8024df037a2080880b21d00140080100300dc708010100005960063080d204077c059a080217300076880f80805ebb012b78804c0800bc30271b0800e11c83400580804207000dd4802c1baa9c0036301dc0001001d8e000860818ceb0001e4802a0c88c0004e08001850800397043cad0004080022302496c8008080013308654c801608001d30455a0812e0800a9700c4fc805e081dd05000108812605d2c4000208030910072c88076080078b01329c8006080016f00f3008068090b329000010803408439ab0002b880c834ef98018c33d06000c0084821100016081b0688ac000e4080234507f98882fa0bb2159000004802e08000b5080010d085819000c080119b4bfed0801208004fd20781c80120320880032589b2c000617cd08004008311710000a880427977fc001202f01000500803c85000dd0803a080021d08006df00774d00300801877001884808406bd3c004a0800d690e2ca0801066b7000072,
  0xab1b40232080026b0d3a40811c0c6a18019e080090500c2bc8024127e1c0004080871700045c802a082800d000078801408003d109628080c00ad900001c08005290877f880722d1bb40012080b633003cc08062a5698c007608005d11f17f08024080044300e0b880446d744001ce082cc2100019c81083d607c000a100007f0eb38080182a351000b4080356f0008b8808a0807d77006234803208027370013108432080059f15149c819e080075198a89080480800833033a4080340800d3d08302880300f48a800080c5f9800280801e17088e48802a08009ad005f64800e575138000a0972a0b000024801208035d5035790802a08016a902c63480060802e7f004a10800c158148000c3d7be000240aa988007806db78004a050bc4000a02220000ce042e8c001208001e7cd07c080284df190001e866394002a080003d08000892560210002080035500fc14807e,
  0x800083080220803008099170012c081700813099002720827c080119b02ada880b4080028d9ef68080dc08001b100b26880560274ac00120803edb009b388048080340100b108801604f0d40032080f8cb0004e8805805b248001e080049300e394802c08000c5082edc800a2d6a80000808000d301c0d08076080de290005dc806c142d1c005c12b95c01fe080112715ab5881ce080028708004630155fd0052080023b008388803608005110165b4802a0e7018000c08008230118e081ec06b538022408002e71f76c080ca2ca00c009008001072d41c480fe0b87300042b597840036080148d21cf2080100801c8d00090080200860e89000140800a08003d700de6c80623f22880016253adc003e080fb1b002a40803008000c51c60608136084310500003c80300821ac7000264806008089c30035c482c6cfd2b800300b67980028080475103cb5880069d94f4003206df28003c1fd3900186,
  0x800047034ad08012080017501175480320809e170001e88024284a4000060205940046020b980002964ff4002e08005c90093788020052f58004650a474006812d024001e026db00018863a4001062999c40044036d0c0006080014b0525a0801c35be78003c0809f73001e3080600801391001fb080387028c0029e08006652daecc80260800f5900b9d8802a080017b2078148168080115900873480d20800d2b4c0930809c0800377136d98811808001a300877882240802593030640800a05dfe4002c0801afb00568c800c08027e30149bc801c5fa894003c0800d1f009624809e039df0001c099babb0000188018080028d00c9a8802a0810fb5001f8c801841250c000e0a0a6800a60b621400600803d97026c04801e1ca1000042085c7b900003c80620bd4d8002e08003771365848210236034006c10f644002608003cb08003fd009759007c,
  0x805e7300498c806e8813d8001608042dd0029f4800e078bc0001c08012c10e890880260801e4f0c9f7c802a1fb9f8001c1ba8f0002c08010e7001be8804e081ea970003c48006104ed00018044680002e08132f700186c800e083cb3300012880460803f590073ec8042080464500055880e008039b300117880a00800a6700fa3881b8082924b0001788208080041b2221c883e0044d38004008034190165d88048080033b08005a700e449000c080150b038eb080624e3dc400520eb518009e5063ec004e0802a650007708036793eec003a0805399000690808c0a6978003602ad0c001e0809a9d0004d080280810283000a20800e01b62c000c0800ad902380c801c1263b4001405e6ac000c0800c7700b3ec80520818d5b000330806208003fb014d348004080fa7b00072c8060080135d2805b48030081c9ab000f0c812e0802681001b5882b0080109d5229d880fc2e2750048661a7b4002a,
  0x43ebc000180801777047150807804622000ac082dfbf0005b8800808002b330dd68800a08009230be16480a80263f40012080013701113080140803445005b58804c114b70000e085196d00007480960ca7c8002204122c01e60804541002d488048080253d00070880180809f770001c88038082666b000208804608135c5001d4c80805de264000c08123fb00017c81c23bd940009608c8a7700001485340801eef00295c8006080061f08bfa08088083ac43000150800e445c1c000608fb58003c08109c9002cf0803c08001c100d8588010087de7500016880020801f670054a4800a080002f080058f076741003c08025130035b8800c0567f0002408008f500f5288032080e52500139c800a080059519c350806606861c0078092c7c002406b4fc001808035650010d48024080a691000a5c82b814b1dc07220800277449e40802221228c001a1130c8004e09b3a4005e05e3b00006,
  0x7cf9400220800bcb001f5080140850780240019c28002402834000280454b003f212d7cc033c0823f1d000fa4803a08254f50001e08078080149903e670800208d497500004c8024967dfc000a080044f004230800e0804e9b0013548058201cb400363a68780014036370000a0803ec301effc80062e5db00054064008001e0809bb700101480187636ec002a1aaf18002a019aac0006081222f0024488054080023900a4a0804250f61c00060803023007e30801a0c94b40004084d67700009c804a329f80001608582fb00012c802a08107f9003600808a080009d047004800208001910c59c88006729efc0064aa622c000c0800f6700558c803008001f3008064802414201400240802593008d5480960801549088fe080ae60213c017008004cd08006f1005d450148427e6c025808017b9027aec80c808000a701bc4c8016080121d0b00588074,
  0x805713000ba8801008462cd0000d88132080061103a0d48018421fd4001408129d3002d94804e081331f00035080a808019ed0d02a0819808000a73ff8f0c0de0800cc70f305c830008002f501aac480180800b51002be4803c52573c00121232480048480de80010080ae49001cc8800c08001d308001df00d021005402407800440811a55001ff0804608008f515024c800c08017cb00423c803008036ad0008c4802a12c918006c08002bd006e40800c08000490f8aa8807e03ca14000c3fe4fc003208043690396b083c601f604036c0800e870e968c8004083d3a300015c8066080004708000f1a4ef99004e08017d50ad064809c7b6cb4004e081def100013880085db498004008018eb1916288078028d880092080015108002230b7a350048242d1c000ad1a54000f20809fb300262c80580a76040008081c5bf00017c801c089538d000114800c4f39a4001e080003b0a27b0803e08881ff0000ac80240a91ec012c,
  0x13e46404b0080f001001fdc833a264450005428ee2800240804e670064e08006080006b08001c103438d003003009c001a0d75c00004080047f01c87880020f3124000c26a8d400640800fe9007dc4802414fe5c000608052a5024f00801a08007db61b37c806cd90a9c005a0806e890109408004080044f0479e880086430e800300812017001598801008084ef0003d880aa01b8e4003c0bc6e401081074a400e208007d30049c881220804cf30005cc80b8094c86100000c80aa1cdc000156bddcc400e42a7054000c0802f29002e048294476ddc00ac080457d004eb48014080136901bb6c8058080241900c33c80a808009c70043ec807e0800ffd00c0f08006080109d00d2b48030033294001e080388f001c38807209443400603678540038383314008226b3b0006808002691fc940802e15e7fc009c0813b7900012c805432e134000e,
  0x8023ad00a6688002080f70f0004fc802e0e8ea8001e08004eb19d2ec804808004bd361f14802abcb878015208003df00bdec808a08015670010a080ded8f7ac003a0801d9f0c93908056080031301053480120800bcf004ee0801608011ef0111548060ba705c001e061698002a031fa4004808731050000e4835606555801e408005270800a082f603f5fc003666ad68007828bd2800280800685a26e88801859d018000c08002f5080074f005a01007209e061700000c80060801e89000c3080020800295021524803459d8ac0018080064d99450c80920802051006e908010080018500a5f0805a08017f50254f4800e0804bbf00836080100800b03001a40801e03c5dc004e080003d4f7148802c080018d08001b7065cb100100803127001b90807a080013901bbd4807208000a308002690617c90012080b80f00088c807e080476f0003c8805219c4f4001e83b788002c01ffc0006a050eec008608003d1003b20819e,
  0x808245001408803008016eb00ae8880340838e0100015080140801ce101a738804e080115f056b6c806605644000340800e2f00130885120629b4000a08001f314382080b40800265080064100b8c9001e20d71400441ac804000c070dbc001605d510002c2fd7e8008402d7d000fa0801e13010a7c80080803541006304803401ae14003608005b3022b18802c080509f003da08006019bac001c1206b4001e08086870031e0803e0800a6102d14c8058038a6c00260287a800363c851c017a0aa01800de08007eb025154805854db54007a080c81d0024e8829a14e5740396080387d000958800a0c0f5400560525980004080005903f3c080381b23b0000a0f0ef4001208001a5301608801456ef70008208020fb000aa481283b549c0034138a4400300801ec7012324800608025010ce538807e0851b8700003c804e1b89d0000c,
  0x8008590065e0804608003cb080047f0109150008080399b0007fc802808009890019a4804a02b3a0013208002b3008b0480ae0800d3d4a6860804e080066531f90c808a08045ef000fb08340080059f155c70806816cde000120c589c002e0b316000600801d23030420819a0849bc023401dbfc0046080033d22cd58805408090950007508062d7ac1c0022077868001e080123103885c8006031b00004e0244d4001e082db51000918800c08002230202b0805008000e9080061f00f73100225a5e8c0026664c60002434e208004808013ff001838803a0800bb70066b480508b14a4002e080020b0161b8826c080015108004930308c1016e24717401ba5ee270003808002332d1700800409332eb00001880500803ad5007f188028dbacc8004e0805bf1004614803c27699c01440803c3500e7b482940800065034c44804a097fd0006408054f7001bd88032c771ac00040c576c0032,
  0x81b9eb0019fc80966f1630000a0a67dc001e085380005442adb8000202bc64003aaed4a0008cb76c98023a0800e71074f84803408360110000b4803c0800049080008303503500180802ce1019c8c80382ec214000408007c9017eec802c4ce574002e08006830376c880380ac4180004080112d012ae08050259480003c0801d9500824880400829a530006d8801808004e100ee38802a0269dc004208001078365808054080248500a548801808072e3002c28800cceb350000e08321070001e4805e082c0a7000498823a08041f9001aac8144082b60d00023480088fc1a4006646a62000461804a4015032da14036008016a900242481be0801db30c4d7880160803119015edc801e1733100084080096b010e4880386959c8000c080009708001eb0a028100340d6cc80002041d7c00123e2550001604a42400440800805003014801c0800f4300cbac8032,
  0x8015c10992c4802608792af000020808808000c5012e10806e08004eb4633fc8034080014b0171248036080038b0061e0803605ae34000e1cd968004c099b4000d208003cb10c1dc80f208e0a802a608014752e2c34801022b4a40042080006105bf6880480800137080016f035f89002008016450f2f98801008001156530888044080f233003970806a309f3c01f2a796e8006c0800095b14a40801e8b8bac002608152650004e88036080087102f8cc809608096fd00aca0806008137a1000160817210b9840192b88fa80032080d96d00445c800c115ec4006006f6c400248ae17c004681055801e608018eb04d6ac812c080010f0800133012ad50036038c2800080805273011108803ccf6ef000120ad0fc00900800e3b06e1c48042177d48001c0800e1d2a08108018048c0000b60802cad00536c806a08002ef0099c080788c9790017c95972801fe08273890006a48270,
  0x9a1e74000e0408a0006c0d57e8000a0800d0f30e75480784bc054026c080d99f006f348010a9b6e4000c08000a30800185045bdd005a08003a91c2000802c159458000a08004c101578c800e026de80028083f9e5000048814408003cb0056a081380800859228930800e314c84001e087fc5500009880be080305900c144805a2e4fe8000c080032b00c7b0812c0eebd800aa08bde95000064808a0803f7d0222b080480800b8d00d8408048080f7bd0022908052080150515ec4c808008016b50883f480dc0808c0b00075c81040800a49cd540480840868ca100002c80042111f4000601a7900092101cec00d20800125032078809a01aafc02c401be64007a080021d3482c8803a080391d00249c800608007ed001f388002080065302a3dc803c08011e7120a0c800c080043f3a8994826401b2e4002408022ed00b7ac8072080260f015cd08004076a58005c398ff001d4286bc8002e,
  0x80032b006f0480d001ca4c0002046e38000c144ef000120801633006eb480040838a1900072c801a3290b00094b833680072027edc00ba69b970001a09f214002408e38a300006480580217d400e008260d700021480d80800e216177dc827a0801bef12a2c0803208596890000ac803a080038b0348788008058e88000c1c5d40005408011c50094588508080062b002ec8801409a0227000020803a088bab70000b4800808006cd0112dc800c08020fb0fc29c800c09dce4007008073e500077480560800b6f0469608040026a60009608009eb0028bc8036289278007a0800727007ae48066033db800600840ee9000058802e246054009c08085d500099c81763b8348019805726800580822a800082c4d8800343f0570001e0801a05000d5c8036080016f0808c8808c0800d810071f08004080018d04c69880607f2ac8007201d0f40084,
  0x11df1001c2062ac4004c06345c00320a69f0001606f114004e08072670065b8802c08004b100b7d08054080009d08002331b873900400801a110012d8805a08009255a4af480200e575c002208001e7080024b053a910032080fa4300110c803c080335f00212c805a08004bd007be080289eb7100018080017fa7a06080061e4854003c08024790344dc800608d2a310000308030117090000c08ddc8008a08022e50a2e4c80e61a59b8032208cff4004e08749e7000048801a6601cc005208002811939808062080914500052480340800d8500495c803c0801d210b0784808a05cc58000c098c100288023ee0005408a40090000a88014080268f00125080240800b1105ebb8808e47994c0018b618c4004471dd0c006a08006f7c6df20805c8216f8001e,
]

theorem S0 : RSFrame.seg 52065368000000 52065368997020 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104414014501145514014551510455551554504555551554555554514515555455555555554514551555551555554511555555515515555555550415455555555551555555454555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065367991808 0x0 D0 7638 = true := by decide +kernel

theorem F : RSFrame.finOK 52065368000000 52065369000000 52065368997020 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104414014501145514014551510455551554504555551554555554514515555455555555554514551555551555554511555555515515555555550415455555555551555555454555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065368 * 1000000 ≤ n → n < 52065369 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065368000000 52065367991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065368 <= b) (hhi : b < 52065369) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065368 52065369 RSData.cov b hb hlo hhi
