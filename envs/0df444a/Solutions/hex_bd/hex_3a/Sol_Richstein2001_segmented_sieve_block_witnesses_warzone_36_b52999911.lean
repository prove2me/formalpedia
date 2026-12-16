-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999911
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:32.701459+00:00
-- url     : https://prove2.me/submissions/6f269b16-d2bc-4f41-99a7-70e99acef826

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999911. Every even n in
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
  0x100007121fc98800a46f86c00080801327229534800426b014000808006bb010d44800a09c258005a086b18b000024806c0849a09000384800c0c7f8c000204433000941bf108004825ddd8003203baa4000a080acf1002040804a08003d73d4e6c800608061130007a0803003b3c000068b17c40066080060781b758805808069c50005b8802c08000b308000e305ff61005a073c84056a02dc3802462984d4000408013910eda8c8006083304100007880a40801bc50188f080281d04600096080092b01adcc800e0800b57008468803c080a213001160800a08009f51b3c9c80f2791648000a6127a40018985adc0042081a9570005a0801e1889f4000c888144000224bd980042080139300323c8022080033b70338080601818c00020103780000a0811705000d74807a083b6270000688040039e280038080298f0c6218802408001c90481c09564,
  0x8029f30017b081c808000fb14128081d4080078d0155f88016086d12700009c80745e86ac000a0800c41575850802a080044939bc7c802a0800e3b0049f88062563a5c003a0800139012390802a080434f001bb4800c0814ee5000714803c051e3401a0080040f0985e4802a0b36d49000008803a080036d00684c803c08194210000b48026080052f0103a0801e080247902497c8004bcc43c000c5b9b24001eb335680018093348000c080436901c5c0809e080a6490007f480640801619004b6c80b604c45000dc080144d166ae8824c080124716d880802c0802333032e488070080ae61003198805617a0d400f40800d130da88c8012080070900ce10802008006c500437080e2069f3c008c082d359000154800a01ed200012025ee40054466f5c001a2fa860002408010af07dea880129cbefc00ba0800647013480807008000e903a020823008042430017c0831608000890ea024827e0801d21000ef88018,
  0x8005db00519082d8080183500112080a229a34c03240800e6b2c56f4805e936468001408011ef00511080160809985001be480362be5b8001208057b500042c80781313f40038080172302d994801008020e700fffc801e086444d0001f8805a0a5a5c003852c4fc01920800b93001390811a08004a300514c80420800cb500cc88806c080285d016a608084082058b0003e8800a08016eb0925a4803c099da4001e05ea10000c06fb2800245f1930001e049614007e08003d1015378803c0a30800024080430702e6f88008be51e800160803b89007ddc800e0800d8b001d208126093f8c00a601d118018c0801bbf0168f080c008040df001a7080240800f67002b08803e080078b0059ec81e403db3c0024080131900a71c80bc08024f7018104805e08061e10005e880bc080444b0018b08012080006d02c8c480060828747000100800a148f8c001e01f410017c14a1280054,
  0x4b78004dc0416d8010813f118002edd47d40062080026b02fc1880e491f550000c08016db000b48818c08034130004a0800a09d615300000c805c081b679000104801802efdc000a218d30004408007270b1958802810000b301ec18800c071fa0006c283968007e130fd4003c064efc0002080148d0590b08058083b401000060800214846c0046080ebb7000a5080180800de700126081da08005992fd72c80020a0b68054020fe28000608c478f000014802a080015b0259e8802e080150504fddc807207714800087f07d8003c0800445d4a580801e054e84000c081e9a90005bc80a802d9c40022081e97f0004f8806e08011590f56e4801c31827c001e081ec070000d8801a0805c7d017b6c8022020550000c081ac29000b8880600831bf100007880900800313318fd8801a08001756c6fc4805408004bd008cec801006ffcc00f208004cd1cae288094,
  0x1152b4001403b4ec00e212d38000ec0801b410269088208080013700ceb8802031b6880024083b02f0000d08024032978005e08025cf02904c803c6bf2440032080064125385080b808001190372c0809e0aecf4002a080013d080023b0584f100940801369025f08805a1514f4022a18e90002b808011fb0070d080ae080585b001744801e13c0e800100807ba1000e88802a054f0c00240808bf7000f6c801e08000ef080010f148501009008148630025e0801208003730088a480f8373e7c016c0802f6f0020f4818e01e1b800121a28ac000a042ba0003c0e0028003c08009071435b0801a08000d33dc23480460ca4100050080092b008d508006080531d00256c801607d62800c8080554f00068880420804f07001bac8004063654002a0f5238001e085ce1f00006c80780809301008244801e0c2ac000123ffb1c0006080116f106c50800e3e97bc003a,
  0x8000e308002770dec6d00c83c529c04920802f7501160080c4080006d552498801208001372164bc806c68dc9c0086080f035000290802202940c0006080035b005ee080260866bfb0001dc80b20adf700012524fdc002008001510a819c805a0800455bcbf88800408018ad007f5080260622040016083a31b00004880180801a05096e588002bd78740052056a0000140802ea501ea58802e02e0d4025a08008ad0e4e088250b68c38003c080121f1aead0800801fd60003c0a0438003a10b924000c0802831000d5c802c080263b002d4c80460664f800780804973003fd88012081241b00057c80200c3519f000004807e07140800300802b6d000598800608041ab00ad2c806443db74000671eff800b40806ff10003c0809608694a500021c8012080427300063083b0080033500ec50800a0800a3da81a3480120cc8580050080262904fbc880a008005bf05782880b63d0d440010,
  0x529fc001004257c01b808002ef07db54816616e3000374080cfb500021880604c9888007201b0c4002a080673f0005e080240916a8300002880160656c400da080033d007e68809008041e701c418806c080055d2b3000813208000830800097a0a45d00160c4950002c0800241436108801c0802e5b01a2e0806c6daad800120800a7500162c800e0800cc7001f28801c2c9d9000085f948000821dca0c000c5100cc003c080a805000f3c804e080071f023310807e08002ef04db44813253caf000480fc7e004040800e571d1a7880c036ce98001e067cc40006080098543db108066080038b01686480460800a97083748801808ac151000018802c08004e1031c10811a08136210019b4800a9faf38006266677c0018101c44003c58313c0006080024bcdac90802e07737c000608006f73bedb88066080e3270007a4807408009fd0ae29c813017e9140060,
  0x80012503924c805c11ffa4002e0800025456450800203523c00540803d21006bec800401c6140014080151f0267d4800a08007cf212c40804a080005303aea4808a0800397049e58801c08002d72b67a080060802e2d00cf9c80320800b031250b080122fdd54007807a5c40006082379b0003d080880800059113f408036161334003209c004f00001080180804fa50004c0808a0808cc500143c807245fc88000a7d559c000e08000a308000c50909c9002808001750382f88038020cf8003a0be3bc00b008009a901127c8096083f93d00014881d836a998017a080383500366c81e20800c2f0302f08078080208905758081f8092780b00001080e208019490036248066080079f02e50080066850d4005403aadc004214a5b8001822e618003202066c006608004eb08b4d880068f2eec0052d5c79800022016bc000a0800d3d001620806e08058f900c6f48018298834009c,
  0x8001517f6ebc80f0035174000c0825ef1000bec8006080529d00f4008034083a1cf000258807a08023c9000afc80060834fc300021880100e51e80050025598014a48c65c019802196401b00801f91001eac838a080009708000e519226100ac09924f300001880060800dfd002d6c80020801723008318802808077c50140288012075444000c3b5e0c00540800f47001d9480180800e7d09960c805a080013304faa080180807bb3001fb0806607584c003c08076f10020f48054099597f000024802008305050002bc8082080016f080032b015cc1003e0801459280cc4800a029df0003247eafc0066081b011000100804c127fc80012038214004a14d8b0006001aa1000640805c0f005e98808c0804de10036d080700804847000c30804820aba003681fdf90047208006490036cc801a0805efd0026f880480ac9b8005e03c00c00725ddd58003e069884002806bcc4003c,
  0x8034bb00065080160803dc10003fc8032ccefc0001c051ac800c205df2c0064035de4011014a0740096080091d47a470803a4af69400b0124d0c03ac022974000608539ff000048800e2a66a40010080398b0006b480060811261000e1080360b283c01820800565244000814e080e8930017c4801a0de2b0008a0cbf4400b80800f29006024803e4ab1b0004014ec50002c08558e500005880460806253000624809e08c162b000050801c054d9800680853db90000b8801636a22400240800053083f7c80a4080c7a500019c80120809e3300693880660806ee900038c812008070c700023c821a08006c5006b58814a08032c9008214831ea3d5c8001a045be40004080204d0055a4800208ae90b00002880ac080006103bd00803c02eea800a208040f70397d48042080179b015540802c24d418005823ca4800440800257116750802808010c10686a0806e,
  0x8001a300b63085020804bd9000abc803011baac00140801a03048ea4803c66efcc008a08051970006e8801e08057a9004fac800408002396316ec80320804a23001750801608ac10300002480320f73400036163f1c000a0800dc7030e40800c08005d126b3088008080134900185880361b20b400520800f0701f3c880420800049080017f0e5d950098241a0c00060807d390001e8802408234c100008080420800b6f005a6480940800f6b003d5c817c01fa2401742b979c04e61c6fb800f00801ec7005ff8807c2a86100024055188008cad64b0000608005ad0032b480480b82ec00460805a5b0184f8807808002e302b5a8801e080e045000bc4806604419000080808f230001c0802e080024100bdb480063efb0800245b5810005a075b34001e0f50a0000202642c001208048550113c8803a081651f00011480660800c77005028801208005651bc62480603646a400c2,
  0x8001af010fc8803208019930127ac803608db48004c08003f50f14d080740a370410000088058080c59b000d38801e08007db76a4fc8008080077900832c80160800d010070e0803c06c8e800021594f400240804a81003b9c80ee0800089026640800c54a5d8002a08005d5014cdc809801e7cc01440c476c014e08000c1080011b05da8104041ff5b8000c081662b0000e080520800e17151fec80060865e670000f080360800469060c54801801a01c00240802e0100057c81aa0801e4f0019c8804a080e537002ca4804e080010700da6880420806fcd00335c80180f617c003a080017b09b4608026059f44002857a10400367fcae8008c01d90000a203308c00b208273470000a8800c08001f31af940800e0819583000cac800c08039ef004cf4802203f76800187f4808000c1fab8000c876985001480800d133074a0804a08b115d000044801c1c596c019e0801da7001b188164,
  0x803cdf0022c8801802281801220cce8bd000004801c18531c00b40800ef9003804804408008e100c62c8078080340100083c80640801835002acc800208000130e86c081fe08002f500961480820809b4500a140803008002590061e08032b16fec006a080e5cf006948805002db4800d204d1a401de3f1cc8000c0800a3d1402b0802c9a7fd8008e0871f2300003c802608000611477f0807008000ad08004e102be3102c004c55000400867a6f000030801e08218930000fc8050087b1750000a4806408008330027cc803e08065a501211080b80800269030ae0803008002ab010800807e0807b4f004e24806e080071f012b1880460800c9500237c80d8c2bac40008080040708005ab006fed001c0275c40020080030100c0d4803008013f901bfbc812c3cdd2c007208006cd006bd8817208008db2777dc81700802ff5024434849e0801bef0014988004875ac00018c3ec7000380800971012be080340800ed502acd8801e08001df0128f48012,
  0x4ea1e400220800209016d1081220804e7903eb5481d206061803d4d8bf00004c08003473c4b7880980800503044eb880300800e4b00aac8800cacfb4000dc08003730dbb88804408003a108003ad00668100ee133ee4000247ffe0000413b31800360800c91002304802c0aeb540034080011980259c80185b3d34009208005db09a4a8800a08000c1166ca480360800cb9225738802c3c7c400028080158f006b708014080cc2b0001288028080243d001ed8801208000e901d2a481220806aa3000af0800453623800080823437000368809c080006b08002f502eb41008408029050223a88084080159b0080f0804603af1400c80bd37c02aa08004cd01ca4081169dbdfc00468f8698009e3964e4005a15470800660801639188dc482280801a510013ac800a65fc580024080098f0187e0803202ff440052080aa47000b5880a208011ef16ff748086080027703674880960800b2300c6948082,
  0x85265100003880060828b550000f4800aa62768001e0800d012f07848150080006b0418448068082bccf000184800a080bfe10001c8807808008cb1b0d688038080246700a448803a01c29c00b080ef2400160803a03042c4880de080089f5f307c8048087a947000024801a08068590030988054080041b021b208024080e02d006f6880a00805c4b00d458817c0c09e00018076eb0004c080345500949881ee27f3dc003c08000c501865c804208023350116c0801608a44fb00009c801a2998a0002e1d3754012c0801597004ee480140824b6f000934822c0801b2f08532c8098080e34d0055fc808a07e838001e0801a2f00ace481022f8f58004210c894002808024f700bb74802408054370327e48036080062b00c06080a803cf9000ce06fecc001004881c009608022db1402688102081af030000e4803eb6f278001e080993b00a01c8030080089b1549fc809c4ad77c00280802d1d06d65c8038,
  0x277e5400020267e800a602978400e0080189d02ede481440801fbb004abc802408005bf0a20f4801c08018e50b019c800608006c5002f888020498dd8008e080943f00552c802a087678005a810e4c001808023e3057234801a0801f0f000c108004846d08007edd670c02d8bf5a84039a08000b5025728801208007cd6a068c803e0801f01005378803a6d6a94002405b05c0006b4e94000120801cb5018e9480080814e1b00085c801608018770103208060882060019a01b664007e08006ad0bc2d0806a59a9fc002a080478300ece880421cc6d40020d5695c0066c42e78005a03371c00586d9ee40044080010f0a9234801608000c50c9360801808007e103f510800e0816add00013c807c02b6a4008a080247f00160880d41a312003e8068130004e080296f009894802c080158300140c806a08008830029b8800e042cf40012,
  0x277c0001c0e60e800260801a6b006a7c803407f1c4001a3595a0002208092b9007a7c8110252bfc005e0809521000180812c540918024001c9980038080040f155068807c1095c00008080059f004030808a090e24d00001480841bfb5404362217a8000c089130000c153018000808012fd00452880b426300000101bd020001a1fa95c0042052c88001802c42800060800c9500e024802808001510184d4809e080021d0f1520801e0bd9c4003408013931168a4801e08085a300168080180807f3d001650803833f86000480807d7700869083220836455000144800ea5bdd0000408003fd97342880120801c8101674c8018319f2c001208020a1010a70801a01e304002408179fb0026b4807e08005e7026ea880224e25a401d05e2cc4018008001c100b4ac806a08016e105e2c0800c08037f3018768804408045e30003e08112,
  0x11514800d00836e8d0002e883b00802e9d002cc880660e0a64003a08001614b63188012081039f001cd480840809c2300d7f4802004eff4000a029aa8003c053130006c08cdbe90000488006080540d0039b480145f243c001808044a10513dc81aa081ad4f000e80801608039bb001644801208017b30009f080180225000014080019908007f700d8890060bbcd6800b80800907115fc88002080060d05a52c801e080056500c2988058cc4c0800600d2318001a0804cf1020b04804208033c10044c0807602829c0018080d375007c5c803c0449dc004e0801ca30d13d0802a080003b05edf48012617bc8021004c188026c16556000b808695dd000210815c08000f101150881e00d9d28004e0814fad002e4480500800a57004c0c804808110bd0007e481080816a1b0004848010086c7c000c17835c00020403a0004e08122ad00070c805a2e63d0002408031210005188024,
  0x82c43700029c80102c822400b601d4c8001e080a793001f3c802e1e3360002008231c50000a080940801e2b024fa8807a0800dc701999c802813dcc40002080010117e7508030080006706833080544b3ff8004e080025f08005ad0067cd001008005cfaef534801a082fb8d000188800408009d9004b30801aa52edc0078080031d01e11c801209b76800b402b78000123f7a8c004e08da89700004080100804a41000a2082d80802b3100097081740801f0d0031e8803605984c00c008003df003dcc801e1ba12000042951e8009e1c264c0010081250500051c805c1c65740078081b5e100008c801e023e8800c6087c0400b4845bf4000a0808b0d007a7080840836fc5000078807808001512671688048080092500ac98806e0890ee900003480100800fef2769848054080029364809c8048086b7d900018c803c08026d50006248030080056573ed14800608009230229508002062f0c00d2,
  0x1bb8800a20800e4b02fc4c800cbef92c00f00818f3b000f9c804e08005c9007da08014080052f025af8800408070ed000270806001c4d000720801ff30379d4802c0815b77000fc48016080010f075dc880022d92b40082261cc000381929700660080010d018d3080de62639c0010935dfc00780e5dc40020addff400120800ac105c42080228b6b84000808002dd0dc3848082080004708007e10435a9003e1f4dc4001c0c2c040018080217d003bac8018028af40018080fe57001c2c80480804c0d00d25480360800209aac0e88068080783d001178800c08030df00bda08042081da9d000104802a03ba08006408017b9010140806c080815f0007f88014080060d09ca40801c033078003c67ef90005c0800a8501e488800a17334c000e13c9180046164b5c003c0802ec1002e44805489e40404800800b93101544819208002775ae4a8813e0828d5d000c6c802c,
  0x8170bf0000e8802e0801fff000fb48012080eef1004f68805a12669c00420815fa1000a20801808033ad004a708024036f180044029020000a080305b001164802a375d08006e17a8fc03e2080063d08f418800c080000b15c0c0801408029a7011788805802f688000625329c00121fbd38001a0800bc3001c1c804208002693cf200806c0800d81039cc8801256953c0004080d979002514803c080111501257c803877115400760800acf00379880aa646cc4001031938c00120800e3502a27080840814c1d000108800e17032400640800a4902b80c8222136260009c080c43300034880c80a2b98046e0bc2d95000004807c04326c015852c2dc0006047488000408066890030008038cbbff000160887ac00260f7a78003c08000df0696208048082646d0001908004048978007e08000b3079e3c800878b17400360813847000130804c,
  0x64d558003c080912700b2f080120800af10a5334800a044b3800140801b6b002cb0805208058c70012248048081894100239480f60719d0015e080338302141c807c631bb4002408002bd14634c802a0800e9501bcc0801a0804a89000a0c80880800c6d093444834e08045c700852080080800407004f30803c05ff38000601d4a4004e1ab2700084c81cb8001c091317d0000308042080299b01f224802008007ed024c5c803a08007510b03b880a203285c003c3dad9c019a4cce58001c080016f080060d01bcf1006e036a0c002408012471cca2c80404254cc00380800c4108896c802232fe9800f2080030508005fb006b6d00960801591002198802a08021b30ac63c805a046ae004f20800b65072d348028023d24000e080235908b9f080a60803c3500078c800c0800301939c0c80a20800af100175880240803daf020fa08036082fb5500069c80742b28e40010080033500f2f4801408002dd0096448096,
  0x1b93401244b3b4c0050c1258c00469a2540002a3406140024080e6110003e4801a01c210001e273d9c004eda36c8003008003356266788028668208007808000e510a478803062ff58002c0802501001240800a080057700ff9c80840b9cc4006c080159b0023348078086d42100020481fe0800943027c60833c081d8b5000528802c080018508002ef0613d100185edce0004208013f9016f7c80460da0100056a64834001210330000c08351800220cb274000d81905f000300814be7000c90801449502800242cb840002e08002330cd2e48044b9423c00040803b53001adc800c0800089080015b36f6fd003601d610000204973c002278715800b408017412ab6a08062080340f00068c80060800313063af085aa0802a4f00b304801808005ab0f015c802a2a40f8000e068a34000c2607dc00360db45800a8,
  0x377670002c05a1e8002208247ab0006b480241cd0ac0060080006d03b75480680333dc00d00804bad000594809203d268013c0804b430007e0824c08025b101a4a8845e4a2c84007c0809c2f0002c4801408076b7008d948072030878004614a684000e0de7a0001608007cd1de074807e08000b508002590a552900360806641002d2480421117c8009e089b5f9000034801e08003fb00391080480a6400003408001e790c258801e1932fc003202aa1800121cb95c0012080d1d50065f080186b0380012008810ef00014081c005a9c0001a080836f00e11c804618e40000860800bcf00209c802e080144500979880060802363004efc803c1ebf040008149b84007c081bd9d000dec8066020040023008006fb05d9e083308e37800096048e2c0054080c7630014248004c181a4000e3294f800640803d8500fcc080b626d1f40090,
  0x8048cd009f6c8018dd2fec00083547c400be080016708002d7038f41000e0810a8f000574803008099170026bc80166d98d80024453b700044088f0b90000688016080472f01638c801e253aa0008a080010108001b11d9a25007e0804db302e5f0806c0800481062118803808006f701dc38804608439550000fc802a080030101a0b8800c6539d0000603e46c0042180000767848080c803b4b000540853a19000058800a080095500270c80b408008bf001d0480200804ac301e3348108321bd4008a066068001c0801db30024908020080be79000fb080640807cdb0003d8855a25bd1c030003cab4001251d7f0000a08010b100cc6c80067f815000243c7c38001801d1d8001e081136500084c80ec08013f328d17480180800347014404807c08007ed0221948006080157d0039908014080e1d1002438807e05206c001801e2fc001e08000676f84a080180800dd3001fd0805e08128050002c48012,
  0x812f8f00062480560800aab003020803a58b38400a4080157d01f084806a083326f0002708014069128004c581af00026083541f000134804208000c101a2008004083208004408006f101bdf080760293f400060802b3100d038804e30165c002a2768280078084559b00019880240800bdd001b308084080044f0076f8803c080326b0197708096080038f134c348012035e8001ac3e7d480226080049d0dd6c4807a080003d080014b10dc6900723b23f40178080040f2e30748162029c100056082037700080c800c0e6174003050b52c007057201c004261cab80002080065302501c80180824be1000efc81020807fcf000b30800a0800259010494801a08003df00dc48800a082e4cb000414804806b88c002a04acd00008086890b000140809401b318003e080004303e4048046080bb3d0004b080f20e7b540006080bd17000560832a398464037208013270049488076,
  0x8c23e0000603858c0036086d780038ab22b800300802a5f0079a880100801069056a78801a0810799000a1c801808089cf0019cc805a08030a904dc2080224c0434003208032ed02aa2880c4c2ceb0000206c0ac06d85d4004004626d1500080080092f0046f08018080102b004d0080041c57f8002a0825b4700030c800208005030855e080700801025008f4080180800185020610801813c1a000f6038154006608046b10056b8808c080614b018a1080220505a4002c0801cc907b7cc80160377580030080856f0006d8800c08130910004b080020bea44003045f04c001213bf880042066ba400781333c400b40bd01403fc08005c9bdf7848276a9d308009008000e508001cf059c49002818ec58002a1000209007cec8036087108007e08315cb0001a4800c0b8644003c01d0dc002608056d500640080940802231095c888006,
  0x80018501398080f0b368e000268a47ec00120969319000010803c0a0426f0000088066135d6c0090080667d005dec800a2ddcf800060800f95037cbc8032080010728ead880e40a7480004c08002b3080031d01642901220811183001abc838e08007eb00efe88024049d40003c0800b650181c8800e0a151c0006080295d0006e0801608015c510122c806c021bc401340801a17013bc4810819853c004c0807fc3008e8c800208000832e93e8805408f0600118082a997000630806c0800a97015be8808c03c4c000107d68e000064ebc34007e08000590885188020268e38001e0800bcb01e02c804e3f4a800018080487904a3f0806c10ddb80070080123700edd8800e08bbac006006c07400d0d4d4bc04bc080022d007c44814a44f910000e084443700047c801008013673a995c80265943080010080079d176d7880020800097080043f02240d00b2079b0000f0,
  0x1bffc009802b9f4005e08005570358f8803ca33ad0000637b084001a08002930598d0800a42129c001e0802597015ea0800e153e44001c0842ac00620abab8004e08042c500f0048022081088b0003788008080016f1c671880280800da3001248807a08035dd02b8d48028080adc300018c80668c5c9800080428980010080a3e70067c880b6080285b001fcc8046081437b0002d080da5a2e84000630d1f00012078a040048081ad130000bc816636a5300074085501f00005880720c2521f00000480063aa998004601cf2c000608a900f000060804a080022301a8e4800c01fc34008e01f3f80084080300d00123081d0080380b002ed0802a0915dc006408014453723b481b6080b053000228830e672514002276fc38001208000ad08000c718a2e5007a081381100071080f4080112d114b888024c44c400032088b8c00540c6604009a,
  0x800e095a2890803c89fe580012080436900053c8004468b1c0006081237f00096080180b03d0000804dba001420548c4001a1e66f8009688124c008e0800fa10aa3a0803c023f58000c21ae90004e080013906bff480b608001cf00866886de080134322c21480120808785002468803408003e50ca140800c08003d7043c988026080357d000524803c1b368c007007f1f40018080030500efdc805a08002ef0622e081b8a6a2100048080002b083860803008000ad08000d30154c10004080832100283880120800133029874800c4c38840008080480b00148c80040800c256c8ab48030020a24003c0808eaf00132c8030080045504239c80120c4e48003691ce8400140afda400160800095080059f01c4290012b07c9c0042080013d7ad4e0802015496000160b0afc0038054ae40046080017f08002d700ec89002c089cf830000e082320cf5640348080782500150c806c,
  0x3624000ea081523b0012248038080240501b65c810c080023909227480140809f730008bc800a03cd3800022d64dc0012287600000c08480070002a8815c08105a10008f080f00800905001a308018080064d0c24e0808e01bf8400628f0b4001960d12140020022fc400460800cb32a1db880da08b2c402e60978d800d20b21c4000c1a69340006080007f245a00800e0bf5c210000048010b91ce4000e08586fd000058805810e618003e0808231001d3c807031107c00e40eb11c01320808ad700e490807a082742700008c801c080022347865c800230a840001e080028103cadc8036080052f00ee78803c03e56000a6080244300c1d4827e0787e804e603b354000a0801fe7004068801e08030910006b4800608068e100171080420ed0b4002606b2a000525872ec001a08a7e9d00002880280804bd9003f48807a02b924005a,
  0x8002830af458802c080a76b00c3808028080243d10c410800608017cb08193c801220fa000170a4f060007c0ad478005039387802340801345004ee080de2f9b1c0022550260000e08015670bf8b48082ab9600005a080d943000ffc801a0336b8001c06246000e62a051400a20c20f000360805b3d003fbc800c09362a1000014801828990400225461f8001e0800599025cbc80ea08032750006d881980800a1f004c6881ac029bc001240800acf005118800208000a7080028d09ef2d00b208438490000f080200816cdf00017080ca03d43400140e36a4002208007e100b8508006b04abc0050349a0c005a08047050017508024092eebb000028816008004cf13ebb88132080109d00561c80240800a57110cf4805a080fabb0032b8805602de74000c08092f300028c804e0803e0f04a678802a08140830000f48030d95bd4001e08017c921c3e88208081ed6700016880b4,
  0x80305b0017d0805603286c001008000615fb02c8432054a20000608002e7089c4c805010c91c0084044ecc00a003527400020ce03800b80800bb710636880420a9f73500000c823408032d101245c80020249c8001e04813400c6080654b0029c080240806ef901a128807e08002c5011314802208009c7b6e728806208018ad0dde94804e0800c95019e88803a01dbec002c2b360c001e0e1950000c08014e7218968804c0afaa0006c08005110078488018080dded000a68809c0512a0005c080043f0c95688072080532300200c82680800095107d548012085597b000030803e080055d012b9c801e0324880076080085f01410c8018088a479000054803012d6bc007a080028100ce98813208029ab00311c81ae0804eaf0010388054080096b001bc080021be18c002205b938000608014710bb6a480c808086750045ac801005baf4002a0800b150024d880260aaa140022,
  0x8000ad080014b040a510040486870001a93a0b40022080079f0658c880e6056b0400ca27f0d803c008001cd00bbf8818e080221b03ce448016081a8b70004b081e26c11d4001208361250000c880ca068cdc006208009f7001db08012080173300145c802e2054d0000808000a301d260801008001a302f640800e081545d0000bc803a081171d000870800ec5ee4c001e067af8002225b9cc0048080061f068b14806e0803661021778801c0800fb503c150801e0804879000f6c835c09c55c02fe01a280001808008dd121ad0801a5fdac400587d19fc002608028f7000be0805a080100f01a234800cd8ac5400c6080824f00ffc8800a081189d00021c809008025ab10dbec81140545c4000208000e9080041902ff9900123c3c64006c0804273049c0c801e0a6ff53000010804823c9e00018080156501451080120800623002efc800a01af28000208055fd0281bc806a080000d0800095156c6100a8,
  0x8098dd00d23c803608017c9011280800608000b5080013d30daf5001e0622c8008a0806c91000ffc80aa25fc3002f203513c000208055b700035880100801525027fd88066093464b00000c806008007c9002d24809c080b01b0039b4840408006bb00cd94801e01dbc00016080095900bd3c80145b61cc00120b6406300000880d008029d70016f8800c0807e2f0027f08024100002f080005318fd990014b0e8a0001e0801c4b06084480c00803d6f00d12480180802ba50096f4800434ea44009c020ebc000608008ad576f4880a40804faf000ee0804608003770047dc80a4080050b028c548046a8abc00302dd7c74049e0801e7109e20080540800d8120bbf88058084f873000048807a08000c503f11c8018080092b0742e480d208001fd2d356080c419acb80014429350001e081330f0006948006c003c80016080082184291c8030080013910fdc480480804729005e2c801e3669f0001208031270329c4800c08ff2450000248002,
  0x2ae34006064332c00e4110604011a0883a1f00016880200284f800820834e490000fc802608002c50276c880d60851ce90000fc8026b410d000301f6490006408000a77884a880320800acf009164804e054d78023a0803fdd00049480d6485538006010d7a8024002809800b408000594890c080541bfdf800380804fd901e78880245ec9a000122b63ac000408005d10059f4803e6a14c80006080297500242c8028a42734000223e3e800480801f67001c58801205606c00660817627000508813008c41801e2080025700c3648046080ff85004308803c08248b90002d0817608014e3007d0c816208009d91b980081e6082ef3f0003dc8018043aa40052080059301a220800e05ab9c00ba0fccb0003a080458f01e33c802a0800125080022300c3790026285cec002ea270e00056080094f04c39c8022c7359000066dee1c003c,
  0x100009725e9f0803065bf50006608002950407048188122f8400e20800cb3002f1084dc031328000a0801d7500150c800c080e629001adc809c77e1c400183f411c00240da46c001408148af002d8c8048080033d004dcc807e01b0c8006a080033b0800409004ced018c031434000c0e2c1400200802a730280ac805408051170006bc8072080d0150021f8800c072b200024385ce800360bd4ae5000004804002a6b40002031d08003665f62c000a080417b000f18800603474c0020080130702988480420815601000158802a80c834004008000f13d715480900800e6b009414801e10735800b40801237135e40812e08011d11c0da480e80803daf00647482d21074b00022080bc410001bc808c55a69c00180813c790010dc80f6805b5801f8034e2800300800dc71afc98801c0815b69002790801a01d7bc0058080454101af64800608000251170008006,
  0x93881002800800db7001350801208015b523a384816a86fcc800160800f5b00479480064c89c000328a0d04006c08016f9003484800c04211c00460800a3135c820810208046e50014f480cc085fe99000054806207dc80005a0809f430036c4801c08089390007a4804a673700002a27e6b4001e01cdf000ee6b105401b664d0e80048049fc802e2080230900189c805a058f20001299e94c005610f730002e080215b05c724800e086fb2300006880240803e3304399080a83466c000420cc43f3000004805a080119b049cd8809a080efb3002a3c803e080063d00ea38803640b454001cc07c7400440800bfb1b0f44810e16265000ae08049df003cbc80580804705019c74801a0358700090080065b0062b0803c2d0db800060800d8d0023bc8006080100f063be0803608007d300a91c8004080588d0073a480140804ed100803c801020000073d6434802a,
  0x2718d400821f26d800a801c30800f02cd5e800361a8674009204487800ac251ac001c4100002937eb0880ba046bec02260800fd90086588032085f65f00004c800c0349540076051a50000e22972c002a080044317dbe0801c074f28009c080416500399080245cc0b8001a08cb4a100001480180803afd00679c804608076df00cbb8801808000a308000a705d6a9002a38859c00d41aac140016080078d01e2a0801201c6a400020247b800100800e8010e156d14011008033a300087481fc08eb19b00003c8044080019908002a1016fb5000a0809d3d001ed8801a57ea1400220800fef0014d0801808001a516872080440801ae300c9b8801204c99c00340801acf094674801208003df022f68802a27cd74008a08061b500ad40801408395d10001e8802243a5d402b40801871029cec80060451a0005e14f6ac007408456e30000648066,
  0x776e4400260800e3b0099c881060800d6902d9e480cc08002d79260c48014025c7c004003fc0c003e08026c900f94080240801933001f188036096c4c005804b8f40032aba2c8001e4318fc00960800af30acc30809401c09800200407a8018c080001741b03080520800191087a14802c0800f670891bc803c080349d028a5c807e08025cf0013608018026bf0005808a2b450000c080508667a00010080ba0d00030080cc0805aa100028880a8080003db18c58801408221bd0005f081da04f46c021a0800463007cf880780800a81012be880d40804451007010825c08004bd01e82880420803f5900063c802608121b1000b4880068d0c7400f620aef0001820a1400034134598001e09c4140014080044f12193480be0800517002e68808008006ad01ed1880e80e08f80054022200005408c50800140807a57000dd0800a08000b501c77c800e080004308fb008012,
  0x800f67000ed0802a0800175080055701ea15001e080044f0565e0802c47852802f4080013d028be081f647fe2c0006041b3800924bde2c001208024410216a080880800061192c9082527a00ac00de080175d0131d080140800c0b4c71688022713f94000e5fc098003ac5d474004843a67c002608010fd0089f88040b2de08004a08077f30026cc8010051da400560e0b2800343ba390003808c0f13000020809c080092f085bf8804e032a2c001608112f90007e0800e0800b930e3eac80540800ce3005e6480ba07e5d8008e0808cb1001dc4816a28a6d801de0800af10c9a2c802a0800e6b0082088038095fa8000c6753e0000c0801b6502007880125a058c001808056830098fc803a08018d1021000800808002ef064730801e16bfac0004087e55100006c8008066764001e0803cbf000ee080300b090000580801f49008910842008ffbab000030801e,
  0x24455001f2673c9c00a609cde0006808019ab05a590818615d49c00484a6dd4001c08630c5000024800c0804751001d4c800c0224f4000c098acc0024080064700c42c804e0801669197730801a0810aff000944802e08017b30030c080660800f6b02f34c803e08020b102d9b8804e351734004e08326530008c0808e0800e2101164c808a08002330ef1f080a4110c18011808ade2d000018801816f7b8048ed6807400c40807f8700fec48030b3412c0060029db400562b61c8003c1e898000400800943003f0080180e71b00020080205f004c9080f0088b04f000050800408148df001a88813a60d57c0022080041b008af0804808002c51330e080443e13c8010c0800061053340805008001bb67fca0800c08034810325a88030061148001608028bd00063c803c17af9c007e080394d00418880840801327000f00804e08004191bba24801a08011d100ab508040,
  0x8001cd050f28800c08001510154b0801e0801ab9004cd48006080050911827880140808ce9000e20802e080024b0144cc802488ef3c00140b048c001208006651d17f0802401e8a8004008000e302b42880247f35600120080138700f420806e0810127002f74804821cb3c001c08157c001a080101f02d3288046080128f00d35c80b4c0fda4004a0804bd9017d8081240805ea500bd78810e089dcc007211ecc80014080112d080dd080400860553000030860008049730344108038578620000408013ff000c18800c03390000020808af5000484800609463000100823f770001b0801a4fc25c00129589e8005a0840d4b000074801808041f302ee2c803c04e8ec0006b03f30001e103bec000aa8bac0002a08005f315b9048008081208b00025c80de0801319191860802a0811a73000fd483fa033018003209c3740004099b7c900000c809c033aa40032,
  0x26e0bc00de0801ff311e1b8803216a99c001e0801b230744e880060804831001bd480160812763000d2080f8100030001008374f3000750806808197cf0003408108082f7b300011081240294d800e6080899b001a44800a081d8610000d88090057588006e1375dc005e6582300242083e507000424812405f3c400321672a00034080403f000858810432fb1000580800a39004f8080de081675d000c3c80da08017230e07d080be0e070c0008080052700b98c800408002ef017604800e0800599157960801608039a7005154803c080d8cd000834800c080eb6f003bdc805a0801cc91bf33080140807939000f6880c408000e9080044503f3c1006608054410004ec805a0800c890d50c0800808002651eabd0802edc1d6c00440218d40042080e29d0007b8801e04a14c00360803ea100bda08066080bb91008c2c8288136b94056a08007db029b70809617ee8c007008096cb00c4a48018023f1c0006,
  0x83a747000054811c02cf2c02ac06f88c026a08161e7001270800a080036d0049d480120400980006080293f0318cc8096080003d08006170408010030117de000a27d4fb4000e083390d0005c0802a051f2c0040080122913e81c801e0800a810018908024080475d004f3880140b2340004e08668210000448082080b8750002a080060800c7719f05c806c3dca1c004e0ee0200014080044f067408802816c038007a080040f032114801608001e70725588044288080002a343e2c002e0801bd7066d50808c25875800160800151080034701a065006c080001f08000352caf25012cb38cec05b20e497800f608026810111e4800e298e10002408014b700ef68801c0c57f00008080009708002231e4421002a0805cd1002b6c807689ec20003e1ce7840066045298007c16cb60003e0800d8d3d7c8c8012080003b08954080240ac435f0000088006238f3400ac09d8540030,
  0x8001cf120ae0802401b228002403b010001e0809103010eb4800249dab0009c077368000c0807a230026c0805208004d500b4248030024d740030080b03f000bc48084295a0400441b7e940010080b7a90056948018080733d0058ec84dc2d263c00102d5b5c014601b20800180800119016fb8808e0baa2c00260801e6d090800802a1a05040066083222d0008e080782b9790003408047cb03556880120dd5440024ac046400548bc17c001408069c1001334801608f6a0006003246000180800871353eb080085996e00082032e5c0024080068315bc1c803e02f5a800042ec0b000b408003b30045a8806208024d702098c822287b8a00118080050300c69080241b3c78001a080006108002930d4f6d003a6db0c0000614264400080b6bcc000a61845000020e0d7c004008043e1000c0c809c,
  0x7b6140010081180d0022ec802c0800985001d148054080485b00a7ec807816444c010e717128001801f678002a0e3e3c007c092286f00002480d8081b2a7001f148026c63460000c727898001e08057e5000a9c80429c8df8001e0800f5314341c80580a26bdd00000c8266080634100031081e6080015b00d24c842a08003a90b6370806e0801345000cac802e0800fef144a3880440800fa300df1080b802028000145953180030daaae80022080199300e30480061ae1b80014081c987001b8080520e4b94001ad4a218001608174eb0000b4801408003ad197bfc8016916038003240a7d4008a0520d0009a01eeac02e4452174030a08003ad064020804e6933cc008c589f6c005a0513380016080e39f00080480020805c4b02969881020804e6700237480306c956c005208005fb0d6200800608004b1005dcc80ec0807ba90041bc805e,
  0x2d870001e0801e6d000ce4804a082347100022080604be060000a08002a500954c8014c785bc00582fc6f400560802a1d00144880c6091cdc003c02bdec011803ae84030e08004ff03579882560962e1d000024800208005d50cb578801009d9680008080077300437880101cd2f80086081159d0013b4800c9713b400701a4c0c00300e16cc001402a634000ab97cd8002c27788000a80c469000060230a40016032a78001e080271708127c803c080d7b300012c8020080294701bacc803a02d0f0009e91b88400a608001b103c94880c23feb040010080dbf70002f480f008203b3000abc84d401cc8c000c08001f300aca480f008044db003aa4807a0800d4f15bcf0801e080157f0279a4800602ac88005e0800779003e4c80ae02ceb00038306ee0001008000e9083400801408a22cf0000288004200000d3a527080e6,
  0x84e27700033c800e0801d3f000c20804c0801a2d007b7880ce080128f02bb7480288404a4011601ec10012c0d3a38029e0800059117fe4800c0b5a7c002a08010f3005970806619757400080802615000ebc8058080244d06b5bc806210000c10acde0800642d214004e637fe800100800a39026e68803608006ad06d92c80501bfdc4003006142c003415312c0002080047f72d100804608000e9080035907067500421f10d000da3dbed4007c0ae06c0060080349d014fac80ec0c9335500000480be0d4010058228544400a40800d3d0edbec809c09f56c007e08002bd00b9f0800a08000e9cadfdc803246d6d8000c05ce60003c0b085a50000088030080ec690070588028173b08004e024aec00240967df500000c800668fe980050070dc8001e08d7ac010c0806a4b002c64800c03d46400080512b400fc1042940082,
  0x29f2fc03c4080021d007eb480081126e4001208005d102b598800a282f6c00361d7eb8003008aa7d9000018804808328c10002288014022750009a0801567004df48014795304001004a00400240802285020544804e082e78300015080020802ce10018ec8016080c4910018c0809c01afe80038080163d0d05b8803c08069e3005ae0807802b3d002e0081509b0011d084e0080075700fdb0805c080042d2b1218802a08014990109ac80ac0800b1b00219c803004bccc00120800593002aa8801201ce9c000e080aa5d004ce880160844cb70004d4800881106c005806a37400200811ea300016c800611f9f000ea08000951a54ec802a09162800100874ad9000078800c1daa50000c4fdad80014be4050001808000490f040080246250780012d277fc0030081dba300010480520806be1000c908188dcb580022c08308b90009d88014091f000022,
  0x2f01cc0092083bfdb00008080be08f4043000024813a0803f8b001d3080c60800061080028302b715003401e72c00300800ef903305480362ce590001805baa0012c080042d00b208800e080079d04e844801c035afc000c084b4c008a0839a6f000258800c100001dba573080480812be3000420801e02f8ec000e080cb630045c8800a3cac5c002008260f50003d480ae0200980028081e1070008b883c809f10d700000880e408043390093d080122a517c00280807f5b00777c8066080015d00d4d08098207500002e51c99c00020800a3900d2a08040080023b0b1ae080d80e3fd0000e01b16c0024235a3c003403afec00d40c1891500000482b20b2c1cd000008813c0800443360ba0800802f5700052109884002a0808f53000c4880560800223031c4c804c797b2c001e0804cf10038e880440805bf3027a30801c0802c2f00061880cc0ff84000307378e0009e,
  0x774bc000a02be9000300802875003390803008004270068d082fc124958000c0805197035c6080100803599000780804ec19b5400d408026ef0c7b64802a0800a21003ad880a62c9e8c00062a051000307a0af0003c0800833375a688030080001d08001150abd39000c080106901e9c08024080ae8b008b9880200819457000cf8804e02f674010e4800002b7c2e6c17e1f073402c606b1e800342f4a5000420800a97005cf4803608008ef008ee080020aa624002e0801541234240800210d89c000c0805db900165480f608799090000c880540bad30003010004550042d0802e0838e9d0000fc80482d31ec008a2f75d000c067b510017c0805ddd006748804602f5bc012ec62d50006a412a34007a0800463b7f778800407428000381b97700034033b28005c6989f00030080038f0c5cf081741fe328037ecc6bfc0004,
  0x5a4940040a77fb400500936dc004c032454000c9e84dc0036683d90001a2dfbcc00401f4b44039e08006b9028dc080a0080042d04038080024c40ec00060800a9f003290805e0800337021bdc80f60fcf4800a4080213502e880815a0801e3d00fd4480240b388c0056083d2af0002a8803022dd580006089f9dd0000a4800a024b2800060accec001204e3a80038080775f0042f8805408005a70028d0806408063ef01bd38802c0a697cb0000108016082e11d000984812c0396e40038081b6eb0000dc803c082faef00085c803002fe3c0052c1cc80009e24e2c4035e080001d08000c1904639006e0fb6bc0004be06d4000e0800d69001ca8802e72b3dc000808000d3080074b0110cd006a0803e1101a178808c080024b24ee3081920325dc01ce0800f5b0030b081cc9b4708001a18550c006a0800d8d002d3080080801e0b001340801e,
  0x28ba0004e22f8bc0084080024b01d5cc806a0e9e68002a080c1450016bc8026080768b000508804201d19400ba029f9000720247c40004081a5eb000204803ea405d8000407d3a00012b51d5400660c15f0002c1091980082080006d080010d14b6ed0066080015d04b258803625581c00140230ec006a080087117c0a085900800a134624c0801c08004bd08a1988186654d2c003c09a264900000c8048080059305e0bc80425b5630008a0800be90f8634804a53dc380012080d565000b54806606de68002a08000b501bb6c800683489800d002bed8002c2bfd80002e04ce0c0054080ca9d0028bc8024080085f014094800e0800c5b00ce48800c02ea0000280377700038080013d0503c0805a0800cb900dd2c83820d33980050080279b0006c880220800481332f1c80922310800010929ee000c808169570018508072,
  0x790a3800d8080078d0061e8800c01c070000487c1f8008a8a95f4001e8a3348000847ea7800160804cf300104480960800fd313ae5080600808143000e7080d4080092b00fb1881a208000b308196c80b6080036d01b69880040801ee30012f080060803eff00102c803e62b918000c13f670002e08882400147e03ec001c080093500606c8074080033d0eede4811e0800c0b002c108356081577b000f9480900800251007c548046284388002408003b300c9f08056080161b029f5480fc0535e4001221879800465862cc0014055d84004e7c02c8002e0271bc008a081e7610001c8803c0412b0001e0303fc00420816ba90003f08066080a511007044804e08001af04b018802a081d827000564803e14f2780088ada5b80036080473900042c818e08349cf00014082bc4f5588023a0801c730735b4802c030fdc00460802e0d0008108008,
  0xc28d4006293d0a800460c1134005c65d82400220804801001230801808006470edba0807e088736d0000fc80d4080008b1fd6b4800abea4d8000cb0c01000300801727032eb0800808008a5007960806a0ad97c00240800061079dc4800891c1ec002a01aea00004080092f0cc6a8800e081437b00111480d60802803003db080620b020c064c080026512a6448008028b04004008013d9003924800e200348000c0f8e30001237d55400280829567000174800e080016f028060800639be7c003c08016db0044cc80100809d9f00020480720ccc4800aa32bad4020430c28400100804273000a8c8012080017b17bcf8801803526800140800517067ae0801079fb00002a0800d790dd61c8066af962000982b6090004004a07000548845f801a60e9be402260801567197eb08024080b6db006f18806c081a11d000090811c,
  0x83276b00019880980805045009c68862a10db6c0048021c8c007208006792a421080040803ec9057108801e876fe4002a1a1918001825f3980024080add50001e080127e063c00501280740082066018000e573c14001c080169f1c89b48066081e79300067880500802e39002a38804608072d901a10c800208135af00275880106a4e38005408022670509408056080096b00224c80960800fb31cbf88808a08005e708006a1003b2d000a01d7c00006080a81d0001ec806008000f100fb04805a0800685173f40805a050ba4005a08003d70aa11880cc080075502c7c0802c0801e1700a44880fc0817821000af08028c048600048080161b007230808a08002cf0102fc83740800557040f64822e0812f77003b08803a080025120f904802a08000d30800151039ab1000c184878000e01f58c003c082338f000224804202c3c0005a1c25d400be91a49000140806053004f78800a080ea4d001a94803c,
  0xa4d06d00000c8072080006108002c5174f0100b008000b50784a0800a080058f0ac5548126080050b0132c0807e0800dfd0ce124800e0a7618007208845d7000074801608005c9031848801a0799b4002202aa20002603701c001c08000ef2fb8cc80cc08004070f303c803208005f308006a30025a1001e285ac4014403a30c000a82fc6800ae036654007a08003290144e8808a9b380c001008002bd25059c801804008c00620316f0039c0f44a801320800cb30892c4803a0803d3f0659408036080038b02d084802a08000430800209036001001208006bb247ac4802a080aa8000604e804002628a17000040221e8008c738a900028160d40008a080044f1752b4807807fa1c003c0caecc0090062d84005006bf240042535700006608000e97a03a48064150d2c006e01bb300046080bb6d007d0480aa04e3100028080645d001ce0809c,
  0x80429d002f3c8010080037724c2f48014038254002a08016b5041d9881308bfea800080aca93100000882fa43eb14001c08003df004f2c803c08003f5017d6c82d80806c2b003aac822808005290227e480ba080055100c04080160806727009b64806208003050837b080460c38dc001e01fcc800240802d4d001d4080126ab09c00200aab34001e0800355065b60803c8a2f680076704844004e082b1770001e08050080009508000b302cb010016080074b007c44802008001cd080023300e285006cb18b84006a081dc1b0004c8800c02b89000c6080913300042c81b8111bd40024099bfc00100804577007f44801808022db00243c8042080f4130015188030626bf80096080766300e55c85341da90c0120dd1d5c00020800071100b808004081972f0003d8800e1a09740078081946900089c802e8a8bb0003808072250038e0801e394f54002a020bd0000c02f518000a,
  0x29d22c05e006af5c00080cfd54000a08001071e8088802a07cfd400084e777400884d2584000e080151700233880060804e3d00400c8004080015d01788c8062083aa9f00032080340806065007a2880060cc8c4007208007eb006d98801e03954c0044080ad5d00c45480520823c590008a0800608323530004d4805a0998a000187a8350001a080184903d8f4801e0821eab0001008042080051b02061480be0804f850027008008080189d00493080460800a610535ec800825f81400700800bfb00cb948092080010f049510800c0805341000668806608005774f742c80460800e2100282081d4357d98059608300e500008c801e08012b9211b50800c71741800d018ae4800a20801253017e5c80060816105000198802a081c9f900030c80085259ac005e06f19800242a0de000320838eb500014c802a4438d8001608835c001a20de4800400b93b80032,
  0x8002590065ac8006080015b080025f07b3c100020800b89036c7c800458cfbc000873d20c004c0864b4d00023480b6c64c60003408006b9022b1880f208007db001dcc80180800c9d02f7f480220813fff00132080800800f954c5fe0808408047ed0013488030daf638001c18ad4000200803a27003200800415ecb800260806e9f000344801c0800e5d005fdc80800804e3700cd94823208748ff0000f0842e04f18c019808015bb0d828c804608003fb62c748800211a74c00586fb6dc000e080015d020c688016080040f0399b4801808026f509219c803e66b890003a08001910d08fc802c527224009408000bfa181648030064a04001485c954005a08003970132208010092d00006c08003b3087af880660dc644001204b3a8001207a544007a375b2000641803d8003c4dfbe00020092e9930000208022069b4c0048080002f0a21d480b47f920c017c,
  0x800101263af0806e0804f910005ec802e08088210018d8810e0808a5f00029480685fb1740046083a68b000180802c080727f00029880420809f2f001da4801808001613a27fc806608000430553e8800401cce0015e09cd7c024a068d3000080812cf7000f40808811c250000833aee0001e0801cb700731c801036c654002a0802a65000e10800e166f3c019e08004eb2523b882f29b061c0006068898005c07df5001d808007db69894080060800acf390b94801a0802fe7002c8080120800d1f063944803a080004f055488809808001a3044128800c08003fd6ded60802208008290076bc805408007f70181bc8084080061f00faec801208098e300049880201db978004c0800e1d13065080503f0430003408010390023588056076f1c0270049dec006008006fd0c4c3c81b408000ef0142ec80300800d0148cf54802a08007130027c0805409e6cf100001880de0800bcf008f34837408000e9080010702354d0094,
  0x80179f00204880300800a9302f968801e0ab4b4000c080279500676c802a08484b5000040801808004a9015a108036047d5c004808359ed0006ac803a0802bcd06e2e08008080d04f0022108018080007f07cd608018080317300283080a6080001708002d74e329500561163180012080b5ab000e6c803c080457f0003bc80ca08000b5015978813e0cac8c003e0843b7d0000508054371578005a0803c6b03261480880807e35000384802a2a2c7000384077a0025e080035f08005e7006c7d005a099e5000d20800d6901dfb481b6a8b4e001500343400066038a04003433e87400260800509080067f003341000a5c4b1c005488cc2c00121a796000600446a0000c29e488003c032190001808892000140802ccf0093688028795678002464cda0003c080035f1a434881a401cb6000305cc28000500806b0f0195e0804005fb2002dc08000df080025f026ad9003c,
  0x804db3000408800c08000a3022500801e08087c5003a448036081c19b0002e880242a5970000e04bd24005e0800a6300a60880e6080068300358c803002b1ec002208003f10049f88860085a5a10001e8801609aefc000c03216c005608001a55dc4188010995118004a8b0c64002a08012b3212ff080220815f43000e7c80080810a330001e480120803745021ef8801221d9ac000a0ffba0001e16569c000c0800fa315fc0c804a0800e2f04b5f8805408d3a1b0000708004080a3e50093d880240800265017b80801e080a897003c0c802a080555101b7b0800c0b3b3800240802ccb014250800c0808bd90019c8803208f5add000064803c04c1bc003c0800ef900139c8030a7f9e4000601a81800400800337d58c5880f00248b802fa96dc14027608005a700ebc8838408002815e87b0802ac695dc00240801a2f00123c8032031cd000040bcf8800327dd454001e,
  0x807ef70072e480380c314c0054089329b000034801208001253d34c087de2eb75c002c10a9540022080010f08001cd081b59000649002c0014080df99002a348054069814001608008690148e080321ad26c003c0802a55000e14804e022be800823cd7c4001a1811b00004080150b012a08801e02cff4000608001390368a0804a080035b33cba480481b9724002ea5b5e000980800fb300251080fc0d4c1800be1a6304000e08006470040a080100801d210352808006080050906c7148098080080f0fa4a480a2278500009404948803026a74ac02d60881c5b000058800602063c002e0801cb7022740800e083b219000134807c0f3b7c00020b1f08000406a1a0002c7707c8007008024f5087ac880a2080383501857c80060802309018a088006080806500036c801a08038dd00e7b8801c1047600066080028d1a034c800e17d75800d0,
  0x29d8a800a008006a1002508810408017cb0180b081440ce3c8034e11150c00040800101080021d063b1d006c080016f08003a901a5750044834154006c02db3c004023d60c0002080048b03a97880360800df300349c8010080197900630c80240801091027ccc8012092430001a08005033099dc807c08003fd029f1c8024d1ce5c00bc080f8a10017b4819008206030000848024078264005a081227b004ab8814401c6e00114d6a208006e081ef250001348036732290008a1a7944003c071c8c000a051270002a0818d31000954806c08031db0005dc81da190ad00104241c18010808005d5018d1881004894680036066f3c000c080388f026cdc80904fa36400920a66d000220305dc00320800f5908dd5880060801d9911f15c803c0814def002224804008000f100f1bc8008080011b080021d05a3ed00420809b45006eb08034080341b008598813e0804dc90078548018,
  0x801655177dfc80220805ddd006060804271657402c46075cc01fa0800977039d6080041b0ca8000e109e7c00160801181003d50806c58fcf8000c24c4200026020dc4010c07dc9400b42a92ac006c080478900062480200801c330030ac80ae081861f000220804e0579dc004202318000ca0b214c01f815021c0036080152900db30807208032ad00336c80020834f4f0005d8801e406d3c00120cb1c8003c03e8900052083a0c030252ebd8001008003ad162fd8803c3a9e90001404ebd80012098b05300001c809c08024d9003bbc801e932c50002408004bd3ff4a8801e08013af018fc480180a45340058080570500078c803c01f5e40080080651100a6f4803c0801df9017df4805e0802ce901e540803808006110acfd080945657280108080dfb7002898805a0803923013674807804beac00aaa714a000e4,
  0x8087a900a57c80720800bcf02cf808016080021d08002a500bb45001412b54c00160800059b6880080960a476c000c08005d10550448006080038f0129308012168abc0084080095f017b748008080094d008b3c8004279ccc004215e8f80020080089f1219e88022371c04001e10000710c8d78801e0802507008acc809e0a3b571000010810c584e680014066e90001e080100300166c818418000113943bc811024ac8402f2080420503fdc880740818cfb0001408030080247d0041e0801073a7c000602a7b000122080105101000480d01aac54003e3596200076132c3c003c08010930099cc80060a7f7000089a20a0005290a5b400303cd83c003e08002f500e660803c080102b00fec8802e080015b1ced148026d9ad8000041715e801dc3e35c0000608008f906f6ac801e1dfa98006a0d175400e00802cad000f04821c0800191080040f0094cd0024,
  0x21d88c014408003b90266cc801e080010f080038f01c821001c08010fd00c64880f2080ae6700043481c0024e6402e4080179f0010cc8256120810000c08a40bd000078803c25ad0000327d9d44001208000d3080023b04caf9000a08079f70040d4800608079b10040c880624687240010080087100480c80500f47240034081a231000a8c8084084ddbb0000cc80600807faf0121bc802c08006bb08178480a83e9f5400700801feb006f6c812008001df0a6644802a02134800261889cc004e08112370010a0800608000d30669dc80ae6869180022db7a3400380800dcd00266c80460802a83011dd8801408002f9080035f00887100ac080009708000b3051d39001894cbd8001e111f24004a04a88800b4b5bb500048038680005e1b171c04c4925154004202c7680072be5a2400360ebdf8002e080010f0b559c804a08005ab031ca882ee342f34002a0224980072,
  0x96e38000169cd4c40156436068015208196370000ec81240803d7b000b94806e080022d029d20802808259001160d0bd403dc49faac000e28067000240f7cd800121b48bc00180bab5c00060801253002e58804c10ffb000b40801d390046f8807e0cb5d4000813b5bc0028080c433001c74801a0807187001a7880040800241080028d01d3710096080010d4cf794800e084e78009c1acd1000ba080241900155c802208006651b05e8803225badc002a911ea000a00800623393d20803e159ee403040824b1b00054c820643d39001e628ddec00e2080069d077a0080243a126800665e64f4002a0b46a800a80801eef008aa8815208021f10014b480166c71e8001a08001f7055e8c800a08b8271000090802a080010f08fc64800808001df16658c800c0829c4001c04a3dc00200e9714003a080319f001bd88032,
  0x213de40004033bdc003e156ec000220803e230008c480b60801f5100c850801e02ecac025208f6e1d00001082b8083c13900014080c012404002e60800905001c74805a080018500f8408006c31eb40048cd64f40002672da00012036e3c000a080057701cff8801e0808a35000204803c01b93c001409cc44000c2cc594005a085660500004080280803b9f00eaf0802601b1c4001c0809c97002ea4809608000670800115030fc1005a0800f0b1e97a48002420698007044d648004407d8a000e4047ab8001e0803ff100139c80700802f4d00081c83980e86dc00ba071d0803661c780400420865f5f000058804218eb240036081b14b00023880120829dfd0009bc808411dcac002e0803a6300537080480d77c000600800503c9cd80801801a0d00024080103d02af1880840804031001e0080c0c5a180003c0808980044,
  0x80326f00153c8006080a0db001de880121b56dc005aa7cdf0003c08080cb000408805c01d08000540aa04800ac08000131f6080800c080061787be08801a0ef7c40106184188004e08002e7190b3c818808040a3001784844a01ec880066082cc57000974804608005294fa0108002080025702800c808401b994003a0a4c70002617ce4c000a08056150011d0800e08017cb002cb4805a08034e1089860805408009232cb0e880220915840024085f99b00014480d88552f4002c080b30900247480100ec454005a087f093000030817001fb50006408006478c0b0880ba02049c035408000e309b58c81ec0803eb904631480c63b8c3800e0ddfae8003a080229100512480320800fa700aa30802a080048b3e699c800a080006b03cd08804a08339f10008a4807e0b1b18000a705624002c08a76b900004c801608000491c9080805a01b1d4000e0d29700036,
  0x801f0f0009d880ae08002cf0d2cb4810849577402d60f4260006c2cd0480014640720000a081881b000594802008030d103dcf480100812f0500102c800e69ffd0003c5532f8001c1eb760007408a6ead0000388006022d8c0054561bec0028095b63300000c80f60800fad020ec88056081056b00385480365b6330019808008290182c0806c234308003c08002830078508046080122302817c802001bc94005a1d2490019202b7ec03b40801367017d4c801e080016700b818801626787c0024d7076c00121759500042080230b001b24804e080023329ccd0802a080368f010434801e06b460006c476da8013408002d70233208102080021d10ad5c8006b2ebb00064037788004e543dd4001448c764006a0b1c900020063d30000a1f433400782051ac0012c4af5800540313200006,
  0x8040f704e3cc802aaef3c000c008002591ef0c0801e0802f81038a0c801418d34c00100800a6f00486c8110608c14018c080374900356c8220080dbcb00078c803c42bed4004208052eb000c788066036f9c00020800445080055d004a09005806dc68002601abac00460803419009090807a08013810512fc82d452578c003208000a70ad4b08006080059503910c802a0803275010ab080480808281000380803a452ae4002608133bd000140811a080d74500055c82f8084a1130001bc800204c028000408005db0065d0802c080014b08001910cc969001c080006b08000a707e901003608015c10225b48030080214103210c806c0855c7300003c8030027bac00b0084074003608006df003010802e5a80940096168af80032022f7c00540809535000224800a0800167080089f00b329000c165d5000300800bdd003c908450aa08b0001e080860f00093c8008057ecc0058cbfae40002084f63d00005080dc,
  0xa7eb40022080380b015a98800c0800a5700735080361b813c000e0531c800f401d160005a03db24024e08000df3e6050803c26c67803c609028b700004c815608051c103aa20809a297234002408009eb1855ec80440805f570003a480160f249000121d007c00020810dff000a7880160638dc006cb7d7ac006208002cf148600800608018b3001db480060800d810012e8801cc9bc70001e08041cb002004803e16d0c8001c3be44000320206e4006008065f300b5b480a617ff7000de209c7c007e080d0c10001f881e203f4e40282a782b0006c08273b900057880f0080017505859880a8cbbc7800100736f8001e05c7b40050080015b0f28c4801008002a504374c808475adc400487a5584005a0fa0e000180808fd500111080668fc8d4007208000b58b2780808608000c5080011906e8b5002a0801db30030208046,
  0x8d2fc0036074710001c08140db00055880240843d9f0001b0802402c1180006024a2c005c0800cf10b14ac81142ff8e4035401b1ac0366081f8fd0000c8808ebaa50c00021c7f080004740460009002ca0000740800b2900251880220809073000bac8006087e0530001088002080663b018bb4805e08250390000a8803603eb44001e08006a10080a080d2080019100b424813a080f5290003c8801c0800d2b11ad508008080219700070080040ea9a800140801cb5011450802408057010017c8802206ba24003e3047f8001c0820533000210801e08019b5003dec800808019c702d6a4804007dbd402ca08006fd0a4d9084d01bc97000b40800eed0016a8802808001250cd2a8801808d653700004880aa0801fe700962c80042afc6c000e354bf00006080384b01c27c8010081c5130000e480080ac3f400301598fc001edb4f48001c080007f08000a315a021001a,
  0x80271900373880300b7f180008027f8800160d0464007e08030cb03b070803e1add1c0040029fc4003008020c5000b4c801e080031364f27880e60816d3f0000f480a608000b508000c703ec4100020806c5900292c819c0866ac00800801bc502bebc81a4264bd4000404bffc004eb7082800b0082f8a90004b88016080014b00fe4c80a46e2ec4002487f2bc000a08008cb0044e8805a169e3c000e4ab76800dc059ee000fe3ef464035e080011b01669880aa08000e3010d9c80180802335075494800a08113db0003308006080028d4fb924800e080b947000dd8800442d26000789d4490007a080021d0f076c808208188090002588198042f48002401c6800134031f280046621a14000c080031308005b3005bbd00440805a290030f48016080062b00edc080320801615000f04805a080acaf000568804e08006f101b95c80a633c6c0006e0d5bd40084,
  0x10c878003808007db0d46488022b1dd040018081f9b1000a44801808001a30744fc8006064cc800420908f401402a152c033417858402f40475a4006c12d2540002080dd17001c48802a0800dd50030c4800606c8f80004374df00056093c14000c25eff4005208002ef020d48800808e3280016080081500e8a4802a08003590800647009e2900380814065000578803a14ac24002c08113890001c4805a080074516178880ca0801279041964801a08041bf0008c0805208121c006208011e701dd58801eacc13c00b408005110112248046046fc8012e1404ac03a84396c4000608025cf000c5083b40800cbb010078802e4b5f4c000636c8a0003608557cf000054801a0800a85031d0080222c631c000e080004f03b360802a6beb8c0040085956900027c807208000671b9b2880de08000ef22a7e4803c080024b080035b01c7f500360803acd0004988060,
  0x80474d0007bc801e08015c1040ce080180800ed54faa908012080003b191124809e080170f00ff508034086eecf0000a8806608008db0303b4801408108ad0003a4801e0840c3d00035881321000053c87fbc803cd319a406f690ac10002a08012d102261c802408017411820a48028080013d050fdc803c080094d00c33c806c0b4d440006080aa81000768801e203454001408009770aaef4800a0324f00024080179f006c48801e088a13100003c803c08ae94000e248db800220805a7f0043d480245fdf9c004208014990092b880780becf8005411ae1000060800cb313ccd48066024d680008071ae8000a0800b8d038c34802a080018d0125a0802008001a3014120801e1218c4001e08095ad0035f880240f60e000160e22cc00267debc800160a5531100000c8066080018504ae50801e08eb4a7000024804208000fb51897080980801d69025880803a278b5c002c0801a1100269c8046,
  0x53fcd4001021bf1c002c6811fc004808008c3480f4480d05c130c000e5b95e80096039be4002a13cca8031e0800c6d3a5b6c84f8020eb4004c9ed9b40002080e1890022f080165a8a6c0090081c46f001a6480180805b49003e04802a080027700b2808018100110001e080146b029664801e03508800840323700090084e85300003080300fb9d000020800df3022afc8042a6fb08001c0802b27045f90802a0800137d5393c800208001cd0091d88024080236300cb30804c08001bb010b78802403bf10001474b3280012027b74002a035570001c0800b4701147881080800dab0900a8801a330b3c00ac2daf8c007a6b880806400800a85112f6881020800cf70116ac8080098d0cf00001c808207ea200002064c1c002a25c708002e080881b000414800e07685000060a67a400180808b5d00c22c801c,
  0x800eef2ce874802a5694f800460837f7f0001d48026474a90002821b9a000c8082d4c3000130827c08064c1008be8813c748b600086080160900499480a24e7e10002a0800935005434805808012bf011cc4803c8f8c5c028408003b3074fbc80060f5c8000367fe82c004c0801a4d0682a4803c080077903f0fc805a0815fc50002d08018080183b0143a0801808005091e5bb08002080377f025f94803c082bf6d00051480300803c89000cdc80640806b2d001e5480ae0ae9f000aa0801c8d016e6480168568900116067e7400a09de87c012c08010c1001e9c807ab3f548023808001a308002a5009799024c0814e87002df08002080cb5300077c80820800be90014888024554d60000208265d5000064805808253d50003cc800c0803367047b44800e27222800360697dc002e5f00d0003808004ff0e4d40800a080004f2a8e7480aa03257800b4a235f0003c090457f000028804e,
  0x1b85a4006e0800425005a8080220816315000504804208214a9000af8801e072b340020080224f0af154801661a550005c08008052c8da880ee04505400fc080033707e654803808113dd00035c80046a23840008053bcc009c080f2b30053bc8034080063d004a4c80363e2230001a11407c00480803df30518148042080214900a1d8805a9854d4002a0cc6a0002a080438b01a4ec80be0802c9f05a03084740805d41001ea88192080059300471c80aa0800071080015d021551003c0801181001d0880240801ba70767f0800408001af013c98801e026dfc0086080044f08004fd004ee1000c0800611591988801c080230b00471080140ca268000401aca000320539fc00300319ac00300dc084001e0801433030c80802a08a3b9b00008c80120a7a980106022f74000e027fa00022081f477001254801401d69c004001a01c0008ae2d74006c08c21bf00007c8018,
  0x800251080037100d0bd0012723648001805ea28003608208850001bc8024080121f2077748038081d08f000104801e02ed38000408000c5518eb0801a08033c100240480040800f9500a4948024080205100120c803e453770002e0889d400143c860c0016088e000014086a855000028801c08011d11706a08042080554f00b4fc806e080057703a9c082ec08009ef06a69880124d9b44005a08006a1018e70800298ea1400c004f2d40076080003d08001b703eca100c68566140072085b1c90000308104080db910003b882560802351002424803003708c003c0801ec1021444801403c6f4002a08dd5ff00005880600800be1015028808408019db0b3920801608006f10020dc80420eacf00014019f48000c08008e1031510801260eeac001008000a3080045d016ac5008002074400300804c8d00adfc81360800035080003b092221037e08000c157ca14802c0802e3f032eb4809c4899c4003a080011901ab208042,
  0xa87dbc002e0800151b3e260801e086b6ad000024805005ed9c004c086897b00003c80260811fab0048a08022080410b001f44802401b75c003c080751f0048b4805057b42c0036048dd00024560048005e080016702052c822e081313b00069082d01e0ff0046829db40006008000e3080016f01bf010032080011b01342c801c08aab3d000024800c0803c53007af4803808001eb03de8c800c4ac0ec001e0801d7b001fe8800c0f6df000120805dfd0029b48006d9bf40005a0800aa90180d4800a091e4800380b61f800122582540006081efdf0000b8802a596e9c00160802d1f021b58805c68176000242649680016080007f08001f7053db500421e9dc801dc08182c90009d0809003f77000de271b7c001c080082100c54c801e07c320007a0d2ba4001e08026350c3050805a7e8ccc0030275ef4038a0cea2800ae08003a90156348040,
  0x517d040008b9060c0028080387d01d1cc80c2337ea0003c0800dbd006b6884da08000b3013ef480c62c5e38003a0800683043fbc801e080015100ff7880b40802e7900cb7080120804453000d2c800608004bd0083a080065bab44006609a5a800300805b0f004f388032590e34000a1650300012080013913dfac807e080064100acb0805a2e0b54002408026ef0265d4802a0801d39051840802aa1303400080800b29003f8c800a1a4c18006c0d7eb0005408002bd0058f8807414bd6000460800b03046f148002084aac10001f0801006ab900042021414002c3eb97c002416f07c0018080008902914c808e08000350800337219e41006e0800565003944843808006070088cc83ea025de0002a4ac984001e0591d000064f00c4001c0a8a1400180800c9d003aa4801208025190034088008080139300a13880468cfacc000c065a540044,
  0x3e4f40030080290505613480823b5e78001e143c0400f608184a9001890828e080065b08a3b4800c08008e9001be48098033d7c00100800eb9012d8c800e080100f059e10805802ac6000b6080c5a70023cc806c7e56bc028e08008bf2a8a80804c080076d0f115880180801acf00085880541dc43000022a5bfc001813bd6c002e0800bdd21d68080d4062f7800e208011ef019e84803e027998003008001af654a88806419aa90005409d1a0900001880240800b29009a80803e08021a10020e480480800be10061cc801c08024a10074f4803c08000490f5154801208000e50407a0825a1eb20c03100aa5bc00301d9b2c0006080358d029fa080840800133101238815601b324017c17142400240801d350b1fa4805a0b35d5f000008800c08a36750000a080161bb79c0078080092300258c801e080f6dd001ed880b608009e30100b4801003ae6c001808007c3004a1c8024,
  0x85bb790002ec80061a5438003c03272000180625f000524a007c00500802f8300072480060800b3f0253a08022440724007e150720000e14db14004c4d6afc004a080679100972881da02333c00a0080095f1dec748018080024b1ca1fc827820bdb40190080112730b79c836e0800a3904d6f8801602c7b400066bc5b000143cad48001c0231f0000c0812157000bb8803e080244100065c8012080019100c2d88028080834d001c988032bea6540052d231200096182a3c0006080d1ff004cf8800c71f0700008080003508004a9053601008e08837400443c8eac000a2e8258000e090052b00001c800a01a98800081930e800cc0807271004250804c080110b166548817a07d01c0060467e7401760880a590000b8800c196ae0002a1b41b400840574fc003a2c1db00188043fc00042,
  0x80132d00227480021834100028080030500cf6080660a659c0036c64de80018060c7801e008246a7000ee882f4080d82f00225080421475ac0032122158003008068ed01a138801007c278000c08000d30b5770800e043054003a5b08c000020ee7a40036052d30010008310cd0001b0827208004a90b794480121b9e48000c08001a5026c5080b24a9c04000e39e930005825e180004a1869a4003604f18000180804b1f03d8d0800a080016f0263dc8002c3fc8800641320f0010e0a9194010413915c01b44d1a5c0002080092b05bba0800a0f894c009e08063e9000370803c053a9800be08034910025bc82d8080483d0128848036080069d0108808030169720003408053ab023f88805008003f51418a880340802f1102691080300802d650029d080060417cc00a40800cc7438ac4804809cc9400e4,
  0x6b0ac0024080004303fad4800e0800a8187fe48809a22668c008c55ca2c000405220c002608005d502c3a8808e07f9d400440888a7b00008c801c084cd1100039c803c080058f6fafbc803608642f10000d8801a0b65cc004c0bdcfc0006569dc000a808002bd0800649007411002c14ad8800d0080055d04d328803c080004f31b000800c08038d5009648801e024e7c0044041a8c004608001fd0800277043e19001e084344b00003c807808070ab000654803e62251000d0080016739e8b080c608004eb00600c802401a4e4005408011d70027e4808c080275300b4a4826408012d12215dc808208000e908003470384f101f4080b111000758804e080d8fb00086c804c0800757009bf4801a0800d550051e0803a08273a900009c80140800b03012254819e080187f04c6b8807008008e90020e88092080444b000884804e08019cf21e948802408004b1a250e0803c0805c51000838804c049a70008408000fb080022d0139f9002a08032cb05eb6c8060,
  0x82fdf10001d0802810000c703c0c080140800a9900e938802889ba28004e03db6c00da08003ad013238800421f450005c08006410e2eb8805a085b25b00013c8064092b66300000c801a0f0b68004860eff80246775424054c52da14001c08087cb000a5c801807caac005008111470010dc8046080007108003b908d9c10008080f377002cb0803603979400601b94b4000a061cb0003c080004942f888804408040df0003b0801003d71000182f56e00006133194007e0803f79010c98804808440150004c880140800c9d006920801c0801271167da8807808088cf004c6880da0f9914007c0838cd70000cc81500804f25007a7c806608001b10a6860803608007b516c37480323abc500042080580f00233c801e0800119143a70801c08145d9001a88803203405400d6d77f780344080016701e44082fa080e1c1004cf4801e089280900005080780802417006d608018080c42d0012b0800a,
  0x8016c30030b48044080ca3700040480f6083b60021c08001bb080033b0223d905040822dc500016080c00737e000940803ca70305588006080bc23000d448014080a1ad0001848016080094d046668801e080010f0132cc800e02140000301772200058080329f0040b0802a0905dc004273c5d80014216850001008002ab1a7090800e0eaaf400280641dc001a0528b000460b10fc0024263cac00182ea814004408002f501f664801c080107b347394803c0801c330a242c808a023ee00164289e58011208000970800449041e4502900c6913300000483100a461c006608007573afea880200851a8001601ebdc00901bd254005c080033b015194801208006c5066c808010d37e20004e658314001e63c5e8003808001e701dd88802815ab18000e1478d4002e18fdb0001833a7a00014080664d006f38804608021730ddae4806e,
  0x800bfb005434804608252b90001c8801a081095d00463c80940f087c004801bbac000c080037101479c803837a07400821e0210005a709dac00186b9d84009608002a107aca082900856d7100004083900684200198080013911c050805e08009592efadc801402a8e400160801d9502c3a0801e080039700ba2480240804a4502385c8012080009d034ab8807a1f2994002a080402b000c708070080bc0300129080180800581078f60800c080026519a5c880120802fed04bf6c80420800c0b12f06080060800251059574808acfbb80000208160a90001cc800c04e77c008a0626b000d00839a610001508018080026b362880801208001e7d650248018080f23300017480080825dc900014c803a080013900bdd880d26a197c007a064490000a08f92650000248048080028d07200c801a0800053080006b182019001c08122b300120080062e6be400180801faf0068ac802abf42d000020ae6bc00ac,
  0x2c8b78007a0806ffd0062d48084bda1ec0052080268101c1b880500805b87005108813009a93804d018e138013008007cd00f888807ebd243c001e08001610220b0803cce96b80032824a4c0052080183510b93080245f6898002c1fc150000a0874ed3000024809e2978e0004e0804e0b0321d4800421060c001edc5e40002001af800024080a28b0097b8801e08013d900dafc803008181430012a48078be37fc000c08d70c00220407d0015215b05c003a08003971ada3886ae0800f3100936c8002dc9b68004898831800041470c0007a08039a700062c804e080648d001570801e08e17bb00004c8004080091d1e876c800807752400181fc38400780554fc00420800115072e98807008006d900cac8802002e228005e0800e570341c48002073d98000c0801cc9087bc0801e10f094003c04318c000c,
  0x161fe8004acf7034035208009590a182080aa0932a4003008008c30b438c801c038d9c007808008dd0a6eb4806801e1ac01840801d7d0027e4815e2f29300154080004308296880081b0ff8001608083570007d4802a8c0598005608188cf00071c8018415b5c003a674e98007e0800e1d001a34800c2140bc001e0800aa9c79f98802c080013d033bc080a008004070800425013201011c08314b700044883060577e4001c08012310060cc80300801ea100138c802a0800377018ab0806808003f5554c00803c0819865000548802e8be44401b8081495d0001cc80281955dc006c08006fb0639cc80b437bf84000c08012df00317480080805aa1008af480100809a6100887480540267540032135838000c0800a570053c0800a08002d7089b5c801886fcac00721d5248004830000055eb5288020080036d08006170055b9010c08001cd125d9080cc08000df1c5eb8801408003970198508004,
  0xaacf88001a08041bf004544804cdb5844001e0800fd90277e0800e08b324000a1431f00014080276d07dfa8803005d7a800120800ddb0021348018080096b001d44801e18ab88006008001c900f2f8801c087350d00006080140822f0300074881ae0804c6100063c81b0080013d00cbac80e69ab9b0009608008f9003854844208004bd00a140801403c988004e309874001608003ad738570800e2747840046080a26b00e1a8801201f10400020808ab3005d80801e0801b41002194801c2ffa0c00b6784120005e8b6e5400420782a000620e773c002e08003050072c0802a080011506785480200800f67113c14801208032f90006b88120080063d009428815009f098012c02b9100030433570000601a5b4005238e8c0001e0802f5700099c80c041162400d8082cee7000084801806588c008008e299f0000148016080043f033df88030,
  0x80518f01e594808a08008ad51e3b882120805a8500039480821b9ed0014c080013304826880040e0c10001a09febc00640802e57059b5c807808005fb006e94803808001bb0e207c8018193f9c002e0510180044110b4000780a206b700001081e4080025f008bc8806608019b10179f480422a7038012208176d500017c8046080064d8ab62881d01ae8b800ee08009ef8661e4801a0767d8008419faf0000c116ac8000a3874a40024080095500365480320800119159d8880b828537802101c66c800140800c9107e5e0803c0800a97140f78800a08014b1002d3c8002108410006a080d58b0007ec8038c4edb4004c233c6402e20871b003b60802b3101d15c804c082b93700006c801408179290018ac804e08586ed0000e880523cd0bc00c208009a3605f80802a1460a400120806dc1005e188010ddd4080074ba9a00005808032e9001e3080b4,
  0x27380000a0800fa10f2ea480c6080088301cda0801e080127901d7b4800c0a790400360800bc3074a60809240e8a4001608062d50057f0803009c9f0002a08000d30800277102d1500320910f33000038802e08002b308005cb00dac50054080d7110001ec803201dbd00064080078b006ee88170084d1830002a88028085aeed000078872e08008050072a4802e08044590019e08006090f24002c01c36c001c08022630044f480420802ee7005e8080060570240086aa7a28000608d5c1700007c805a09f03f30000088022080007f0386648032080ddfb000d00800c0800641008c78804e157dfc000c7ef34c001c080015d8f7c84801e0f0fc00048089712f0000f0805cab5408006408976cd00003080120800b9b03fcb4810208003ad028ab88054080013708001b10da22100482b371000140bcd38008a11581c002ac449c0000a080009508004ff018cb5003c08030fb01b2dc80140b65c401d2080ae23002aa880ae,
  0x80697100248080460811171000534804e0e1258009612ba24004a0808909001208800a080028d0c77dc803c080149f193824800603840000267d45a40066080025709bbb88048080bed90004b88006029da4002a080015d3fbf38803c08004cdc465808004084ed69000318809c08008e102634080087c75d000520807d8f0006cc8014097acbf000014805e080b501004cc880120eeca400500244ac0012080203305e240801e08001d355a8ac801628cd88003008001333452888026080189b0057ac802a08003ad0e5808810c08009f712fb40800e0809c970065fc8028bac59400080817add00026c80ee7bca6806a43ae0e0003c3ba158005408007bb785080801c0800e1d0f3b8880a81b4e48003c08002870eb380802c080357d0116a88052083784f0002c480502728dc006ccddaa40010080302902678480140855fc900002c800401c914003c08714950001bc8014080090508009eb001a45004e,
  0x80015d03b88080200226400030075b200012036db40046141930004808091f9005fa080722e87bc00260806d99001250801c049638004a08026dd00524c803614e4d800220801e3d00084c809e080313900336880280801b7f00fe88801e0611ac00620800251010aa88178080467900c528809203634400461d6d48056c6a78d0009012d3300024a3ecb80036159f7c001e08d9cff00002080520801ec1156dd48024054bdc004a39e3e000280270900008080055701fa00802808009a3010cb0804208098510047dc800c1cdacc001208885e3000030805c0c8ed8012c080010701bee0805208437350002f480023fd5280012278aac003c01bdfc000a080371b022668808c0808a8500403080520a1d4ef00000c80080a95bc002ed5daa0010801ad30003c08046b10007c8806c08001f3048300819411e718042c,
  0x8001d3041668809408085cd003e708014706aa800ca080022dc69b3480320805e2b003d90800a080035b01449c800e1757800022051d44015e2cf180018008005db06a280804c6be57800420806bff0005c4801412101c0060080002b3d4b54801e08030910088408016080642b00035480120812407000c308158162d4000460800ddb00fd2c808a080008908001150face1004441246800287bf9a801b80972e801ba0815b4700045c808c0803a1f001cdc800608000df03a940804c8537b80014082159900010080360818527000b0c800a08015c503d980803e06b0bc003408077c50002c480660800b9b0037b0802402e51800cc3d0c500042080796700e754809e081e17b001070809c08009f703b7f8804c077a6000081ffcd000a23a6b64003a080184d001de8809c08152ef00036086260ac8a400040493bc00020818f73001088804e2baf2400420836e650003288034,
  0x800eed2cdaf880f201f76c004c0800ed11c2ad4801e05b3800074080033b12d2b8804608002abb4a614802c042dac003c01fb3400163b18700032025e2c004e1c7210022236d5ac027028dac4011a04dfa800cc6e5f60010e096eac100001c805e080208900f55880180802c35002da88026cd5adc00c01b9fd4001c080041b00c864808408001c902ba1c805028e88c006c08186130000dc800a08000a711e680804e1a35d400660802327001158800c080899500120080125918ac0030081c1b30002dc800608001cd080037702bfb100960bd83400420800449030840814c72aca8029a08000a30251cc82586f244c007008006492db61c802c080065b0098cc808a03eba800ac08014a100ab608042085f86900003c804e818280003608047cb0005f4801e08000c5012fa8807809aea8007e08002ef0441b480489a1a3c0018d52d3c001a,
  0x80737f00166c805a08022bd08e1208018080485b002c508028065e20006208d104500001c801024d1c4006e080018d080067f00d12100220822e6500032480b62b94f00036448844001002555402840800f2509526c844208788800720802f4500fa7480144653f4003036aa24002808002dd06f5048018089244000808019a90052648078080224b02569c80060c8f6001aa080102500c2d48004067104000e08005fb0474b880106fc438002c01c1f00042d52b6c0034029c3400547de20c0008081934500025c80240819c25000134809a02331000a81033800054dba96800740802813009bf0823ed37f7c0042080019100b13081a602590c001208012df1ca98080220802ff50074648056080302902fb7081c60f3edc0090097f3fb00000c802a058890003e4c72fc000c08000e5080094d011ee5003a080116f2f2548806642afd40042,
  0x82714900006080fe1dd22c003a299af0001e06840c000e08012d100315880ee0800c917ff71c80f8109604032e08000fb292230800e084285d000284801e27b6f8004811da2800160594cc003008186530000b4800e05aca0005a0800419abe96c80124239c8003a05724c001e0305e8000c0801a8701bf00800c8548680014080401b007f4080a8a5143001200815c2300023080480619a0000c570b6800288050f800600800e3b004c6880720800623004c5c8062d37ff0006695a3a400b20802cdb001e6080b008006177198c081ba0800907105fcc81ce0809b2700c8d08098080004f1cd800806a0804d3300495c804e08002e3007f50800e08004ff0035b4800c0800cc006a08002ef6282488120080035902ee1880961eaa94002c01ea6c006a0b84d00036080a795001a1c80381aea9c005a080363b002aa0802a08008a528085c803c,
  0x1aa92401b60800641007ce0803c3b524801b608003cb021264801408073f30002e48030030b3c0024a12d14000a084244500004880180800dbd0520c88020c1dd88002a094ccc0480087055f00007c81aa0801e890062c08046080002f08004810588cd00267d5ee80028081fe3b000138807204df4c0008080686300f1cc800c5e59dc0120180000baa819c8066080006b0bda0080120b836c000a0800e0917ffe8804a6c48bc00120800dff00a310801e08004a30faa6c80160800d4f0e4eb880900812a85000318801e028a7c002a0821d910004388068078ad8008810c098004808115d90002e880ba0f9aa4005a0808ecf00042080ae080eab300309c803024df74001408001eb4aee1c803a08009ef05ca48804808008692a037880365f89d400d208214b5000c1880302eb2b800d20802e1f050c0480807ef91400d0080047f029eec80060397c8004208004b108005770038f5008a,
  0x821f6500089c84fe01e98800a80800137094108828ea77314002a0cef98005808026cb006168801204eda40014a53e44000a4e0a980018080512300dc08803608000892622248020080c0650076ac802a080013901db588064080006d080028302e321001e338e4400080801a21001f5480120802a83005cf0807c080a6930001f8804808116fb002718800e02cb0400180802531097a74808e277f80001e423f540018478adc005a17aea000182ab130006208000bf054de48030080363100f1fc81ba01f608046433ac1000a00805f470137d081820249640022b32878004208000c501386c80de31be58007a083cbfb0004b4800408014750159fc801e0801b2f022b9080140804f0700092880542144000030282ee0000a48696c000e032650001e0801181058f548036039d88002a0800bc3141874802a1b1ba000ba035e3c0010,
  0x15098c014a5908a8010c079d70000e080094d005a94803a080ca690099c0800e1aa664007808005a700e924802e08042cb0205f8809e08096d100cc0480660800709005d70800408001070259c8801809f431d000018801808003770670f88078080007f13d6b880200801a4d004a48801c0800841016c80805040792001981c043003ca0800053d8e94c82e201a7d8005c0800ae50033e0803abe7ebc001408396cb00059c800a02b8f0000e0523ac002a080191507348080a808489b500007080347324980030827478001e080083f0076ec801401c57c000a023f1000300618f0000e0802ccb000614809a080004f08000bf03a2c1000c0800035080007f3bc299000e081bdf10007f4800612f200004e080baf1000ee4802a0804dfb0014f0802a301624003c207acc0052506a60002c08050a1004168802a080244107ca74801e080006d07fb9880c0728608001c0800b156f8100812e,
  0xc4be8005408003e5bd3bb08064080043f6ae318807408004c1004300809410a5f80048082f9d5000a38802608045af0012dc80c40d1e2c0086080f0470007488034080011952d40082c602d28c01a408010af5085ec823801e53400740816ef100047c800480867400325cec280006080010f029c14800a08492310000a8806608003771db26c804e3c82e0008c05621801263c1d5c014a2fc9a80034080004f21df80802684465400062ee4e800060800fad0010ac803a08014bd01b1f8807e0800a6f07f6ec808c082ed1d00005c80e2080015b20e1108060080366b0015908008414800002202dc3c00027abad8000609fbd03000014811208005170800529003fa9007e0803ca701edd480b6080b6b3000ee0800c0800eb1002bd8805808f85090000188042296e140054080247900240c8092083a439000068820e08003df2d941481940805d1300eb9c818a189e1000800417d0005a,
  0x22f988004e080025729198c80280804aef0013a481320806e17000c488006082b20b00014480380806f6100044c800a15e208002c0992e0000a2bb84c0008c95314005a21d50801420df0a400320800481178fa0800a931e84002608013d900778080460804d290004bc82d2157c3003a62be5f4013a2452d0000c0252e800180808837000968802a89bbc4002a79186000460811a3b001ddc805a08001c908002650086a10006adf13c008405bb6c000c099cfc00320800eb9051af080160800fd30fe4cc803008109e700125480300804c670119f4806608007e1c853088008140ac8006408006a326214080320889b4003a08002c504ca58803603e58c0020082551900047c80060828c7900037080700804cfd002eb080841d9e9800081a93080034080285b0020708036080675100270c802c080395b0297bc803a080b86700877880c608012b502cae4801a,
  0x812c13000244804608004b10800757003cf1001e22c4dc0018061b2400620803653063b8080b2c8e9d4008009d49c000479d2d4000602eff8003c19899000b408030c700334880020886e1900008c800a091f5000a4278f68004c080018d016350804e08000351165bc803217af50002a0f47cc005808010b105153482b41a48d400ee029c58002a139b9c035a1b2ee001bc0805c4b00208880320dc16c001008ba6250000248014080051579c0c480481c357c000c083884001c0800167010af4802c09ea7c002e9bc058002c08003a90081d080b408001f31d4c98801c131fd0003008004d502fa3080321bae2c00300a7bcc00822de4d8001a18e0440270080086902447c80ae080156b000da88082de05340008081ea450013c48262080490d000b4080f02761e00260080235302e2a0802206603c0002,
  0x8044ab001830803e0814d85000104801c08004270040d4802a08010f114eb7880440800dd5029a20802808001af0800287011251000e034a8400284856f4003008001d301820480180867639000054801408005ab00f574804e1168d00028080001d080015db4fc01009e08000ad0b764c801208000e5010960805202f4cc00e604e2f0014a08000b50157ac858e08002590090808048080434f0465b0803a036e4c00320fa5b8003a08010af067584804408009ad00c11c800a084627300004880180800a930113b88060035328014c080146b0a258080040804133054348801e0293f40036082266d0003f0800608018d1000bdc800e7faee80028027f780084080222100a7d0801247d9b40014080013740213c80220eb5c0000c09fb78b0000188078410ad8002c0805347001ee080b4082d4af00012880060800ac100fa348492080064902c0f881200808df500033881320800c2f02e53480a208018c12071a0805e08003f114da448074,
  0x79fe280022080004904659c809608003290e4e2880060800cb3006234809608000e5080020904902100020800e7100b974811a8ec4a8004c9008d00008a4bd00002205ee54007408573c70001dc801eb755a800540e8db0001c08006cd1f0c98808c080087168aa60804008008e9007e6080e008010af00236080be2a57fc00aa080139100859080d6080082311bc5c8032080389901438081a413a16803720804d1b0004dc800a080503500c2408050080011900e5a08024212b18004e02aed40070080280d03a14c8036cf50100018c42e40008401c9f8003008003cb066ac880980878c4f0000288018a51868003a08009fd03b1fc801e04672800080800b4706e488800a093313b00003c803009b0ac00ae08050ef001cf882128fd7b401e608000a708001f30bfd09040008040bd041418807e0800133116f7c804801c7dc00440f9fbc005a08005a74ac87080900258700010,
  0x822a71000780802608009eb019dec8006081cebf000dd88028094860900001880180296b800ec08004b10261d0870808017bf000a40801c04f3c800420f7e0c00180809bdd0015e4803c08005150800641007bb5403809634c000401a7b40050081d89100021480100800443133164803608bdf610000a8800608017a5005bbc800c0802c35000a148036079908000e0991940048cbc26c003408013f303c3b48044266f7400120823a83000fb8800a7b9c8400f00810c4f000f6c802a0800eb723d66080c83e8ff000a20800b150e1a0c80ac080134500642c801a080012506bbc080960800ad966bda48012080080f0ecc5082f879bd8002460a36ec00aa0800115080017b22c72100340250680074b6b91000280805135000900803c0800fd3011808801a080055104ed6c80760800ce3004878802a080269f005964808c0801169003bfc801278ed98005a0803d1f0323ec801601f098002c0818215001120800c,
  0x4d38c00044ffcec003c5f08a40024080017f080059300a2e50002b52628004c121d40000e71449c001208075910002808082a7eaf4000c5d426c005a08e2453000030803c2000003bf44c880020800da306806c80180b9487300000480280803a79014b8c803c0bdad400180802b27043194802008021731295ec80a6080013301e78080866f5e24014e02fe9800140800c110ef350801608002f501854c80300339fc00740897df900001c800a0968e3f0000188030271458004e053d5404da0805761012b58821c3990c0002088d800001812b630005a0551b4002a07e568000a0b0d24001808008213993cc802c0b608c000c0801db30063ec800c115e4c004c03d104006e63f6e80010080430f000b58802c1429100060080006b0800095061731007816d9e00054037dc800cc56686000ca91059c0006,
  0x467d8004608181510019d48006080075100f7b0800c0800aed0024188036080281b09d77c808c5654ec00b808004ff04d2bc800e08001cf08003130151190034a16280003c081fe13001308809c08000250800043169951009e0805437019bc4805e0827c1f000288801a080a625000c5c80704d484c00f80a381c001009da3b500000c82a20807bd300b750832e07893c0002080202d037390801c0804d4100be98804e08002f938f61c800e0800d6907b8608040080384703a0e08078174570000e08000ef59f734805a0639a0001640968c006c0800329027c9c8032075cb8000a08735400920868c0008808017090574b0808a08000f1015444801a04eab8001008008270440b8802608019ab20fffc802e6d80600048080037308004a900d4d1002006b4100012324a4c00041e0264013a0a0570005208a759f00003c803e0800f253c7870817e3f039c002c76d15c01322b2b78065a,
  0x80b5080016101904007249cf980008335cd8002e0800e2f0f0b1c80360ba060004e080793900873c803006de24007a0800e57022e7080040977d87000018806c080103f023a90802a0800199039ccc8012081123700010880020800b1b14b4248040082e5b900008481b0080064102b6ec807808012530254f481e2081bda90002c0810244aa0c02160c0a10000608006f7003c8c8040d894d4007e08000b30b6d78802c3323f0000a6c9c6c00960540f0001208001af0ab06c80aa0813b95000158800c08007eb0036208004340db8009610698c000208002230829d8802a0803d750086d4804e0802ab9097658801c080071f06df8080b408006df5dea18819a080079f00e32c80840994497000014804010002ab055be4809c137ff4055a080127900253080280a1220000e0803bd7001444804c029ff4008005180c003c080490d01df8c808417b11400540813c91001724804e,
  0x519e580006080048b00fbc4805c08000b302ce0c801c085930f0002f480180800a1f35dffc80260801a35001cc0801204dd9401263e4cd0000a080024b08002e301c3bd00140800a2111ef24801643b558000608058df015c0c803e05b1e0001e080051501de24836c08015f70527d4808e08341e90000f081b2085839d00020c8240080b131000f8c80283d368c002652951000040dd508007e3f41c4001e4529d0005a1a7dec00660800053dbd17080180804c0d02394080080478d000640beea8004e080d4c50001a4802a08012d10033d8801403e770000a080db3100144c80423fdf9800060800c91007b3c804208019ab24cc788002080020b03c91c801296d700004e0803f3700481481325cae00003a080486b0115ec80140822c2d00050c82b208001a368680084b60805c4d0182848054c4d89c001c08995cb00003c8068080149f00ddbc805a07f93000061976d4004e,
  0x8030a90028c880b4224f70007207de4400427e9f7800620800f4f05bccc800c080560f0029cc80720813d2d000268801e120c7c0012082288001208956c00963220a800a20800469184004825e0d2c6800c4080014b08002a500f5d1028a0802239005e7c80ba08064850014c880963a30f4006405a12c00300800aed00f63c800608034e103c3a8809008003df025728803608007b5bec7ac8024080327700066c801401b88401363949e0002c06fcf80024082a451000100801e080d77b00037480220806c73001980805a06e9ac006696090001020a3c74003c0801871042c9c807a08013eb00eb708154021ca8018008010250064f880ea080013902b6d4829002e3f4005e080019100b268806258b394005208001c9038cd0800cc8d6180038089d59b000028800a080042715f84c804417aeb4002a27ad08003c080007108003470e5f61009070a7400184,
  0x3ad60001c08002e30315d88050080035b05d2c88004080023b88200080060cf15c000e3c5c38004c08009ef00c6c0803c08a3b2f0000788032080022d01165c805e08016af0025c8800608004a30569dc800c039cfc000c64b3b401200802f57003c6c815c75024c03fec970a8003a10c9bc00a20b1840000608d00c005c0800cb90083cc805404663c00ea0804aed01118081740922e8000a080037301539c806e424e38001c124fb0005604337c00220800449123480800c0800047080008b1b13690044080d96d0032e080160800053080011906318d00021e8ab000240a27999000008806029d3e800280800e95015af8802c080018d059c00832e72840c003c03731400302b05fc0036080122b17ec2080a81be7f0011408042e302cc5881880800071072628800a33282c00148d2a34000c08062090021c4802e477a3800360a5cc6700000c8102,
  0x924c60001e098336700000c80121203000032080046332e9b4800c080972500025c800401bb0400067556d0001e080040700863480740800ae524cb9c803421d04400c608001c90318a88170080acf900027880240627700006080860f00097480280cc3e4001e1c5228002608024cd00307c801008020ab00363c808008051170039d4811e1a32500024080d2e90006a880960639e4003c07521c0012080f23b000360807812c990005a0800bb702febc805a04c488007a080085101447c802202ebf0053c08068e10034488010119c880018080016108005db00f589002008f40800540b872000ba748f4c00180bf0d39000004802e08007ed01cf20806c080004f034b18800e08086c50006dc802a9ad278002418bc300022080024b08005ad00b28d001e21333001681e204000a81d57700006080065bc233948084089066100003c803cb729c40002,
  0x2da8400884af49c0096028770003c93b8f80006080051b02c34c801208000590675d88014035cc0007636cfcc000c0824d6d0009fc80262ce250000459f2f8006e76a0bc00040800175098fac80186d7c1c00660802acd002a18804e02421c00e40800be9004efc861a0804445014090801e407a5c001008000b53362348014080b69b00064c8052038fb800320801b23019c1c803c031e34001c0801d0900fe04802070b3a4007065373c000646ea0800380bf0f80010cfc8580002081531d00022c80280800c31056124806017af3c0024080144d20dfe480120802a130db70880141f77d0003401b7c8004a08000a30359cc802e0800c4100bc2880c20812c95000a7c801690d698017008009a302411880602c303800280a792800380471580186080d3eb00085c85d019f69c000a0800137080044501ff990024,
  0x80017f00c30c80500806f1f01592c804c08022310f1554800c0801b650035f480f05299d400a20db8a003780296100122080019908002e3008b3d002e09ec70001e080018d060ccc804a080004908000b318a481001e0809e170001fc81c80c3e4b1000004805402683400de08005ad005750805a642004003a04c5d800662b15d4003204e788001008000290800167072b29000e081714300115c803a080009d0fed4880421537d40002208dc0004854ea10000a0388d4030841b8f40154080094902184c800c9616440002081447f000298801608057d10017f4801808009eb08d114800208e55800460618b40002080337f02a818806c080480b00f280803a081273f00069c801a0ae8480094080109100b1f0800208124b50034dc82e2357ab801b00334880054080025705932080962943640066080606b000e388186080015b230b048012081152d0000f8802ecb1e040008,
  0x8005cf009fa080061ef44c003c080099b00689c800c047e7c009608004e103555880520800fbb017dfc801202a0f000b00800a1f003d70817244fa3c0428080103f165424800a0802519005868803e0821a8d000314801819ab240088080959f0005f48038081108300062c808208007270109c880d208126490001a4802a080137b1da780809e057e54001666f43800b60764fc001c025284000608033830020e88018080eea30022c8805a09ae2b500000c801a08002e390be7080be544614003608065ad020e08802a04c92c007433c7b400de08f0b0035444efd800300d985800340801b37209a008014435f88001c08000c502c3a080a80800209ccc45080fe01b574003608004490237e8805e080335b04074c800296f608008808000df0fab18803002f3b8001e081f5230002c48020081a9c00180ce99c00303584d400a20800065046a18800a,
  0x8001e70bf81481441f989c0056d8fd30000408001330ac368803e0802dd30006ec805a03d40800420801855173d7480a008023330042cc811c0800bcb00f7fc8102028a38011a50604400fa236850009e5ff0540082080079f001e90806c056a18004a05640400dc376674001413340c01a8d135ec00d2080095f4c96b080aa0805dad001304800a01e108001e08002f900570c80201335bc00220b06b800748dfc2000660cff7c003c08001d300b62c80760801aab045330825810000070800035513601020a174aa400080816e4300042480300801297045ee480400800c6d18960c80440803775000514803a080032900600080600800025080070906e1c10056027efc0012081a6e7001550803c029f4800060800d8b00325c80300800ffd003eb4800a080132d0159d88038080049300cb38800c0800a971332108084d8fa4800302383b800482bf0a8000c,
  0x1d33400740812ddf00034c8036087ce1f00017080765d215402520805455004f80801e08018d7172e0c80560801147003d18800c080049d006f80802a0a6b74008a0f3d4800420221fc003c05ba5c00549feedc00c00800d2b0029448076099b58000606c72c00020803ee10003e8804e0800071080010714603d0034084cfed0003fc81b069ed3c01502e2384008405a3fc04400d115c00520800df301dbc880140b3060005a0800115080015d01e1f5000408003133cdc2c80600804c330036248050080015b08001f30187f5000a08000a7065130800e82907c00040803d03001344803208007610e29a880240cc3a0004e080096b0282c480a2077fc0000664b98c0052147690007a35d01c00e4080007f051f5c812404182c004a080332f003268819c10464001ac080022305a178800a46577400420800f4d05e4d0805608039910119a48028056acc00a8,
  0x106080000c0800aed5cd5e8800c0560d0002608001f70d501c804608001fd01129880200801fe100081880d00d372800300803c010018d8802a080118300177c8050080712101bcd4801c17aad4000c0800b2d002574801a15eec0003408000c108001cd02d169010408000dfcee190813858fd6003b4080002f06e668c07004768800068e7b2c000c080065b0bd27c801408b2f40090080100300112c804608104bd0002a08006680f4c00121c3a7000060800bb705496c80b408021d7000c248056519eb0000a0803979003da4800808010f300180480060237a0001e89a14c00b80852235000324800c1000007c800dc805408093430058ec801e10f788010408020b1018430801208001f300b8848124031b8403200800b290a9c1c8006080036d00c418802221e76c00541d958c000c34a094004e52f93801140804dc9001e3080420801273007d64806608005170056a0801e,
  0x5607c003008045f700f72c80380894eef0000ec80040804133004644804a044a58000a07c85400ba01d340000e086cfc000c11da240030080035f08003b900859500a6080011b04032080860837d1d0000d4802a08005cb096e8081d40348b80064059a30005c8c77580004080008b08000972a8d31001a030f74000610a630009408009a90026b880203f96e800b42425c000a203991c052e080e33b002de08024080089b25f9e8800a080ca3700365480c60812b1100085880067559dc008408000354f34f48018049eb400060800b291470a8800c08835000120800755004d1c80a408004eb62f3b4800440aa3c005a13bd380078805b18017613c1a4001c0658ec00123b62b000140492b80028470c58000c01f4a000200803b5f0223a0802408002410e1298802a7e548c00348d45cc0030266574001e,
  0x5fb00400a20c909800164d0de4001a1d8f58002201e9540024398eec0062027158010801ba7800e8080c691000408800e041914004c0801387126f54802c022dd4012c08003a1005f7481ae080257300478883803320780028163428001e0800de709378c80060384f0001803efa0000e467894002e080052f23b72880b0159488003410abe000420ab7b9100000c803c6283bc00140820ed90008cc802a08004eb080060d003a49006408001cf08002810088e1006e0808e510011bc803c0f4b64007c080153d11f33482360800f43492e38805e0805b4900090c803606984000380a075000180930e00064081a23d0004f880b009e8e802fe080094d480774824602ead000740566d8008808000c708d8b880140a0250005a61c1ec008a0815a0d00024880c4862380002a8c06f400300507fc000c,
  0x48d38800a092cb68002008001f3018d78800408000112b9200802a12620400080800ad92508c4802e08003ad053f40803c080109d108168807e07379400c208001eb04958881980809ebd0006e880063f010c0024080229d07041480ea08e963b00001084448ff1380028080064d011d7880200828a570000988096a80b0c008e081b15b000090807801bf60000626fb74003c080587b001af4800e0800cb9005800804c08008dd035958808497dd60007808003fd003e1080060a2f06100000c800e0b0b4800240806a69020b008004034f9800480b0088006024754800260803f7d00b18c800608fc673000010800ac921b4003037dd9c007802f0640456080455501dac081dc083381100074880520292d4000e08003cb028598800a0802bf901989c801408554c3000164803a08010f10053b88078170b08003e3c0d4c000408003f5005fc480a208000b3130ce08032,
  0x83e7af000060803002a6c000140804643014ac8803a44bfd400fc081091b002634806802494c014406a744011a080090700b3608004080ffa7000c488014182a10005408188ab000358808e085eea90000b4801408028c102554480780802cdb00b3248064080001f080011b11d5dd000208000ef00fef880123e69e400221f37a00030163800016e73ce3c015e0801e25023608849c08019ab0369f080143aedb8002e080349d04fa7c80240806cfd00e754805408025ab017a54801808235f700033c804a08002570204e88010082345f000b88805401d310000208004fd08ac5c804c01c6ec00487162d400020806d3f01ab0080580801d6900dbf0802a080014b017d2480062a3a500002052114003c0800a8500d84c821c7d877400a870ab0c01de0800f4701e9f083e0040510002201ee94001a080c173003598803c586d80000a080ec1b0001a480a8082132b000a2c804a,
  0x80022d080038b00769900982c552801500865add000088800641326c002802c07c002634c2a0005808013eb0a6ef0802c08033a30491c8803a40029c003e028108000a1d47bc003014ed7c001e64ab98001a5dc874000c0800ddb21dedc810608001bb0674a0808a0801079004efc80148937bc000a01eff0007808003f14b3660803e089f0c00161800007adbab88036d25874012e08009fd264ad0846e060e540022b41a100024020b38002608006d90a8b2c801608003b311ef5080420800167022ca4807815839400ea0802bcd0b2a58810e081ace1000ad480ec0809e3300ba2c800c658d54005a08001c100fad880be0882fbd000084802a01fd28002c0800e09006a60800c0395f8000a0800edb0044ac80080931ee500001c8054080061100365c802a08064210002688010085cc8007a080605300bcbc83ca634500007a22dcbc0076,
  0x2a9a7c02f80301ec02101e96e400380840ee9000124804e08033a1000620800c08003ad05e0a8801e038134000a39aea8004e117a8c0098b0b19c0036080af270001c08064027d980048081d8a90001688014080881900adc0803c6707c8000c22fc7002ce247fd4006639a5d8001a08005db362f9c802a1ba940000a0800043a5b5a4802608005112aea20804601e66c004806fc0c01160809373000ad8825e080136900104c805a0a8bbd10000088082080028300711c805002ee04016c0807e2f011b14806822be54003a08002590093a8803e0212d4001c08f37c00140a9b8c001c08020e30007ec8002029270003a0802dc7025df4801e0a8120002c0810d9b00474880340811d65000360812008062dd007aa0809e08012b90f26fc8022080031d348f6080625a4cdc00843e4cec043803cb24007eb3cc480028,
  0x80ad8100186c800608000670efe20800808150b90000d0806a08043b500bfac810208023dd0d6ba8824c080029508002e7031921010808001cf08003c7026df1017a39828c01f20814e9d00250880080800f7f001498804c0800a9f152190800e162fdc00ba08117ad0003808042128af4005a0802e01002198806408003a9027d8080fe0804bbf00e1ac80180800a311454fc8042b93f900024087a2bd000028808a08017a52b7f9c80420804c1b0021b0800a099ec3500000c8030038b7400120801d9f0a25588008080078d018c28800c0800683176dd08054080259d0021c88082080ebfd0005348152081b077000260800c40c208007c0711f0009007dc700026080006108004c70326a500585ffdb400d23355b000140800bfb5cb2f880060800a210258448072100037300dbb880a00902d2500001880c008c6ab500007880141cedf00016059c1c00060217380020b3ac680036d29cbc00185ca58c003c080064d05600c8084,
  0x82b063000624806608016f905a8e88020059348003408035bd002880801a0800e09048904801c08003a146cb54802c080351700191c80160813625000ed0802c080088300e6988004964770009854af00000a0369e4005a0801afb006498807469bdb0005a094666b0000148004627c3c003c117edc00060801e2f02c3d080d2083f0eb0002948014080152900152c814e0802fa5003eb88122091e17d000044807e053e5800940802a550ae6c081be083985100065c81c00808b5700045c808a0800043045ab080e0086329b0001108004080036d349d28809208029a10c08ec806421693c0026347690004c08b61d300001880360800425123e34805608022b7001580803c08010c900108880520c2fc4002608101f5000188805aa83e54000a0800dfd00ec10805c0802ed30151a8800a068c7c012e080074f8064b8801e0247240042081510f003008802e01e6b40062b35fa800640800c9d056580802a,
  0x80327b013000802e0803703001dac8036080107906a308802c08001d30800551016d6100280800065102510810e0803455013be4802a08002cf03d62080085e5fd00046080110b3e460c809e0801d1b13d37880700a7b380008a4ff38001e0803263001b948288080195b00a094820a080465d0020a882342672900144080751f0054f88010080410b013ba8801a059f24008e083b2510001f880064ea38c00541d5974004235f9a0000c08011ab0016f8803606719400300802597002cdc806c0800e5d003ffc80620d97e000280804c730017d080563ad0740010080025900d2b48048080045d4a0e4480022825b00006423b140072080004f07c9408004080c8d50011e8803e2c699c008e0801c73001b6080440810073005ed88058080048b0f565880de08002392844fc8152081caf9000188814e0801ef700c1a482d62affc000ce0f9a840252173f80000c080102b1ef7a8801c0808df5001290801e,
  0x646cc0001e0800d79012e6c800c01ed540084057734001008005cb182c3480fc0a8324031808001150469148180080026b022cec80320800133080042500d239002e0809cc100c83480080802467008fb480483d7af4002220ce68004a01c024004e2576c80036d86b9c00600802a9700094c805461db24008808001e7037dac8170080c59f0017148018063fdc00100205d4000e080457700405880662b9a740010027dbc000c6196a400b002c5b400b8081911500042c80f25b1d2003660f26ec0060081e15d00044c80ea080187d01c580801e2f9a74001c0801d090008dc802a041808005a0800ef9002c6480b4080eb850003e4801e080010702af6080e008003a90061a080040dd3e80002080560b0047bc80100800b470428c4805a081240003c08002dd080049d00c37900f808023ef009e6880400800049080062f048a390066a0935c0018023e8c006e,
  0x805c77000598803408007cd2b24b08014080038b00840880843c7780002e1eb3ac00362f88d80062080876b009cf4809a01c8c0008a0a1d28b00000c80ec026c24002a081ba15000c8080040800029109bd880f005d2880032173254006a1a2f20029c0816147000428807c0854ae1000210818e75ab5c006c0800cf126450c80ba01d978004c080022d422070801e08006fb0093e4800c37827c005a080ce510067f8807e021fe4001a0803e6500995883a26dc154003c33176c0012080096b03c6388034164af0000e0be0ac004c0800c890013bc801a818dc8005a07a7ec00fc1018ac00d814546c002825a28c007e42dc200050030080002e0801e010014dc806c4294d400cc443094015c025a94003e083a5b3000080801e024afc0052037920001ed6b6b40042080017501de208050,
  0x80fc410000f080140800d2d00269880220802029000c0c801a1fad10009a6056dc00a808023950295d48002072818003a0802a7301b144800863c64400160800f7f28348880061b4b3c005c084569700017c807c0809e2d00462c8036080096b417e70800c0800a1330766880540800d4f001e30801e3b95bc031ac8c9c0000408000670800607030a69005008010030020c8800618899c02b802f5340006080b56f001090808a2bd23c002278ef58002007b4e8001235833c001c02f544000c08013c3000ef480a20803b2d06ad4080861cca9c01f029132400960802d61000a68801a08000bf013114803a08009c70dd700803c0296e800b6080917b00076c803c080067f12e86480d02885c402a2086254b0001c0800601b784000a269ca0002408023f3105d988012080006b08005510596f50186083dea900004880b63c0ea400d28d85b8016622992c001a,
  0x8002ab08007bb0066150022080047f003990800212d594002215a03800c20802345000e0c8028082856d0005ac808c08a478300005c801c08006f7005d0c80f208019310470008142074f940068080539f000c34814a25e44803de081374b0019f480cc080988700052c800a1e5790001412c958002e080642101bd7480fe0f9310007808064750004408030037460002808053fb00663080180244e000141483a8005e9e265c00540e1714005a0820d0100102080120806d3f01962c801e08030230012c080de030bdc00bc080dff300017c814208003fd1cea3880fc0bffd001d06462d000b409b46800160800ae5005eec8066112110000c175008005a080032b1e08c480ea02c3700050081cc8b0000d0823e0812ac10006fc807a032920000a080035b00555c80360801091012360802008612d70000a0804608023ef01208480b41639ec00020800ae715a828801c,
  0x50fec002820ec14007a080107b0018b080480800617d6c120803406d54800f60800cb90326f480620807fb50018e8843c08003ad1b9750826c0806401002e2880820465e400620800a9f03ba10812c056b5800ee0819637000144802a0803ae50008e880020b922400580809e8f000dd4802a080109302d0608026080b0b10002e480220800fb30a4850801e080052900554480180277140036080010d08001a30a2f49001a12b9140024a2d8f400120800557025cb8805814f4d8000e2d4e04005a0800713060e38802401aef000ca1afde40014053054001c0802513002634805a0801a6900598887b6080051700eba480d80801b05024054805a74b008002c77ee40004e08023bf00af948024078224000608029e9001190803a12cb4c00840801af300141c80060443b8006e080bb910037b48012702aa80022cbd4d4000808006df006644801e1144780012,
  0xb30f9c000c080fde500034c801c08002ab00f30c802a02cfa0003208080e1015f14806a032bc800540800047080006b0342c1000c08021c1090618801465ee80001805ce30006638dfc4000a2e6cb0000c0399a80080089be8000a09a7f400140bd84400160be950002008004c7017fb0801c1ffea800122500bc0018b421b4006808002e300703c819e08bf173000038802808037f700196880740806193020ba0809a0b9c4c000c24540c00d2080006108000c71478d100600801a6b0e0b50804e05df5400f208004a301b8f0817e081659500044481b801db240058080015b08004c702a06d00260806c8f000688800a163494006e06aca800100801e89004a58801805eff800604bc7c800c6267dbc004808021fb000ccc8018081064300438c8056082899d0009d0800608004c10049848040185a540014bce16c004208001b14ac5b88012,
  0x24035404460593f0007808004257fdb6080160bbdac003008005656963e4803809eaf4000405d204002002945c00720870de700005880a204d59400ac0879061000024800c0803775019164801a100002f080006b1600d10096080023300b4dc80664f2cb8002a08000c10ac22c8046773ec80042080046901d4fc80300803be300458480b608004a98b7f188136382a3403ec08074fb0005248126083d4ab00026880881fc2d8004208025cd0058d4800e080016f00bc38805449c58000780d8190003c042278000a1ee814000e02b4c800120800a7500995c80480800bfb004d2c802a1e0da0000a080116900980480240804b6d007404802c081362700178c807c03e394001e100000bb503088036031bcc0024043e9c000e7a1998004c0f501000780800101080010d02682101d6057bb4067808011630164bc803a082254900009080080805f63007580801e,
  0x7e986000941816c8006641c0340032080682d0005a880240804d8d0037008040080243d000a808018080cf7d00507080924cde9c017a3f98a801b608000b514c8dc805208087c700a098801e9a6f44001a08009a90018688040080138b00d2488006b82d2c0006080368f04dca08006080597500ffb480cc0b41d400ae080014b06dfe0801e98067c000c043e5400cc0880d4009208064ab006ef080be0800c9d09018c80200801145008e4c82dc08020b900d6cc806408023c90024b480420339f000540822ca50001c880240802c770965a08008062810000608019db01daf48064080871f000d2c8036186cf0007a3bdcec00048415cc00ba364b60005a0802c590017348020090584004820936c00248b5394003c31ff24005e105ba00008080078b6a037080a60df01401881469b40016055f98006c08000130f1b30808a,
  0x80b15b001de880541ed4a0017408c92170000488074080098900181080dc1ba78800020496b400161445e8004e0806efb01727480c608006d300e88080260804c4b0073848006080224f022e28801e0801619004804803c100002bc04c0480d6082b3930000a8809810871801800800f59086738839408000610f6090803e52b2cc000a08157b7001aa080080844123000050801cd17df8003609b994005001d1d4017a0801b41001b5880dc080491f0010e08072042204001a08003d1025eb8805e0801237001f5c80260800209b16dc0801008099bf005220802c0800bc303b8b8801c08000ad1e9330804401ca08006408000b3080035f0465c1000e0821c47000cec81540818bdd000e3480480800eed00141c8056080c3110008c0806408005950a246882e41f3b5000ee0819b67000594801808010a50067a48042083412700042080b60801df900193c815c02c87c001e0803a0300904080a61a664c00604c0eb4004a,
  0x2ef48002208028bd00759c80780fe9c4000208000c5025220802808024d907a6d0805a080393d01589480180801021002d9c8036bf9b8000b43f1f98003c0801d630007e08012080096b0099fc800c08036f700309c807a08058f10003d0803a08078dd00044480e49496d4003208003ad0af870826a08011ab0037048162ad92a8001c04560000a4080008b080011b02b14900281094e80074080030100898080284da5d0011c6675e8023a084deab00032c801c029b14001e09531000120ae45c003e0806f85000fb0800c08027190018f880400800871004338804208002bdb1daf4805408037f305c244801808004bd002f0480500809185001ffc8058022efc008608181d500016080b80800125080025905dc91023008006df9cba1080f49d084800bc096370009608006c5002d64802a023e7000b238618400206fd5ac000a08041bd003438807a062abc001c08001f701bf0c8042,
  0x801df5006b04803c11bd4c00020807a1500a3e880360802ba5087754807c080e7fb00078c800e0f63e800ba02d70c0024091675300002c800408049630159e4805603e18801da084c8d1000074806008002ef0e92e480060802681003b388016080094dd0d31c807e080107b01776080b4080490d033ee8803c0800f7f15fd80804a0817cb3000ae4820e0809ce3008730804808001cf53214080501587e000040811d250000d8838008000e90e8c8880de10cfcc00280c93cc0008c7f574001608003b31e97b0809608016390013bc803c080011b93b5748012082a419000bb8800808053950064b8802e2fc3f4004a084fb8006a0800a391218248194039aac0084080016108005170197e500de12f328004691babc003c08015430285e4800c08080410002c480240803dc90019148008080b28100371c801608000ad5a6d38800c411030001a0e0fbc003408008ef14f49c812ca3b02400120800469199b188050,
  0x95261d000018800808000c70683f8802a080006b5e8dac80660839ba10000b8805e154b24009808013270012ac801e0801da50064a0808e080605f001a1c80781aceec0102082d7bb0000f081200252f002cc0b1cb801aa0801849006f7c804e08065c5000a88801e2beafc003c0274b4000c08008a502e75c8046081a4fd0000f0803c08033670034088036080029500c66c806c02301c0038165524002e0800e3b127b4880085ad26800100801c8b00c2e8803608337b500006c801408044fb00130c801602899800a837d628005608005db014e94807e0803fbf03464080420800ce502c09c803408002f5054fb4814a1413c0001e080006508001b10d3435007e0803f410022988050081b08900090880ca083a4ed00056485160808dc50016388002025bec0004080134f006d1480060a2690000e08015c5044b6c80460f6288005c08030b901b2b08118080003d59a600803c0c78a800142222200076,
  0x803455004650801e045c5400480801e89063a5c800208308b7000a60803c1e666800900243b800640420c000840800e950063d881a608006f1025c04817e2a6e100270080110b004cb0800e0801021001b64807e080189d0322888192080073738ad248102213f5000840813e770000c8802206d58400621b37c0004c080021d03af688002080226706499c803c082430500107c802a0822645000308802e080094f002304802436a104004202b890001839ba000032829f1c001e094220004008010fd002520804808000610456f0800c208ba800ba080138723556c81aa080198100b070807e23535c00186f3174000e812f38001808003d1074048804825d4b800360ce66a3000004821c5c3da4012c080059f25d2c4819c456384008a50d960000e08111ad001a6c80480212ec0196083e401000078802a0874edf0000248008080b7ef008b248016,
  0x3c6394002423aae40004082bbd90002ac801a08001bb0f5e70800408106010005888056080439300af848042082a18004e0736b4001208220c3000118803673ef1400646a689c0090080630d01b84c80382bdcec006a080285b014be080720846bb5000054819808422f900006c8038168efc002a08da89d00002880120804b4900059c803c08003df097ffc805402462c0024064b8c001e0804d33001940800c080570700db888016043554000608001070800283058d110014078e08001808a9c9100005880660803e33001c4c80900800f4d0086a481c203cdb804da0bcda4001c080121f00fbdc802419626c00080813b2900016c802a08043f1022eb0801e1e8e84000a08011631fe540804e045354005a3f73b000ec08254990000b8800a08022e106f594803810bf4c00904d18ec00166ddf58005408025f70022e0806c08007c99b431880500812c1d000238801c,
  0x8006650202ec800c02882400140801d5d176bcc81ae0800dab002b0880740801dd7005950802a63b26c00040800acf00941480540805b2b005bec805c0801cb71bb8cc806c0837e5900019c801602085000bc0f650800226c0324004805ffac00420276000050081315d000be080180829b550003d0809603a75c015a0ee11003380800cbb0013a0825e080018d080020b03d7d5006608006532504d880f608322550000948022080013708e398804202dffc00380800e6b00190c800a0800095080010103d7a1003c08acc8b0000a8801e56270400500800685002d4c80220811261002628803e08001c162b63c8022ccadb8004a47045c00400807361001fd48048080d1b1000114804a0ca4500004ce98380350084df050001b8800a080095900396c802a0800089150a8080846b5ba80024080037300483080ae0ad2bc023a0634e001da0800c8902f3048056aa2100009c080b11f000488802a,
  0x80127104e51c803c082055500008480605ba8a4002a0809e51000438801e080023302001c801e080003b25620080a80ba69001920814e7300038480a406c6f4000630b498000c236320009c04df3801ec0ae29000900781d000100800fbb2b791080300800c731f80308006049bfc001e0800805002868802408007cf0023a0831808013bb005d30809c0800137054168804aab66640012974b40000a0c92340012066e280074081a7ad0000e0801808009eb16e85080b8080164f1f6e008008080035501847081060803509003fb48060083ed4009811f2c400580810e7700048c80500801b410726f4800c4ad3dc00160807d1d001320807a0b5c64001ea899100082086695f0000e4806c050c64009c0a6348900000c805008a111d0000c480600800b6f07050480f41328ac00e00800f5b00532485166823a800460800191080025f066ec50008080959b00025c801c,
  0x8003fb083ee0802c08016b50012c8801217875c005e0afe180014080079f27f280801c0d5f18003008020270750a880184ee2980030092c817000018804e0804937018d44803c08004d50e7edc80c008013df0020c4802a0ebe30000e229f7c007e5962b800220800e2f04cfbc810ab83600002e0800269024a2c80187c2fe400a80801723004a1c80246698f4008602695000600806779001370806008037c90015d080820800f4301077c8504400b8402780531ec00646729240026c04fc000240210580096082678b0005248054080002b0fa25c80345331e40008080422f006134805e080013302c0d08002084859b00025c80100a4664003208013f300b3388046080113916812c800c45777c0030026fac003c2eb6fc00080801709004d8c80180824b6b00009480660823fc50000e0804208a088300006480408db7b40014080e68f005e6c8058,
  0x8001f30f604c802808047bf02c28c8024080486b01a4cc808612abe80006080f8cb0004cc80cc0804a39001da4807c0373bc004408028130006a482640807b5f0002ec802e0803c5b002dc0856409c23d3000018803807ecf800182c0a9800660800ffb00265c801e080166d025fd08040100004f23c7f080560e707c0028051b94006c0800161080075700b3f500060825b37000510801e0800b030068648024a0dafc000c20793c000608033ad0182e8800c20f0d0001e08000d303a7dc8026a05e98002a0801ad700544c804e08eb549000068800c1e0aa0004077cee0000e0808261003e54804697e7c800540afc500092080153d00e8fc802a0861b17000028800a2d927c001408013bb00251c812a080013d0746b880b008008dd170308827c07c3300372080071f0066148082080dc49004a28803c0bc2b000060af74c0020080004906002c805e0856680026045ddc002e,
  0x802b270079c08048062e30001c0800fb5002298802c08000a703f92080160802c87000c24803c063a8c002608227410011f0804208000c1080025713164500e20800f7f1745e88024080074b004ce080140801d3f040f88801e23c9cc005e08000e5108900801e05ced400080803d8505c5f4803c091ccab000034800602a950005e0800265022f2c800cd3eef40012080c181004cc88038074788005402bea0000a0803c89002ebc804208102ad000288807a0823821000b2c8018188c3c0082023d6000180801a7b001f50800640a49c0042336c60000212746c003408001cf00c32480440801c330027f481d2080030103f0a8816408004557522c080047c858800840800dbd052530803649d0640096080002f080009d0562690008039028033a0803745002d0c805c05198c00300801a4d00a3cc801804b8b4007045bafc003c0805ae5004e9c80309e7ffc005a0802209005760801a,
  0x800049080008b8df0e5004208003f1006780821612af2c00020802135000f5080ea0801b6b05033c800608007798a953080409f207000120cba9c001e08b17eb000030808091163000180801393097520801808019cf0024108006080b28b0013e4804e0874e7b00005880d807e32801d208006ad006bc4824c08226430006fc8084080032b1a94cc808a0819e1d0010808020080025700efc080420901513000014801c0801afb03c23480500802291000afc800ad0daf0000e05cca4001ea1e088001e0801381003e8c800acb91a80096080092b13ec848008080d4930005b480180879f190000ec8072080da59000278801e0282740052743628003e080219500cafc803a0800139080036d03b08900661ef1d4042c08006470139d480080265b4040208060bb000c7080246c47d800300a89e800340ea9c0001408044f900def8802a028b5c000c32e61c0006082543f0000a08022594b64000e,
  0x803a6d06c21c801e08001c10bd030807e02c1e400149a4144001608137c90005a0803008032f9008a00807e279d14003608007ed04399880020802185000c1c807040e6b40048084579d0001d4808a057450001e29f46c00785ef13400420800af30025e080780802239027b70802a522c540030080aca90003248006082552f000330803c080089b062238800e0800337210b8481f8080435700ba34805208005ad20b5d8801e0832cc300018c81040f700c0006134cc800a2080152901118c801c056a5400664d94300026289dbc001206f98000340a4448002a2f4b7c002008003d700a094801e083dcb5000058802e0862d6500003c80a808064c7000a748048080008b02ab348068080090765aecc80c626fe1000060800b2300b9cc808208008053750608140080035f00e0e0806001f820024a0d6bb400120803581000f1880420805cc300123c80140804261003604807c,
  0x800ddb12996c801208006850e23b08008338b4000a008016e5003d80801e080044901a334802a0f89d00018080118100bdc080440801a230008f881602dbd48036242bcec02d008240d700006480300804a03017d14808e08010fd008d18803008471dd00010880420800f290429cc8018080dfc30002dc800c1fc67400800f5df400240801843000f448022263820000c080189d0161e8806628e77400200800de5048df4801e033c800028059c100080081a0e1001cf080dc08b42800d4ad6d50001e0849c5d00003480181a4eb4015408001c101cadc80740815d2b0014d480f00800e4b148ea481860a11ccd000008813e08036cd000e3c80520328c80018080001f080007f0c18d9001403f5f0004c0b1fd80024080986b000a5080a47425880300847dd800280804eb3004d28801208004e13c12848026080364d01f958805a393c7400880800f5b00207c801401cbd40058,
  0x2eddc00180800fb503de9c805a080089f09294080440805b2b00552880b212b5a401d008007eb01726c81600a4ba402c408000ad0bb32c827c081f745000324804804ceb4006817d10c002808021e900879c802c1a66a4001608001396eb2c080180295b0002414665800320811ff900233c80180745ac0096239ba800400803fe9001218801a083b195000344803608003e50073488006028a54003c080bf9300028c803c946cc4003608360000ac03496800900800101085de8800e049324000c080718700058c80301fada4001008013d900c20480aa081b80005a062f440076080b705002160801a08003d7009b9c82460492a00072117694038a080775d00098880c6084c66f00007c804276c838002e040d1c008408001f3034944801e08041b70003a8803c08001f77ec3008096080368f00051c805c080018d07d39c807e08014a10fb3608016,
  0x800a3d052c508258080003b051000800c6aeac80068080667d004c48801e2d41ec001e082aae500026080a818fe90003c2492d8005808023630151f885960ea95c00360803bf500bd7080180803e2f018320800a080109d00ab848032235eb800100519a800420a152c000e0800e2100612880ae13bb5c00168eb2a0001e04329c004a180000b3839b08006732094001e082063b00174880040faf80006e0815b0b00112c80120800061080016f050a81001011f520003e0801931002a44801c1c5204000e08033d30145d080125f2724005816325400d8595b6c01640f529400640800529003534839806285400b40334dc0090220e0401c0570144004e08002bd06367880080808fad0002488024af1ff0000a0800035080006b7f7f35000e08005992639e080541f73c8001c080009503e940800825a270004008bfcbd0000908006,
  0x84fde000aa1142a4002e4e0c9000fe08024df04fd8c806a08000c52709608098597e5001c003a17000d4576f98028808184f30013288024080151120d2f0803608001370231c4801e0800f590037a880100816a150000a8801e08152bf00309c803c080013903144c81400801d7d0044ec8208080b5c003008010730ce1848032038020001cc14aa800540804fcf0045c0806c087518d000048802a08001a301c014801a08012b3006d6080820829c9f0000b4800c577f5c004408029d700b0a4800c0802c2f0021f4805808007f700bd24802cad0bac001e08003e5012620804c3e52d80012bdad4c002c03ba4401020800355004448801c08008a5003150803e080a5a700067c835e2ce9c800f203a3fc001c08465c70002f4809c080658d006e0481ce0802ec3008c288008047758001e17287c00280f3c9c00840801a2302100c806e025648000408006470077a08018,
  0x80048b11688c808c081a7d10000a48442080018508001cd0dafb9003801eb180004363390000817f060002807b870006c0803ea101b91880a8080bb1f0091988018080063d005ec880200d5d28006c0802d0700886080880800cc7002730807208013af2548d48038080067f002c14803c04204c000a081b671000150802a0ef04c000c035db4001208058b5002b208012059e1400962ba970001e10b2ac0032080038b01e850806608008ef0079cc8040080008331b51c800e48d53800340800dd300e2e0806801ed900316085a71f00014480ce0718b800fc081095d000310829e080044500dd94806e70dc3800e21b39fc00245d687c004e078810006e71041400100802eb7000c24800e02f2780006127d44002a080b3450016a8803405c370007a08004814fca6c80124b41480034c915f0006008000a308000b30f8611003cbe0488000c,
  0x29c5d80024080a15300488083640800ef9006dc880060804f6703a1ac802c08006d92394dc80360f587802a0080079d992458801001b468004811b0380020080d8290006f880822937e4003838cfd400a23d4b00003a08000ad058d048012b8ab0800420322140014057f34000408009f703ede4803201c8d000c008001f3080023905bf9100280817245000780827e89429c023204902000441c7c98000408017f5009b108060080051700eaf0820c08071c3002c48815c080222b05b40080b87daf30001a080703300c31480162d201000080800161080094300b0e100280800b6f01bd50800e0804973002fb48054080247f0016c48006347f000004037698002a09845400480802033067434804e0800d1f05a6188090080269f0e70a880960800bb90c072c80060410a0001e0801835005b2c803608255e30001c8805609dfe0300001480a0080013703bde480d43647840250,
  0x28bba0003208019510042948054329ee4005a03dee000fa120cfc00ba08d048005037035800b24f30a401f2080092571e170808604f39c001205bfa00150071140000a08085eb0020dc8036604bc000080805cc3000410801c09cc697000018803607a0340002ace4b80040080c29f000828801a215e6400d61370580212080e25b00012480d208e1b8d00002080c401ea98015208037d5003fc480fc0501c40172080a6b5002fb8803008135af0009a8803c080013914088080023f575c01980cd75c0034081d8eb000114806e067438000a34f85400260a07535000008801c5e85d0000c0448f800d8080089f0f1a28803e080101f0110bc8054080056500603480dcb7b1cc022a4957e800040580b00024028638000e08173ff0003a48028080d1710028448026031b50001c080022d006b888038,
  0x113990007271074c01780c8cac02f00800e7516fd8c80183bff3c0042087350b000028808a080049347e5f4801e0816fff0009c880345ae7900020290e90001008015cd012b70803606aa4c008002623c005408009fd0051dc8072080079f82fd0880960ae1f4001e0802d710070908018027fa000520d66bc004a080010d1297e8802e10c29c000608000c708006cd01770100120800647002e14805405025c002a0806713001f208018081aa5b000210806e0307ac007208009890afb10811823fc40060205ef4c0058188f34000205e62800900876045000088800a65bd7c00720812b870015f08006080e6e9001b9c8038080031d06f11c800a08051970005a0800c08c16250000188060080008908000ad0655f9001e08006d3003684801a01e2d800e260df74003e080e9e70003088046080f9cd000b64809229e1d80070082893f000078802c0cbef00028,
  0x2a305c00640802c590041c4801a08174a1000190801c0800bdd008808801883a64800620801d9500283c80e405208400600800a3d001f64801c080101f00116480060800e2702e5a8800e08017e90883648028206b8c005a059fb800a8602c280008084a9b90001e8800c04538000480d9450018408000a305935880d4080684d00034080e20b37e4000e0522e001360ce8bc0060cf46ec000e0800cb3003b6880240804b8503721080be75960c01dca98604004ebec00000880809d010060f0829608089b30002bc80040800e2100c21c800e08002f5007820801e080477d00eee4801608001671b0828803607f58400620448a8000c080f077000e50808808515e70001e08078080749b000690805a080f503004efc80bc0805cc900168480286cabb400d8021d44028e08011a700bad880020800c9d00ab2c800c6c9f7c00be081c7ef0004508008080038b3da90080a8,
  0x25a45401d402df9c000e1637600042080057720caa4803613c2b0005a0844e8d000044800608018d9002830800a01a904001808000ef08002f900f6e5005c0762ac01200800b4764347480fa24210000f60802593008484800e0e7ed8004208336bb0003bc80a00800c2503e34c813208009e37aae70800e2b41ec00ba0808495002140800608018eb0d168c8004166614000e0805215002e108024055ee800640802bfd00060080c21e5dbc015a08000d3080020b03e389000608020fb0007bc80360805deb008af0800808000ef08001cf03bcc10030080006d08000f1334461001e03e15c00f4081d08100015c806e06e7e002d434bdc801b8085ec0d000248802202313c001a0800dd30453708034080005320965881ee,
]

theorem S0 : RSFrame.seg 52999911000000 52999911997654 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410510504500110544154055114155451515515554515545145455144155144511545555555545555555154555155515555555555155555155555555545555555555145555555555155554555555555554555154550155155555555515555555555555555154515555555555555555555155551555555555445515555555555554555545555555155515155555555555555555155555555155555555555555515555555555555555555555555555555445555555545555555555555554555555155555555555555555554555155555555555554555555555555555555555155555555555555555555545555555554555555555555555555155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999910991808 0x0 D0 8075 = true := by decide +kernel

theorem F : RSFrame.finOK 52999911000000 52999912000000 52999911997654 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410510504500110544154055114155451515515554515545145455144155144511545555555545555555154555155515555555555155555155555555545555555555145555555555155554555555555554555154550155155555555515555555555555555154515555555555555555555155551555555555445515555555555554555545555555155515155555555555555555155555555155555555555555515555555555555555555555555555555445555555545555555555555554555555155555555555555555554555155555555555554555555555555555555555155555555555555555555545555555554555555555555555555155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999911 * 1000000 ≤ n → n < 52999912 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999911000000 52999910991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999911 <= b) (hhi : b < 52999912) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999911 52999912 RSData.cov b hb hlo hhi
