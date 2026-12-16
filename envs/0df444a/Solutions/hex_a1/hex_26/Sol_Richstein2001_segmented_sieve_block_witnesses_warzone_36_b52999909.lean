-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999909
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:20.374171+00:00
-- url     : https://prove2.me/submissions/32140efa-29c3-4f8a-a702-44248f51aae5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999909. Every even n in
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
  0x4a5e401aa02c46800365aecd4004c0a86cc000802b0e40030080a44d009d1c801c0800259038fc48066043440001e36dfbc003c080078b00dc8c80120802519005aa8808408000a702f3a0801207196400061c23f0004e14466c001a08044d700092081240800b51020148801e080102501179c801408003370642bc805e328788001202703c02ae6836a8011e8d37740396080008308001a30270f101ce08095b9010674801e087da3d0001388044025ff0000a080049d01a51480088b5fc4000a08017630014288014080494500aff0809a0d650c006283ac2800606add8800043d677000020721fc007604cb60000c0a0ba8001207a69400201e9cc4004e080247f04ddf88016080020b218f348038080002f128c0c808260db780008057748004208117050001dc801e080013d06fb18801c0803c350008a09634,
  0x8051110008588078501318000e0861db700009480660802fab03acf08028284c400068061690004c08004090800503003f4902302aed8800160801ca5080c1c8062097ec8000ccb891000640808c81005ad88042080085f069a44800e0805dad000d1880de080051b00d484802e086b9030000f080180d10400050080003508001df05ce6100240810993004e9880160801f970472bc819808001a30800329043fbd00020801e0b000e48801e1702e4002808018f5000b64805606d540014a0809931000fbc8394080552700141c805402a9fc001808000dfd45824814035ca7c020e08011a7003c30802008001a500b090801e08cce40004081658900036c80240841c6b00029480686d9054000a08000bf01a820801a08004b1160fe4803c08275ef00008c803008009ef004bd4804208021b30035b0800ac0b394001e414c000018249f90000e08018a7003f0482dc14f414001cb933c4006008001bb12b97c817c,
  0x8527cb00030c803e8b3f28008a01b3dc018a098d90027e2a738400160800251099528807e052fbc012208009f5ddc9a880ca0802ecd017454806e128638006408000ad148830803ec37fcc00760806f85002d18800c18a8f002b8036600003e3f37c4006a080051500aa70803c03dc68001a08000e512b37480060805c890003e880300806343000298807807f3d8003c0800f290070f0814412b758021a080008302475c80e6081b9b90002088094080d2890001808002069ab4001c57d13400144078f4002e080021d1d27408054076038039008002d7005d4880a40800c83006c1080a008043cf0007b08030080003b080015b045ed1000808003b90b2700805a080598900beb4800c19bf1c006c08007bb025abc800a95bb18005c030c70000a0800fad003054806e2dcaa000520e913c004408008c3035a44805a080408700044080a208227690004b483ca,
  0x8016ed0097388056213d840064254334000e3023d8001c08000c70918c080f208007b50e768c801c080040714931c81f20800107011ac080500929e000d6080cb9900018c8056081c7d10000f8805208ebfc001810535400e001bf7401f60802c81000708802c08002cfbad31080a008529000ce08003ad04bfdc822e01e9c8004ccd70a0003c030588003803e2d80046212424001e080006b09c9f08002097c28b00001c800628a2a000180806ac900607080340801c13000fa880380800125118078800c0800355080041b006641030c0800dcd17fc38805a0801b3b03f04c805809063c000c085187500039c80060807321002fa080c00801a35015ea080441ad488016801bbf8008208000ad01f854802a18f15000200989eab00001080465d4f1401a00800b7b00d9fc8070525bac00f808016d9000be480040860e5300024c80060800e7109ea0080540802b4f0019688012,
  0x8115b100054c800c0a47cc000c08005a7025b54804e08ddb000aa106b340004ac1ea4001a025760000a0b5c5c008419886400d401af7401da7c92b800161000013833b8c803c494bd400300822e130001bc803c0802a6d0143c4800e08014a106d6908096212aa4002e0804aed00e2c8807870cc3800380800fb3021e98807c08244930001b080180800281638ac08006422934000670f3980006080812f002364801e04db200084080060d023178802408058bd009ff080240db708004408001e72a9dc0811e097700b00002481824efa000004ce9d1800980871e0900002881560802e1f00113c835e080028d0ec0a0801e08005951747bc800628a208001208001f7020244800e3ed4b80010126a68003608126490000e480380834f090000a4803c152c84000c26ee7c01620827f5f0005d8818c080dfc700037080040803023003e888030,
  0x800f5b001cf8817a0350ac00080828fc100022c804202e2d00060080050320f990801c0801d410074288014023a700018080474d027640802a0801b9d003424808208004c700ae1882d00802ff500e418814a0257dc00600d43dc007808000a308001f313239d000e0329480024080a2d100226080660b3c5c002e02f74800ba0815443000d448014080010d01f4a480060889789000050800c6367d8002e0832dd10000848002c59e7800120822e7900007c802a0807e6b000aa080540ef2780006639c8c00c012408400162128800008080013700c550800608094c3002324802a080370101eeb0806c14298800e21bb0f401b8084190300022c8010080017b014c1c801e314ef80030085079d0003a8805034bd48009608025f90241f4807008049df006cfc80aa3064e8009602a314046e0d474000e44ad11800b401fc30004c0808eeb010a88801e,
  0x2cbe18007e08179f50000e480240c5a24001202ca30006e0800b5102455c8082080476f01521083f80806d0d0007008070080281b0041a08044abfcb8006a08203770010ec800808cfa4000a080001f0800959072de100086c89f000720801b910036ac80281f6fa4006c08002b30086348020080026b080031300f09500721357600034080222111668881f20800047080037103356542542c947c00100800bc351c624808c080246b000dfc8016080a2b300391880140800e950180a080600800eef221560804209f25c0378080215f00203c80ee080011b085890803008002d701ec908060170b5000060800dd52e73f4801e08011450030488014080782b00244080180e8690001c05a19800740801faf000ad08018080e6630004c080122d53840004083363b0000548038080357b000604813008111b3001a3484f20808ac70005a0800e08030ef0082cc804208008296953c0804678c15c004e04f9080074080c773000bb0810c,
  0x296f38000a02bbe4001808003a91ad864800208029ed003110803c080033d01862880ee0b9cf4000c0450240050222824001808028df0220348004080108703ad4c802a08000ef00f078804e0811a3b0001bc800c06372c017a08007c3004d10800c0800511255cd8809608529ab000384800ed9af50000a080201d0d6284806002f01c00aa081cd150001b8802808006490262c8818e08011450195ec80640800a3d07275c801a0800fb501a9808072080f04f000a0c806420154c001e081e30d000e588018080083300901880f60800e7d024d5c83f808082f9000de4800608008e1022880802208000bf1907ac810208010c1126078801e080229d03453c805a953ad8003e07a62c0030cdaeb4001c09e19c003008006fd0946bc804a18f440006c080194500269880b80828313000a3882de8a913c002408002cf005f5c809c3eae2c002a073aa8001254d10c006613155800a0,
  0x8017b304099c800a0800eb90ba150806002481000180815adf0001808026080044921cbbc802a08001fd3eff6080240819865000118802821d428000e08013c3005f748004080051145e9f480566ba538006c0800be10048a0801208009a900229c8070028f5c001a501c68004008005db011a78805a0830bd50002dc8134080059f156274800452bcfc010e0804e3502d738803c08001eb02a150805405d3a8011a0801a871f020c803208058a9007c108670080078d008df080068def1c00680bc195d000004804208041f903faf08004080b26d000408800c080025f00825080800806187000a70803685d6d4002433d4cc004208677cf0001488054695e300006a95b740078580184001c08001e7056b2c80a20800493036978804a25922c00f4081ded3000fe4804e0800089325aa081e2080a289009794808418e02c00d60808ad7000a0880b6080062300330481d408017770010fc80247c8e3c032a,
  0x80269f00e55c801208000b3019500800e4aa64c004e0807271005b88803a08007eb0c73bc803e01c4c8000c08035770226408024080050b004268802808010bb0327a88068043178002408005810075d08066872e94003a08015b5000ff0803c28c008001408015bb044570806408002f909166880962cdf6c00901f6e9c03e601f1b000be30579c00200bedbc00100808759001af4804e08020ab0121c8802c4192000354080026b01a28880f40801f85047af08056050a1c00460bcf8800320b7d6c0018080035f004c0c8004080008307c764803c159444001408003a1064b74804e01a0e0005a047a7c0094401ebc00140c2e407000004801096fc540030080155f00735c80020812a0f002438804c080048b75bac080fe08011ef13e3bc8010080179b17145c807abd6310010c1064b8022408030950269b081a8331c8003e606d2040018,
  0x67c1e800840800d8b0b4fc08068332bf0000c087b2cb00002880d008000fb080067901de690308372c5800600801813004b28801e08002a508002cf035535000cd093c4000c0997ac00580c7914006008006850be8cc8036080006d08001af035b21004e080602f004e0c82be08002dd0dacb881ec0812e2f0001508006095a9c000c0f28a4003e031b100040080035f047cd080a20ddc3400d408012c1001bac804208002d702a5e0808808000b320a8d0800e25ad340066081345d002a0882d40800985006c00803208093dd001084803a08006f72b22288026080008936d79c806601f030001006fe10003e0801b4f00b464810c7743840156080083f04cd10804407a39800182b980800060231bc00360800cb3007b80802e080050b8d4b24812e052c88028808013570016d8816c1d5e60000c2891e8003c0804483053b5080060801e4901629c806270e880004c080033b1a2de882e2,
  0x72234005a0804ecd0004f8804203537c006c080246b01fb3c801e0808bff00afb0803c2f6448002a080017500e6dc80f868e0f401741fbb84004608511e70001e082e40a7dc80054094227700001080780801181002740802208002f5044ab4801e08015c100c0c08090cd6b6000020808e6900584c803005f4a400a803703c0036080035f047300802e08ca91b00003c803c0800dbd00fa1480c60800dff00c1e0807e081037f00206480380835d9d000064803a08000ef99bf408048080181d005190840e0800e5d0017dc8006a11e28004a08023c900147480103021fc004496acf40076872b20003e08006ad002a74804808039cd00ee548012080fa43000250800c0800bfb37373880180803f790050a88318088959f00002880226f548400a808000c104e75c805602517800220812ed1000abc80840b6424004a0802e39073198802404481000be02cb2c00249a90d400a2,
  0x80040930b65880260240bc00a0080143b128e2c804e84c9c00044bdd47802a003239800d208027e30bbea4803a468420000cb07d68005c08053fb000dd0804c0804c0100247880a2080073774a6e48054541b84004208008270b2458804a0eb3dc005e0801a6900cc7880720927b4005a08008e100966080e4027fd800144ce05000b208005d513e93c80aa0a6c42f00000881b40c951000260800cb5115f9c800a023df0001e08043e7054b7c801428b974008a080110b001658805e14898c0194080e1cb00010c853e0801c0901c36880020801349001c2480520800d69041f70801e0804b130014c480068f374800180803a79027be8803601b84c000ecda5d00120080138b124c10800c03846802040800287014a70802a0af0640064080017b0685ec803208002f90081b08058089c0a1000060801a08363590001dc800a081e731000c488018080002f08001c91634e90006,
  0x803e0f006110807e09e3947000014803a51d440001a62f38c004e3efd100016559a3400440a35a4001e0800bcf03fc8080c00809355004d00803608033b9000a4c807c080793900885c801208003134f882885ac08518db00036082f408004a307eee8807209a9b6f00000c80060804603000df8802c0f7c90004c08242cb000198806e08020c502aaf48016338790003203f46c002208729bf00010880560c5c74002a12426800780800f670f1528802e19fb84000e04d8400060027080001e02de8c00485071340066106268001e09409c0084080181d0025fc805a080648d00829080460801933001bb4833c08001c940fa1c8056139cc0002a2fe234001c0c47c4000608140800684f7e5800f60800e4b0fc22c836c08003cb5c9b948012080010f02e69080460800b65002ff4803e2b1ee800180a51e8000a16d88c001e,
  0xa0d4940022053d300024080946700034880180800de74f939880180820c21000af880c00800d0f06dd5880aa0801b6500b41483460800a3902db2881ec43c650006826716001fc0803a630350888038084045900003880601c0af800246293500004205488007205aa44004808004d505535c800c080a7b1008c4c803e28742001180344d000080804b5900a9a080c60800101080024b01421d0082080010d00e1f08008080037300d9c0801e081b5bd0004b480100800aa90073448026612688000628b10c007c08016e1002bec801208003cb01e2d080a80806ae7004da080c801f01004f00800e7502cdf08038080024101a5c0800c08010852e49388004080175d06a9e08056080025901bc4c82c8080563901d37c80e40801a2101557c804e0e1c000042080363b00a83c800e48c9e000160800e7d00a1f4801e080ba1700124880141022f000360800985001954802201d760002c0813adb0000e8800c,
  0x48cb10000608004a900c264803e08976cd00002880a8080142f18ba58809012bba80046100003b1068548042080161500841880480e2e780012217eb4001e0df2d8001e087d81f00018c803c08025e100108c80480801b37160b84801208001eb0479108018081c0e10000c08044094fe8007606cf9c000e9b1eb001240800cc700199880b408001910c7200801a055154001e08002f50758508028081f1630003c08020080004f0341008028070ef00102080921500d1c4800277bd0800820805dfd01724480060805efd0006d8802c0d04c0006004648000dcb8cb78043e085c06500023481504ae3a4003008435470001d4803c0807d5900372c801a080091d011fe0807e342164001e6bbb880018080c5d700029880ae04cf34000c080944500035c802a1561d0002a0251740012365c4800840824157000f1080900803bad001c30803602e4cc00a8,
  0x8039410684f080143cd5f8001c0b6a90001e039d5c0066024ee80056080465d0008848048080063d01658c804608016bd1e71a0837808000950748b080180801159048540801e04026c001408ecec100004c804008025130ceed4801a2fc338000a857184001208002e7187e90801a0d4cbc000c083a08500062c8004080103d003504804e08002ab0cb880801e1c0ac4002001b824011827ab0c008ac45240003c080d1770085c8825a080027703202c804208012cd00c2b0800a08261fd000bf4800e080025f04b22080f608089db0001f4805e0800d2d00a9f880fe02dbbc000a082a91f0002b8808608021b5030d4c802406ffac00280804c2d03dc2c80680cc60d300000480782db684040e080100f0191688142080163d003e0480120800e2100b40080080943239000010802e08dcff9000024801801e14400d408018b300094c806c0800dc9002a0480962f7f080022080a56d00086480d2,
  0x6faf0000a05adec000e0803ec5040180800a08008290118748014593a74000a534750006eb1bb6401b45411c4010a0db3f800160800199010a94810e0a995002a07292100024065bf8002615517c000608029750124108088081039f000960824c08003054dce0881620800175022be4801204056000680820a410000b08018080f463000520802408019490223b8806c02830000e80800e5701fad081800778b0002008001df0306b0803c11217800300800d210047d8801e08072f500988c8006080036d068e9080303f3b5000e82a7c20004e08000112315948002080008b06460082b20801ead114fec801008001eb040d948030080078d00d55480540949a4002a529ce00006080392f000564806c03b5bc000e02e4e000660806c7700052c8030d1a36403de08006cd01afc880e4081d6f9000370808213167c00120806971001d28809c,
  0x45da1400a02cea04000c080018501296c8014080023901a2fc801e0813a3f000370806c0802f57000818803408114610000f0809e033a1c003401f0a400e002436402ee0802fa50006d084a28e308c00542ee27c00720801b590008408020080007f40c900800ace11d4002a4fd118000c063180000e0800ed500ef6c80180800443097b74802e0802dc50022c880a4081428100047080841060e8002e0802e3703422480500803901000f1480ee08001d3199f508048080007107cce0805008011c3001180806408009f501150880180ed0d80038080548f0025a8808208040df044d54800c0800d13027c3c80d24097880084040b3000e008000c51535f0804c4c924800541b405000202c7a90003608079af00047c80b21e1d40003008003770907e0803608003f16c3744804a0801091002de080461b026402cc28cd2c00220800eef0288a880142860300150,
  0x803bad0009e48012080075100ca20802008014e31733e080060802ddf095704804698c358000231bd0400240f6d5400180801feb0299a480700802bf30667148056080058f01568080465ba3c4002a0800c5f012060808c1c4098002a724ed400420804e2b01b350804608006d918485480e002729c001c08993230000fc816e14661002123689d401080805c7701414c80a609ce10000233d40c003a08000f10763f8809224ecec0094880f7402d008000ad02c634816a5a9e7800180801cb7004168805a07697c00160802fed0244c880960803d03000474801e080edf10005a0801e08000c5019f14803e0cdb3800120801807002c2480ac05c04c00142149ac03c0080002b7ee32c805208025cd022da08024447168004e0ba7a4003c080395b07134c80860801a17000db8806408012291d8950800201ce14002e0803347000870802085ba700042,
  0x126be0004c08114c50012d88128080025100ad68803a08047b102706c803ca4ce7400b6d56e6000e2080f7e700012c8008080aaef00197c8072072d28001608009a903bfac801e0800061074580804eb0f2740074c286e4002e0860a0001e03d47c001a18c59001861becfc03c0029d74017405a724002e080005323d1e08002093724008a13b8d80022086094004e133878013a080011910e8b4803a0235800012087345f00003c802a53c47800ec09059000486ae320001c04d08800240804be901f32080060b313c00440805c29003d94800a0809b930049088048413fe8002a080862f0009cc8002080a2290010308010080c8ed0028508086087c04300004c8126b67068000a08006a35ccba4803208167630009a080281ce8d0006008026cb046e3080a4da6098070c080103902ab10811ac704c4003c,
  0x45720004a0800e2f39b924802a01cbf800060ecbe40036081d07b0001c080123091c4001c08051e30034bc8014080017f06faf480be7838400068c6c1f0000a4d1b1c000608002ef51b670800e28e83c002206aa10006e0ba16b7000004805e0815ad90015d88278032df802ca0805cc9003e74802a080019908001c100f501009a080006b021e6480bc080023309c7dc80460800a1f00d12881c416b2c0010208dc7400240801da7041b94801008036bb002ebc800608004b1008598803e12a5bc003a0805527001f68800c0800dfd009e408066080019107923c801eac114800180800233047628802c14461000880a2a20004832055000480800089080015b05a90100480221100032030b2c00046141cc0036080100f5686f8803208031c301ff648016080e3630048d88006086ed4009608008e10103b08020080576d001670800a1b49d400b48e5894019a,
  0x3502c007c081285d0006e4800c54435c0036abf408010402032000062467cc001c0801279001d1c8014080018d080075100cf8d004693e628001e0823d1f0000cc809608000df0207c085fc027ce800062c27d4007606f210001808008bd3b2260800208001911a3354803a0fe0b8000601bf5400022796880022162b7c003046b984002406957c002c51085c00840802a5f02dcf48216080c71900826080040809e27006be8800208019b50385ac80540800cbb001514800a08077590014e8801e07fa64003608009430117f080624fbab4000401ab5c01040800277381e1480220816541000648802a080062f0f6dec800c099ca6300000c80260e93e0001c3594480068448ca8004611badc013808033b90448bc81fe021360001a080022d3683b481f823b0dc00c602539000fa080008b03ebbc82fa08046f9000ee88054,
  0x8107d10002fc802408e54ad000064802a08007270020c081180895329000030802a080129705f2ec804e170a60001a08007e100b3e4803c0801b6b00082c804008025f7079b0c803808003470428bc80164d6b3800e6a4dea4005a01b78800340841f11000390801208006a3024e64803608026f5007b6080929fe5840034080156504c1c48050066934006a122ca000200806c9b002120803c220c18002297f5fc00120dac400020bf0980004687696c003c081392d0003248032b93738003a1ad15c033e0800151080025100ba5900b40803afd00d6c0813808025cf0035308060050e1000161fc7ac008402d1d40018025e0c000c08005cb181884801208065ff0123f080243aab08004e080485900ebbc80480dcd64004e08001250e77e08020043ca0006008010bb009a60803613deb401d2076110003008000e34e73b080c02ba0700026,
  0x8016150bdee4801008002390a0c2c801e0802605058dd0804e080944b0003cc801e0800a9900faf8804e02c6dc0206080438d03b21085ac080030502609880483046d80010031d88002a08029ed000744805462e80c000809a3ee700001c802e0b4de00006080153d2256fc804201fb30000c096738000608011fb0153cc8006080095502aba0801e080089fb69f4c803808011f546fab480463b91d8001e080017f15d95c801808029e90037bc802c055d44001608003a900967881080800ddb00562880180801f0f004ba8803e1ed124003a028e48000c080dc51001d10805c1652f8000c0800af30f14e0807e08039bf00312480222800003b4f720c03c0800a8500eb988038023c08002a0850fab00021480280805e69000e34800208004cf01efb0801808002bd035ce0800408000fb00f378801e084f85b000204801e080052700882082fa1e4a040008026dac058e08004eb01168080b80802395002b50801a,
  0x8007cd0b1d68801e08104cb00129c804401cc9c010602bed8000634f56c000892294c0018118964001008009f56c567c803c051b4c00b6080060d09e9a8801e091dd4000a080091d135df8800c08002830089a0807e0245dc00020be9600084081436f0000f881aa086b60f0000d4802e0801583005da8811614c1c4004808092750007048672080205f039ae8801c085d9a7000150803e0468940040080b93900024c801a08059210006a080303db140001c0804219000e8880a20809b51001a64800683e9c8001edcdbbc00380800199a7143c800a08000f147c928803c5f010000360804b770029dc80500807b9b00075480ac0803e1d0140dc8096b064900050025f3000ac0802a6503b59880629c872c00a80800d01002bdc813208c300001c080042702713880e4228300003602726400380801ba700238c811a0571d00016080074b008ea4802c,
  0x8000d326f37c801208d6649000018802408008f5a513e08030080477d00090080fc246bb800cc08002330f489081fa08020ef001684806c080b4b50040e48058064a6400081a53e4006a0e505000449bdd5800a6080049d0099e480180800647141dd480062d7b00006e091397500001c8004b25d44006c080f0010001a4805a08097510004b0811c09f4d8009a05013c014a807cf0006802be40006c08701d7000028822e0800175080021d00b92502d644c0200078b5b5f00046086bf410000248024080010729e1f4805006e17c002ad232f8004697907400060824a49000ab0802a081006f003f0c8026080303708e0f0805e0800137cc32dc8002080422f00077080b430f2f80060080008b06e528803c08001cd011170801c08013672371f8802a08001010115448018080095f60e214809c1412ac01a608000591953508136081aa401d609518800dc0801c8b062580800c,
  0x80425304f54881823ee78400360806c8f001ac8805e08072a300098481944cfbdc0028081019f0000e4802a080035b025c80806c080796700f3a8804e0800d0321f8f4808406375c0024080538f004f1481fe080156b051840805c41f66800640804cf102a6c080625edb9c01240800ce50149c4811022f864006c080c1c30002e480dca560cc00480818c4019a08010e7013640802412ad9800643b2e30003e08015830011e4803c3f91ac004e1287a0003403c7f8000e0801d1b00197c812cdd256400ba080c3bf001db0800a2317d4003cdacf6400180800e7101d70c803019e78c004e0cc3a8000808160b1001d18800408015cd21c6008050080051b00d2e0818603c40403c008002410800347024575000a366240002408fcfbf00001880240801bd1004230800603933c006c0823fd1000684801482aa4c00700800277008a8480320801b37112e20800a,
  0x6be09400240801faf0076fc805e085ead7000150807406aec80022082baab00011480560a5b180016dadeac002a0801da500094880ba080041906516c81580c87bd90000048148963aec00149182e400600804bf700047c8034468e940102119190011ab2401c005c080c39500037481a208013f919c440830c08a703b000078807a4b518c00a8080210d00157c8012043dc000060803f3b00046c805408775af00005c8010080002908001e73e2b0d0006bbd820000c08013bb0016688008081406f000a288016080014b08004a300fa45002008061b50007dc809c0a52bc00c608ca21700003882084f7358002c08001677266208030087caf5000140801226a2e40006082e21900043080040800049073728c068082a08002808001cd08d378807e0800d3f00cf0c823015e98401620805261010df8801e090674d00003480065c7400002a7406440022428d780044043e200034,
  0x42fa3c003c0d219400ee08000430712b0803814264002a0080111500140082500800cbb0013e081320c05ac0068083267d00077c8088170664000e1f670000460a2f24005a2c0dc00008265f70003c579428002208056150038ac80080807ba10003f4800a08002ab3f099080060803e57000dbc801e08000c7013cf8804808389bf000438806e11e75c014808079ab002c6482ae0813373003dd0804e0800dc9044f44802a080096b830d4080103ec6a0000208004450150bc8042263c680072081e83b000874806a0800a8579a760805c08039290072388198086bf7d0000888004080b4e50005108026c1044400520804b6d006f0080a8832a7000980801567014380800a080661d01ca04807e08a5d01000090801408008c300342880360803eb900565c802803caec04100801ca30012dc81f60804c670055808090186de00092088f52d00005c803a080020b03f738804408007db3d2d408036,
  0x80044f02cf88800c0800c31071a9080420802965001cbc800c08002dd0571d4802008003df04abcc80120806e29000370802a0800c6d06880c801e080151f08d08080126c82fc002a034b3800120806719004114801804e70c000a0806a3d000660800640f8e400120840ad70004508054081a3cb0001c8801208c1cc005c0645bc00b2080043f026778811c78a7f00072080373f00663481f6751980002a050d24009c0812fd70002348306080009706bef881ce08000254208f4800e0801bbf0010d080160803a670004ec81a4080003505b914800c2706fc001a08002a10077f080060800d3f103334801c080349d0011f4804e100000b4bb8b0803230410c000c08017410019ac801e08009e304c0d8803013d0a80012cf193c004208006470d48708018074020002201c8240008128a7c0012089494f00005881720810d2100066c80600805eb700b184800e0800fb5005e4880720efa0400c0,
  0x8003131b5358807a4f093c000608005772a3ed880220d1c34004a08003d111db00801e08c86b9000094806026fa64001c6f216c0006080052f020640807a156454003616d4200030064c000060c6acc0009c082d33d00009881d2092945100003c84c20803d1f000660805ca8306800b80453780102025d1c00025952d00030083922d0002908012067a5c00f0080024b0d9ae4803a1561c8002c080043f00e480801c08002650589f8803c8b96b0000808000252b04c080180510d00030080aed100311080361c41f40012080017b01b5208006081263b0012dc809008af53b0000c48034080451300995480560c2560001e080013308ef948018080092f5a0f9480780845c0d00040480360800827011908806406aad00032050bb400100dbb34002c08006a301a89480426b13b003060803a4b0012a486d011166c003c0801583023b448012,
  0x80da3f00014c803676879000181a980000522c1d4403420800e4b00e418803e033acc0012080055d02a8f880360800dab0030f4806a574578002a080319f00e9ac803e523408014a194c1400840f3314001e3402700058080018500fa2080020800bc300f32c804017504400020800ce51faab8801e0844537000064803408bc45b00005481e004730401c20802263001bf0813808003733414c0805008001bb08002d705fc61000ada7ef400a808017a5270f6c80327e33c8003008000490ae1288058207918005aa65b3400320894d00006b3b0e4001e08003cb0081b8801208086c30007b480069c4388001e5ed434002e08012370016e080aa0861f4030008002c508008ad005a9500104eae54007a0825e41000e3880ee083ed400680804e3700456481d208005511e9a6880b601f6e4013077af6c0120150c240192588e580030,
  0x8005cb4305988034080c03b003060803823c3f00028274b60022aa7c0b4007857bf2402f2080147100265881b26084a40006082906b000068809c08001a300d5b080400802f09000570805c095ee800120803ba7013a8c80220807c490002708056251fe4000c0803c35003b248004097aa19000024812c083e33f0004bc802409315c900003c802a1044300012083006d0000b480207ff6cc00c60800115025940801e080975d00184c801c0800acf42483c8006433740000e89995400701257b4004812372c003e0808587002d08820e084a3b10000b480e40801139002dcc80380801cf9009af4800a0ed810018c47bff8032a080159b06255c824c86046c00660800727012c00805c5099a800120800dcd00d9e480126e7b000004080008908000a30786d900500801093001b988024043bb00010138510004a080409102f5fc80060800c0b1425708030a7e2d0002a,
  0x80475d00b588800402e98000660805f3300975c807e0800fb500403880b421345002a292d0d4000a08002e7036d6880c608045bb0012e48038081123f0049e4801e08016e10010c08064080002b080044f07fb19006e18889c004805b504005e0827b59000990806c543df800da080233301f48c82ce083d7a1000048801408012cd018280807808105f100125080240800239066ba880a8c709b8001008040a3000ee880500801f85002638800c08026ef0a2b208064082af97000bb880120804bb300e0ac807808005a705bb0c807e07e498001a1f4cbc009005539c0096084d2b7000058801c0804f09009030801208647bf00003c81380bc5bc00de08001670105c081ac4bd8f8038208001b7025d6482881fb39c00020464b00022080051b6684fc802c39dd6c0052080006702cd30806e0800c11026df4801608d67e700001880141a92a000062bf3c4005e08000a702d5e8809871a4780030,
  0x8001fd080032b0133c90090069eb8001a0800455055eac8024080c547002d8c80340844a6500006c814c08045d90021bc801c04053c001a082ce6d000b60802a5b70fc000403923400320801741005ea080363ae85400406a7094005008001850800265060a3d0042020ab00010080f80b00273081c8080061101cf20830e0cbba5f00000481f048fa8c00a20800653003a208030bfab40001e0dba14000208000e337d98080180800ad90043f08010080012542e370802c23e3b8001e08288c1000344806a08008bd001f68800208307c10002a480300917ce3000014805e080335f05e36880128207dc000c09177c000e2ded1000346caf9800a201da3c004e080011b033108800e050abc00ae27c2b000ca8b4d54004405cb6c003c080094305272c8028130d4c005608000a7359f00802e443acc0014738b9c00180800821004e8c802408001990ea2a4813e,
  0x9e54cd000010806c080038b0089d8804c080f8a100288080e608037d5000ff4801001c0ec0006469a88003e0d5ea400160800d8d0430e0802c0800dd32411a881787086780062081ac5f00059c8010024c54000e045938001213575400307e06ec000a08004eb02fa00808cb96b88003c08023c5020db080780800c0702ab808192080260b041744802806dc2c006e080022301dc9080a83acf6000a008002e7b780a080320803bc302af64801608047ed000e10800c0802e9306b20880122efa7c000c0801511001d04805c114d0c004c080008b080022d019e9d044608014d530f0e08268080277705721080500822d51000190800c0cb1f8000a0eab940012080006708000830320a1003c0dafe8006c080c2ff009450802a0800b5d0049d480500815805001e8c80040802eeb020424808a080010f10bcc0810408082f10005f88042081d86f000a0480400851ba700018c8026024478000408001cd040aa0803c,
  0x8001a5a92db080300802eb10142b08024080016707fe7880240805fe700474080088e73500016080309100de6c800c04f05c0092080ca01000e088064080481900420080c20802ea50254bc801202bd1800221aaa8c009074e4f400680869071000094804e0802ce90389c880840807b3700478081d20f0f9c00a40800d01002cb484ea080307d001a4080bc547a380006cbe54c00043f60840054080440b01ed8c804e0800065054ab0806208078fb000c74804608c220005401be280002034eec001c08027ef0028bc803e1201c000ea0802275001f9c812c08007b5bff0fc801608019a90010688018160248000608010510022ec817058d2240084082403d0001cc801608005e7068b988044040e7000460800c2502aef4802a08045e30082b08044080023300fc588310080316d0058f88150472db801f4080bb3d000500809a0809fc100678c802431ec3c00300800a21001704801a,
  0x8004a90a4b18806001fd7802948874b000100807e350055b0801eda079c000808003cb009a54802e081370b0003a8800208c01c9000014800a01dd30006c0800083c011b880720800175901d6480a8080147101a8ec80200bc404017a080701f0005f083dc080017fa7638881be6333f4001008005f328b75c802a76684800020803571082ea4804647b2a80018037b7800180830e80014966ad000d0a0dd9000840800bfb9f2e38802a080011901d8ec80321813d0001208038cf0006ac80c00801c99068f54804e080534b0020508078083559f000080843e0807d3b0034ac8054082db4b00005c817a03ecd800903566d8002e1d8314003c134994000e083134b000068801c07f4a000480937683000030807e0de6fc0066080156b01b348802406c7800078080045d02c31080de08009a310faf4803c0800371080060d00819d000c0800f430e5dac8012080b5ab0014a08078,
  0x81a30f0002f4806c080821f00021c804e0805a1702bd1080ea080043f00bab481460800977098ff0800c0895327000028804e0808a8501378480100801a7d1005b482d8081714100023c80600be55c001e080e14f000170802a134aac00120800427005af880101496e80030086f7a50001c88042087bc400ce1ccaa800103d4898003e57fb24004e080112d049ac085021061f400c6080f2930055508030486d5000140802d650015f880360400fc000a099948002408004d5003720800608007c3004ddc80622225f0002409fcf80034279660003e5010dc0118082cce30006b482d2112ed0004c08002cf31fb7880260805a290004fc8028082411b000354801402183c0010027ef4001a0803703006fe080cc2990f800184688d8004c05c70000b40801e250203e880060800f4f001e3c802608807a9000040808e523104003e3cea280168,
  0x8004a904cecc80260800ffd0355c0801e08002f50913348040081df8900018c800e7d216800160b97e4000e1706e0000408001910213d8807a0800071072ac4800446967400360824b3900009080360800c6d00285c80121285e0008c2225180064080035b004740803008000a78687a0806625d76c02423781300318080016f0777e081a417ebe8010808323c3000688807c05f5b0000608007bb3bb224808a081f295000150807407c5b80052080008b087c6c804e78628800060802b4b01e84c8018080314b00723c80904801740012057af800140800cb5003160800c01c55800100ea64800f608e34c50000248014080a6d50047e480100803599000ec4806202449000060808ebd000614802e08011c500a93880a408002bd007dc082b60aaf9400c0b1f0e4002a08001cf0ffa80804e0801e2f0075e48032241a800046831d14003003063c0018,
  0x3cf55c00423d66f0001008000c1091f5080660800dcd032b14802ab3625000440800071080007f16fca900160800a3d0d9c14803c036c3c00420802c2f005640805c080264b079df8804e0809e4005e067590003c0766980060083c7f700043881520629840036080df2b000728806a4950e400c00800f47115a9485c621ffc8002208132ad000114814a0d18b000a23784a40038080199302e6e480400802ce300a1348056080013308002b30a9ab100c6080983b0091ac8034cf876c003e08013f9009160800a0801981000ccc800c085055d000174800839c194004202ae6000e80a74900020077bd00006080335b00135480041bf5ac003001f02c005c056c3c044e0820f750006788146080201b00116c81260c4d500270034630008e3d8f24005409fe7ed00000c804e0b94f00020080162507e530804c08008834aab28803201b0bc0034,
  0x1de64000adae038001a084129d00008c80180819df900163c8010066774001e080006706ce58807208067370157bc80122f937000260800151052724809a09357000a80804ac300c0c080c80800a3d018af0807008002f90b36d0800808000d3057640803c0802acd000718801c080033b00de3080fe0812f0500109c81a4168acc00f6177fa0032a08364c300010482fa7968e80010080655f000e2880422834c40078827754004208016a90bfb808012584a24006608006cd3fe850804808000b308001372a0c01002a08044fb00a32c800e025070000c668f78001c08003a100a2c0802a14319c000c083cd2700048c801205d75000082ca7a0005a035d94016e08000830719f082221afb1c000c08187570000bc805808003b3006b9480200cb076f000004804c0b6c040018052ee4000c103c74000e080fc59000e788046080328d000f84804208022e101e46880c2,
  0x80055d973e0080061150d400860a8e98001005d6180024494b800096080015b02e4ac80b0084227100026c801e03531800b4123310007208000ad016bdc8096083e881000040804e083cbd50001b4802a0801c09001af0803c9570f800ee0801bc5002afc809c31e1bc009c0802ce1000bdc81ac01a2b401c008022a3004bb4842e082310100020881907010e800300801fe101a7a8800608008e9575bbc8012085b33f0001f8801e08473410001bc801a0804e790003b88042080800b00e08480545643a4001026a65400780800095336f2480320800cfb195778801c080028d309d2080020803d97000404804e08a65d300004080300894e00004080090707b4c8813e0a78ec01520938d97000028804808bb63f0000888066080673100848c802e080fe7b00348080e4080763f011868812201abfc0070080052f08005cf00819d003608032f9000588809e082ff7d000074802802b74c03fe0801583001420805a,
  0x6e550007a108dfc008841d5dc003e08000d3080011b0f311103ae3aede400240bab1ab000004804008001330d1b2c80420801ef703dcf8802a3fbc0400180821d5b000ef4807208037c901fe6080b4080c10300046880cc18000170e71e08024083eeaf000048801a0a448c00040866f19000054807e39b2e00060020b2000140806fd301209880b451cf700264bbb878011a56dc44011408006fb4b81ec803c036ca4002a0889c2d0000e0800a18d86c004208015f7000b88802408000650342c0804208001d3008124807a1484c8008408432d9000040804030c6c000b430e3b8016a0801e4f0d94cc81bc0800e35009034803a080015b016ed880060808db50074ac801836d8fc00020803e2900173880a0086ab65000048805a0c76a401c80590c4030c08006fd00ae24802634f3d000104d133000080801ac9072440800601f51c002a080fa3f0003208070,
  0x801fbb16d650805e0297540006027048001a080098f00698c80b208011470058b0801813f8000006029f6400060805671002bc8802401c020002a19e21c0092081bf3d000338800613771c0018319db40036029a8000480803f0d00043080300535d0001608004c70cf3e480ea15549001ee08003c702dfa48120080ecb9004574814402d4cc035a9d419800e40823cf5000b90803c9dc948000408003059f27908008090d60003cb345a8008208001af00e0dc800c0812ce500195c8044059cd4000a08019b50225908012080003b08001df16dd85002a0801279000f48803208002a50184c4806a080044f789f0080cc08006d30097f88030080155f04ea98804808139eb00376880120882fc004e0815127000648801408016f901f3f08130080281b00273080300800a6f0f7ad08012043c5c001801bb7c00660835b27000510803c0a9008001a0800ceb40ce64800a,
  0x80036d06bb4080100f98a000500812f71000400806683f0a4002a08002f504796086fc08008f974a38880164b8154001e1642800006bbf80c005a080001f50ebc0805619abe4006a0814add001a40802a0800e21568b548002765c38003607d254003605fef00048284a8001b40215e8002a295764001e0800c7799a4e8801e080018d02bc7480320800d8707ff48801c080008908001d3078ff100680801eef002b60808a053dc400166f41a0009008000b555698083260804aed0029b48168a851dc015a08179db0002d080e0081b6eb001df080e2080062b0142bc803e493010000a080035b0526ec800c1788fc00080801b91000cac802eb7b508000286be74003431943400aa76434800241a83f00004080b263009cd880142501600166034cec009e08014d5000c9881aa0634240208086467300023481b60a0c98023c,
  0x69e5c40264080023304b874800a0378a8000820bb880324080051500301080060802b4f002e0480460801b6b0136c880489e76a800121bd62c00260800e7d3c1fd8802e081b00b001c2c8008056b24008808184df000c2480140890c91000034805e08085eb0029e8801e080b6630010ec805609da74b000010807008016150031b08008080080503472080109376800042080015d01d9ac80d2089843d0000788062080374f0026bc801008002951ef09c812608001cf86407881be085899f000184811e11247002d008000a708001df044f7101e20c260c000a08005b305329880020801b7f03dc6c80ee095aa800140809c2f0035f0800c11ac580148035f88007408001f3080051100c6a1004c080006b08000e904c5790024080004308001eb21d681003e4c471400120803259000e60803c080045598b3b88022080032b01bdbc80145b4a2c0076080c3d3000390805a067d64004e380f4001220800f07008a5c803408012fd000eac80aa,
  0x806c0500ed6c803007cfd4005c125d2c001cdcb68400604a15ac00ae0fc8e8000675cbc40032028fa8006a0800683002cc4804e0807603013758805c080134300389080cc6e6c68000445723000f60804a5700314480aa517730002208009a90053c480e605fe0000486592d0001c0800281459b28802a08000830a1b44801e0800427037488801e07dd84030c035d54005002aecc0166080059f12be08800c080046324f8108396031b84000e080c06d000248801208001017e8f9c805e08709730000d88018080047f028ae8801402363001121479b40092b0d388002408003d70041c0804008010c9019440803e09c65c500001480121bd8e0001810d57000300803b39005410803c05435800b47886b0000406184800140800137c6ad00801ea2a8940064080606b00098480e60803df3003f1082fe080016707f38c80c8,
  0x800581007b008134a1561800127a1fac01440e538401f208673ed00014882760818f350004ac803008092470030d4801e0b8d8000464883ac00a4080103910d41480460801aad005a60804e087be1d00011480840800bf5012e7c807808003d7005b1480420272b8000c0800b89001a70805a0800e270014f4801a08005db00a6d88004226e00001203a41c001e0806f3d006ea08030080c7fd00264080960800a8b0299c480aa08080e70064c0814a09a48c00700806c6500279c810208018b3105df88048733368000c08026ad03522082f61cbe5c01ce081cba90011c880d0080412100331880180662580038052cd8001648bcac0014053af4002a05293000820800829764304815c3c3114002008058ff0049548036080203302f708800a5c6844002a45cea000320812d91000104803c08000c10800175026f5d02460802a6b0060c8814a4267cc022e05ceb8000a,
  0x1000059861300805c46fa78003408005e7011d6080240c4fc80038031a9800648587e0000892c87001247bb598004a0800b159dcbf480040960fc000c08021af0f3f9c801e01ee58005406aa70005c081b2f300011880581dc6e8014c0f569000b407bb3802ca08075bb0018a481aab6e220008a85787c032a0800115080040903e549000406a23000060d5114000e01d1f8003c080006502ca70808a0244640016426b10000607cd34000c3ff0fc004801be1c004808031c700078c8036511b60005a4074fc0014019e9400109098ac000608001cd0c28f8802a1d7ce400240845ecb00006c808c24662c00640467c4004a0837603000058801e08c09c004203abb8003608045f5004ce480e2c446e800547139100044080009d0174f8804608008f902b94480ae,
  0x1c3f54000421decc0006020058004808015490047e8801e080038b5f4bc4800201cd7800100800fa7059bc88018080100f00ece880740800095034c10800ccd7f3802c808008bd0054a883aa28fc3c005a08003b90287e080820804ec100ecc4803002ea040026080444b0003d08016098634000e0608a800184d27d8002e08022030d134c80cc08014e301317c804208000a70bbe008018080a3db0006f08282080019926190c814a080cb350038b880143df8b0000a081a3b100189c8026099cefb00001080340801f0d0b38f8800c0800ec3003bd08008082d9190000a080120803c0100ac54805408052c900189485e608065a101a89881648197c000067e8bcc00540b6024000c0e8e0400040837f5d000054803008137c5002f64800c09e1fcd00000c80061f8ee8000808016150014f8800a87f09c00360800dc7002dd8826a0800a971386fc8068045d34000a57cae00090,
  0x8009a307a7c4803418573c00329e4398002e080ca39003ef48042081eb290003a88026812524002e08004cd1fb81080180804c7f01dac0801a085341900032c80343c198c00080800cbb010f648042080015112d1508004aad79800d40800985864520803008003a9005800807e080baf10002a480e2080017b0120c0803608020ef000d44803c083124001208004eb00bcb880300fd818003c08087a10081608072a0b18c0092080383300197880167be37c040e08064f70004b0803c0804043008c288054599af0007408001e7014078806c0801e950016f0805a0801499009d24801e270d4001a401fdf801f801aaf800c00800dc902ac08804c113eb0001840ecc0000e3c1b7400880806ff5010a4c803c0b373c001208000fb01cb78803c0800281006780801408030b902751880167830b400ba08000ef76d478808c08000b308000b5cf256100c00800f4f001ca0835801a6100002,
  0x2483b8002608007eb0262dc80040809fb300033c80247ceda4007208063c500049883da364c64003c438b54037c819edc0012164220000eacf0240006080d7d10001b88034080042d1ceb1080800803e41000f5080520820ce1000b4c8020075d9400540805dd30008ec805e0a3f68011a03147c00380a1d7400360800c0758b098802e181c440002081267d0045f8803a082069500021c804406b03c0016092c70003c080315d001158800c068d600014080a4750003f880420887cc0040da691c003e01e78800184cd888003633cacc00480fab4c005808003d7016bcc800c0844527000054803008000ad02568c8012080007f08000c528f14100144f7b58003a069fe405900843b190005248402a5e980001608027c10de24c80120cc3900024088a2590000d8803208027d1001ffc8010bb60d4004e08003010160688002,
  0x1e3dcc084c19177c000408000ad08000d366ce65002c081437b0012c4805a44ed6800101b448800420805f65005e5c802615116800069560fc0028080042d015a7480060806b2d0013208018080011b0800281062971000208d25ad00008c8090080903b0014fc801c0803103007b9c804e94e378005a08004c708005150086c5000808047bf005fe4801608007739fc1f8804e0801e8f00863480d408f4bbb000014803c08425990000dc805e0811975000270806e083eda30000c48004080163907ba2c8006186ae000421df664005c0786dc001c0801d4119869c827808003c72eb7ac80b4082de1b00016c83de0a9e6ff000008802ec63ad400d2c85008001808000a308003d10285a9006c082077d000c30802a2ea514013e080700003244465c001208008a500902880280423180014c16400003608399650000bc802408009fd34d714800a080049d4b7c68800c080006508001e704ea2100180801391003330804a98363c009a,
  0x8000290d2200820a080232705c38c8040080089b00435c801445ed34000609c65800ac495ba0002003202000240806d7301ce5880180804d05007c7880120323bc000a5c577000b62d847c000a02781000240809c9d00a2a8800c0800841011310803c0eb728002004feb80046080035b063b1c80060f03c000121c89240362c85648019818be78035e08000fb080014b3109bd00500c63ac009a0800b15004578808c1e7000002208017bf001e0c80121df088000c08028f7002b80803808005fb002630806a080f475000174800607fe9000080800199027ee0800c0210980046083258100012c80e608008e920d910800a2f619c0062080940900107880040800b9304053080080af64000160800067080049d03c1d5001e0806ca90024d880240403b00002080015b08007c300b89d00b4080032b080040700b84d007204bc4001080805117010990802e2782140038,
  0x8be517000018800c08003590800419004801001a08005bf00de94801e031d3000820804bf100e22c8014028b7c01800808f1500025c8168080002f08001f324dc1d002806c894006208001eb00958080940e9a4800080800d550cdfe88010935e08002c0800853001df08052034134004e96f390005a073fec0098080037301165c80b2080040f2c5a28820a1a868c030208456d100023080580801ecb10de8080560800577005da480220804e0b01317080240801ebb003b58800e080aa830060ac803608003fd58724081660801a7b023424826c02b2dc004821fefc00347bd3d4003c639dbc00060802bbd0131a0809e22daec0022a8bbe000260ec284002a140f8000280805eaf004ad0801e08006df344d3c80560801c2d000d88800608002bd008c8480221377a800aa08003c78beefc8042080047f0033a0800408065fb01147880b401eb100230572170021c08042290084e8830c,
  0xac633c01f207e220016608904c00fe080002b2f4698801208040a900044c800405ab4c000e0800bcb002fb0802a04a344003c0800115042824802210a10001801926000024071ce800300809c650005588050081c2310000888046094224002a080003d08003d106562900240ac8f000cc080016f080017b02293900180800b1bb88888805687d684000605c350009a01d2bc017608000ad04829082520658f400f646b6e001c6080161300f3e480260804ce703b9488034858d2000060394bc00061f1358009c080003b08000fb07161100b6080110b019414805208329410000c0824c083ba130001988014129e0000240800c6d1968c8805a08863c0028724b3c001a0800f47021380808206cd4400f801f1d4010202622800ee0808e6900e73c801801a844007e080016101998080542088780080080014b757bc8803601bf74012a,
  0x2f9af0000202777c0012081169f000278800a0804ea1023ea480660801acf10f248805008000f1012ea88040080003d0800089055c39000e080071f7557f4802e8505f000ec080032b0255f882b22b55d4016208019790cd9d0800a08008ef012b648006087a50000246223c003a03211800081ce89800100ec328001e08011fb2c5f5c80120808405003f78804e080f01700335480120801e010012d8806e80f72c002803d35c005c09d073700001480ae269e78002e0801a17002ea481f2753b28018802096800cc08001c900aa80804008000e50cf0008108082a1db00033080b008016cf00283080b8080207d0116a0809e083f2630001cc8004080051b067374803c08237190002ac8018a2f03c005406afd40062080177700a988803008009c7022dc8811e0801fbb001f14806001c8cc0072080004f556908800e08071ad01003c804808002e307d5648022080e9b90003d88014080655f0002b081b6,
  0x800059408530800408000e527a8d88036119e44000e0b43e0004c072738000681c7440026142bb0002e59d99c000e0810f030006f880340810c6700315080120f0c0c011a0806cb301bb28800e089d843000094807c08099cb0055ec802a080f9b9004ef0804e0800a810020ac801a33cb80000a08001b10091a4802008000a308000e3078f150040080107303569480540260f4000e18b4280046a0235400020802c5900330880040d1610006620db040050080166902498c80a8057a540004571e84018208008e90023a883ac0800067080006d9b139102660802905005fec80fc0ae2fc001c0803a15028a048002081c8c500071080100802d71024f908054108a68005017039800640800af3194d00802c022e8800f408069c101f740800808004cd00c1708040080009501a25080240800175028a28809008008290531a8801487a22000401c4e20001e09426c005a,
  0x8001fd009a58807e0808ac70015f4821a08064f9001b7881fa0e099c0130081b3a100194480020b2ca000be080051b00a2e48008986464001608300e500016880080801fbb0008a880520800c8311718c80c0219fb4009e08013c304e098814e0804d2f038f64806208003b9aa96f8800cc27d40004208009c70096dc8058049314000e081fda5000310812a080033d019e2480540800b6f003ec4804408463d500004c801e0800a7b0216708046080cf8900014482220801bd701b2a082a808038ff00829080060a8a6c009a0f17d000ec01d548000416b090007a08004eb19a0b4800a08023e3001428811c08002a1024350802402997800b80de708001e0855cc002c08002bd03b914801820c5b400520891bf1000030809c0801f9107456880080800aed02c938804008667a90000a8801408010f300346080d008005a706810080fe1b4bc401bc080051b47fe94804049bc2401c4080156b002ac4838a,
  0x800a67007954801c080203300f6fc802c08005c9047ca4801608023d50039c080420802bf300173480fc08ee321000024812e0807a2700182881664c2eac036807b064002808001c100efdc802608000e908007cd01811101980a550001903a70a0000c1cc2d8006c1a60d0000217a15400780802209031ebc803a15358800080820c95000bd88024080004708000c76739710006262f3c00040859ad100006c800e08005adc4b5008034080011b03cac880260a28ec002e08001cd308af0809608283c0312080052f7b7aa08270a6cec0021c087d1f7000048803c080178d002f1080bc08003fb42eb78806c08038c5014b408076578cc4000e3a8038002a0801acf011e34805e0801525044f28800e08062d7002434802a0325a80012511984002a0208c0002208252e5000144805c0e423c000c080a5a3000694801208011450011a8801c08025130484b0804a0833dc70004ac80161f3ef00014,
  0x8004812f5874803008006410e0864801c080071300e2a480c60804b59002e80800c0800059d407d880961b86f4001e0800067313800802a080eec0012080446f019b188054663ae000240fd6380014080f877001450801608003cba57704804e08002c5009d08800c080079f004e90806c3489d8006c08ec2000240b7cd8000683da74000208022a30a25988010084e6350000a880980845a8005408094b50053b08022831ffc0042080019904b0488096080008b0800191030e35000e08017ff00db80804c0800b8d0023e880180800e17003e2880e004a338003a081f96300120c805a0800cb947e5f081560564fc012e08051710047a883300803ffd0015b880540800a93001fc080c6788d4c00280801f7501985480085b6864020208046a9043830814608009f564bc5c804608638a10000788008239e580016230334003e08136db0016008028080af8b0001b08012080008b08000b501f11d00c06058440008,
  0x3ee2000181fe39000140800b5d007678801c08001d3020c10802a0bef5c00260800d03007850800408024cb007848802408110150023a08062524884000c08108c1000b54800a15a7700026611e3c0190022dc40066080003dac7538810e307974033c08010a51d6304829a0806f8f01dc7080140802b2704c26880601297d8006c08009890132b08052080364d00102c802c08001fd01d7bc8012083401b0000d0804cc52ff80050080085102dfb880ea08000890533e480120955600034080061f05c568806010621800980802fdb002c38804808107b7003608809608aadaf00002c803408002e3080059f00612d007e08095f9000438800e0801ec7030dac800608000c508001a305dac1001208054fd02277480600804393000d04800a080fb7d0012d88030080309502eb188002080069d002fb4804c08001f79e6cf4802a02b758001e0ae08400c808037d500103482b801b2840312057598009c1e0320019e,
  0x800b470dce1080d2080025900cb84803a032298001e60fa5c07f80809d5b0009e4811c08644c000a1f1b800002094e1bd00001c801c0802da903de9c80380807d630028cc801808024fb008a7c800a0800233038f108014080990d0006e8801c0805053018c90804808007cf0f59a0800c08004d5419dd8809c0800611050cd0802a08003731a15ac80480808851007c44801a195938003c7e20c0000a200cc40014080280d06ded48016080ed65003bb8803e5168e40024080003d08003470ba61d00301652b400062f526800222c9cac000ea26698001c044bb000f8083c5650000e080c08989600480140a2003fc2cbf880010080bfd5003528801407cb20007008002ef056400804e080d015008a2480060bc358004208145f9000474802a08000ad04968080120807877000924803c08225c50010a4801408006df00260c8018080857b012a64803a080e4f50015a8806c08045410038408030,
  0x2303dc00020238a80010080003b06baa8800e08032b7003704800a975be8000e080035f12d0ac800436cda4009c08000610800175024e7d007492ddcc0040081174f0000fc800208006d3c3c710800c75c7d800ba0477dc00220628200080080013d0cac60804e0801733007c54804008000250dcee4802a30993000f0081550300021080080f2480003408007510c4b78803228096c00b21422f0001e9eb05c00560801d090bf1e88028097176900001883900b4438004a01ae3401360802fed00fe5881a01de228008a09a01d700001c802a0800f6702c6f0801c08008ef00295880663fc834006e3110500258080aec500a64080120aef4400160814b33000ff0803031df100014080164f0010788010080c457000318802c221510001e0830b4b000274806408567a1000234800c75b91c0078081855f0012fc802008026ad08608480642fa3e40026,
  0x29a450013408095e900828880e80800b9910f60880aa086a8770000dc800a080074f935850803c080004fc343f8804e0802bbd07701c802c03b944001c1a79e400c09bdf54005608008f5004b40800a08002a1080085100672d00d8b5e9e400daa8da98001c0800359013290804a1dd4ac000a1c2eb8003202bbbc02c2048a80005c147b68030a04c82400da5b7f0000be08000ef09b2ec807a08007db0916908070085469d00021080201ee5900046080283100545481260808c6f000738801408060d90006b0800a4eaf74003c0dea1400060891d15000048802c23038000b821abf000320800059bc45b4803008ed3c00360299e0001c0490c800140413800078080598900031080840808821000278811810a62801040801d7b00e6908154080119b00a0f884345a0140012008001f3009d00801608017c9006144805a080034703d0e0802a,
  0x800b23b8412c8202080022d0800469023629030247209c000a86cd0000068b6e3c004405501c001e15daf00030080043f006d108018080058102ede0801008075f5004380806605bcbc00780808e510015fc801a0801ca5004870802208001b700e88c80d80804f6d001ca48326126fd0006ab3dd14000802dcdc003c01bd4c002e057e58013292e8fc0062080f047000dd0800452d9b8004408025cd001ea0801e0803a51033e148046080169f000e8880a409463001c0021bd00080143e30010208006bb68a3ec805a020cf8002e0b9574004e9bdc600050081500d0017008028080025f1cc3508006080273700d8b4802a080049300c030803e080048100790c82da12756001a00811c5d0000e0804c11ae58000808010c90754a88010080f5c90003a8800c490200002002a6400096a4f834002e097218002a0a1d24005a,
  0x6c474c01c208002a53f7c0880140809d970091008046080afbb00af1480180807fc9002e74804405ed24003a08025970c703880aa51cb74001c092e76d00000c8072312af8009208f024002a0aaaa0004832b51000060800af397bb44800a3a245000028db5940016dd4d80003e0885a1d0000948018080065501dfd480ba0803775047a2084fc0800be93df33880f2080094f0871fc80481abacc00221498b000720800db72e5744801408006f10024ec80060914c800100520680302080025904faa480220b9bb0001e2bc28400de08001d308002dd01f339003c0800aa9074f40802a0c063c000208010f30521a8802808bbf0f00004880180803a790039d88002ce9e4c006c367ed4000a08005a70319f88014080993b0102108138080021d0146e08238dbdc5000380802e25031180801817c71000288eb000006e08010f130cb6c81b40804043000dec8050,
  0x6eb0c001e0804633005c50804208280990009d48106080010d0538e0800e0408ec0018080de7700016480360802fab000508809c5655100004080af7f0085c881220800265092e5480940800665954624804e080092f006960803608bdf4000c08005bf04eef480900a1a84003e0535c00012035edc000c02fe04001608be37b000018806e089126500003480160801cb702a2d08572080a4c500b71c805e801bd00422080f637001004803008003cb753f5c800416eeac001225c560002a08016e10e23a4800208011d7074138807e2ae5f400a2100af8000a080266500134480080801ad7001cac80120801145004d00800a4fd84400060801f970548a0802631372c00e80835f05000084802408105a1001554801e33b94000b6d9ccfc006408008595f685c805608dae31000020802e080007f08001df04494d00089d5484004608009fd00efb88350080743f000b6881fc08040b70360308192,
  0x80bab50008d4801c0b2f44002a6096900078080031d023dc080184a72d00050080032902015083520802f51009a4482d84ad8ec005808017410fbe8c80300804faf00141c812e08041bf000cd081629cff44000401d3ac000608267c50000d8804e08006836f9d44804428756c002a087fcdf000020800a0800773006444802a02c0b80006080035955a49c800e1aef900024080da77000a28801e080135d042e3c81180db894000208d9a110000688060080031d2584a88022080109d00bc4c80500803f67027fdc801219b770001201bc5c00228fc958001e16509c00a2084bc550000d881a40a662002344343b8006008006f70c40388006080023b223d6480200833a7500014c80061d90600034b0cb38015e0802635008ffc8244080a2d100021c824c05606400068048700008080494503a1c0801c084401d00016880f8080018d08002ef02b299001e3783ac0018,
  0x77ce8002c08022870008808264080428501119881c635562c036e03655000660807bf100020c805a36ed700004479328002c0a3bd0002e06b4e400380802597064d6c801c080026508003cb02c3ad0012020508005a082c63500029480720443d0001a08192e500026c800c036cdc0028080953500149480200be4cbf00000480b202d630002a080327b0947ac8030080156700f36c8056029a70013827556000660f3374005adba8a000706489c00170080051706736083400807dad000de0822e080091d07e5948026bc496800120a813400700e0de400840800aab00618c801a08025430c23d880ca08048e5000384801408104450046dc801e080002f080011b06590100ae080700f0006dc800602c2b8001e03c514004808017f5000df480340937bc700000c806e0aa1e80042084ccc900017c8030080031313c2c480900805d1700064c800a13a91000da,
  0x874e670000ec80400800dc93f7d1c80080dc8ac00d23e9680014a04ed5400540806e7701327481c808089cf000fdc81c601a62800da0804a8100f89c802a01a32000364334e4008e31ec78006659d324005a080474b008aa8803e0806601000e3c800a035508002402db40003008036ad010020800607773c01400800dd3001174826a080013d04dc80801e340ab400a00739d400c6183648001e93e004005011059400640809ff500120c81e8384704007e0ced2801d462d16001249a3e4800080804e170185f88046080011b41bf8c8012080c88f0009d880660807fed0032ac80260803bad002bc08030351f2000280812be3000d508078080136700f4e0801e08003a1338f7c8002061c60001e08079b7004484801e080010708c168807008002f904a74880060809a7f000e7c80544a29d4003c3888fc017008007790ba25c8112,
  0x82929900007c80ca08116bf002040805a050e8c002408ea4c900003c8002080862f0034c080422be7fc00104bc414002622bfb0004801e040005e15e99401620808dd3005ac080f2080052717ebbc807e02882000a007a76000365dcaec000e0a42acd000008803c08196550000e082da0804a6b000ffc82e80826d7900017480d8370044005c31d5e4006c080003505336c802a05331800181675b80006080005908000fb0445fd001e08023d505b630806c04a558004c087abab00006080080828d17000310800c0ac98e10000088030027338000a0800c89060a74800c08009430029dc803261707801140802ee7025c60802808000437633b0800e9d68ec0042343af0009a08015d700114c80300802c2f000e64801e08389d5000060806e199d8400166c6138000e0b261c0078080aa810070dc807e02a5f00024080065512cd488072080022d08003770136850018,
  0x80993d001074800604ecf0004e06c504007808007370069cc80cc081f25b00011482f0280b8c01622570c800de926ddc0028498f5400020b22b8004c5ebba000501771000016b3ec8c005a114360003e0804a5d00070c80460800419480f7880060800eed002b448036088f20005c2c7028010e0800b1b0453a480ee0888c7900015080ba080098f002a9c801a0670a8006a1d543400201984dc004208011fb012d30800408011d1018fa8803c08907000020876bb300011c801208009ad8a1468805a080058f4e0ca4801608005cb006408805a0a917f300000c803c0812907000264806e080b26300476082fe89583c00fe093808001c683190006e080b86700b68c800a6fa80002640810bbb003eb881e808017ff0080f880761028f4003e3800002aa4ab4c016b89014000608b83db000078804a0800be10a4a1c8022035010000e,
  0x82027f000cc8803c085e4d70000b0801c0241f80026089391100002c800a42ce2800200800241128d8880ae0802fa5000e6c80547b16ac0006182528005a08007790d2c0480540b92c40066084a6f3000460800aa0f80c0012080277f0005e880140800e6b008380807e07a6e4012a086a300080080c9110048d080d001bc90005a08060bf019c5c800ed07e40006a0801319002c04807208008dd04c4b8809808041930027b882ce08052090009848290080491900412c802a7a8168000c0eb1f0002e08003290217d480140817113002a1480220801b55000e28800c080415901f47080a408000b3141c688016468da4000e181c4000280b8950017ac80934003008001f300a08c800802532400060800283060280809c91a438009002b2f8018c0801dc5037eb0801c294b88003802e5580030a48708013e3f3c5c0016080003d08000f1c36ba100a2,
  0x80af990091848052080026505fc5882f608022310042bc85020800151139548802c0806ef9006640803a0816769002d9c801a08cc6530000588004084d293000030802605e40c00cc08001eb0189bc800604696000582ff2500054085e5d900022880020487e40018080015b08008bf00dd0d0064080b6b300a05c803c097f8c0042c0ed90000875694000100800dc9192ae080200816b1d001d60811808012cd426d5080c8080017b0c3fa0800c08018ad0019888064026c4000124818cc00260802851001a50807808035090093e0805e327ec40168b9b0d401f2080025f127b90838408000a30318a880788c6ec80084080d7fb000d508056080336700b4c4800608086630056488054080061f13a530802808a51b70000c08074080f3fb0003b8804208086a700148c808e0801d53000d0880b6037ebc0072080041b080045d00d8c9001e084494d0000f4807207dc18003408001e70325e0807408000a70854f8803a8a6a5c000e,
  0xccc120039248d694003a0802b8d01d44880620800e713dcd5c81680807b1700383c804608eba80084080258100d3e0806203e7f4000a0612a8001a080366b001b14801c2d351c000c0a8f89100000c801444e46c002808007cf00f5c4802cb5451c00180800f4d091de480100801a7d003f54802001df7400280c3744001e08016d9043c38801e08068ef0070bc804e080003510cbc08002090754003a0808461001188802a0811d53001d4c8014037834004601c5c000140800d8d0b4a28803c1ce3a001300800a8b0c9840824808011d1121bd0825028ff50000208b6d5900002c812c1223a40120251c8c009a03294001280800a9900aaf0809a080074b00399c80120802803000d68807808089950003d8805008006a301764880524cd724004a37bd9000040b19a8003808231d30000688004087fc21000090803808010390052a080240807195016e288036,
  0x80017508002ab00a0f101da081121300078480cc0802a1300db0480163a0458003608000a3080017f23a32500245e868400020803d7b001d80801ca258c8007808000830458588018080080f0202c8803c0c0db0003608075fb0094bc80de0d27f8003c080006502481080541204c8006c29dd50004208000710800161033aed001a1e4bb8003a6132fc00922509c0002e58d4e4002c163d740118080011501535483da6d0c4800040800cbb0085e080140f36e8000c0800805027ce080482791f0004608010391f263c80660844f150002e8809e0800b9302f534805825e7d400aa50f758001c08000e3080013304020100f616b75c001a0801b9d0b7ca08046384ec400800812adb0001dc802221a7d00014080014b08001c90d0619003c03ec5000642d3be800022e3bbc005a5155d0004008136ab000f908018080354105754080500800af100f1a0817a080629500044c8346,
  0x8000670311f4800643a418000858c358004803419800fc020270000603baac00240801c3d0014fc80220800269074d78804222aebc001208236c30007b080a80800b6f0302a081b81206b0025c159f4800860c91125000004800a0810e53001cf880243bf7300050026bd001a4081427f0002488298d8b74800de0807baf0007bc80267ae2b000464c092c003208013f90297408004320bc8004208000e3080031d06dc7500060932e8000e34e3640034741774000c103e54005a50641800300804e9b012318800e03000400d6080245f0019b080320627bc000404e7bc001a0811b670003508004610ed8010a05b37c003c080a44d0012148024080548f00032c80e41fdf2c01feb859b00138080016702140081da8082bc007c08006d900f5f4805002074400160800e71001458803c080008b2572b080b0,
  0x80d217000354803c085fc8d000054807202f7a8005088f868003c08a460000a0810c8100051c803009bdfc000808008830a60ac807003bde400022895f800640cd3b0004e080071f0f30848078081ad430003fc804808016e5084ffc800808000fb08003f5052ae502080803347067494802c080076d483554804608000df0161d080240800c2532bd88800e04c79c000408d36c9000024809c0805e9f009edc80920801e4f0032c8803a3bcd6c0006080024b009d6880c65f7414002a50c6b8003202f95c001c083b7470002f480022327180042080151700814c807209a9a00004080187702e5d8814ccdc30000a804f8b0025215e144022c39098402720af390002808000c111b380804204aa24006606d230000805f960001e08fed0b000014803409d94bf00000c800c05d74400384de16c00ae08001c908002d700e4f90006080127102b78c807c,
  0x80006d08001911992c1001a08dd3f500004c80b80800119074a0c80020801cf90027388094341c700020080032b01aef0807c0800dfd04b558804e0886fb300009c804e080001308000a7aff501033c082ee1d0000d8822216c14c0032080980900aba0800a0800853001c2c809e082b97f000170802e08001990372fc802c080bb3d0003bc801c080077309a77c8098080448f031bec80420f9950004666363c003e08001372ce04880663b9a4c002e088bc00024351f18006808008dd672538802a08037f300670c80e41589ec004c2b4b8c00f6208488008a081000f0002ac802c4bc89c001e1fa960007e081f2790005548010080064900bed480da0aead0004c08010210025c8809608016931253dc80f00836c350001d480321e2758001e08011c500a8a480480803cc701700c801806b624006a2c6e3801d00f4ec800c4ddc9d003ec4ae9e8002402ca1000c008022e1001b70802e,
  0x8019fd0021e880180854c3d000058801808006530a0508800c55ed30003008340ff0001d08064134b080002080951700071c807c0836a5d000144803208004c10150588024080c17b00302080047b02b800260801c8b011cb4804c0800e35061e9c802a1022a0003030618000686f5390002408015bb0065a8c0221d61e4006064509c02660803f7d000a4883ac025740000c2138580044080f2ef00016080820973a40042668c2801380813c93000258803c08016bd001d1080440d8058001e0dd8fc000c0ac10c006408029e3005fdc80c802077400c04f324401480e469c002c08211f700055c80460800fa7001ed880a80818f590001f880bc29f540002ad8551c01fc08036cd03c12c80fe080169f003338801e0800cb935f5f4809008002411f5d9480220806c290139f8804208001d3026a6c801a081a5930017e0803abca1a400620379880094,
  0x931f2c00427a45400068c3ffd0002e0819c810000b48194080015d08003d1020ded016e080033b019a5083188037e0002e08001cd00f4bc8054080492b00992480060801c73031ef0800e4b57dc0058080015d08001a301188d007a31bfb0001667e09c00600802fdd00f924804e5dd5a8017408117130001e08008080015d00e8108004080013323cda8802408010790b154080200802add012980805a0580840076080404300102080060803c8500573c806802d8a40196180bb80072080083f034f2c800e3cd25800660803c17001eec80d60800b03004e60801808004ff889c50804408009710088b880360802f450045a4809c0285dc00580800bdd05ab34802a0800b9b003c00800808041f30159d080b808001d3022c80804807bd50010408010c9001408803c08068b10014908072a420e4017e080062b1d23b0824c0800d69001b788020087f2800a002aa08011a080132d2a76ec835408001d308001df0a76c5001a,
  0x8013df008a58805808020ff060af8802408b0f29000030803e039d3c00041194540036080017f10c800800208001a3077d4484c803f34c01120800371004368803c080028d25e690820c0833065000148806418e67000629126ac001e0327d000124a852c0040081395d002e5c80260800e09429500804604e08400440800aa98baf44802a08043a90018388120ccf2980006073c4c0046081744f0015c08078081259f00189080123e373c00120802bf9058cc8800c01dd9000bc08016ed001dd88102088135900005c811840e63c02c008006c5006484803008af3401cc30323400fc03144c006e0801f1b001f8880280573d800140825cf9000100806a080008b020cac801e029910007e08145630006b480248572440026d2106000340d28e80078080229f0920b880da0802c3900a2f4801e11d368000c0e650000181baff00046,
  0x38f3e4000a080058f02e2f08002083fa9100055480c40812deb001a7c80900803c7102d75c80680802443001334802e08007c36bf1a8801208001f34d4f248098037f4c003a162810000803c2800030483760004c0807ce500406880360973bc0006218790003c08019a303a398803ccbc760001224fabc0006024b1000427e3e4c0012080018d00c7f8801a03d244001e080cd1f000148800aae6e1c000c0cf3b400540801025441264805608347410001b880ac080043f070b008066080722f000e348012080026b02d090803c0800dff02a79880fc08002c50254a08062c7b99404d80807ebb0101f4800c08014a10013a480320808759000590801c08c057d0000188026a808a400dc08096a90034bc81100f0dc400a808467ab00049c80e815c59400380800509034394810004dde4000e04ff78000402a720001e0800f0d01035c80080804291003dcc8036,
  0x81916b000a3080040bc658001408006a3004960801808018d9036b3080160803b2d005724800802dc7c000a083e76700006080ba0802ba5034e3c801a0801369336e38801c0e13000002080cd9300016c8012209878015c3b2d6001540816589001ab883720800f25522bf4801a0800aed0652a0806a080926b003414800e08018e5016330804807e0e0019c0802cdb00cc7880240803e090007e080500809c2b00044080166b727c000208002a57054108024080058101041880347d47e00162027d8c01320800dab00f2588014022e70000c0806443023e28804808315250001a8804c080283d000ff0807a11bedc000a060c780048081bb9f000198801a080939500026c807208078a10024a0801e01f1840018080026500d51c804202a79001fccac878006c08000e9b2a16080020803cdf03cb24805a0c351802d008002575f78a8829a04cccc00160804c010237a880a802fdd8004a,
  0x2d1ec003207312000180801e8900449080060b0f2400540928f4000c08005b3a20cec806c03c02c00041ff80c004e08aa980032bd7ff4001c04230c005a024ee8001a0664b4004e0a6da9100000880a863eae80034a6f470003c0800053260fb8802a08009f503cd2c8144b5f7f401464eb530036408cb1ef000048809889e3e80252080297500090480fc0806317000bcc804008001b1016b3c801e031c20004401ebf8000c0800ad90102408028081494b000270806208002650800511010d6d00787e43cc001c14fdfc001ed20e880014022e20002a0800757007874805a301c5800a0080011502bf6880120800b1b0470f480483322a40024080005308001eb1e1705001808095b1000bdc81b008018fd144e94821c08002e7080040f015a4506509c17ec001c1ec7d4001a080009d016d388018159a1800160800551013164800e,
  0x8001c900a5b4802a08153e30000a8800c1af340004e1fef6c007e2f9bc80078080a64b005b38801e046254002a0800b03031b78804e04e21c00180800be90360b48006080067908e3b080241070b8001a1873c4010602e78800440800047080021d05ce41014408038c50006c88046080080f00207c804208000a3036768803c080060d006270801eb09f6400261820a80028155868000e080055102096c803a0c4158001408000f106d2e0807808391970000508022c809ac000e0560b000160801ca306b3dc815c080036d4c5d4481f8bc0a9c019808000ad0fadac8108080048100fa4480500800a6100cf648006ada9d000480ad780007e080d979000efc803608028f7000ae8801c080503f0018608020710c20003411c0580044083ec750002908010bc805000320c42f8d000004802a086590b000208801608bb97300005480740802e8500bbb480ca07701003f6,
  0x94e6b700000c80500874840054080314501e47c80b208029bf00f0f0800c093f18001e08003b302b95c80f24f181801024bf6bc001609352800540af1a0005c0800503004948808208003fb03689481f8080fd190026f485420803c5b000cd0802208b7df7000084800e913bd000240b6df8000408050a1001980803e308e640036b9a87800220802ab9001d1c80540a5f86d00000c801a085d21b000178802a080157d003d5480460800239080069d00ebc90116080006d778c9480600801efd01b05c805a1ccf4800040800293009f90803c0805227000498801e10965c001e01e60000180822d7700015080427f9c2c00480800d2d006b94803608019ab110010809c0808fb90005288116022e4c01aa044af8008a0803059014e94817a08000ef08000fb0153110390d4c7b000343906d8000e52c61c001608000c1080011501fa41003c763338003c0ca35000800800af10055908052,
  0x8004a92d7068800c0885dff0001508038080000d2bc000c06408003590190c8801e080008b08001eb0dc53d003e61a780000a029ebc007a080eab30010788024080067f009d3084c611cd54000c0808a79013f148068021f14007039fa44004880ad44012e080002b07937080f4145d580174080005908000c57ee4610014636f280040080690b000f188060080029300b29880020801a7b00269c80de09c63b50000088012080392f0079e4806c0f59240084080312d00287c80341163ac0030080152b00168c816a02030800467c9ddc01520800fb51a79c88042080763f0007048060080468b001bac81aa2bc910001247f794006608001eb0d502080a0063060002a01b9e40186080128f081c0080ec08002390a5178825c30aad0003008032cf004a10800e0823bc1000aac80242c1adc002206b5380006080c4610005648026080020b08002bd022ff100281c2fc000187b249000ba,
  0x806ddb000df8801e08021b5026a9c80380800cb50025dc800a14f4180038080079d00395880d00809ba7002e9884aa080010702ae4c831236504000140ae86800060801c2b1555e48018578d04003406e42400020801e1700daf08028080811d0026a08008081c6f700127080300267b000060701cc00125fa380004e0664cc003c08001e7517bec805a4246b8000408003290418b0800e03159400181a6414002e08017b90faf98800e43a9d4001c10b864001402df6400280832a830000b48026093d900156080dfd50025e48028aef09c00840396540008db2c5c005e080cfd10080a0809c5e8828025801d538002c1921a00010222cc0002601bc2c000c081f0670000dc802a0800355a7a3988238ac6bd8008c080023901978081f201bf04002e8493c000180865eab000150805608001330383fc80ee,
  0xed378003691be7c018002f28c00020ce4c8000a461e14008a08001a300cb40803608051490005f480bc39b23c0070080016f00ae6c80440852bef00008c800a0800b15044ca0807808001510211b0801e08002e708002f5022ac50008083d9f1000284800c25d974001e021c50008263de5400360801f99008ee0800e080bf93000f1c80a208003d7007580803a08028df003d74800e6620f000600809301003770802a080008908000bf1f1bad02ee0d930006662a81ac0072080b2b70046d0804c08308110004f88048080004f08000610572890002080489b004a54801608002c5343ff8806c080028d0814e0801a083d06f00013c800c066ae4006465e2e40018059e2c00120b2a58006c08000650dff20803633c57c0080080156511c1bc8052081e100008020fc000a610245c0042080552b005a90805609c81a900001480700800de7001f14810e080044302b1e880240c8d00003c,
  0x9b5c7b00001880c80f734800c40450f0007a0802c9f00670c80be08142190014a080a80800599702f90818c080050b2da12880322ebd7c004c0803b5f002544800802011c00180800e95002b6c802a08007e1009f0880727dd7c4006024620c011e7709e800e6080042d00472c8076be79700002080028d0060f4801c14c19c020408006a10089dc818027168c019e3bf910000c037cc800260e968c0016080dbf7003d80800868e2b00058daa0c0021ecc8cb400303e0b84007c08007552a87cc8008081a3f5001574800c0838040112080115f00d920814408007cd241ab8803808083ed0029a8802a080046900ce54802a08004a30b0ec080460a2aec001408006b9008294802408586db0000d480240800cf100200c805e07be400038380a500012080013906940c805205c7480014080434f00056080cc07b4d8038e05c334002a,
  0x8aa46d000024800e0811cdb00025080161ec1bc002c09c93400040804e3700d224801e0b2c68003ebad1240010027ccc002c0800463050af4800a01cce00038080029502ac108054184018000408001cd0d4f408006084bcd100006c806c5f7bdc0012080e5a5000f788012080067f5681c480140ca354000c84c3bc0004b63e2c024e0801d410038f0817a08004e180a2d4800665baf000040803e630032b88042467d24007208024bb073d40802a080024b030f3c803608022f7002700801a4f9fcc0018080360700110c80a21975a8000c01a6c0001602bd1c005a0804c15007c20804e08004eba4181c807e081594d000108801a0800223021efc828004a2d40248080114700155c802a080496900ccb0804642b6ac004a080510b0082d0803a09c8dc002654eed000360caf8eb0000048010080079f02e20c80a20800c83003300800c04e5b80120,
  0x94174500002881a40333b000e806e7600042a8d7dc000e0804de100b480802a0801693000f4c80040805aa3003b3480020802033000aa080040661f8003c43caa000500801319006b00801e0802263002b94805415775c004601dbb000864887340066c56758004003e3e800b03de9e80088b37b58022e112224034208a335d00001881ca084804d000104803c0800a1f30e92c805e0803daf01362080500813e7d000680801e7ffc7c018c6ed4e400160802fdd001b0080120a90ec001201bd38000e0bb84c002a0811221000178806a0800577123504806c0c552c0056023f9000040800083080016f02a859000e4c66b4000a4e6078001a08212e900038c80160b1a08000c08050830144c080740611f8003608005a70191ec80522e75080012080dc750081fc80920800709009400834208c4e4300004486c4080177b1a52248054,
  0x2835d405c8081042900111c802a0800059080017f081181001e097adc002a08641e7000090806e08023c5001aec8018081d41f00018480240805b79001634801c0801c190343bc8042080658d001020804808003d1012ed080541627c8005667e65c0046080002f645c3080360800e710046748012c32ca0001208182390000b4800cbc1cfc004e0800095044a48802c0ba2f00030080107b0036d08042080026979e91480543024a40034021b7c000808003a10fab1480420802875096148816e08000fb01f174801808219230002148048080b005007ea4800a0800edb02b188802c0801bd70107608010080022d008700801202f9c4007a449af800340800a570e0580801208071630003fc801e08002f50212a0804e08079af000abc802a080094f77fb50866c080030518d9c880c6080150b00b91c809e071890003a096ef4900000c8024080094301148480263c0788000c2067700004080040f041508800611d93c0092,
  0x67b0580108066f3800060800d7900708480120802f51003f28807857803800960800337007a5c8010080033b02705480b6096a00007c08000c508001b1035b990006049df400024d9b2800421896a4001e7ce9e8002a080085100e72c8046038fb800180805a9d006198800e0487940016080013d0265208026080425b0113fc806a0768c0018054b040029a073194033e08018fd1f361080060c7d6c000a08070190059108002080178d064dcc808a08005ad0c70d880be1282d400a20804b49015b88801aa9438400ea080ace7004d90800c320fa80058080009d08004630190f9001202ac9c006205e5200024082c071000238801008000d308000e90df549002a03f98400bc08076b5000c1c800a08031c308c988801224243c00e634a12800665003840090036094000a092bc800120a009fb00000c80bcc49d5c01c60800047080023912240100ce,
  0x58551c005a46981800120be29c003801d8c400180802b6900118c805808007c32876ac81524e7490015a080008301d8d4801808000ad08003a102c33500182c1fe400b601cdb0004e080089b01e274801005cbec00a20803d7b02049080a80806403002e2080140fbdb800427d8a2400cc04fb4c002a080091d001ec88018082e7290008d8806404fe3000260802f8300190c82e6080005308002770ec89900ba0df494018e082aaaf00024880cc09b99a100001082440812eb3000408800208ffa1500004c80220805eb70048c080560455bc001c080e70500069c801a9076480010340d8800bc0804601002690808a080011900e68c803402f57400060804c2102ef08801e0800287036bc4802c050e9400be08004b100772880c608000d308000df014c1d006612402000802a21a0013608001151f917c82c008003fd447c8c82d40bb2840078084722700005480141bd9b40006,
  0x801c1302167c801c08027b909a0ec800ca0db5c003e11ca4000400800469082ec0806801ccd001f60979bc001a01ced00034037c68002002c4380004075ea000780818053000150814c081949f00089884e6080a8370077cc81c801af2c00640800e9b001554801e080968f001f688012081207700066c8014a59dc40040080e71f00033c801a7fb9e8001008036ad0420788036080092313506c801e5dcdb0002008740f300019080224da5dc002c02396c00160e66b80066794dcc016a080079d0044788042080a6510089bc805e08053f50003a88036a2e7540050a439e4010801e11c004ccf912c00320802485009a908046879b1c002408c484000e080b40b00148080280312f0000c035d1800180802e0702aa98806e0800b516574b4801e0800e4b07eb50852c0ed948000c080c0d70005a0803e14e5440034,
  0xd38208007c0801ebb071b20801a0871a8f00004c802e08005d502ce50801808020ff02a960806eaaf49401e408080a50001bc81e608003b9048ed08578098240002a089fbc000a0801a930a5ac880140802d610064f0801c69634800480801b9d02dac8800c19017000500802089046f30804808ffe00090116600002a020044001608001012419808020080594b009a408042080006b12337480221d91a80006081dfed0000b4802a025d58006c5337c000260805fb3005404801e08004cf2716e8801604f7040008d4d61c006608037ab00d1b080a808001cd04ba6080040800cf1009f78805a99600c0030046104014a08433c70002d0839205d4ac04660560400050076ca0001e100000da102848030092194f00002c800a0800515005c70800e04fe04006408094a500498c803804503400100802a89002d2480d2080043f0286f8800e4348640018,
  0x3106c400340800a97003354800e08002f9015e08803a08021fb01d19c80a808001671327d480021b28700042080db430008ec800c08002e70a33f489542bb5cc00240809df10075ec806a0649b0000c7eb83800080800b15027bc88036035324004c08001990f26ac802a0226b000080800515029540803c01b238001c08745b7000150806008009230038108036028c74000e01ebc8000608014b10066dc80480804bf7008d04800a08008155ccf88800c08001cd04b600800623db1c005a08002c5080033b00e64101260800e2f02fe748032082f9000b20806cf5004344819a080036d2569588040422c58005608002f9021aac815608000e9039fa081b608137c500062c82801f3c2c020008071f50017bc80342dabe40008c329fc000a08002cf0a2618802003d1d8000a080021d0f7e0c801a08022910006e08070080064957e4c080120800059080017b51b01d000805a41c002e0904b0002c,
  0x8004bd3e8bb480060d6bf0004a032b3c009a0800745046ff8806805be88002808022850051488042acc83c000c083434900012c804a129628005808018c106bc28803c0804f67002bb080120800dab1b9a2c80120815ba10026588014223480002e0800355967a34806e05fbd800a8349bb8003a67a5d4000c547ac400840c5f4c00080808c5d007e14804c080565d004a3480060800425137f108024136578002a1e2dfc03de0801a6b000b288390083285b0000d881140800ce30bfe50800204dfa40102080222502e1a8801c0804bcb04431080b0080031d04b7f0802808000d306e220803804ea70002806a0e0002622f424000a029700002c0a55f8000c13c010001206b164006608064670014608010020580000e5ea88400060805f5d0020a880a008012c102d9d8805c08000bf01be20804208006fd0863cc80e20800755002538800e,
  0x8000670800305053c01009a09a7fdf00000c81b8080035901977480dc3ca94401aa08011a10068108018311b20007e1f19f4013e490b7801765a8234007e6f7b400106080028d006edc800e0803c6500d28880c6120cd4006049130c000a034548003e0a38a4000a632b08001e4f25040072086a0190000488086080024101e9d481c8cea8840460124a64006c088aefb00006c8012080003d08003a90d6471005a08c67c000e08000b30696a08006080fa0d001f04805e1b9b2801f853f388001e080005930300c803c08b662d000084818808005a70082dc80544518f40024080a3fd0003d4800408002f901422c8006080adf50001e0800e68460400242cc054001c1d891400020811abf003ac08012080448303b5fc800664c690004608024bb0013d481280806da501511c859a091d00003009b73f100002081981f315000781a60800022,
  0x2ff2d003ea04359400460805c4b019f5080023004b40046a10160003c08000e90c5e9880020800dab002bb48030080134906910c802e080006704a5c88020080013708002f907433900180806e33013eb8800a08031ff00107480080948ac000c0846b43000044800a56d6180030080c6550001388030228be80048082e067000678800208017bf00a23480366e69d8006405a660000c08001a5217a28801e0806b9f00189c80849d2c240156a1bf3800e651c3bc01a20800427010e1883300801db7002fb88290adfcd80030151988006a08014d5008c94807e05038800680f6d78000408005770eb980800208010e70038448060c17e4c00224dda380024080020b8acff080180800277079b00800e15f8e400241396940042709bf80084064330002852944001100207e0009a08016cf0009fc803201c9780048080d2a7001d38803c,
  0x80010101f8088010038e38000c07512000123c68f4003c039b64001808002a104a334804e4c3d58006c08022750920a0804a03afb400482320cc013208001af631258814a0f6004000c063ab400c401acc4001e08090070012188024202620003208000e9018b24800a081b9e3001a28800861d18800168f3604009c288e94012207909000b2027cb4000c42f57c002020aa0c01ce565028018608015430f700482e8c7d924002e080876b0044a0801801b270000618b8bc0086080df990006588018081cc800100800ef9001c088024067bc000260800fe920007480ac087f54000e080112d2421808082034ac4008408001371a052c80f2528b30005a642b6c0010085126f000054805407be340012080059f03a1108008081f0f3000260801e08072e3002c84805e67c2d804ac,
  0x80094358b288807e08013692ae43c80145e892c00160804429007b78801208007bb0db54c801e110aa800181a20f8000e3794a4002a081cafb0000c8801c38550000560800c7302030c8090080042526db24800c080019100a4248028080015113248c8030080061143baec80320806ccb000428803408113330001e0832047e46001fe8a2bcc00280fd76400481c0974000c99e52c003208030a30021f8806c08000290b8cf080fa03f06c00ce08006411eb260800606181c0024085d1bb0002bc817a08000590cbdc8804c080002f066cc0803c0e8bd8002408000490753008002488ac4005224cd98006c0b3280003804ec700046872fac006608000c7080028302e9c900e6080004f063c7c800aae076800e608021dd019d0c8022c85ba8002c038050007808002f901bc808082081d95300018c805409417ab00000c802452e8dc01800806ff5001c44837a,
  0x8000610659a08032080325900053c805e080000d080028394800100129c7fec000c081d8bb000aa48006080e1fd000168803c080b3f900834080120801aad0138cc8078080003b08001a505d595005406b30400aa0391f0004c08006fb0681a88200080013908001a500b6a9003c0800a1f00d2a0802217dbc4004e30b640000c023bc8005401d280002a080033d247764802c05a5a4002404fa24001c0cf8040006080084103d5a880423c812400a80d61f4002a080474b000d20805a089d28b00003c8036080e753000300806845a91000420476cc00460db960000608004cd0bf52c8012080006108004eb084b11001e02642400481c8b940032080258d0008c0801c03ac6800060838afb00027c8006080008b03fcf0806625ae4400e41339a40036080058f004ef08092082520d0002e48004080089f007a648072084fefd000360822a0bdf1c012a080bb4300034880020802c35000cac8016,
  0x5fa5c000702a882000122e5f0c00202357e400220800d8b009828801a6876bc003a0800035080011534f1114020524d10034c089988d000018822a32e05403660800295023af880061a7c2c003a0827f110001f880441db730002a08a8bc0046080003510a19080560b7b3c000a089d3d500003080140800a933c2d58800c0800edb002530800408007c90b74688024135f60001e0808dd30004ec803c080dea7000474806c080013901491c802a08007370868808018080037703de9080060800e7532a564800226edc0003a333c540066080442301c80080bc080164f007648802a0d792c002a194e6002102421400672968bac001608940670000308008451ca0002e082159900009c802a08087b3000e10805008000e3014f50800c0800aa9012388807009758f7000018803823967800347927800008b120b0000408502e5000048800604518c001e,
  0x823f8d0006b080c40b920800540b9700019a08002230800517007745019008011ef01b174816408037a9010ff482827f77200222784a840016086a9330000f080440802ba3000a8880220224040032084e4610002c0801c3cd54800020803f5f000ff4801040e2040054082cab90000fc803869f5fc006608003a90d3900803a0902ac0084084438700003c801e080099b046c088048080089f00619880125afdd400260805cd100f2c88052cfe0f40084080894d0001d480ba08056330006488014080013305f90080cc311c18007601c494000208024fb001be885700800b3f0041a882b808a5a51000028801208002f5dbd72c80100218dc01020803c5b05d1e080020a387400946cbd24000c08054eb023a6c804a080570b01a3a8801608031270624e4803c08003010c4c5c800c0809b770046bc8006041c4000480800acf01a4f0802a4fc1dc001415d084002a1daee00090,
  0x800577017db8802208061c901143c80127333200008080006d08001bb0306b1005e0800107adb1348036080aae9001f38802c0800061074f30801c080a2830009d880301bb388001a08022250006c4801e0800c7700c9288024080012510d9c0800a0984cc001808001e77f98b480060a23f00036080076d20570480542608ec0084080060d002f1c802a08013d5001380806e0806593000f34806609cb4df000008801c08000b5080017510c9e1004e080fceb00038480200803e87033b0c8010080193312f84c802a0202b0008408015d700ce58802408001610ef40083ba0800bfb3cfcfc80ba3ccf18037208002ef08003df008afd002c3493f40030377c2c00060aa2f00024105508001e0cd9779000004804c08000bf0e1924804e04f06800540562b00084080071f3e0808805a45f9b4002608266f3000268808408001a51d4e00800a3142740008080f51700128c801208000e30bd8f8805a08000a70800239020595005e0827149000318808c,
  0x803259004e60808c0800565002f688024080085d0800925001e41003462c4d800da028e640276080463d01dca8825008000591e8868800208264a10003948006080023900fe18800c62287000180801d99028f4080786e83d00022083d9a300048c801a080966500a8c8807c0800841013b608024d19fb8003c080002b217fe08102226644003c08272e3000174806608a51330000a88014086f5470000b0811e0800c11001c5c851808097c3000214800a62d570001e112d7c007208004c100ed90800209eb4df000014804808018b300495480f608046df00281080460800c7301b2ac80360800ae719fbd8803283b41400340800515a47804801408004fd00b65c8024080e1ad00373c801208125db000bc8802208003a103345c80ce1b09f8018053d0e80060207cf8000a0958a40054080b5ff003aa48060080046301ab2c800c2ea52c001812999c00620a1e1000f6080aa170004f482fa4726100294,
  0x8c511300001c80c0083419f00004c80a8080150b00137c802e89bba8007a080078d00321484142c3d2c013c080279b008f348012080024b08003ad00927100420800b03005d54800e04dfb0002208003fd2d3a1480304ac8ec017001b5d40160080296900803480f01ce9cc004408134ff000124807c0801dd70021cc8062080db800665ab014018452c7f400308c9a840006297f78006e0341cc005a0802c77015ef88012060544004c4af0ac007e080125f02c9a0801a27ec14004ed57250004c0801945005688823408001c1070f50802001e050028c0801979189468822208339a900009c8074080f5d100275c803c3aa044000405fcdc01d6080074b017aa08054191198001c08002a10a6680800c31b108002602d244004e080064d27d180806a08271b700039c804434737400160d63380044080091d004550802456a9380004,
  0x7ca7b8000a08094130001a4800c04788c00142d5fcc00780800c89024dac80120800049286400803416ab680032080b66f00030482fe08000a3075a68816a118604000a08010390011d0803c0800641035868802c01ad80010e219584013c080b0cb0022748066100007108000950467a100b614d0f4004c08000e917064c805c758e7c00160800a131f5258802c0867b410000e0800c0444080070045018000c042ab0001e0391ec001408001bb04651c813607050000745b97f800300803b9b0632f88202083bae300057c81a42cee8400aad3f98800e4023c3002f2080038f00fb648056080085337b2c0803608045bb00b03c800a0264c00072203814004808880d50000b4802610c280003c138d8800dc08060370006f080140b2c005000008807c080033d0048f0802604ccfc000c0de22c000a0837c450000d880129f0a740020,
  0x86671c00041badc400180ede64000c0807bc700f7bc800c0884c35000024803002a4a40026088a39d00003880aeab5c6c010008031430104f48188075d64040e10000251ffdc080d22352d400040ab3cc0032080220300647080100f6ed000065074ec00060800e272a91f8800e0809d5500727c80220eb2d800ce15f0940022575538000c0800025100004713c0e1006208551a700013c80280265ec002a0807159006c4880020a339c000c0ae1e4009a037e78006001f008026c080049313ad10830008003fd14039080660dddac029204b2a0005c080af09002e888046082b54900018c801e080004fcce220804438f0c800240755b00016080018500c33c806e080187f02375880040800a1f1ac10080600801b37092040801e080085f0aaa3c80780800257032334802a080048b0134408012080002b080010f1bbe450054080058f0348fc8116080174110a6388030,
  0x74428000c02a5b0003c1ca4680030074b58002a0baddc002e32b698017c08038a700acf08004080036d01039880d208008330a2d2c801208004c1a04c40839208b145100001c83280bec5c0008080062b15d894801e08000a7080035f01630100a213607c0010c98214001a3b07080042080fca700206c80180801b4f0089548006023ac800460812961000a8c802a18469800080549e800a00435a80032299fb400464879980096080010105f9c480124daa980014083110b0000b0806a158ab400548f54ac00a24908900002465bd400585df62400960800aab8f16f080320801459001c34800a0852235000168800e039e240028bdb8a4001e06ef10000810204000ac08012bf0110b88030034d88007a429f4c005e02b57800360ac68c015208001670c1a48812608170ff0003048150,
  0x80059f05d8cc808a0800727cc2678821c151ac000ac08000f102c5388072182b8c005403f204000619635000440811d65002398801c0800b8900c210800e08000d3374134801806e0740054080102b0013b4801e08059170009a0801008001e707e9c0801829caf0002a81ff0c001e0802ba308f10080aa1c9f54009c0803d7901c3f4805207bf9001ec0804eaf00517883f80800c830bd7188208848b680098080173303afb880580800943002c888002080023b01f4bc8078028a5c002a08016af271d30801c08004e1016338802008005570050d8800a08034a5014f4c8012080089b0067e081b6080743f012cb480260803581003578803616b104001e08003053b4a40803a08009ad00495c8014080063d00c29c801c08000fb3bb56c8042181d28006207a17400120805945000c80801808008150c0230800402173800500802e6f004738800a08006f70594e4804a080003d080017f06d401006a080ed950006e48002,
  0xad45c003c08256c100007c80dc08be957000024804408047a500251c802a0800259011f488006080586f01bc1c802a5d9878004025fc98004a0808341000214802e080003d151f9880180800b47004a28816a1e30ac003c0800ab500bcd4802a0816f130001e880a808260450001b8800408025f9055a7080a475bd9800ba081b6cb000454808a08006b92c4ee0801ca932d800300f1c080042080084100ae0c846a080ff8f0011b0814a0c07c0f00000480100800fd90ef13c80120800cf70074e8801808000df2942e880b00b5d1801f008141550002b8803c66357000187dbec0000608418ab0000cc80260801837000ff8800a0ba714002009a6c2100001c81020565f0000a0b00c4003c080524b0155dc80621aedc000dc08000d303ff48802a080016f00ec1c803222a390005a01d054002a084c3bb000358805e08045550459b4802037a30c050208018c70d0c98802008024d702e868807e,
  0x8025bd003568800ace6d6c0038091b2c007804d95400e80803fad012114809e080042d03b588814a080031300f5b485942fecf402580801ecb0079c4800a097b1030000188068160408003c0807087008ef0800a0801cb700476480300508d4004408034d300203c801008010bb0d1d9c8024086b8c001e1dd030002015415000160801aff000aec8006080b40d003d68806e05d2b4001c1421040020080089f55c904800c13f5d4004c08013bb0081cc80140857e2d00002c8004081fe5900036c80d2080259d00af80801a08020630503248010080c8db0008f480c240478800281cd148021c04b12004081800013a5b6d0838c08000fb02d868800608018770a009c80420800f53006518802203621c00121fc800000c0800cb926dac880928df37400705ae4cc0012100001d6c264080e6429e24000c08030d701fbd4801c0800083b90d0c802a3bbbf0006e,
  0x8015c1180e78802e651eac0006080040900789080740800e4b051f68801c080f4030001508096c3a704007e8e78980056049124003c0800a1f00ad848390086c1610000948010080dbad000f8480203fb3e40022201360009c08006fd00b658808a82083c001a0830e690000e081de9c6bdc003c04fbfc000c09767400182569a400380813f03000914804208005bf0d16508076181254003c10d19c02840501ec00ba0a3010003408025070061f880960800d87202b3c805c34af8c00c605eda8027a2928e4000826b9c40078110af400be08023450012188012080492b028f8c8066181c3800307648c8006808a4bc90000b8804e080202d009944803a080019100ade880840f4e30000608314290002ac802408c3f40060dd36dc0026080164f000cb0800a0800577013194803e080050b0e0f608004080064d0469f88050,
  0x80033500c284803a06c4f8006208018130e5d8c8004081ba1300008480440801c3d048f9483720801345255920836608032f9006d94800a0800bdd15c300800c6487980024019e60003e0de664000ac783300020034270001803266000240801c810241b8800a0d09ec0012080023b0070e080060e597401e60819cc900022881ee2674e400ac080170f0452f4802c05b6cc00220800aab0c4ed8800208006f714530c80180235f4000a080569b022d70801e0800209093ad4803c02850c001e1e7a4000243a3ab8003e05b2ec028c0800551b4db6c806e080cef50007b882709c2eb80130990af8000808028130b6f08801c687c0000240802a4f001368801a0800515030854804008005652d65ac8054033dbc0138080022d2a8244802a384a980020080222b0072f8814a080049300802480580800d8500291c80080ea844003c0800e7508f624802a,
  0x80121f022f2c8024080181d0011c48092081cc33000520800a080385f00e7e4806e0801d39000970801c06799801dc0cac00000c022178003c71629000120806343002e6c8010080a939001f5c801e08037d5000e70800608000a30d3c5c801217d840000e0cd4440088080010dba054c804a673d00003c0800f3106ed68801e0800f5340a20c80280800c772bf8fc802608001fd6f56308018080089b06358080360800b5d001ba480fa01d5200176030574005a551f8003480c34900334031068001e0802c810058ec8042279cd8004a0598b40052080f38f00051080080805f35009c80807808202ff000070800a01edec0008080141b000cbc800a84d3980054080003b08000590a0dd1006e106f34001e20864800601ff108016002644800120804f85000924806807ea94002e080804b000348811c08006bb010490807808025010081a080222eab8c0068,
  0x43e4c004208008ef001d78801e0801bd100091480600c4b9a9000004803a0800107854ef88044080247f000aa080482aaf70003401f3c800323ead7c0060049bc4001208140fb0001a08022080007127d76480780807e73004224806e03979003908a89b0014a080194505da5480b221b2f80038080346d0899f8802232a71400441d356c001801a8ac004008255950000848032a6dc78001608000e9080028d02709d00180815a5100027c800e080069d003650810e08053b90004cc800c080321d0006f4801e080009708000ad253b4100040c106800120803ec3005f7c8134080ef1b0003d480f008171e5001f0481180803cb5000a8c80b408005fb155c34820a082a9bf000a208282025af400262d8290001e080063d0311a480e45c2394002a0ae338005a0fd9ac00820804937000540805ad370dc00a2080094d009108803c080f8d10001b0805631ecdc006c67cb340040,
  0x840403000108804208000b508002a106042d001a74c5f0000a0800fb30011c48062053b48001c0538e0012e02de8401183a0a1c0078080151f00bbd48012080010101fe0080501131e00030083f1b7000100805208000350800043ac137d004a28c6a8001208b18cf0000348084080d9f7001bdc81a8080020bb74efc807449a35c006a08027ef0022b08048080d09900030082e2079a7c00de080027703a680802608051790008d480547010e40042080131900197880a231036401720800527002fa0814008001910151a0803a049a340030080013300e58c8032080cedd000a58801604bc6c009833feec004c43c1f4001a08003359806008072091a84007c0818bd500020480620275600154080e55700016880b4080008b408b7080020801475016f4c806634f28000d20800347080040f0050250154854c0401aa08007e108f16081f808008dda87ad08162c9d53c00240970d40044,
  0x28be48002e5f6fdc0050080249b006ab4802208011a50e4e288050080b4c7006ef88040080112d04d5c880de08018d90114fc80d8cf7ca4001e08012fd009ab080ae0805093001cec8014082590f0003ec805ab04038027a0872f0700002483b60672f8002808001393540788042049c2c009e080543b000788802a0a76bc008a08001d30859a0801008005d1387780802a04bb0400080724f4006410578c001acbc7a000040800bcb0161b8802c08009f7002ec0800a02865c001a08178af0003f8804203700400240800265110b84802a0383480064081cb8b000390800c269d1800d8081663f001ab88098080006708004fd027989005201c194001e04de080006473a24000e080048b08005ab0076f1002e080004744f37c817c36124405140814f8f0001a480900808e0100816c80260800f6b027868801c080044f0c201080020ea44c0048020084000a0800043c3ce588030,
  0xedd3c001207dda0005e080011902ee9c8006aa497800685cdc88001e6c593c010208010b1001388800a08000ad1ca3f4804a08046c70034a080be01e6fc02f60526d800120bfa04007c080247f032afc80a808004ff04dd6c801a69f30800d6c8103c000802e4b400300806a930172c4806a210be8004a08051a10003dc80240801afb00202c801c19ec9c00120802ec30020d0804a08039290015bc805a17b2e8002e0801ead00989480268c37400072082bef10000ac80ee08007b5124f80802a1ad29400080800cc702f6fc80b20800cf10147d881821c252c001822960c017e080a3c7005d48805c08372b90000d0801e080a457003784802e080374501a058808401db500450088298b00015080e0080079da5e030800408008510550f88186ac1c1c00500a80a4007e0e4760005208000c50203dc801408004b10b1454803c098b8330000148012,
  0x1e531c00920806a69008b10806c0807c8100216880dc082e9270000608002033eb40046070cb0002c08074e70158c8805835ca4800741c32a00088080175d16ac7080b008098fb00023083e20800e9501f8fc8018080e6290002c4807e271980004a02f87c004608002931c4fa080180803f0d001f50803208b7947000034800c039afc00042ed5a4000c2c2dc4008a08028bb015d8080ec08b4f0700003881da06c424004608002dd080038b005ec900200800d3d1b078880fa54a0740080080068303647c80468653c800380801517002de8800a080019900d5b480780800fbb076b6c804e080166907a1a880d81b679802a808007cf0bcaf88018080dae900404880300800305006f6880d20801d690222f4801c080103d0047ac80240802fc30033fc801e080384102d0d88080080013300c35880701bde180012080028d017724801e0807eb9000af88026047c84002887623402a008017cb0017f48044,
  0x80098901b5808030a800a000a0097e60000c08024cd0066a8800e08000e928d6448096164d8000a608041210102fc800c1020e400263f1790001c073188000208002690c68cc802a7d6ec0002a08052a5000a9c80600817ae900010480162dab00032a08973c0006080594d0013e0800208c35c0048080011b00f0bc8010262e3c016e0807c9300045080aa080dea100160480240890dc900008c8058080234500180c8092304720027008006fd05c2c080c4294a980032086903b00002c8006be85480022080cdc100032480380b66fc001c080259d066cfc80a2080006d08000950a2be9002a1973c400020f9bc000400807b1700e1c080c00800dbd011940802602601403c00499dc02f40807b8b01253c807e0c1bb0003a06572400180858e8b000144802a080410b002268801a053c8c00160c5e080006ce2b6c00180a54fe300000c8174,
  0x80b9d1000674814408121b7003ecc80de0295f0000408000fb03dd58807ed8cbac00241f0a7c00540801c4502c3ac8036cc4bf00042080b33f006f84803005e6ec005a080bb4f00076880b60405f40538bfae640032080074500629880a2080463d04475c801605734800740835c53000280803423ce980006082996b0003248002080006708002a5023579003a08162c5000a44800e0803277003f5880120800c0b00ea7480d208363f700041081a209877cb00000c811408068ef0008dc80060800623014028803c48d8c000023fb6cc00120800aa96b28088012482924000c63ddb400300802d1f011fd4802e04cf20009c02a6480066923184019ad0ef88003a5c6fac002a080861700246084fe080296f002cc4801e080188f260a48801408000a308000a739a1c10012022b4c00fc0886b3100008c8018083565d00004c80100802b3d002d3c80083dfc1c009608640090000b8800c,
  0x807a2d0008c480e608004ff009f20828e0ca52c00100dc6ec005408005f303501c801809ca44001a08045bb001708800aaad6fc00b401c0a400a4080078bc4063c82100808587003c6480cc08059f300056c80780837bb900010c81b6065fc000f008011690035e0800a02fed4000608014d50d0140805408011a1007f68800c0800281019680800617988c001208006bb0442b080ba01a46c001408295d300098c804e080127d05667880780800dbd0042f880640ca4a0000c080100f009a98802407ad00001808098b100063080c608007bb03765c81fa0800139080020b043c3104f0088de51000030802408001f700cbb8801459ad000106080044f10c32c800c08023bf016464801e050d60003864e0d0003408014b70901c8800e08005c9003a04806402ee0c00080848da9000044802a0cad80001210072c00580d005c005a080020b3dc9f8800e084ad9d00022c803608024cb077990810e,
  0x8000c708000d30122a1002a029844006608013270bf94080600804549006180806808039bb000dd080040801ecb002028804a0804f7b002adc808e1acb98003008010872028d8802a8de96400540a81c5900000c80061822b00018026e2000380811939004bb080a81dc6200028080e363000450800c083d48000608000350dd8ec80c2021dd8007608317ff0002ac805008259df00007480342531c400782c7804008616a66802d0512c48034e080c2cf001d84803608047b1006790802e021e640012082cb330001b08030081e7610000f08030c96810007e0de4bc0038080366b08311c80d653be18000602ed4c007208001b101351880920804f3f03e4a4808208008f500bd6080c008006652bc8608026bafd24005808023830035dc801408000b5027f8c806608002590497f0801c0d021800020805245000b2c806c0fa454004605d6f0000c0801c2b0028c88126,
  0x2ae700012032dfc004408262510002cc809008fa8cb000044806c08021c70007e4800404f11c006008015411f38e4807a261230013e01fcfc001c092c55900000c82a883c3bc024a084ab79000318840e0ac637700000c802a08005951fb9a880062195940068399f9400040cfffc003809027bd00005c800614dbd8001e0e02f4000a080024bb307188030020c28000e642284002e6541200078393630001e315e04000e07268800160800f53009cb480800805f2700110c80060803307014f608022081eb5d0019d4800208f948003630429400b8080028302313c800260680800120b033c00649d068c0042080206300b98880f60336cc04ac18cd4c022e08000b50800337017c69008402f8a00066922dfc01565326880010080006b055a28804857b178004208064a300462c802008021f500b20c800a,
  0x84950b000440806a080123745f98480a8080d981000504800e02bf00005a0800425071a44806a08003350d1b0880ae01e06c004249f248037a0804681006484831c080006108000bf1789a5004a0244b800340801cc917205080720fbe5c006e0341b0006405b6c8001808021b500dcf8803c080089b7c80c0803c081693f002448801808007370076c8806608c76e50000248038080417b0025e48046042450000208089950006c4802a06224800460808ba30005ac801211bed800f80fc4b8003408000ad08001190c85b1006e08645670000c480580802e07059de4820c080275301433c81480800b6f1e3f54803c47e2b400085c5d3c000407edbc0050080050b08008ad0035b50442080a9c100196881fa4485040012080003b060670800c08000df048148800a0800abd00693c803c086b14003205e9480022089516b000084800e0326480048080015b0f453880280c190800020801069003c2c800a,
  0x3c59bc003c08009a903b314808e91b798001e080158f03b664823a05db88048608082bd00e10c82f0993b6c000c0d075c000608142370001d8808ea5f99c00020814e8b0002d88030080094f001b08800c6a1230001e2d3efc004208002410a1210800c0cd02800121a812c004c18b1840006846ed0000c0a67b8001e08006830032ac803c130014005a080fe9f000ab080200802ce1013690803a08012b900222c801a0c3968008e080963b00387c80780520bc002c1c5ca4004c08356390005dc80e6080eacb00050080b4080360700ff28836a0801655139efc806e2f2f2800b224563401640494a4010002f61c003c0800cb908319c800814d11c00100841b6f00015c8038080954b000e8480129f568000f0099f57700002080a808000bf014ff0802a37a3e400820800eef00e5c8801e0260f400244b6084001a,
  0x80305b016ff88012080a3a50003e48020080245f014884800401a5140006080037720cf10811a047fc400920588280144095b737000010802e080a87d002dfc800c080010708002f906c625000e023b6000a60801625001af4800c548de400bc08011a5005654804608000ad08f4a8c0f808009e302daa88132080152b00245c80e401b44c02440804577000714807a194c200058080b71d001050804e35c334005a034da000c808008690086b082d40df968006c080177b1c4a9080380818e210006a0801008001b107b2408006215a0c000808107470010e4801e0820e0d0015c8800a081656b000fcc80741c91140012037448003008001cd0db7b8806408000530af320808a0a3224003601f020000c02d4680006930b340048027474002608094670074e0800a080085f13e264812608006df0057c080120801583002bbc800c098d84004208001c1029b80802c0801ac90013288036,
  0x8001f3061d0c804c04668c003203620800040832bb5000090800805582000de5c9bf40012080024108002cf013241003c08003730048f880180f8678001008126f7000258806e080352d006874800408000b3109ac4800e9ae00800180801d3900cb388012080678500080c80a01ea17c0012080dc9f00054080020806c0500170c800c080dac9000c5c804c0800a3100789c801808002518242d4802a1315380054080007127756082900800029080006d27a0c1011e080015166caec815c049fbc04f8079cd4009008002a1b5d5bc803810be540004083305f0003b48014080013d00b564802408011ab007954802a0d4780000a68e4640032b1bd88002808001510145988006080064701c2fc801421e1dc003c0443e40054081e2c900055c8096030b08001e2f99ec001c9d8dd40002080244d038fc0805a024c6400520801b31022188823078210802c4049780001c,
  0xc739cb00000480520ce298008c080254f08abb08028080006108000f175de61003e38f13401245d7854008c08043f9009554825c32640c05de032f5000300997629000010801614184c002c0805db9000574802483804c003046ae940004065fac00120dd9280026067de40018103abc001c84f15c001208008bf02a0c0800c0516a800e0082132b0001888058025f3800060306cc0048081ab3700012c800c038cdc003e04d018001c08004c70f4cb080500803379001f70805808006fd0dd400804a0be93c00940800709011fc4809201b520002208036b9018ce4803c08014330016ec80a80802ae301ae14802a08001cd08ea40805c02bdd800640801db30036c0816208037f70171b480482b26cc04c40af99c022e10e748000612f00400100bb404001e3de1e000624b4e8c0034046b540020,
  0x8016150765cc800e09c6b000b40800c9502067881da32069c01240805b0100150c81d008019a900127c81f6186960001e08002650060ccc02a08000470c0b10808c08006170842a881920513ac0120080032b3c9944802401b434001056a0fc006001dde400321301c8001c090627f000030805008000e53914b080041a3958001a08142bb0000f48034100001d0800043656e2d0002080051b007cb8808e02f3340054063ce4006e0800ce35136588142080766f001eb4821089064c0020133ef4005212cba000ce1631bc01ae080bd67001e4882122c4af4008e080012559431880125b0104005055a0e400600803419003f0480cc2988d400c40803dab00066c80300800e1d16f2fc8030080006708002930a82dd004a37b370003a033b7c003808120e900028c802405f17400060807969005ca8800408009357e1ef080240344b80054080010d8a9240804a,
  0x69e00001808671e900013080640974d01000018804e07218c008608000c51a2f6083f008002a1006c8080a0080023301f14080060570cc00244b0d1400308755a4001a083575b000098800a083904002a08148d3000a508008080152904e5e080ae02e51400ba0804a8700e3b0800a60636c007408054710048d48012081e955000770806010ad50004c080ae6b0009a880380265e8000a080061f0053ac803c01cee401da14a0a800260684a4006a08184e70025988018080014b0800185199579063608021d701680c8014161fec000c08001671476bc808206715801080800d2b15913880200800b65071e5880d208002a10c8dac80162a05e800440ba04000360802a2f0054dc8022088f50001a082437300016c801e08028ed0055608054080354104514880ac0810e1f00186080865796a400360800871001f588052b3388c005a0809b2f001770805c289ca80016,
  0x6b7fb000900803ba50004d0800408021850d516880325c8084001e026758007c08024f70beef0800c08010a50104e880080800d791815b880dc0ba210002608358b1000154801c08004c7008d9c803208033fd00baf8806008009590e7aa88042080003508003711475e50030083271f00022480c008006d30026d4803407e33c0170080014b080038b0126c5016234e688019e47626c00280805aa900c18c861821ecdc002c08057130032fc801e08002f9007b6880469499bc0020185e4c000a114828004408028130ba200800a0801a8900bb5c801a211048007207bff4000a08027c100b640801e06bc64001a080a2bb002470802a066c4c003408001610435fc801208006ad008070800e081ba4b0000a4804608066310098288008081cdc30000988046080098fa8bf64801eb86fb00012080016700cc9c80660800101045900801e0e175c008a08010b121ea3081d00da69000964abd440072,
  0x6dad8800a208000f120626c8006ab75e8001606c1bc00840800ddb0134f4802403d91400c60817959000ea0823c080038f054ad8827611a6ac01d409091c00461cbe28005a08077710007a4802a080006108002e304920100a20801bd1000c8480140801ac909521c8016080e879000d0880720800bdd0220448060080276b02124c8176080e767001a4880240800503080065b00395100040f721800241fc140000608003d700693c802612887800044f4760001a03e9bc0052080e917005f28801801c12800120800ec3068a6c806e9c0668002a1db33c009a08017c9101f10803c0928c5f000018807a0917e4000406d50c000e01aec005d4080281f00151881c2080f13d002db4804e2e4ec8009808019b5005708802a08694570001b480460af0f80008080006505e1788028080100328408880187c7b98000e03ac34002a01ae28003408000e30847808008,
  0x80c03700022c8012022a1800a01590d8004e08000652102dc808c0800239006f04800c08002a1080051500658d000c4d527c001c08005bf01cca48006c09060000e68ab0c006a60e97001621449e401ce08007c3178470808003017000e4c0c99801da768974022e528e9800dc08009c701bf0080da8ad52c003c0801a7b041e24804001bce4007808009490573fc801208034810060c08020256900002808b4fdf00009080687720a00034451758000e08001eb01ae84808a081d093000c98801c08001cd0469b0805002323000460801e4f00189c801e080107b381af881c403076000c4080386f002778828a0801a4d001f0c82f40800cf704e9f48144099484007e08002e33fb248800a08010390020ac800608018a70564788066080a52b00534c804408013eb00d3048046080e6e30039a8800e08000b508000e93cc7b5000a2586d800180802bcd0089b8809c080075701c0808044,
  0x62ef8006b002156000480d8a700058080285b00b3a080422d813c0032221f18000a0803217003cfc801a4864f0001c0803173000b28806e17134c003a080028308005ad0065b9001e0a9344000c098a3c001a0e37a0007205ebd4004208391801a45c10b0002a08016d31f48348016b46b10004e08006f71e5f648066083480b000858800c1259700090080015b026eb08036082108500006c805608003d7080094f003ba9002808006552277a8805c0800bb91ac890810e0836bc05260800cb901db68804a08002d785329480420817fd100119080100802e25002c70800866c40000640802ccf0015a88030083838000e27442c00223de228000c08000a31b44a0804807d1f001200800823007e908018150420001808008270075f0804808012bf000d20806ed724cc0142b43b400012084a52100003c808a023f88001402a1a000ba,
  0x28aa00008085f44f000070805a0800fbb01e05c80420871dc100012880a80801183018158801e5da34c004872ecbc001c60152400260bcdb8001c0800269080035b006fc1005c0803f7d002008805e0806fd700afec8036080010f02e9e0800c08006410e0718802c0800c5b323a10800608002830099348012082278f0001c0800a08186400180a683c006ececda0002801bdb00140c3b99000c0320d50004208017d5007e04877808000c702283c80a808003fd043c74800c3849b4008431917c00860894c03000020802a01a23400120801537029df8802e0800b6f1bd584800e0800fb5002e70800a0809037006444804205f8f8000e081d9650006dc8040080016708691c8038ac9f6400400ae954000608002ef080031d0126c1006608000710981fc80260800fa100789880060b54fc006006a2ac0016042f30001401c71800760a4de4003208009c70737a880dc,
  0x2ba940001e080013d02b6d4800208086e901138080060815c7900044c80040816ec10021cc80aec712b000de0800f2501b9cc80e003bf6c0022080130704bf90801487d888005408bff8300008080ba08082430025ac8024082922b0002848022080131904b18080e60800d3f02935c80b815915c0408cc16bc001803828c002408039bf006024808a13be28010408025130aaba08034081cc8100013880ba080163d002f1c800e08009071566088054080024103080080060800ffd019f1c803c037ccc006c0fd4fc002456a164005aa237d8008208024290a166480a208015491559a0800808005c9003b508048b7e6c000220ad52c001235dee800121fa2d4003e080420503195880d201eb7400be08052eb002ad8802002c1380292067be405a2080c7e1001f708010367770000c16f728003262dee4001041754c001a0800b570059008010,
  0x8047c300306c800e0aae86d000008802408008f9027ad0803408001332c3f5880180801ca501b4f8801209789c700000c80260800a3d006428805208018ad0054cc803011d384005001c1ec00dc08d026700003c80de2b419005c0080018d08003ad0353f102921c0374007a1da7280028055cc80026081cd2300012480061a09300022080577d02ff048060079b24000208022ed004268801c981ff00014080248004c0c0c9000080802acd08b0a0801c080032b34c998807208c6e9b0000248008088537300002c806c01d36c00160800ceb0e51708026087b24500006480d037d67c002a0800125080014b063e71000e85f694005e08000bf0190f8804a0c7a50f00000483ea17c03000900b4e5002b6b8f9a4002a073cb0004e08008a512f02480481211c40096080023902f1788008900f2800160df2cc0096080028702c0d0806208027170031fc801208005d5002a588034,
  0x1963a40060025824001408047890073ac807ca443e4002678af28002808012470071e8803c21723000360ab6cc0294080105118b9ac863e0819481000580803a2aa404000e0803199003c108042080154303122c80340801f1b0010d480301b62dc002a0800ad9c0ab3080303167d0004e080011b00e64c80e00803d03002efc800608015170293c8802e08067e5004494806c05a5ac0014080144d0085dc800c08222c00100800fb300df5c8050128cfc00163207d800144daa00003a89621400260800137080048100e441001808013ed0ec2d0800608009430045dc8006080f445000538802808007270028988194080010d25e98086f63f47740064061224000c4c7a24004e0800e5d0035e8803cc1dd60001808004d5005a30805403eb38003255397c001804133c002a080048b14a1a080120b9991300000480b2368418000e1c774c0004,
  0xd1331800164954440098130dfc00280800f434e6bac80ce47f2a0002a08164ed00175c807008565970002048150bc2f2c00380805f7700296c8018080973700539c800467182c003c080064d09daf48006cac9e0002011c7e000400271200008080026b2917708016c9177c000e080156b031708800a08000b54361ac805c080bf0b00193c803c08047390006048012080143b003320801e0804fa50210f4800401a1cc010a0680a8027c0801741005fb084ce080011909037c80548493d40066080007155af0080360d720c002e08480f1000078806e08054910003ac80767c69500020080047f03f070805a1573540028080947b0026ac801e0800685050370802a08115eb000264804e080001720d000800c0d9098003c08000ef015ab0800c136f08000e0800241016244812c0800853011d0480d8084638d00003480100f6cfc000c0800329085b548006564db00036,
  0x6d475400380801efd001fcc802a0810ccd000538800c0800679190b2082ec3459d802367f94d400280801a8705b6d480020801565001748802808001a366d6688014080044301fe50800c090cc800640800a8b01a370806e03a9ac0010d8decc00382dae5c00240806c83006e148004080011b13fa7c80720e4c30000c08004270c163880d208005a7033c84803e060d5803720801145008f3c821c0809f8900182c8004080ba170083c4805a15d980000e08010790c8984801608000c7038e6881164a122c00460800191080074500a0810078da34300006bf760c0150080069d04d3ac8090341ab4005c081534300166c800c072884003a08002392587808002080191b1b7ba480161bb730007264e684001a0801b4f002d38801c08007d3740100803c475ff80056080349d00045480de52526000720801db308d55c85a408163f90004bc80180813f9900342c806608003e56b2c988068,
  0x800ce3003298801e0805ad30076dc8076082b1710002d0806e080025910f9b4804877b28c002a080023b027a90804617b1f400da080a9a3006b908010d31f7000480800151033360803c0800dc904d328800e082f21b0002cc80a6080157d00528080500800527093ee0802805bb30002c842dc800060678a400340f507c0066080374f0011e8800e068624003c080083f5d160480661bd168000a0e4d2c00780b7e1c002c080266508869c81fc5b388400740801ec5017d648408080094d0d05d48126237500015a080143b021084800808a25c000c08384fd00017c80483ad81c001208052b1000370807629c5a4003e4e2848000407aa0000ce02f3140040064fec00061d92c8008a07c374004208025bd002dc0801208000bf080020b0fe3c5000608043bd0014d0800c0802e9700b1a880080804e670012688024080309502c720801cc011e80336,
  0x8020ed0110708026080354104746480369594c8006008005cb01b0f880b2648c2400060800d2b0010f8801a05ea24001808004250078c4804e0c53f8006056fc68000a0845a0f00005480ba0c40200026080010f036374800a08087dd007a4080149b3338001c080005907b660810402dd48009408000ef0a365080720800377120ec480d80fa13403b002a5fc00880803fd30012b480200811e1b000154805a126da8003a08002f9092a0c82dc05a74400260800bcf428e40801e7f555c002a0807027000230800cba543800a808058f10129f880648d4c80003ca4f808002a08042d300234c8030083c175000564804e08018b90073988018080344500049880020833e4d0001e480100d1844001808013f30069fc80380800137012e6c802a0800871012e508066563b040006d102b800a008007510360d88480d05fd8036e080009d035d2c80520bbba80050,
  0x67475400120809d31000ea0802403bf58000208010c92315548028080082300585c800c6cf36c003c63ea5400020800dc900c730802808000df01eae080c61711740012662b50003620c9f4005a133590000e06b8fc00660800329028ac8824408002a52077e0815c75e9e8025408003a90068c0815403bc5802120800985155dbc803608004d5007ef880400800fd900178880780805dad00cd68800c0801efd035b808006083765500012c80aa0244a00012679a5c004c0844f2900033c80120800fa30e00408008043f30000a0bc4e4005c11d4b400420666e0007e08296400120802ff505b6c0801c0dcfc80030080665b000678803e0802e7900418c803a08008ef3150a8803e08052ff00152c80ae0819a0b000560803a038664030c054054014c02521c00be0be5c001d40809e510004688146080025900919480180806c9700e60c8046,
  0x800e87011d24807409177970000148030080008bd06ce48048080e095002e04807c080049dadbbcc806c27570c052a08019450ac3b8807c0800ab56d6ad080180851cb5000060801208005f30322bc803c0801e0101d6dc80de08008c30a40e8804e0800115080016704d275004e080619d005d308006080c65500431480140bdb24006a08002f9165a088032080483d001784803c0a2c0af000014801603c6c000143e9128004e0803b2105cbfc803c08006ad102674809608000e90fa7f8801694d33400d203f858000c08017bf01ff5080440801fb515b098803a969eac00504bed94000408000a308000e303957d0024025b84006603a158003208008f902656c80c0d7370400dc06c72c031a594b4804bc0818679001e50805a0800b5700233c802805df84009e0806c590004d0802a838f4c0046080092b724e30801408002412b97d8805203d074001a07c37000420800f5b1e5be4800408001671277dc8060,
  0x8037f7000fac80480e3c6c0004080283d004014808408025730a24a480029e0b2800f032ac2800ac0d8e10007408001c90d3b5880220832ec004208016150259e081a426a138008a9b7d2c0360087aeff00006c806c04077c000808005cf005144800618b3b000600800ceb01ccf0809a1568c4013e5b5a200288165d500008b612c000484c5950002a0a5034000c080de3d000164804e0801ad7004958802e080250100071480145c596c009008048a100baac80b208000ef02fb2081a61bfc8c01860800f95000ef882e222f0c40004080ee19000534801e08016c301e6c08036080d2790001ec800c0863940036d3011000064dac24006e080138b009cb88072395474000a2f68b0000e0800c9502c97480345cf454000e080004908001c90e9051005e5b931400c008017b305c54480360ad9e800aa0804e190033448028,
  0x801c4b001084807008004a3700c5c800608006ad1182a8802a08152b70019bc802a08002ab0287a08060082ea7100096084d68686b4022209dd25700001080240802ec1052288806c0800101105610803c0acb8801240801237139e3080080800503019840807802d6d000400824ab1000cf0800808067e50035c080ee08001fd017d6c8108081c08b000324800c091854001e080007f08000970e6b81005008037df00196080040801ec711f898802408004c7004ef080380801279021ca0801e0800241014e2480ac08c91c30000848096320ca000b6189b3c00fa080010101d400803c080394100157881620800a9f4445dc82a007362c015608062510006a8808008006d9366488800c0800185011840803008027170a6360804e0809ba7001c2480780cc80c00cc095c32f00001c8046080019905dc30808c23d2a8003408001a3023c708006037dac000e08026810dfcd882701e23d800f40800d6930dbc0803808214550008f080040bbab8006e,
  0x8551400127b1850004e0800c6d11bf84805e0804339002fe8812c5889c00014da67c800ae1303c40022080022da45878803c080024109ed00805003b0e0001008049e70009c08024085d7a300010880ec08069df000be08052081997b000a74801e08015c50138c08042080035b005c34801e08009a3001980802a08af85f00003c80543e634c00440801f4b00086c807e08000df08002bd077e010082080632f00156c8188080101f001cac85ac033c4c001c087dd400a40801307007c54805405ade40070a7100c009608001610952e0800c0804d510032b8804808001511138c8803608065f301f3d480140802c0f001b2c804008930400240ca3ec00482833a4001e08001df080049301ac710018080005338c8208012080010d05c73c8020084000300043c80d2a38d28003609dbf4000a17008800140db190002808051cb0091e080ae5f2fa4003008002873152f4803c080089b8291dc805c,
  0x6551802bc080022390ba00801805d2700014098ca8004c02f49000fe,
]

theorem S0 : RSFrame.seg 52999909000000 52999909997504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004141440041051454411554511510115551555555451555551514411515114451441511455550414554500555114451054555451555515514515555555555554515555515515515555545555555555555555515555515555555555455555510555554551154555514551455555555554554455151551555555555555555555555555555555555555455555555415555455555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999908991808 0x0 D0 7650 = true := by decide +kernel

theorem F : RSFrame.finOK 52999909000000 52999910000000 52999909997504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004141440041051454411554511510115551555555451555551514411515114451441511455550414554500555114451054555451555515514515555555555554515555515515515555545555555555555555515555515555555555455555510555554551154555514551455555555554554455151551555555555555555555555555555555555555455555555415555455555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999909 * 1000000 ≤ n → n < 52999910 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999909000000 52999908991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999909 <= b) (hhi : b < 52999910) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999909 52999910 RSData.cov b hb hlo hhi
