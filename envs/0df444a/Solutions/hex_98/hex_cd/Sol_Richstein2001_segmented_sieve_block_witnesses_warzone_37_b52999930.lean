-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999930
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:23.274308+00:00
-- url     : https://prove2.me/submissions/8282f5d7-162c-46ec-9762-04edb0b4174f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999930. Every even n in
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
  0x241e00036087422b000054803008055070004748036a82a4800180802b550043988006080019908003f102bc2d0012080275505d498809e081f11100143c801c0800de7003384803608002dd0122588008080279d0c8528802808002ef004d588002080f74300307c80162824380054a887300018080167503204080060e5cbc000e080040f01d9a8802a0811f7d0002d4801208000e9014da080b40a3021300000881480878d5500016880d427cb00034008015b509558081800800347457f8080200800277405c40816c0802197000f1880600800581261678816a0808351000aac804ebddc880016d3fbfc00a209a1d43000018803608004c702d204803e081a5790000a0801c027f1800020801f0102ff6c80360800049080023b1925d9001c0805171001b008020080017f0ac7c0804208012b500152c80480e09ec001e31b8300082642b04006c080188f006dec802608637bb000238801003bf28009e1677d400a60aa76015d4,
  0x698dbc001c08d5e4b000024802a08001bb0800419008641000e02990c000c080ae8f0033a480ca08042c5019548802a08069c5006654806212d8a0006657334c022e085b163000148800c06e1a0000408025bd011bf8819a0805a1f003f0482d05fb8340264080009508001eb02c9fd001e080010f4f6640802239e484003c08002dd0a9e24809002f8ec000c08003b308005d5004ac5008a080038f004c9880200cd028000a02e20c004e0810aa5000b88803614b5fc00020833f8900021880640817a0b000ed08036496fa4001808006b9389afc806002ada40072080156702847080600888d5f000090801e02accc000208000832ed650800a08003b90362048030080006703dcbc800e08006a106224080783bb1b00016080201b03414c803608003c743b168803608028d50044648066035a00006c048ac8010a0810d0f002e3c81748bee6c02e80ef38403243829fc00f00800bcf00fb8c800a,
  0x81dab30003f0806c080856f000f788002710f8c000c08003b344a7e4801008018f5000f3c801e08169f1000d2080200806c29000da0801639855c00060800dd3004e48800c080005313f8f08012080352d020db4809008003e500d7f4801e069db0003c522888003602f3ac000208006bb8cacf880cc28e19000720800853007a14801010bb0400265e33c00058080003b0800653054e71005a4b9f2401160800067031810802802c0a0000c08000ef00fca88026081cac30001648010087d74004e1e63c000a80da25007f20b85540008080164f210914800627ccb0002408000e92ed69880180800ae500aec8800c02c420005a055154000c03cc2c000a70e300000802a0d00012c61864002203688800087cc2e8004e01d3a40046080044909d2f0800c080013378e53880a4080082700373080b40800dc715e6a88018080c2210002988006,
  0x22f9800ba08016eb0c82448036ba280800500f50a8006c0800a1f019250802e08002230644dc833808009eb00226480060801517006868800c08001a353e12080967a36cc001e458d28005e080109d000e0480e423e7c400f01000067610b9c802a080b327000240800831ce70000608007371210dc803c194cec000c119c8400460801ca30226c880080bfb78014402147001600800bb7472dd081be08008711aa2fc800a0800167015720802608393d900025c806a080004908001b104cc810030526c20004434f058002808010930067988002081412f0024d480420800a61001dc080dc09b0ac3000018803c10cfb0000208032a7000e24804006186c00fe080738100029082be07ca7400965c802800540804fb701eec080400839d070000c080360803b21000684802408056390039248048080035505ab7c802a080161b03dc68803c080044f350a30824e08000b503a69483362afed8001c,
  0x882afc006408281d500012c802a022c08012c08009c713587081e205a584006c0809df10003dc8010138114003608098f5009b58801e1d10e4001a08005d5083618802839b7a80074100008b0405e080420275ec0190257cf4003e0805a5b008140804c0800151a7365880e01ce178001205d034009a530b50003216922c0102080415900116882380ed46800026a88140052080056500e0708150080071f074130815e083a71700008c800466f7a400aa0809073000518805a080097133b5f480fa0271b0000e59f804004c08002f908005ad00f7d50074081f5e3001054801c08008e9004a048018080036d00f36c8032080ce99000d788024080618700dd80830c080151f00c898801008055a9003b588050082265d0001d8801204d05c002e074988006608000fb08001c90aac95012e0800049143000c0280813987000810807802c1c0005c0c716802e0080020912f5e88090,
  0x802fb30028c0803a0800337080047f00bb5d000208056b10009e8803c080067903961080180432e000040b4fa80020080009d02cca8804c08001e7039e40803c080028117a04880260811cb90000f48004059244003e0800c070205d8810c0801e7104bf60801e08023f90014c4800c0208bc003608002cf0e0820803657264c00506420ac000608010a300260880040800f2901cb008032c465dc00160800b6500c4508050209b10005e080015b0192b480d41be324004e08018ad0038b081fe0813cbb0003148618080d09f00187c80220806b0500cd208006080326f000d14803c080434f0159e4800e540dc000280804ac5001fb0806e3abf0400c6080c3e90011f881182c0cb8003e08000c508001250405a5002e0a5600000208000610e0ac4803608003ad5bda508046080ff8f0000fc801e0810777000108804208005570113dc8084080026b0a1ae4800615cdb0007a081dda100058c801630b61000c6100003b1d64248230,
  0x80292101d66c81b402505c010a084d43700028081ba0801d9f18e8bc803201b2c8000cc587f0004008a090015e029164003408075a1011e2c803c1d8c740032080013300df708016080b5870028bc80b0ae40f4002804596c00140801c8101588480060801a17000b0080b8bc60d00014154d1800220800923005364802a0801f910061b080ce01fe8c00ca080055d0ce160812e08230750003f4836a0800ae74471b0826601acec000c18baf4004208007c385a408804e08190f30000a480100591cc003c5463b40012040110003e0801efd01bb74806c080232f00068c80fa1dcf88002a08001670da97c805a0211e0001408022b700e6a880540a03f5900001080040800137051ca882000805a9d00162880303dd318001c08007cd003ed0801e12c924001e08001c93f874880320ff26c00220800755007b908812080205100445c800a08003b9076638802c,
  0x80ca4b001b3881b40a0da0008a1b21e40012080836f002328804e080004308df9c859a39d278003009e958003e1d0324004808015c1000cdc80a8080bc450001ac8016214a1000120b1aec004208001eb0227e880c208002b30055c4802e0267d8000208100c300305c80700803cd10039848008020bfc00120800b6f21f850807e0802f5100376c80181724a4011208002dd01df4081d415169800020618ac003001bbfc002808013af03834c803ea73ea80006080349100359c800c08079b10003d4802208a900004a081012f00239c811286d13801100451b800cc9266b000fc083fb4d00048880a80800427ba08a880c40f414000ae4a117401e608005155573588114c1a610000c080187d0f82f880ba01c6bc0014081a0a5000e6c8066080715901aef0801838e240002209a507900000c800e081667b0024208082089336700008480b0,
  0x8001c1429b548018385fe4005408338f300018480700800e2701ece4811608052c90008c8866a02259c002a07dc100056dcaa4400160a68d80018081a869000138801808199d5000378802455da30002c0228e80010080416b026838801a248f74001e080090502492880900f2bd8002808070ab01b2b8801e080037300c39c802403413401520800047043c9080060802203007cdc80a8074384003002b2dc00480813b1d0008a482560800833005a7881bc080002f080033b146881012206d0b404ae343c20002603076400460836f8f000078802608017b90c1754801008006c500225c802c03635c0022080e525006c00806698da440032080004309a67080120802ce1030f04801006567c000208012b9005a28802808002830d054880446840d000c4028518000e08042890014e4800608113ad000800808a02ff84001008026ad008b5c80182d76bc010a,
  0x8000ef01a25c80a80808c8900063c80aa080031d02d34082260800617003e6482c00cd4b4003408042530272dc808607d90000043cd5a80024080df2b0001b0800c27850800140e53300070081c63700009081740800265055638804e01bc3c000c09b272900000c8074081e1bb000ba4804e0800d6909ca70807c08014b7016488805c085fe370000408036363b3c0046637758002ca70e70006008037f301e4d0809a05a51c00b6080020b009e50829e08043f9043ee48032084ea3f0000d0801e0ea55c002208038b70009f080140818f37000148805a4e09a4003c024cdc006608004ff041ff0809a081b9fd00033c812279b62800b208000e301f08c80440d4e7c003a08d4f8007204beac000808686c003c0802ba90304948082080012508001752168590020a4b2380082080033b0db4a480420802b69056c40804a08080f500326c816e460c90000a0816cdf00084c8020,
  0x6d41c0012043020003c0802dd3000a388006082537b0000e4800e08066b500680080580800047080008b3c0e11000c1abd5800560812fcd0017ec804645a20000720502ec0096080012508002930122110014b7c608000616b6dc004c081e0e900026480080bf0155000004812408065c50243e480aa0801a6919c6b88222050adc003a08007091c71c080540739f8004808005b300c70880260806037002eac80a616719000e00800d8b00d67080f6080ecf300061c80ea08003f500f11080b4080832900164880c4081171d000180805a0800107080058f03063d016a3ea8c80046b0502c000c085f4df00024c8012045ab0000e05cb64003a08008052bdfa0801a08e2e6d00004c80b87b70d400a208004e1050598806008026050518888014080283105e1f0801c080276d004c38807e080138700411c815e01c4e0003008006df00aa808048019f70018c08045c7011a08800a08338e900030c8044290a4c00ac,
  0x22e000001213c194000c2d6ccc004258d1c000200800061080006b04d301004022b4800074185d0802dc08b16000420a1e94005208001cf08446880028f830c00100551ac00de08002e30abc48808a603fe4001804371c0012080074b0fd110805a080aa810008ac80bc08138ef00010c802e26a43800420bd45c001408096a100655480180811abf000524848c0801c3d0eeedc8046080014b080026b00d57900320804e9500078480b808004630072e4800808290570000dc8016080008b03697880060800f2554807c8018081f1ff000954800c01c5cc00060800ce50153d8803c08000ad0511808120b81c40002c08037df0024c8801c0609f0001812ee80003c081f35d0002e8804a0e662401680861afb00007c802e080833500cb58804e7c599c00080800a4905e7cc808208003a900bdd8801808008dd00a18880120828e130002c4808c080275f020f24800a371b98002a,
  0x9e368804760800107083c0c807c19a2ec0042080009508001750659a1003c08175850018d88048081eb2300013880080858af90001b880480800fe9015ff8803a08004fd00729c8026080058f00f7888004094347f0000308012d3c41c000c08001eb198c54807a082514b0001c0807208001b147aafc809c80b96c001e1ca978002e0801d71000d5c8084baabb4001a2a9fb00154028b7800060de4d400541d9a9c002a086a60003c160f08007a0747040198db17e40154080045d00d58483fe0806be1005420806a0abf3c00f22eb3c8000a1b123c000e08154b70000b880040802a8b003870806e08392a50003ec80cc4f3dfc00c4080e189001134800c03fb4c000e08032b3002b408046020514000e5db878004208007bb0800821002ac50096080045d01338880d6088d41500005480360800335004ef08030080faab0000f0806808092d50027e084140800eed075a48807c,
  0x1a8adc020c0990a4001016a46c005a08089d10006788054080026942c96080480801fbb0b37f08014080a2a9000d28807e0802291001054801e08008ad0266b0801e080c9d900033480340800061080052f06b575001a9f00b8000a0801fe1095094802aca689000a2080953500039c803e080154300185080420812c770001cc81540800a9f0159b4817408001850d2984801a080529d000b38802e081d18500045c8140054bec04540457bc0012982740006c19c72800564d1c5c0010080082145ea0c808a0802bcd01dd78804208004d5006fe4805a107a900012082bc450003b480ce08824a70000d0801808002bd00aa6080340806b23000288802c0800a1f001b2080060286c4005408021f10043fc806a0804be5004a28804a080022d01828c80060812565001e88804e1c6d74001c0909c6300003c805a08005db00447080027a794c00ba27498800a2080049d1801dc80f40800511006ad4832a0f89880018,
  0x50bb00050155ff0001208104c00d2080187d02af0880ae2bf99c02949abf7c002808005ab00276c807e0800b9940a17880540801aab0077d08036080cb650002f4801ed714f8001e0800067080007f09bbd540240520a400080a6dfc00460801867069918800c23eb9000186e3d60007a080076d0d6934813e08003050a78d0816c080043f040e788074032ed0000abe5bac004a04e988000625f27c006a155da800140d29400094223b7801140802417014df08020b6e810019203efa4000616a000000621d47400462b07b8006c09cc30003027dad00014627758000408005fb00c600808c08416b90001288028a5a0f800800802c5900df18801602517c00a8080864d0032ac80a8080e68f001fa4813e08023f90045f080e00820f2300013080a00b5170001429b2b800281d24880312,
  0x8000a308002e702952d004802a354000808004c17424bc801e08010e70015b88048081ec8002e8617d400a408011c5094784800a76f5900012080151f3704c48018856c8c00500caf569000004800608083690005f0801c4da9a800680801021117248820e080f5cf00090c81dc2a2cb400060802ec10494a88052080a6d500015c80c608000e506e118802603a7ec000a0badc8014c0802db3003ca083ca0800eb70016bc80480800977115c14800208026d5000d5880540800029059ef0801003add0004a0842bab00004480520c2808000e0238cc002803042c00360801b7f0ba8a0800208006df0bf84c8004d92504001808001e7010ecc801a08000950399d0809a11c42400420802b7b0672488144080033d1b3510805670816400120802d4d00d2208292031ac4000c074e44002a084ec0b000030803854556000900801a11006dc0804005ed400006080010700dc448012,
  0x81386b0005c4800208005a7911c208004080358d084768806c0811f8700054080020800e750375c48040658b840018081ff9900143480a80364d4002001eefc001e1000301009440802e0f6954005c0800cbb009f4c80180801279000fbc807c08000b315bdcc832a043d1002400803749001050835c0dd348005a093f1b100002c801c054534000c08080770002f4812808072d7000d0c801208020b902ac808016080cab5000b7c80021b8990005215fa5c0030080015d024ccc8030080019101abbc8002080658d000658803c080a387001690802a0816b9b002914802425b28c001e080179f0718b880480800a9902684880100803d1b0176588054080100f002340803208096fd00031c82c40801d530042048432038990005e026e14003608001bb0ae8288030080017b023208803608032cf0565bc80361cf950003608002770074ac800608005930563e880503c5908005a080158f04b34480fa08011ab000cf080de,
  0x800a31189e148046031620003854a4f000369bf3cc001e061ee8003c0a48c39000010800a0800eed00140480180586a40038c785d4015a08001cd00916880080800b290024888012080008b08814480180800a6311393c800a080188f091d10803008001fd011af08098080094d0077e080d002298000e40800281080034700d099008c08004d5196ea0804025236001222c69cc031008005db02202c80380800acf00ba1c80040800581103884801e0803ba5058d58800e0809f23000e6c803a0d4aa800020cd9e7f000004807e0800a130099088004080201d000cf0803e822e440028aeb88c0078cc08f4006238ab50001e08070c7000a248028080031d00d4dc803201bb000316046ee401a026653400d80814d8500019c84aa08010c9003d308016c2b80c00080800557003844800c08001bb80c80c801e047e0000640800455d7a708806e0801aab03875c800c1b11140010,
  0x80136d00e71c800a087248d0000c08024080587b00061880444ff9d0008808006cd004e60806e080037757ca348006075f58002a067f4c005808055630210fc806206dc10017e080007f08000b32aa135002c0ee8d4000601a09000b42a4b58000aa066bc0036080099b002e08818008e284d00001884e2080131901b37c800c0806ef9008e6c801608007610029a08080080150b003020801e1a395c00366634780028300018004e0802527000c54803e2b0eb00028080dd9b0004808018080db1d002070800615d22400ec71113c00ee08003a1012ab08038089677900002080725e979c0006044810000a2d503400120861ff1000108803e06718c00180805aef006ebc802a08000291ba6e880460809cc100029480180804a5d0248ac805608a25003040800dc906ae18804ed598640036080998500588080ae793f1402fa08027d108b470818e091337100003480b4,
  0x801d89138e348006036e70003e081fac90009dc803c01a36c000a08014cb01d058801208002ab22e69c800e0805d6d00c72880a608001a35be1a4809e1c5a00004608008e105610c800c092b44005408001d366d6448044080064741650c80522c95c8005a0382ec03500881dc700004c801c1babfc000c080555100105c8024081a7a90000e4801a0800f311ee458805e08044ab00ab0c81500805fb3004824803c080157d001764804ebb7028001408043eb02e150802a46008400780ee5a4000a080fa9d000198804e080028100ad948014035564006a080003b080016108316103b6276bbc00728aa970000a080673f002ab480320801c1308f1088016080f5210006b4801a08039dd06ac488054ddb3300018068320061c08221db000c48802a080110515981c8012026fd0000c08207cd001278803208669dd00003480587fed14004408006070031c4800a086ed79000078803c079d10000e,
  0x80004904b1b0801803990000a20800751001f2c80480804577001e24801e3c27f00060080029323b350806009171001e804bce000c6599f0c002808123d3000b04800e08011ef142298801e842e1c006408034570198b4804e085088b000198801e0801e25000aec806e19f7f0006608ec74700001c802e3b1ac804c8424d5800080879e95000128800cdaba30000424b8380038034c58001c0802b310008a0801a059dc40018080026b08003010068e5008414db54005410348c003408046a900eb1480983c13fc00282009ac003c08033d30039fc802a7898e800a40804fa5006a108054298bf80030080bcb9000938828e9a628c008a0806d0f00245880c6080172700652c8052296cb800560800af37fdc5480d2088d78028e0355cc00d2080035b014498807058e6d8008c088a200022061014000c0800db70032dc8054,
  0x81ecc70003c8808a1428ec00825bd43000420802861004e54800208007130a6ce8801682a16c001a083e6630000b880be02444401d0d7192c00e20805d95002e38800e084e8530000348016080c575009960802408161650016088014080024bbeb310807808004250076c080b215cb1c03860f6b30001c19e048008414ea10025808026d5009ba080a472b6d8001c0802ba5006c6080080803edb000f5080040800133080044501f849001408026b303176080180800463004570803608009d91af4c4804608013570c5448801a02ce4c00ea1c795000761f2e1c00025ed980004c031008004808006a1002aa88048080e16d0001c8805c0810c7900115080c410d17802a80800ffd03fdb8806c08004c7009e60802281e04c004e08000a308000c7072d8100bc80e2e802340811213000220822802d3500114691dd8001c080285100fdb08032900a0c00280800acf004c5c8006,
  0x80240500323480429f2658000eca06b400a00978ab900000c804447ff8c000a0e8830002a050f0402fc52e62c00060658580006041e24003408008bf01ad0c8024081b60b0002648060098611900000c80e636923000100801cf90b3d3080662b3bb4002622f2b8001c629040001e55fd940018082af6b00015c8008080030550c74c808e08005950031688084514fe000060809b2f00099c80446e491c002404c3b400b2c1812000500800f67002b40809408021b505890880e408002650178b0815001dc7003e6088ae4000c07f1b4002e311af000441436680016080138b033edc8014080047f0800a3d0032b50016084475b000318804808006a3022158801a080878f004d44807608c654b000048803e0800515004ed4808e886aa001a4081a945000f4880560800095028b8c80880800335080067f00690d000808077810014a4807e08007090089908024,
  0x80fc6500400c80880800a7500e2d480360800283580920801a5fe444005e23f3d000020800ed1132304802e08008dd01473080320800a7f0e5ccc8030065b0c0042080003b04b128804c08001cd022830806208004190060ac805a08150f100212882520df904007e01ae18001e0bbfad900000480520800af107d8988300080402b02077881ec0802f270023a080800a16e0001803d87000340804ed70197288014080034702f6e0805e84dd1c003808f8b4900001c801010e7bc002a08003a9080040f014b81000c08239110001f8806e0c55ac0010080009d79a4b4801238f8c800960800c77003d5c81be080121d0290608234116948001e0ad53c005a8bcc780018442ec80012218f5400400802e01009ad4801826a93c003e08030a90004d880040804b1f00264080680800b29024d308046043ac4010e08004ff008cb8804a95e12c027c069d9c014408136490032ec8034,
  0xbc3f0006c03d298003c35eee000300511000046080687100cfcc80480801e2b004344802c4aba44000460071400cc0800e710023c4800c080010705bd64801a08007270096a0801e57c434007c08556d900026480cc1db16400c001b60c0140110e7c003021eec4053e95deb80066c1e3e4002a0802a97000798805aa9305c001e080001d09f6d8802c466b70000a083198500051c80240508ec002408003cb01e0b48020089053b00004c804e2efe5000162129640020034b4400180802683000bbc8016080a0990016f880801682d8002a080006b1f822c80c6780068007e082d6830002548036040300000c080062b3dda38805804c48801800825f450003d886185821c800260e84cc002a080f319001858804e78ace400040755ac000608060d90025088032080008306e62c805ebd5058009e,
  0x8002b30d8240800c01e3a8001a08002cf00d87c800c083097f0001fc801c219b34002a08007e1004110803e058b14001c0811bd5003414801a111ce8002e08007090036e4808c19757c005459f4dc000a034608007a080646700dbc480720b58e0001c083e0110005b880565e56c40036261e50003a1d1a14000c08001a5080055d01049504e2080078b0098c0855c080de4f0014e880440800bfb003800803a087dd6500003c80260804be50145c080041c0e4800262815cc00ae3bf590000a0810c1f000984800e080002b08003351b7be1002808001fd0252f0800e0a205c002a45eea0001008012af0034808030080078d0020a0801a13e04c00301b14b4000a081ebed000a3880142b05100016a528bc006008003f1a9d3dc8008080de29000b1480b80805b4b002e4480f20c05000268080578900537080180800241abc60081760d6364034008000675b458c80f2,
  0x80d7b30030d8804e0bbe5400c60803b9b00066080d40800115014708805a4bad84000a08039bb004bf0805408152bf000228806008000e92c1ac880440800577005600811864c0b000e608004c704873c80a60809e330002e880120808f15001e24801a030aa000280802867009bd0801a08008e9564634800a0828c690003a885040814db50000c0800e116eac008a080094d00bbd0810608010b1010c14806c08051f50003fc8018080634f00113480240256d4000c08045e30194ac808408016bd002a3c800e0802d65027818800c080009d0b9d20801e0801d9500157c8054046f7c0042080060d18f8f8805a5715d400340808c8f0003cc80200221a400a008000fb09c12c82a2393dd8034008000fb080024101bcd90032080745d00178480341676040012080002f080014b0b092900148f2f00003008019cf15886080100806571000a80801a05f8fc00ca175008008a0d857c006c0814dcb001df482f493bbd40012,
  0x33b58c003e01f220001608009f5001c8c8012080033703a89080ae082367100008480268fc998002a080acab00b5fc81120837f000180803f8b004d4080aa080041b003c04808433ca4c00220802593000de0805603296c000601de4800182fc458000a080033b0116c4802c2556440132b97de800240f92e0006408018e5019de8807a0800f0b121b1c82dc08040df00322480a8080f5470028c4805201dfe800420607d4007a0336400120048580005e03542400060800df342583880084ae2980054080092f003100801e04a5fc00280efcc4003c08027d101848c806e8af560008a08017a5004e3480ac08315910000cc800c14730c004e080012508002ef08f40100120800577006414806c04eb1c02541cc44402d60800fd10019f081b008017e90851508028080010f3ef700801a08001cf0800359018e25000a080006b08003b9035aa9000e053ef4000a,
  0x8006d907307480140799c400063d4078000c0800f5b1028b08076080f58d00191480080b201c002e081284d000b28803809b618003a08011590471fc802c045d04015a7b04c801440807e35001920802a08013810859d4800e86fff0001e036874003443632c003c60b79c0032080055d1103f0808a08057c5002e3c823e08011f5012960843a01a87c0064080095f0375fc801a291350000a247ee4003e08006fb015fa0800c0f144800060361dc00281db5b4002608131c50000e0803408002598842088014088fea9000050802a0810811004e4c805868aaec00180803ee704ece4800814983c003a0415c800800564f8006608023dd03604c818608008530c1fc0800c04e848000c0800a49022f30801c08600910001388012080017b14d35480020800b5d00d37080b2080033d1455b4817a0802beb009e288450053d48010e02229c0060,
  0x1baadc00180800bb93fa794801a03eee8004208335c00c60828553000088802a042b3c004067debc00360411d8000c10308000620801dd704aa3480e208239390000d887860291240030926994000202d3b80018080feb3000cc880186feb28013c0802773006ed080b0080644301ae108012047224005a01dfa800066fa55c000417142c00120800a610623408014082df710003988082080a2890003fc800e232978004215769c00cc0465ec003a0230e80014081223900034080460803c6b0045b480080800137889d0c8046080188f09fdf8803c081360700186080a801e5d002ca2b87bc004e080386f001fe085e44728c80024080aa3b0004d0805e08229c10001bc80180b1a2c0014148c34003c0800bcb002d34802808045d900063c801a08013eb1e1f00802808525830002708084171858001e0819def0016448018,
  0x5b38a80002080931900614c800c080468d000efc8504080050308455481184fe48c00b0068534003a084be75000060806008006a1446820801e08004bd00321c80609de65400060800a6705f898805008005ad013da88040080332f0005e8801a080026b3f6b8c800c03d5ec001c0a9bb4002008006ad085c248006080052f00e8b88028081c7ef0008b8800c0800f95013740809802cc3000660803d75000c4c802211ac0000a48491d8008a0801147001d9c80480323ec03000906ba9000014860c74335400160801d7b1468b08030080a81d000ab0800c080061101c9f8804e080018d080041900ecad00422130780050127738000a08001370a1afc8014511e1c003008002d700c34c801002a384007408012df03d7cc802e08000c1080017501add90030080c39d0012d88036081aa670001d480603a9b54002408031730019a4800671905800445af890001e16733c01120819acf000d508042,
  0x80e9ef0027ac8024083573d0000dc803c080074b005b54800a86916000ae13655400b00801edd00bd4c80042af66c0134146c740100a5a0bc001e6830e8005c6002c000b8080d823002bb0801a0800a97002a1c806c08000e30454dc800a080022300fcf0806650b284001406179c000a0802f41008778805a66600c005008041ef0078dc802a7e070000c408015f7000b28807a08077710029548022080032b0a89c0809604395c02047b2fdc024c01e63c002c1062f4001008005655fc9c48020080092325ba3480960800dff0078508034067f080026081824d0003ac8022080df85005928804ad8172c003c08011a70abb8480840800da30021d4802a0803335016a908010080003508000ad0d16d1003e3716e40028080035f008dcc8030080137b000fcc80480800293145bcc815808014b700895c804e0800199cbfb5880a808039ef01cc78806c08005cb00a9a0804c02f7780060,
  0x81dee70005a0803208004633fce24800a08000b30e9958800e09a0fc00d880e95400ac08070870003248066080021d00a21882d602772c003c081c54000c3adc7c00121214e8003608009f50494c4801e0800e0901dcd0803808009490b77008054025c18005436d97000780806811001b4080060807c0700631c806c0ab3bc012cd196cc038e0801d5316dfe880080859e1500011880120b8454000c0801bd900148c80120845e7d00008880243bd7f000b8080483d021b4080480824d070004b0800c080052f012af88062097767d00001483420802e570006d081b60800d6908c98480520804783028440800605292c001e080095901cdb8802a08014a1001104801208000a70f8e80801808003a10071d08014070a3800042ff820003c0803979024dc8804a0800e21067954803c08002ab008b04800a3e8908042e0808ca700078480a203f0f80010080a59700052880361f6ee40014,
  0x8016af29325c806c377f1c0018084c109000414800e068260002205967c024008069bb0007d4815008002ab0deccc80b003b4d40018807db4005a084d92f000418800a08001150168fc81620236a0002a08005ab7cd7248032100003d079b58801c06c8d000560257e402160803a13031ce881062b695c00d2d20ac80030280d28004a10c72400240e1fd4000608001a50174e0804e0803a510007fc8082080521f001980801408005570a7668801e07829c0534086b6a10000c48064171bf40038086bab30001f4804801a6a40010a2663c000e1d6a1000160ebd1c005408003b301de14806818d46c004608024d9001c808030c3d7a000080831ddb000610802e0800241009f0c808c0802263003bbc801c021f9c007a0719f001625678fc01ba1e1d88006c0801229001ce0803e08084f1000334805e08055e7003a388024,
  0xc8a1d40002048cf8002475251000369952f4001c1fb93c00020801a4d0044a8804c08000b5099ed08098cf73c0001c88beb8002a080116f00131480a208004b10e6e50800e256e3400180652dc0042090f1f500002080400800d037c482080446a4168004e08052c30007dc80180828def0000d480d2036928000c08113000060ca15c00ca60a2f0006208002ab01facc804e0800653d685b084140804ab100452881c20203e40046082668f000558814606ed44009065297c000a08020c3033dc880204f22a80006025454001608172000480300f0006c228f48008a080037701827c804e0874c80002080006b080010d022dbd003419bcb40042080266900e2c8800608039eb005d3c8054080051b4d05a4801a08001df080033b01819100f60231f400b80804b430013d48260b82f140156082c01100086880760800af30093b4803c,
  0x802c0f0726e08096d46e9c020e0803d750012a88006080004708000ef062a3d0018030e34000258acc8003ac4374c00380804db101c92480040807741008f4c802a0457680014080295d0005f0804008010730045308006080708d0013ec802a0ef670009808011a70087e080462f8ee400560800ab5155f1880360800481025c1c80a809e1dc0094100018d02216482002fac04001c08002f901451480900dfa1c00261c83e000100800097055f8080060800c3100a47c80260b6626b000008807008136790000d880cc085a443000030864e081e5570000fc800c0806f4d00627c8032067b58000a08005cf08007790028ed001a098b7000126a9714001603fc00008c73c5f8000408016ed00af20803c08000a731ec4880260a48240064047cdc001a082f34d000560803c0d94f8004c08023e30046b0803c08084410008b88008020998001e08033b9001b7c80240553dc0004,
  0x8013190674d480460802513042b888024080007110800080866cab940024041fcc000408d093700002480025412e000043944580014080022d00ad50809097a3f00024080169f00209880520ae81c001e062a480014080c00000a08002e700990c80440a6c6c0060031b4c002834071c0032080715d003c10804002c4300144080057703ca98815e0cafac0244080187d1180a48012518880005c43b788010608023830030e483c6043ad0003608004ff17a02480140800869020e2480060801af30090b0801e080022d0c5d14803c080a0f300080c805e081b0a1000420800e09e20400600c7d0c0018081d61d00043c802a080655300b2c0805293c99c003008000894a478c802c08003d10d388c8094080153d002ebc80b6081bacd00013081fc0800ce508dfd8818e08021b5136d0c81b6080d181000bb080ca0800097cf44dc802a089655700001880380806e9f00041880cc,
  0x19e5cc00120801d750038188054082f7cb0002608024260a98002a080178d050c3c801e0785f80046070ca400062fc4f0000c0820a2900016880320800e595804bc8058080003d07794c800c080467f01b594806e080003d05735080340802821000978830c0804d83021c30805c15d4c803f00812c6b0000e882b26affc40064080c547000954801a044e48003c0446200022080015b4e872480060801e8f00ca50807a5cf134001c50286c0024400e2400060800101b9b59080080501800018073850000c88e0e80022038cc4005c0800d2b004114800a08fd1800cc08a8bcf000030800edbffbc000c0855def0000648036080ce9300031080042df28800322ae54c0010a81fd400540814e8b000d748036080909b00045080ba080a37300c81c809008000b5015e4c85a8080065525105c83825fd9d8000c080051700d2f0803c08000890254b88002,
  0x800a990bd4fc81020b94700028223a4000e6133a7400ac080207710e21c80a2080133734e3a8813e0450240020586d5c005a080179f001348802e054b7c05a2080a7bf00d318805408128d70000e0800a0801d990008f4800601e000002c052c480042081e44b001acc8022c6ca2000062ab64c004e03f61800c8080728f001d088156080127d02d3d480fc0806aa30024bc80120801ef7001220805e080018d12464480240834cc700012c8018022a7c0036080143b03f24080480eaab001940b77a770000088028cd45c8000830882800480e8a380010080006d080007f9476b9006c554220005a0800d1300110480600800b5dbc493c828e0800773028b308398080009504642081680865900082081221100447c800e0821d8d0004908028080fd6d001320808008008dd881da080041775b8009c080006708000fb06a86102120800b9b02ed24800a080042d016f0880140800259138800802a,
  0x9071ac01c8080290509d8fc810a3650d801540800c2f0031b080260a6f0c002a6178d0003c1c0a9800ae73bf7400ea0800fa300105882a40801ec100ef40801208009c746625480060868e730001b08018080042d1061a0802425c848002c0800b2344ecc0801e4400740366565af800485a19480010543be8008c238930016c080005914c388802649dffc001057cb04000c080244d0174e480126d5b7000320815f7900277c800408001372bd814801a080112d003190805ed8adf4012c6297540150750edc00ea149b980170037c58001c086af4b00003083380800223080045d0162410060080096b1a39008018099cc43000010801c0313f8001e884c9400080808dad000be480420801fbb1317b880720c8e94006a0802ac5010650800e08192af0004e480ac08012c1043ecc801e0818fb90001e080180686d000a80a1ee00026,
  0x80035b004f748068080bee7002bcc807e08020ed0bda6080040809e95000dc8805603631c007c080035f041d9c801a080004908000c731a38100ac0917955000018800814b2e8000a08005290056048026083d5fb000148803c940e400018080020b5968f080b4080065b00321880061582e402640838f330000648108080146b00afc482b208003d1080041b0049a100101c5fc0001808169df0001b0804208119a5001eb48012080d2610002e880fc084804d0000f0800cdad228001e08003f574922c8042080fe57000138800c0800089048a8080663f303c01a6a488b800cc080033b102cb0802a666a0c001608013af001c5080267c6dd4005e1e919800ba081961f000ec4800c080068300375c80480d8174011664d60000520afa94001824b4b400063be1a0003008022bd002ac0806c08228ef0009d8801404894000ee04341c004a0801f750017b080e40806073010bf8806408005510b7fc08012,
  0x3186ac009a08040a300cbb880300803c3500b2f880120800251c89934802a08023f301a7f080980805deb0090e08010080010108001e703138100028a3364001c08002c508005c9007a95001208013d9005ee0807e0804a0f0010ec803608009250abeb880325961c40016080093536355885b403b24002e20571e4004c0801271021a2c801201adc00020080038f8d980080040cfca8008603f2ec00340850891000054802c081a7d70021bc803c08b87e10000ac800a01e8a0000c081bb83000348806208002dd00a88c8022080dd170001808060080020b0a7340802c1e5c18000a080017f00ab6c8066090b71900001880e40800eef050ac080147fa6c8000a08007cd078ffc801e08001fd02d9188014080007109f46080c014cce00078bdc610006a080009708000fb4e044503f6080006b076fb081620800abd00381c821202bbf80040080b7cb0031c8815c081313b000ff0800208b227700002c804c0800115080016700d8850038080204703652c804c,
  0x16c5b0001e08000c103e40480280807bf10004ec803e08012710b3c7884900804969001e78819801c2d8000c08034f1007440800c0801a2d06cac880500474e800660800de7051b2c801e08038cf002c0080280807a7d0017d08008b50460000a08001bb019dc4800c18ae2400e604a0480024100001d6a7f20804e02a784005a080107b14f63083060800397005cec801e047f08000a080035b061f74801e08764410000d8800c080179f2165a080180af0b0002c082b28900041880f610ef7405ec07caf4002659b2c8004c080011b576a50800e173a740012080092336fb5080480808d91004b2080105556c000320801bd7000b448022067698001a0800ad9001c7c80540857397000194803a08003fb0107e8803c0802a5500fc308072080a86d00c4748078073fec00f811087c00a628bfc0000e0a37ec00120819f85000280806cc3cad8001808001850db928804e,
  0x8021e9007b3c80740b6dc4002809585c0042ddac18000603dcd400120817a8b0029888074027b3000766d5e64001202f3a001400823a4700032080721351f4003c1dfaac010070119c00a4088f43d0000ec804c0891fa900003c80a214832000260801f4b003fd4803c4ab76c00f01820cc022e5a03e0000654f32c003a0802e7f096de0802401a32801a60d8874003402ea94012008002930800a39005ab5029c1f8bec00040cdfec00080800f59206c148058085e3cd0000cc800e087173b0000688034a243e0005a1c47b40044129554002808004810062c481920800b231933b0812c48ba1801b602e674006208014b1092068801c08013f335a6f08014080241700e55880360801945002ad4800608087dd0030d0803608207a90005cc802a08019ed001ab080420810ab7000ba480220800b11150fd880aac07e8c0042,
  0x800d4f0040a4802a10c0980054151ce0009ca76a4800d231a4840224081692b0004848108080170f001dd480e8080014b8b56e480e609b710001c0808bd900fa98804822f3680038081e835000a28810c267a800014024cb800105c5ab80006080085301002c805c08019811c525c8030074eb400460c361800cc46c1d0004a073bbc023e083c96700006080c6080227f000c6c800c0803dc901068c827c060ffc000e5591f8010c080159b020850800e84235400d208194bd000130801e080085f00bce482021255b0014a080016702b95c800e081237f000160801c08006413770588044b6ace0000c0806f8300d0e88064083b7a70003c0800e2978fc002e0803085006d38805c02f1d0029208007ed06c62481700801a050056748006080013d08001a308de81005408088510002788034070e90006e082a2d7000064801e08003b300f02880121033b400b8,
  0x801a21000fa081628ec5f400220e89f8005a0bb53c005a0383d0000c3d696800085ed15802080aa9b8005c080063d181280802a7fdfa4004202dd580034080c2050003c08032081387f0001cc801c6389ac0036080b22d0002888032085b9810000ec801c0801b2f001c5c803c041334005c3d5f3400dc0809f53000534860008189d70018b4807e080017b6fa098809617c87400140bbba40024080029304b794805a082b9d30000c88028080002525c6c88008035df8003c080227305779080365f1334003c080103d0069048012a935580004080275f001080801e09a2240054027cfc0108d4997c00b60807c1b0016a08042afa65400b47ac2f401021ab250012c3cc1a8002a080018d080037701048d009a08000d3038a308018080413305556080020841a1700008c80224bbbc801580708f8002a02a364001c,
  0x4948800180590e8000c080004fd8ee8080748b68980270080065b2e476880b408008a501f550805e14a98400240804d2700044480180801f67002c1c80a4080157d046114802e080046900e3e8805a0801c9901d214800c0800c0700fb04800c0675cc0066053ce8000e080467b00e48c80340501cc000c080a69900066c802a0804453004c3880261a2bdc002e0800e7d00543080f0061d7000b4080260502fcb881a008016af000bf881081a76b8005e08003472ec10480e6028510001c081a2eb001e78802aca131c006c08004e101c0d4801802f46c001a080102103e5a8803c4f33f00096060464003408006cd22cfd480502fdfac001608e11b7000030801808006bb062940805a0c348c003c0800b7b029f1c814627c3e8001c09aef000240801c8b0e10d880608ea478018e0801aff163a548006080894d0005e0806409b824500001880b60c4acc0186,
  0xd7065800600800a7f04f9c88090a37808000609495c0038038dc4000a2cedb80012128ebc0072080046303ab00809e068204001e08030cb002be88016080044300b0c4801a08080d7000368809c21277000100800035099cf0845608d15df00003c8156028f68010e1d0d9c00aa0884a801f63052a4003808003a903a46c801c39723c001e08007790bf6e8801a08065b90004b4806c084ae0f00003480060800043039aa08024080b2f900212880040800bc3292f50801a08009a9814814805a03cc68005a11e634003a0800ab5058740806e1d16bc001208054190008c080ea0801505073d9c800a08d67e700001880d2703a0401341fe11c01f2080032b2ace4880120f5aac0016080a49b0007f8809001bdf8005008185b10004a8804e0809221000b24808244f8c80038033a5800a208008230021ac818008034f100307c804008016152fd684801e,
  0x31ff9800c80800a3d0b9fd8801c01bbd000020800d551edae480101712f4003202f198003a08394c003611c1d80012082b23b00092482ee08118a3000e888224080550d0010a080883cbbb002880800089080025710098100c838ea300030797890001c0804eb303c3d880567a0d4c002e080033b16b930806c080913300e0e88002085bec00ac080090704e3b48026080bd590018108018080161b0219e0801c08006df1741388042083337d00036c802a0dfc50004a021d0c00060688d0000c080566b025a38803c081a7f5000260800a0800665006564801a080013308002d701256900285dfb580182672ff400301b61ac000a0b3a30007a0ba58c00d23051f801a20800821004fbc808a080074f001fe085f00cf580003c080010d03941880400808bbb00028880261802fc001e08002ab632c00801c080143b0062e880183d6578008008018d70013e88010,
  0x80fd0d00025c804e080a29b0001f080420c401a30000048052080029500d548800c08063050006308062094d299000014806613a500002852fd70006008062a5006e70805c7544c801c60800277030c0c80d21e33780320080077900711882080800d3f5ea83881f4080597502c23080060818b35000154800a47cd90000eac433c001008006cd01719c801e0800fd9030c78800806a058000c1b64d0002a080064701fcdc800608018d91beed080fa080933d001404801a31ef680028095e2310000188012083787d000054803c1a0a3c004228daa800480817d11000258800cd89bd0009c0800a49251448804808006fb050e388192608ab4009e08000f1080017f2ad7f90216056384003004069401f6080163d026eb0810a085eeb5000064832402374c003609cfe80036043e940076080157f1ef2d0803608015650c6414804e092d453000018802406eca0000e08091db00130c8016,
  0xe8a6c001c288294006e030b800064080068304d388801e08003fd095f94803c0800cbb43b2c4801e0648d80018088d6b30000488080d2ac580052080134f009ffc809608017bf002cb88030080838f008c28802c2b4b9000880802be7014a0087dc081d539000bd88024081badb00020080420807087000c2c801235d2080006080a5cb002fb4800c0836fd900049c80040800a93092484806c09909df00000c807a08080bd008c60804e082d27d0001dc802805f73c00a8154e240002080ffd900142080480810e770007f080100800a3d0537f08072dd6a0c0032080244306fa88800620b2dc000408256c70001ec804e081328f0000d880780800233009918806608451d50000848116046bd0055c1053a801b60a050c001e42141000080800989032960803c080031d118bb88040080319f004758803c080667d00ab30804208095e300f4ec8032029d8800900806751002f6880060840c2d0000648018,
  0x743ab40042067170005408007eb592548802608001b728d9bc80460800c5f001590800e080cdfd0018ac82ee122f3800dc059ca0008014bd200070080079f00edc08054089c5dd0000488006021b7c000821d0c4003a08000df595308801e5f42f4009603e3a0015208002d702d11c80b803fd1400d4034d84000a08006df075390801a080023329c32c80a803471400100800acf0374f48014080c0130020a4810034d244003ed7b4d8001c0800a9f002670804e2f9c04002008012cd003ee480280800e8f002ea480a2080033b01032084e808000b50800185019df1022202b904015c01b98c001c080562f00e0c4801e080f42b0001e0801e0800151020634801821f45c006808018c1003374803408077ef00021c8078080f0e900279c8012050ec8000e08066b900032c801208095b10005c88076420f240024080115f03ad3480560801147108d5880360806ca901ae0c8024,
  0x52f130005e080700f0002048074080100f008e84803a0807163003af88062a34e5400340803d970665f480740801a35005c9c80400802383003c24805608009eb04d4f88022044f1c0060080152504c56c802a100001d0b6d00802c22b21801b4b6b5c001940329a8003a0800841049c2c805c061bf4021615e24000d20cee1c00785547ac001075d32c00240800059080006b497e7500260828380040081417d001758803c07ea8000d20b0634007e049560000e0802f5100086c80f00cb245300000480dc0801835202dc48102a6cdb8003289dc1c00040c0294002408006b9d819a4803c3c9eac021e08019a90025c081d20833c3d0000fc800e08001fd02290083540807d3f008ac8804608018c7003aa4801a08009f702a6e8801c08005db2f4a20801e6c8f64003e061148004608069c500021c80960807ba9000690800e94651c007213db10014e,
  0x80d94500089c80120801145416f90803408002570f9f18801e118d04005078b1f4004e1c33100072a8e03c003619d180000608445090000a480183b5dec00360291e800340f77d0001820a84000020330f40036081618f000b3080460802fc3009b048030080062b002484801e08002690066188026094ebc0034080033500f48c809e67eb48003a08001195aba0c82ea08054f7016b1082d6080058f06c5fc80fa0832d7d0004b0800c0855cf70000a8802003d1c80022080079f6e1c6c808c832e8c00400c720c00c00a4b2c001a08139870000c880040800233020160803c0802ec3013098803211059c00580801dd70011c48092ba32500018082b189000d00804c11a7c80024080d235000ba0804411ca58019c1994a000ba08001191fe21c83c20ec8a800e808008dd2aec8880ec080021d00adc0801208003e5019db4802430f2fc00d2,
  0x61e10000408064c701e228802a176964000650a7f8000206e3bc000c083715d0000bc800a081c3030009a8809c0800277080033d0076210030080026923c88081b20569cc01f60436b00026082cd8b0001dc804c0aa57402ea01b63803c6d0c3ac001e01e2300066080035f336ab4803a0836d0000e0a112c0010080028d025ddc80140800683007a6c803008bb8a1000034801608002ab0caf8080020810f0d001d6c802830291c00080567ac001c02d2c4000c175b9c00505121c4005e080033b1156b080320a3954001c773afc002608001df08005d50167d9004808001073a2ea8801e02c9cc00c40721bc011a0809ff5009600805a08002f5022b3c863e08035a1006970803c0800f590176f8802408151270030b0803008019b50454f0800602b25c000a28c5900038289b2000d639e28c016e0805189001b18802c7cae400036,
  0x8034810037b4804e08012790052e880060800a6700478c805a0800305471d588004043d4000186e4630003e768cbc006c09c2e400c026fe9c00240800425012584800a0f1fe0009e080010d080037107075d001610a838006203b5cc038e393a6802121bd19c0130024e34002a0803a4b000cc08024080013708003cb019a29002c080481d0021e0802ed7b7ac01e208c1e6d00008080601740400010051060008c08014b708b138808202463c006ed96b68004c1c3b3000c808011fb0ae88080580800593006cf08056088a9110000d480f60804e35000cf8801e80e6ac00040801da500084c801237275000e408229c7000528821ecc0ae400760800a67053ca0823c082e49f0004788286080076148a14c801e08000ef08001015db5e1002c0801387005ae880420800d55003acc80de0765980018360a78003608002b308bd54800c080051b002fe480040800607061c5c800e,
  0x8036230009dc802e081352f000198803c0800b3f06ee80809c0800683009858808603002c0114080491900049c805a1b67a00028301830001e0830ef50000b48090082c0a700006c800e080107900bdb88052080a24300120c801208020b100189080560524e4005e9c34c8003c088cc27000030806036e850004e23c52c0006082271100013881ce0801cf90017ac808008002510a8dfc802e08016f9021ff083ec08003d1004f488066080492b010b1c801208010c900ffb8802e0800fd3007a348014080b1f500479c800a02ac300026080031dbd148480661c53280022080150b00b13c803e080d4f50002a880462c5b3c002a16cf08000608016550300b4803e0800139080050b00f23100160835f0b000144801e33a128087c08002cf09f6308050080135d07b470807208005ad01548480220806f9b00ffa88006080065baa9afc80540397d400920801a03001790802443071800100805117001248802a59daec0008,
  0x800313017e2480dc0dcbfc002409a2c8d00000c804248622800440824839000a70802a0278440022072a08007e076b2400786520d4008a0ee308002c080014b08003b901372100480683b0009a31dde400600246240042ac6ea8006e0800b23008f84801e08026f501c70080222bc0a400e4113b5c007a0800bdd04c0008298080040f28b5d083547dabb8000e06ca540024020d1400960f002800a00800425284bc8821007969800604c2dc8000e09099ed00001c80041567d4006e08092a10002c8802a0c3785b00000480121a9900000608004a301ffdc8016080051161c12880a208052970015fc803840686400880805e310013d4806c08038210122ac80080800dc73476b480640800e950265d4800c47af0c00ec08b932100004c834208011810098e080a20800fb317b324824c8419fc00306babfc009408002dd0440648014,
  0x7986900078080005308000b503bd6100960809c4900024c802a0e04600080080a3e100322082b00800b510b784080c27ad00403ac1258bc004eabda28002a2d36cc002c053e2400900804ccd00731c801633ec10007e375b0400480800337009744807e080035b06b178805a029154001a080139d01bce0804c080006b05ed588062086f4a90000d4801808561c000c0802467000a7c808810000b50af08c809803724c000c11b40c01360ae10800da08005ad008c5c820a0801bef01ad50808208030550a06ec81f808016bd01173c802a08003b90044e8800204ec44002e080059f06fdf88014042260003637e7ac00be29350800380443480124048e4001040801e710b678880ca08002ef01a55c801a0893bef0000708004d6fb48002a08002bd0054b4802447bbfc00141ab79c002a087a4b900017083cc08003fb0800685005a69027c0800d55100cc08012,
  0x503a0c005a08034bb0009608086da6aac061204705000d873b980002e0800dbd53352c801e08059f50261d8800c93efd00008082e09300064080640800eb10027d880c608000a30618e480d8204e1c000810252c00341106c40006080303b008b3880020824acd000e6c80300a3e1c003a08252cb00036080140263480034080010f03c4b080140ea3f80022080014b31db8c801a080241703d1308058b59380001e3a6f44009011b3ec00620806997000320801c0800ed1092a7880b4c11ac000c04743c0033c0800427aec0a8812e080004f0aa5dc817e0267900110080c81d000350803004a2d0005a0808f7100e62c802408007db003a94801001a3ac0038081d75500008c800a0f5eb000fe02f7a4001c096ccc000605d8d000d8080003b32e6e0800878cb9000520812db50002ac80380801db300242c80040800a13c647348012,
  0x802197012fac83dc08002ef68d6b4804a1e7fa0005208002330166ec80060be050004e08089f500405c80f6081c60f0004c8807425d3c000224107cc000801cb2c001208001b11d6ca880821ce6fc00d40bff52100000480248098ac00644b7b5400aa080f2bd00167881aa0803a2700097c8030a933fc005816ac4c001411c6b4000c0800ac1013d5c8094080018d009ccc80689da2f4001e0803a130030e0844a08017f3004d74802802fe14002a37576800241f5ae0006c026298015801da0800300800f290cbcc880280802969000f7880360800fd900b7cc803c08000e99c28d480c80800c0b00267480ea08168c5000ca080280808f15009b10800c080092b002d78805408013d90846f080240804b0b0025f88032080215901d0ec805e08005990ff91880c20ac9c40016080696500070880545682f0000808006f1024500804c02cc28001a080127922b2d48010,
  0x1c9544037e080995300c970804008003050f88b0801e0800647002f648036a6d2f800620385f40070322c5c00a20801567022a4080303eb560004851c5d000060e577c00626872800022251b1400080376cc005ac38b88005a049f84009020659c021c5889ac01d45ce114002802616c002a5473200026080115f004cac80100951c5500002480660857755000078800c7f49d001822d8464009084ddcc001616ba8000621a2ba4003a08025f90018d8816a12d864004e0800125a38ec880aeb08bf400c67c919000a8020120008e0800b57053db4800c026b5c003c0800be1015474807208235bd000f9080180725a00050080033b05eb4080e208028ed004d4c816408021f100248c803a0837a1d0000c080961b837c007e080380b0062b880020800445b62ccc806408002c588ec6c8050,
  0x8054b300690c80420800c255310d8801e80837400660801e3d127e008080080008b08002b30d9d01400c080094907f1f8801008f0b41000018803c080115f0173d0822a080555b0003c48394082cd230001ec80782f8ecc001a08011ef00ea5080c4085ffc50000788008034258004008002bd008dd8803813d9d800101ff8780060080b2a90007088032080025757ef548030033aac0016084bf47000078802a20e314008407aff4005adac718020608075fb0059d480ba080015b0742b8807c08000b50800133038f11007408001513e08a880280804c1501af28807a08013bb21cdac81f80801a7b011eb4805408096350002a4806a08047a5004938800e057a6400107ebc9400120803ed7020bf880300801ee319ce18811603de2c009a08002d7080055100d1590218060c38000a083724f0002f4800c02664c003c02c574001201a3a00018080425500e0d080c80e4920002ea810a4005a23e5900002,
  0x803ba5004e50803408000a7151968803c080032b1ac9d080a4080c9790009e8806c08422710002908028082b44700018080980800c5b1c49b08018080658d001160807008000670300c080f00427200020030e20004808035770005908012080a2c50002cc83b40805c4700026c823a0834de700005080b2080041b0c078c800e082f6d700011080160849d5d0001d480260800ae500252880c00800a7b003518801001add80090ace7c800b00291f800162ddf14001208001c10cca388012080289700488480200802c770066bc807c08005fb00f1ec802c0812e470000d4801e1561b8004c08001394ddea0803008467270000c082e2096a1401ca8eb51800960535b4011e080ac93000480800857bb90024c0800265006b08802a08036af005a5c801c08002cf17ac3c8032a17818000c090404d000010825e065924000c080018d0373348046427890002a08505430000fc80060800925003e10800c08000c7080048101b2890036,
  0x854f2f000054801a0800ed55260b88010080083f5b5ac880440801dd70057a0802a080004716a974c02e0800b7b0da43080185c424000741408480040023d7800261c8e9c000a0910c5f0000188042084f0af00009c8014081e97700110c808403b36c000402a63c004a0e2468002208043af00edcc808447fc4c001e08441170001208060080010f0b32e080320803c850029a4803a48b988001e08001cd01e54c80200802e5700067c805e08002590185d08006080062f06a5cc80660a9db8000208091d90001e4800408136f90001ec805c0806f9b00305c80760c0d9800b00a7fbb30000088316082d9f500011481bc08012fd1d66c483420800115080022d0f5941003c08011c300b0e8803238bf9c0006080004904197880420801f0f00ef14804cca9cd4001e3dba80004a041614003645bf80000c14a84800463d38e400bc0802333000b14805e080112707c15880620dbb3c008a,
  0x80095503dfb080780678c0005c0bb238004608012cd00201c800805492c001608001252e9140802608056ad009c648004068dfc00320809da90002d88058080116319264885400800bb90014888008082973d00072882bc08db199000030800808011a10431c0808a08024df004f0c800c407be4000c1ef95c006609a0d0001c1a1258005008003fb15590880b2080390100fec4801208018a70009308006080774b0007a480080807b9b00182c805208364ab000210801a08002c500727480be37faa000080800043052cf0800c080035901e3e88046a9d54400b60944c000306b18e000344a95680044080078d0166708072080156501d354801e080d2830019d0806c080559700ada88058080015d00bb088012181b9c00d4083ffb5000064800aa7e9c8009edc507c029a080043f98a0e8813e19c4ec057003d3fc002e02ea400036080021d81183c8018100007f04c7948054,
  0x29afec0172084782d0003d881ca13d15c01bc06c62c01a808004fd12399c806601ef0000323ee9b4002a080f4c30016b88016080074f7b8c94800608030d7000c308008054200001805adf00046080254b01041c8002080807700034080be28e44400800800c9d2dca7c80600806661008d1c800409bd99f00000c803237dc6800340800fd1002e50806c09824d9000018808a0800377bc6f4c80123d2420024008015170c0960834e0842ba10000b4800e0e7c2804680802f8300c68880069118dc005a080a0e5008d98800a08001071221fc800608a100b000018801a30ceec0052163620001e039d5c00060821d49000108809604764c00180800851005f1c801a4e17c8007e080159b18a46c80300800623838154801258b4e800ac07e3f0002604a20400f43b8f740012023958005a0805d170004d48008daf6ec001608001990488e8809c,
  0x1b4d00018080078b052960804c04f0f8002c0dcdb0004206f224000a0801b8300ce88848e080286700224c80300c3b85f000004800c1832740084123d3c00060b2af00010080668b0003f0807408030c7001bf8801808019330bb898801c0816735002a00806c11a1980068604808008222e6b400060224e8002c0802a83002d1080282f90a0003c08b908001a0e5a740066a8b2a800465f030401520800f4d0220d8834606b96400a204e7c8013a026be401de08025f700b8c880200803bc306e1e8806a0855f0700003c81680a9e84000c08047bf016a04803c09678c00240801bc50ca17c802c080097700b134802408004c108005ab006b9d000c0d1a74003a0800af30f3bd0800c0800eb72f659880ae0d3df4001402357c00240801337085e44801e0642d00072080a2d7000914804c080202703c92481ac0802947002a8c8108,
  0x288d2000183d80f000320800cc701f51c8034a541dc00da08050e30004d080960800e8704e9dc80ba060d300288080378d043880803408005cf1db698805a081d03b0005048024080247d0ad994801e05c76001620805215000fcc809e0800241077da0801208cc55700008c8310080019908003d1013df50018086df07000084807433e29c000408130690026f4801e0805ed9003b408018083851b00009080600ab3300014a5bde80022084d407000114816a760130002211cfdc000e09a64ad0000108012238174016250798803f0084721f000068803c03e510000a0812b3f00419480843e0f640054168c9c00740240dc00a6080035b03ff48806c0805f3500eee0805a73479c00140ae7fc004042a0d4000c420da4001e093796f0000308018b481c0001e01ca1c00483b4f8400140d23ac00160804339007320835a156594000e,
  0x80815300af44809824e5dc011888da240336080048b003e28801e02688c00202853140054080069d017f748052488fa0002c0805e210257c8807c08004933379b08356084839d00005c8012db16400012080cf7d000cf4800a080009708001250218e9001a1934fc006a08000831ce30080081a0290006a080232704055480e00801d870068e4800c0976c5d0000148022b89e00001a0806f4d004cf48018080549d00eaf480463a43700086080135d005f9c82aa11a5d0015e080267b00139c80b2081209b0007508002048274003437c1940084914dcc00a80420fc000808000bf080029302842501ce08041b702c4e0816e33d5dc0160080e98f0001a4802a08002bd02c8b08038080008b08002e30e32c1000614321c00300c6784f0000048016ce33b800540806efb0004808006080046301788c800e08001f75dc1a8807e08000b512094c8022080100f00496880780800425bb1dd8800c0805bfd01d9708018,
  0x374cd8001008006fd108b58804808739af000168801808401770000a88006030f8400680ae7e4001008000470b9e74802a0805c4d00073880120814473000a14803008002590134dc801408006f713605480b8080292306d8b4801e08bede7000060805c080410b0032f8813e0e9ccc01e008067910006ac805808514c00442f9074005222fdd0002ada74a400601ff974002a01c368000c2bc290004808019db004500807e18a6140078080008b02ddd4802615c5a8006a4c89e4000e24a9a800d6080002f529b548014a2b1640034080013d08006fb00d8b5003c08394850006b480a4082356f0004e4833a08008db005bc8815c03e970001e08045f5001aac8002094d0eb000010801808005db05dbc0800c0801ead08aef88016d1193c00b608004eb8c3c308022caba44000eabbe1000060801b830525ac804c0800ed1013734805606cb60000408025e1029ad88072,
  0x80002943ec00800c080013d080016f012e29000608002572525c4800248a988000a08021f1002f04800801fd74005a0804b0d000500800a0802479007bfc808c080472f00ccec80848cab7400162897a00024080391d000708812208017f3000c4482b0ab540c04a0080284904a42c806a20e6e00090080023b00a68080020e623c00640800b6f326ebc80500bd6123000004800a942c00001402076800240802659020cb0801c206d48003808b519b000068801281a33c004c03f36c000e60f9b000420800c31001ab480240800107b3c3b4800a36e1f0000803fc2000700b124000380806c2b000cd0809008055a9005b708010080096b623c708066081f09d00045c823c0861b7700012484b61a9e60031e0d9c840036080420702049880100800cf7011ce8801808cb08005602259400280a5502900000c800e083923b0004f0802e0275640042125af00044,
  0x446e80032abc53c00060896f110000688024059a20000a0800b6501f6d48024138c9c005001c0fc001c1fd25c00140269240016069348006208046f90007fc807c0386dc0300504d4400f2759208002e090ec40168146a0c0002080329f01d94880400801147009d68800e74c5b4001ecf13300010102a50001e080258d00132c80080832387000164803404c0d4000e98bb4000b408006bb1846a8804c08002dd01f5c0800808039cd000a30802408075a7007178801602a6fc00500800a6f02b5d480480801aa70051dc8148080028d005ba48152021b78050a030094009c08148d5001c7c80180809bcf00211480461df310000604080c007e08025ab08b218800808a494b00005880ae0800277080028302be5d004e3d52c0001c080092f6cb3b8c0ae147ec40044080356f00100480041a13240012080016102fbf8803c,
  0x8c134001c0802275077a9c8014b4d444000c01ba64001e0818e450001008016264cb400429606900014b586c8001201b8d400461534c8002408008dd0163b08068080448f000f20802e09a937d00000c80fe1e806804a808000a307e1f880303edeb800f20800199b7c154801808052c3036d348040080a6ab004bcc803e02f5a8002a01bba401a4080042528ceac8154080024b080046302112d000208186b3001f00802e11dbf400361079b80060081baaf000168802a0807a2300eacc803208000ad015bc0803008199d5001ae0801e0800841004e34800a0800607003570800e0803923007334802e08006cd012408801808000f10466988012080024108c6ac808c1cdb4c0076242ac0006ccf39a800b608000b5080016f0779d502ca11b858008816a148019a938cbc035e08029ed0062b8803224f9bc00240e17ac0010080c07d00024c80d21c06c80030,
  0x68a74000e808000e5045cf081c20805cdd00150c8044080a59d00143c8004121af401aa2ffd7801f808064f9000408803047a9a8006e0378040012080064d0883888030190c28008433577000900857b9f0000b0808817fca0006660feac0042086012d0001b080380802f2900056080cc080098500f3f88042080edf7002624829a080004f17791080300806c310002f0805a0802d71000cac802e08003c70074a0801a92f98c000c0e7344001604861800b0b51468000408008330ebbc080242240e8007804cc98003656e6ec00a404ed340010cb2164002608004fd01a8a8803c08e7623000010803a08002c522a754820008024f500e8f4812a08001510117d88104d77760008e0800d6900149480980801d7b189484838e104cb80042082277d0014648078080094d06a89c8050469b8c00a81ab964002a08081a7001b80804008000a302dc008026,
  0x1ba9000340800fa7002148808c080120d007df08036085bd400420802f7d0236e0802808005c9002fd0804808001df024240800c59ff58001a1cb394003c94f91c000a082e4d5000168804a08e2b7d00002c829808005570091d4807433229c00360df970000a25bccc007808004a308493c8084080543700146480140800a67001edc801e2c056000340803437010878801a994f34000c0817f9f0020e4802a0832e0700012881b6023b7c001201b218044e026a84004a08016e52acab880a6080009d23c9048032081027900048880129b0f24002a0800eed00c2b0800408059ed004b488030081affb0000d8800608031c302a0cc802a0800757012228802a2c4eac008c0379ac01a20800aed001d8880ea098926b00002480da02a61000280808e25000420806644cc04000ed3f648000c08000950545608018080064900c47080880800ceb061da0803202899c001e,
  0x169858006a0800b1105517c802c0800a8100c554800608006d90d390080640fba180026055cf4003c082107100032c805208000e53426f0805408008f5002ce880060800095080024b03da7d000859113c002ec13e30000e0819775000d7c800c0800709612efc8036080568900e090848411adc800200806ca900a718809c0801f99017770804808003cb03d4008142080033502b014806c0801669114b94800e080178d00120880a003a3f8000e678524001608022ed004b0080020813481001304800c121b2c0064080b39b00072c803231c858000608515d70000dc803a08589d90000a8807a080891b000e74804055cc2c014408009f735445c809007ddcc0012051018008008004a91baf1880180804505000538805207181400722850c0002ca68c580066043784007608068630079b084d40e6e08005608007790093f48060080536300071c80640ec61c005c1e5c9c0006,
  0x80c101005d48806656c6ac009e0800ce300ee70801208005090052ac815a01da78003608009770c16bc83660b93a00296080188f00dbc4800a08001390268e0802c0801271001c288028080166f01963880141882d000060800b1500c6348016088fc8009861f298006c11ad10000c043b88002414bf900016568e9c00125b0fe000020802069002474806c08030670007e4809a0805a9d0030f080080803ea1002f0082aac55ee400300803a5b0082a4803e0800305014ef080780805bd501a9e080d0083e4910000c08042080763300534c801408005db030c3480ac046e2400480800373056d3c805608001f3080023b04d901002a1d351c005e0801cf90075f0803202ad1c00ea01d318003636dce4046608098f500108080140830b870007b88088094488004e03d0440104057b9c015408025d90019748098080095901d96c80f6080003d05816080400800107080022d03b7610014,
  0x56f494000a0802ecd007d8880d40b6620006401f9c8000c25ac4000120a869c000c0801f7b004f2c80b6082f95300035880041fdd90002008003fd0a64f0816c074028010e080017f014a6c808c080079d00a8c480541949cc00040808ed300c30c800c581d0c006c03bfac000c10ca4c001e030210010a03979c00642aacec01b2080044505f21083c4080cbc3000318806e08010af00c104805a080035902dbf880a67b1d64001a94b4480016080013308001851ed9ed00440803d37000f8c802a080b5870025f0800a08032b701230c8042246708005a652cd4001e080652f0012d8800e2c047c004208000fb080020b0f01e901a4081481300380081080800a670026508076080186708370c8080081af0300140c800a03ab30002c0aa3b83000008804e73e84400040800a7500b63480080800f0d000fbc80240aec8c005e0e62e000aa06a3b4012a,
  0x80b213005080801208083b1000e24807c0800e5d017424819808008537ec65480e67a5688001c0827ded000c30808c0430580078084917d000208803008854230000e880220812eed000114804e0800b23040f388032080173327e444805e79bb5800800857dab00014880480806e2901a3f880c4024bd0000e063a1c005a122da0004203cd0c011808003d12136e4803608001fd02dfc0806c080035f3435d88042082226b00009c826c08000d303c14c82a45ae814023a080356500c3908026080044900964480100809b6f009954802a080975b000a50806208075d100bd34800c08013df00cd64805850cd540002b7f98000540b5e38001c8be1e001141464a8007208123eb00101480060806317000a6880140551600006080664101744c806a94db80003e080033708004e101040d00dc080003b228e948020081400b0013fc804e08079070013f08070083ed79000330813a5b87c402e8080addb00191c82b8,
  0x24124012008050ef000e3c80c008001cd00f0bc801002a7ec0012080032b043de8802a08000c10800557024b950008022bbc002808033fd00a14c801e050448000e08080bd00763c802801d5a4004408001cf00bfa4805e03fbb8002608091130001e4801c08074e100e934803c08026cb05ee8481ca084b043000248800c08001c928be00820a080247d02990c801c08006079373bc801e08045af0004388036574bfc00b402fbbc001208006ad008b8080060808963012abc801e0820a550001f8802a0556a40066563b08003e0802d4306c16c815a080122b092ec880184db1b80258080062308710881e00806fa3013fc8803008086a5004cf88024cbc22000020807d03000e9c803008009fd5d485c800628ae90001e8a20fc00120bacd0011408017270448a8802a080154100224c804e12f9c8009a080047f04d16c801202922000780800773002670822808003fd01b960803e08005950095548012,
  0x801f1b004980800608000671141bc805402976c00185023ec007e09cde00012329a8400ce04dfe000281d69d0000e06493c000c08100b1000fec809008044ad001064802808007cd00c924803e0800e75691450805802d540005453152800248da41000c2080358f07703c801e08012c10022d08028080024b0084c0800208003f101a1d48036081486300071080460800971003b34804a54eb70028008002f500705083c0222b700008d4d0a00054080405d003a78801e08006851924b4806a08017cb004b788068296978000408001d30ade50802402f598000608002b329f9dc8002049f880006080116f064d6c80100800943010dac8026080018502644080160a3cd4900000c811c01be24003603a9f0010c08168ad0016f881ce7c9e9c001412d96c00420496d0000c073988006408023bf00681081ca080cb9f000be483660801b23013a908042,
  0x48424006a080fb93002a0080383588b000f00800a31009bf083dc3217f80014080026598551080600f745000b201eedc001e08002d70056d08014048c980084080038b0056c080780a9e1000282ecb00008a04e9b400a80800043c8e4ac80121658e8000c35dea000a8bf70f00096caaa8401ee0669f8000c2ee9d0005808023d502994080080acfd0001608001a3080041900b275005a08000d308000ef0cf2d1005c0804681000908804c08087b3004b00802a0800b8d040a1c800608008ddca1be080149df0d800160871a3700003c800288d9f800a208036e900171480180801e25000d6480e80801d71002184805408322d900048c801e7f01a0001a08afd4000c0800eb90037c4800c080010d1094bc801e08524e1000080803a0804f2d00186c80a2082f5010002e88164080def500370081d40800d2d3c7e0884fc2710e0004e16e98400320800b5d9c50608070,
  0x30bac00140461fc002436dc6c006668148800660812e23000b9c864047445c012e080073737fb10801c0841f950003188008080238300e218802226d11400265239a8000c0803d8505e82080581121d0001a05a83c00dec1fac0004e0818049001dbc80340806989018204801e080025f20c100803208003fd0332fc801c08004cd006834800c0c6f84001803432c00b00800905007d3c80480819a3b000e14806407cc5c0494200000778e08cc0a801adf4007003147c006005c72401080801b25003dbc801808411bf0004d4809208000c5017f1881e003d0e8004e080077900577480c6080a379000a0080166a0344000608045bb03e8f880368d2064007e0807a270020a080021b0094007608016c3000f908002080364d001edc800a08001bb00b658812208001e700cddc80040892b7300008480180861249000144806008000e508003a903fd8d0024056c340080,
  0x83c9230000f0809608480290000b480e40800a21646df4802a0800e4b14a34881340765e000880800eed0085b08008314a80007e080045513fc34800a12231000204fe610005a0800133130cf482260800373057030800e13273c02ec11c8d4003208001eb099d88800a03884400f2098ca1b00002082a60e084c002e080072711ecf8813208002590a9d34807214883000320ccdeb500000480a00804339016cd4803208002ab080055101292900180806fcb0088d8801203f494002a0828e2f0002c0800a08218ab00009c8024084fb8b00005480061118280024080006508000a303aa7100260829d1d0006648016080031d15d5d880c608001152dabfc80068ddc80006e45b90c003c05551c01020801543016e588012662efc0040080701f01b5f480da080195b00dff080be0af95c006c08b001100003c80960200d0004e3149dc00f60800295009648803c080010f080018d0858f1001408412e70001e8803a,
  0x9c894006005243400120800d4f12f2408066081abcd00009c8026084c9b70001e880340828ec7000cc0801a080385700044c80580800a6f0c6bdc80180800cb3511f14810215100800f8acd0d8000c080011501bda0801c0970707000018803c080026b048ed080662f0c4c00840831f2b00011481a403afbc00660801d3f03dcf8802c04b11000c00802011001f90803602b9dc0022086a000048080002f08000f12436f100260801ad704807c8066082809d00039881020807357000ff48034081c3930003fc8008080568d01015c80182fe8a4007008003d7006bc48272080293f007e688148081ecbf000d08827c08001a506336080260f49c4001e0800377011b2880240d4390002e0800a811c6e24802c0801e2f0049dc80c0080d18100017c82145bbb1c005a0800e3b04de80803019cda000028c5634003a25a50800020801c330027bc800c06a714005e08002bd02ba1080a4322f28001c,
  0x25930010808002a100c380807e0f6f3402d406672c038c1984940108a54bbc004206d010002a0c1586500000480280809d0100018c8024080055d003744801e9ac3980018080b8c10007988026c4c82c0004080068515069c801208010910013e0800608028f70011f4801a4710e001bc05e6d80054050300000a0804c21029fc4801e090a783000030804e1d6dfc00800800d81001b748046154f68004a080c2030001e4800608073bd000f58804c08008e90030308120a9e0f000240801f7b07a47880981264e800d205f4c400040ac5cc000808dde1500001c803a02abe8002c0803acd002b30817a08008292679f4856a08009a9c8af9880c008085b7000c0880b2483f54000608001991d70a880088c5a18002408007cf005e00802208003b901652480780628d4002404c47c00060ee66800440310300064130cf80042,
  0x1d9f8002e099708900000c800e0801a2d09fca08484140b3801ee121654000c08960c001608000673609a8804e080017b02e5cc800c081d6db000084801a156dd000040b76a800060804cf100087c8002021ef80040717fd80024080001d080047f15a9510098080619d013700801c1800d8000e080357d000e3c80c40800e352874548044061d24002201ed68000802c94800c00803c1100b1e880c40897e6d0000c0803803b690019649c0140122080302305abe08154019fc800e60e5f9c01660803ffd00252081940800b3f004118804c0807f4300066081c4c14eb8005e0845cfd00006c802422a484013e08000ad080046301bd99001404db300004218778001208003cb12ab2480300ae24c0032080b8cd0001c080040213a80008083029f0000c8800c08080cb0015108066080254f0029e480ee5f014800ba082b1050009fc8006062058002c,
  0x464630014e080280300149480380300dc0064026c4c000e08009d901b400802208006df00363c80380805b2b000a0c827c09fdb4013c080014b097f2c8002080550d002848801c082171b0001e08036203cc4008603c60800d608003050668c4814a08699ad000048803c0801db7000930800c080af13001c688044021790001e90109c00580800269017cdc812617f508003c0865b6d000120803c082324b0001c8805001f34800240806d3f0008c0802a080063d4d27448070080102b07de5c804a080802300cd58831805b5b8017ea3d13c009808082250006ac8060024d9c000c0805d79000814804608001fd06fbe880028dfb5c00228c9670007824b700001401d1e8005e080006708000ad02df5500bc08389c00a008041f301aa5481b20801c730b420081b4080067f019a2880020e5da4000a692e80000c08011f5001a28801e26751c0008cc94ac0042,
  0x80cabb004760803a080296906597c803c08002f9006b64805a0823e430000c080603e190000a4061a78008820902800e00808d8500998880300804b6d00098882a60804f6d01c324804c08005cf07fe6c8030080771b00072c80080808b93001874807208003b900c1f080220cb2a40056080399101732080c4028ed8000e080016f040b5c807608002b3022ad081205ac030008694c4b4006c080642b00066480340258e40062698380013c080094d3b15e8825a0ad41c000cab94840012030728001801adf80046080052700597c804a0841c15000098813c08008ef0c7ef0819a0437a4021a0800a39006eb88026021b24003a4bf0d8000e0800da339d964806c080565f00724c803602eac8004014d5b800680800871054aa8805a0706b400100800a1f010f8c803c080ab110002048006093ea0008a08035e700767480800824d630000dc81601bb784012e,
  0x80009503749c805e08011ab3a6c08805a08001a5009924800e080dff1001c2880d82e49a80040028d880056080045500dfe48036082100000c080035508003710066f9003037abe8003608060ad00055c802e08000a32bcbc080b405fad800380cf9e8001c080092b0794d080320801733000bfc820e08003050794708042080143b2620bc82240c9039300000480e842666c00cc021abc01a608020290016d08016080062300a7048038c4564c00ba5aca6000ee080558500050480080803e2303cc1c8012068f3000464bc35400200804a03016e04814a081b149000230800a0569640002067528003a08000ad080010d087dd5001e08369370000788020080455500da7882ec045e70017c23c3c80036081a6ef0002548204308054015408001990191f48018553734000602fd00001808025ab0043b0807208001b173752c8072080103d05d2e880980800e1700aa68801e434e34001e,
  0x80179b006d448018192984005a0811069002748804408000e908001f307738100b263e3ac021c080020b02a3fc8126d0eb880056c6cd940250084339d00038480da081411100140880e204bfe4003c0800b5d0b9f7c803c08007db00f66c800e08594df0002d880ac088d100120080d45900081080900800e4b023490808008005bf05bc708018083cf950000e08060086158b0000a08012087b42d00002c80521da5880026d6431400840373fc00660394280034a7d8d00054b59368005608196750000ec83283ec544017a52a8c800140804261002cb08256080359b0007ec8038266044001e0a4052100000880ea33b35c004808001fd104fb4804608005d50146b880180b3f58004e080014b039d2c809e879ec000041a8248001408066610095f08058040c20005c99d078000a85f35c0068063ecc00d808004ff359654801208003b30800665004ed1004e,
  0x801a17038db8807c08000c7071b2080baa3eb0401940800d2b00259c80244128c4000a080dfab0002e8803e01f07c00668645e001c8084a10b0001f08042567adc00a0542cdc01267860c000b615eadc022e032498003427e250005c080044505d338808e855d44006001a25c001e983640002cce98a80018534338000c0803607032e6080480800359018f70802e3f3fe40018080082904eb04800c786bdc00143f8adc004608004cf2239088018127308046455ed400084080260f081b3882762829d4012015d214004e0bb3f000040850eff00022880081b97d80042080e83d000d1c800a2793c000ba12d2e4006e08008bf009cd0807c0fc108000c0800cb506ebe08036938ff400245b5504001408088d3013aec80640800259037794806608457000140800185175fa8802e,
  0x80187720c918802402f08000580804efb011070803e4527ac012c238994001c080004908002d71caba501760807c9300033882ce08018c1072ccc82be01c2c00006080016708006f100caa500320801c19000bf080340804255025f0880900803d21065268800646b5f400120809a8b0001f88054080064d1b7ef0807e080006d1b4cbc805a08176a70000c0805ab9e38c001a07fbb8005ecfcd1400920cc0b800460801a2f0050ac8080081a2bd0000c4801eb83db00024080069d2c5168802404c52000f008023f90829408118060ed000380636a0005a0800cc70358cc8048084553500016c8030080026b07f9548090080021d064c0480b803be1400aa080011b01cf888034080010708002d70685b1003e0807195000b6c829404e84402080806f0d00bafc80060800ef90801f080023bdf4400520800337004b48801e226b240012080341b072df880500800e35002cd88064080016f0a4880809605a3fc009e,
  0x803fd3000a9480781ea6fc00c0080039706c65c8178084e25100003c80020800b1b0b2bb88006080145900102480280800713003e4c8014080352d039c44801e065b28007c378ab0003008000b5080063d029e51005008062d5001270800403b658004e3d44fc001208000a32dd908809608000e505df0c819e01aa00004e045294000246eb60007608078a1002cac800c368b2c0008056b24004e2305f0000c080560f00060880eecab78c0152c7b2d8047801bc780168d40cb8009808016b5002d388010cf5b980020080024b025318802a081c9d9000254803a080001f9bd90080020b86c400040b424c000e08148010000b880100811a79000798801a0800fb30056b480064c5248006408298490004b0808602980c000608057070303b88210663cc8005e4ec5040024026874001a1519c0001008002234db7a0800c7629780020,
  0x8004cd00424880720801951004c5c80ea080d21f000120823c08b307b000088803a0374ac004e59adf8001409cb30001608008f501aeec80300d3a040008111bbc000c0803a5b05e9ac804646875002581d4840037a6ddabc00700802e5b0569348024080011b08002e301f975002c0809271007aa480060808dcb0009408054bdb97800124e1d6c0072080043f05e67080600801c8b040970800a082998f000654804a5ec2580028080015100d15880124a81dc000608d528000e0863bf300007c8088080810500041480320802653002f7880041c0b3000c00f53100126080325d0006e480660802f75000ac880261141540036080003d080013d382cc1004e389d3400a808034130013dc828e090e7804481832b800e6080078b00e144800413c2540008088d6d10000dc800a080015b05bb30803008000ad08adb080660800061080006521da050036080018d0f208880183b0e68000e,
  0x87e665000084804808008dd03cb7c801e080102100d278803c080161b08c91080b6084139f000194817a080a37b00019080181de9a00006090c89d0000148012080136d00b8f080240a16239000008804e05e6fc007003c24c006008001c9051fcc8162292a2800920800c2500265c80781a3c54000a08004eb037140800c02c2c800561f51dc002a08040bd000cf8805808050a1006df8803801bab8002801b018044c08010394f6ee0816605c52c00a203f690001a31e30400780800fd300260c80b20800049080022d0db3d900540839ce3000360803c093f78005a063ffc001a08001330108808006080016101812480360fcc0800185a2de8003403f03000383fbb00001202a6c40048080309504081c810c8dbbbc01fa1072c0037008000e90157e08096081cc7b0008c4801411342c00900819e2f00037c803601c580001c08001cd0083b88018,
  0x800a7f6663a4801c6b157c00540ef07c00420801a7b0bbce0801a028f84048c08013f3002e6c8024c6dd5c0004080079da37544801e0800305b40dc880d83de0480006041d0c0014080247d0542a4807017bd4c010a4b6d9000cc0b1782700000883dc0810b950001e0801e086ec4d0001a4800c08026690249fc8002033418003c0802b6f0071b080247777e800160800edb00444c800cca314c0042080002908000970a7581000e01ad140036080062f1b056880d605c31c008a080059901b46882520d797c021c183f24001458efec00400803b9b031a64808c09af6c00460803ea100ce10800c02023800800d80080042080ec4d0005a4804c0800c73001644800e035e4000180803c6500ec50800c080065300b2e8803a08061cd0005ac83bc08109930026e48046151e000042080007104304480324f1938002808027e3024a6880087a52580082,
  0x80e0b9000264809e08009f7060dd8803a080287505748c805c7bd0f400300839c9b00034c802a050ed80016081cd83000204804e25968000180f657001dc0800779007b9882e20b80e0100000482ca02504000a808015c507dd70800a08010a328869c8030a73124000c08000655def1c802a0803145001e90809611208c001a0800ce5001b10800a42cb94005409f9cc00440800dd5029be4814208004c7080058f0032b9001209333c00120809b930004208014080d60f000238800408040eb000390800c02e398001e081ceb500018c800e087bfbf000100803c082e61f00029881f84d3108004627cc6c028a026b18003a08002f901433480260a5064b0000088022081b0401400801517003f1c80581dec8c006208000950afc00802a080010100f26c80b80800eb100ad1c80680d4aa4011a080050932048881d408005db017ef0802e080099b20ad5c800608000bf0fceb880180b41c8001a,
  0x1fd35000221c352400980804a0f002c8c800a703428000e070b8c000608000fb08001c11663c1002408004c10058e8805808032b300826881fa41f65c00c4062124003208834bb0000c8800c082513f0000b080960819d170007cc80ca080fbb1002730805a080a535000abc81b2081fb7d0001a8803408000e3030cf0805008035c300091080343fcd0801320d926c00860837c7500017880280805399001188802a18bc3400620800eb903cfd0802408003fb02d9c8802808afa800fe0252d4013601c5f0028a08f9e5900002c807008035dd006a8c806e08000f1080029301ace100180801f75018df081384d8b40008430ca18003a08001df0326f4805a05721000540ef8380042d53f54009e080254b00bd98821c09e8e63000010802204ae7400120800223033e2880960801ef700af14803008005c90594cc8048080007104dcc480260e0620002e022674001a08061b500a0f08016,
  0x1cf30400e8080569b00162c80020804bb301d5a0801c32c3e80084bf12a0000834a5f0004e08072f50055dc801e48cf8800a203b8b4000a0809ca3008be0803808515e70000b08016589cec013a080bc33006fb08004255858000e080817d0008bc8016080008313d1008026148fe400486c4d6c00280802141071c1c80e0080008b4f7fbc80d6080215f000a08815c080038f009330817c1a17d800a2080e35f000c7480a80807ba900141480b408003b32ff8dc81bc1957b40046048d98003608019c7055e3c80380804451006d34803a080004f080022d18d1b90038098ca8000c0461e0004608001f308005ab00e13d00146df5ec02080689ac0036080132d00a1d08086096e1400c408000a305307c810a08017f305e1c8837008001e71182a8800c0353d0001e0209dc00260801cb70097188016173ebc00500801b2300610c80a208241ed0000e8811e080224b0736a48026,
  0x2b64ac01f47339940012123e18004801e398002a08010af11374c801609617b5000018807208001b129baf4807e080039748eaa8801408131e7000110800a08008cb001ddc826602d310003c08016e10abcf880c00854c5b0000c8807009298800f603786c01f408008a54ef43480a608bce310000a8802c08015050567808028080124700e0708002081ff39000104801ccc4164001a08006a16ce3c0801c080015d080018500f3790002af1eac001c080585b009f6c802a080404300a458806c0803f7d00102080de0800827018054803c281ab4003c081752b000354809608006b914b1e8807206e48400320800e5d006500801802c6300084027cf800306b15d80010080adc30001c881e671529c02ac0800047080004f04020d0276035da800380801d89088988807c08006f700699081ce08006c508007c90025450020670b44002479d75c0048071584002207d838001414ddd0007e,
  0x8222a30003b482ee08007cf003ff0835c080417b00b918809608022bd0033c48022080e5370003d880d40804de1002bc0810c08e0d77000048802008000530cfc3880ca0803f8b010b0c802a0821a8b000180800e083145d0001ac80240bc9a40012abbd58001e0a180400248c8814003408004cf0a457480a20802e3309d9c880305f5c08014c080036d01ded0800608251ff0002b48022080004f080085903a381002408056750008b880182950c8003c034dd0004e080028d1bd08c80080836fc004032604c005a080094d041250810e02cd0c007408000fb08003a105df95054a2f8d88004208007eb09963c8054080040717fea4805008000e31d3efc800c088171b00001c8006087365d000028803c124c10006c080164f043df880181a17a8003a188c4c002c080387d031c0c80180805633002dbc80c409500401e008006d3084ec4803608008f50031f8801a055dbc006a080030502841080080744e00106,
  0x29bc48002411bc1000220818c2b0008c4806e0800083080023304a4b1005a054eec00600803853001bdc80483c36ec0022112ab8004453d340000604340c0004c53cf4009e3c1db00046080024b080045501460500120801fbb11d240800e20373400340405b40042080001708001b77092490200232d4805380654180050080b3e3000388804804c3d8000a0800cc7002f9480aa080179500127080945c257800ba080017f259f74801808567a100006c800e08001d3009d18801208303df0003d4801c6ba4ec002a080068500b47880681b2a2800820ea5dc002c0804faf00370c806a0816343001a288068080f373000da880060800b99001c2480100800805004704800c080840500066c800208008ef0166008030026960002a040304004c3cc77400180b5e2400aa0805a010011b08090090153d000010800a0800bcf012834802a0df4580044081ba250000e0815a,
  0x80f7870041a080180807e55000f90801405c708003c080adf5000bf0802208001d3095f348066080cd97008ac0802c024028001808001997dfa888126080058150282c839a0755e8001408058b50200908040080c691001c50826c096f88000408011a1001e908012080057700a794803208022b700b79880700b9f8801860800dcd54834c80de0bda80000e1a8a4400d23c6c40000c08008bf0a34a880303403580070080018508003350398290018080008381c55880140802065008170802e0804511001374800e238d380010905808000e260efc007e0801ad700596080f008000df080014b014c810076162e6400dec0b4a8001e8beffc000e080cb630006808018080153d0015b0807e03306402580861d4009a0801a6b008f1082dc1cd0b800f00801615008fe8819408ba7690000b080940bc4180020046f48003611acbc0046b3d150001805d1e00014,
  0x80118d007cbc802408017090017348026080003b080044f06d851001608182350001a4804a09c9d0001c039a3800321aee7c008e055ae800ea080b01b00c2f480b0082b4c30003dc80400800ed51c233c8392080a2d7000560801054810000188ea0700026bc29c40022080095f19d940817a080d2c70040d480625f1dd80138069008020e1a2e9c007ea79700001a16655c001e0803941035750800c080204d01d578801607596c00180800e9504584c8078080048b1cc4f4800e07c7b0007e29c68c0010080151f2fb77c81ac080531d000c0480160800f0703027080305519d001be0c8cfc04bc080167516860481c008071830007a4800e080e903000680804608cf94d00006c8012081d3b9000e10800c080166d004f6880660800a49ae2b148042080436900e268803c0801a4d003ed0800e037e44001043ea2c000808085090012448054081f2d7000524801e0800b8d001ac080d0,
  0x80fca70008bc801c332c34003008004fd232a9480501000043080008910228d000a7c85d0003c03bad8009008097d9003018802c09737d7000020800a0800b9b001c448042057a38006e08ac040010ad091c0144080296f002ba480361586580182080c97d00045480ee08108c1002ce8802008027c1002c1881680800acf00b1b88024080003b08000c77e09a1005e0a74e4003c0800599030954807e7512f0011608038dd052934801e20c008002203c72c00265841e8003408014d5197790801475b768001608004b1045d8c82060438b0010c0801ce10016f8814c038300004609a104002a080058f78c060804a03b8c4001008027e300966c8042080222b00124883f23b7644018007e97c000a0800f5b013a70804a6553640022080e84b002dd8803c2cb0e000380a3ff0b00001080d208003d103275c805402f55400286db72c001a095d8a1000020802e,
  0x808cad000f04806a6561a801080801ca5001098800e34498400b20ae858002a080211300656480269a2068005ace6404000a9bbef0055e0cf26400e4080328d006a8c80d408079070002d480280f2d24008c0b828c009c080091d03f2b4800c0800ed1012b8c804e04d7b0002801c3e0006c0801f0d0014b8809608000b511d3cc806e080000d19cac080060801c2d0b54448028080227305f9348038332084003a067500005c0800fef00c5f8803a01a2ec0032080de9700029080185906c0001c0806c73006e2880620b053c00c0129224004886f08c002408013df0013fc80229a8438000c0c20d0001a08001850d5a84801e01eaa0003c080014b080015103617900d054d908020008028130008488480080427300051880340803a2b04a5e08078041f7001702b595000460d09a40032adae60004234912c0060,
  0x9bd23100001c80121fc9a8002a08006850055c4804245f3500072080090511b72c80884d3724010a08017ff00ae28800608001250145dc803a464898006608003f101476c800208005ab003c08840c08006cd026d00805c080013d3cf7a8801c4cdc700024080a379000c788018182aa8001457f89000043ade680038026e8800cc082402f000620806008002510b4d60800c28b7e800221031ac018208005b38cbcc0809a0bf6c40068209f3c002e0800c770ac560805408006fb03c82880380801241000f088058080021d080023b0117a9007a369e8c02263af038005008018a7001a38803c080263b0059c0805808068d700777080ba407a6c00180e3c7c001208007db00700880a4080040703a300807ccdbd9800c21cf204004607207800e6085be4900009480fa19753800060801669223e6c80200806421000c448048086c6c011810323c0038,
  0x80f93700200c80460803cdf0024c0801e08090250003b480540ca6bc0012080075702ed8881340560b001fe080139d03031480164d7ee8020619bddc00825aad28003e2f1dcc00fc12f13c000ac1aa900012032a3c005402eb3c00260203f8002ac5de6c0006a7b6d800400801b59131778804492e9d001d808016a9121da0848807ced000249e4418001c104df0002a08017cb00aadc803e08005773ca100802408008690028b880160803a6302f5bc804a080475d00bf78806a080015b0259a48030080059900372c8054081cc970009b48198329fc4002031cb04004e6de89000220800a7b056fdc801e077bb0001808284870002a0800e0214fc004808039fb000574802e0800dc903013880e6080040f143a34800c03dc5400a0080526d0103a4824c05940c00200b85a4004608018fd275730801a43e2140018,
  0x80009d3f541c811808000c508004b1013ca500680488a4000a0858a80018080f74f002c58800609c935700000c806008451c000208006a10e3fc8804e08009a9020d64809a0800095080044301834900360800f6b004c5c8014080678100257c80ea08000f135843082ce08008230dbc5480e00801ad7001f84804608013f9018e28803ca3239000360a65b2300000c8126080575f00244881520800c1100330480cc24a924018a7a82780098080349d04ca188030048758007e08052ab0010fc8012082413900047880342088f000240a930800140e362000a0080035900f1e0804e080690b00da04819208002c50f63608194080138700b408812c1795a00004080becf0003a88018080b69f001e48800808005a75971a8801e0edc74001c0800ad9013a94800e08901c700006881de0805bc902e374802c0801d951a68fc8028bb1f7c0092080296f000a008034d3d0b8000c0800241505f80806e1ab92400ee67a44801be,
  0x56ae54003a080024b08d72080360800059034074801e693348003208b714300004c801c55f2240024080568f000fcc8014034ce40010082315f0003b4801e0801993001e3080b4027e58001208046d50022a4801e080013d012828800c0881abd0000308042028f14002a0801d9f07c69881acc884800030059ea00064416d78001a08001fd01b0f4801008002e70071348090027b7c014004410400ea09f25000d6080177704a0f481a6024e18004c08003dfb38800805008ec60002208001eb2fa0fc80cc103d4c001a08000490de230801c0801069022ed8805008004a9023038800cb6c2a00054081cbcd0001a882620805b4b001d9481b208032f3014b1080ee080022d080039701f6bd00c804e3f40046032b68001801a7780012080052702e32c8002080032b14734080461a5adc0068574f3c00060800ed103bff880461e2fdc0092086848f0000288186,
  0x801d350014d0801a080040f00500c805a080653900c8d880c6080253d00a1b4808a08008710032c8800a080092550ee84802061b9c4000a7774e0000209914ad00001c808208070cf00040881140800fa70d827080f2052f04021a08000ef0155b8815e0825f070000dc800419ea5c00141120fc019008003f1089424806c5e59e4005c080215b00099480c601ebb0012408001fd1fa508801e08002937c371c801806504c001a026bb8004c10b5d0006c080018d0091f88078149fb8002c08070f90179b0808a08001d315b9a4803c080163300e1dc803a08008150070508018077fa00092721f9403de08002dda0cb808282026aac00287bad7c00509bc0bc000c02839c0010dde0a4007e90b238000609315c003608004450331e0806208150a700012482a00800a6f264de4803a0819a800127c93a40012080163d0228608084b3ff880002,
  0x7ac34c004a08030c700837880f041411804720800fef5d7f8c818e0817d29000278805208091f3002ea480120800199a206f0806e0800265024f148016080009d135b288018083df490003a8809c08000c1066120800277a494002e1c82400038080024100e5f08006077704011208028130071a080ba08022670f873c800c0a8d8c00de0811eff000648804a8e045c008421014c003c0ec1940078080038b00733c80e8059004010e02e278000217bfe4003a080036d00fb70805a1c3ecc02be08000a72cf940804a0809397011ca48042543368003a058c2c001ac89f0000042fd91800d8080282100706880140de4a0004814fb90006c08022030008f8809604b89c0078042484006008668e900012480360800d2d00bc9080541d72c8004c1c0d7000369ecc040006d331e8001402879000cc360ef801b4,
  0x26eef80288080307900174882bc01bc60004a65f9840082080051106aa8880180895c800140805ad3020150805e0802f4b019b9c80084d77cc00ac0802a9702109c801a031598003c0800af1282fe08024c92008003c080050901af6080b8332df0002c08012b302ce78811e4b64d4003813cab401fc194454006e08003471d2df8807006076800a8096b66d00001880129a7a54000844e8bc001eb0e2e8008ed72bfc018e080047f030500859808003a1007170802a0272ac0002080468d021268801e0aab6c000a082be79000678801415430000101096e00036080125f0e1b6480320800ac1154610801208116bf000d3c8030440174000a08001cf009ee880360805eaf00285c8006080007f118500802a091b9c00140800727473b9c801008004690483fc804a0805ca7016ed081b0080025fb50ed080c60ebd14003408002a513be1c8018,
  0x2ae64006008004d50cb34c84fa116218014e046c5c000208009497b8f98806a093efe900003c803e0802069014f388010b62ae800060810e4d00255c807e08007510566d080180352e000120332c400d408033350042c480060db4e8001805eec800b2b9fb8c001208227690013b0801e08003b9005f6480aa30aac000a208008830242a480f6025d9000ca08006fd10f19484c833d9740006084160f0001e08008097ed001180816475000f6080f0080c739000cc0803c2551c80038adf1f8002e08004e1005064800e0805a3b005da0801e080637100025c81008c87dc0012080040f0bf100805608236a700041c801208007b5035470802a888afc00d201c19800280801b2504618880d29b3c340042121740002608001af04c04c800408021af00624c809208052e5007fd88018080042d00dd488010081d8bb000c78800e0800cf1001f9c8048279b6c0012,
  0x84feef00005c80b2080b79500013880e6c3dc3401360803b45001350805c5d43e8005a85e4dc00460800647005ce880f801a138011a32513c0030080a28300165480760802c69009c188036080f4210002f4805608c338300005080d6080095f0449348212026c2000d08cacc0002008000e3b5b9808004080969d000198805a096b340018080004793e2a480440801345047054800a0801a2d03f9a880e608038c500330482a6080a0df004ca080cc0805e2d000568806a027c9c00841611240012511818002408000711a34008012080329f003384803e080fef50008e080420800fb30b048c82460802635021770803c08190970001888028063f18005676768400280801d8715f2c48048080032902f79c801408046130074a482ca02d44000d0080de610037e08026088b1db00008c802a277c0000100800035082020804208051a300eb2c8032bd1c28002e08008e100ce0480120dc608010e,
  0x80020908002c5014a910092080490d02be34816c081b3470001d4805008002e701a72c803408028750033fc802c08001250800191192aad0190080dae9001a4c801a080103d12a400819846dab000c004bcb0019008001f704905080ba08008dd0032dc8018080f8210056ac800e08015f7000e5080160801307006b1c80025ec9400094081d4170009d8803001aa7801a0419cf801cc0801525002ca080f80800167015a3080120810b550017848058080094f36adf48036d96f500042025a64017c080575f00197c801e407fc80070080ac5b00133880322e75840030dd851c00489d1e6c004e02e8b8002e27cc240050083308f0006348076080069d005c40801404a4f8000a051c9c0020a53d6400d601a5f803ae20000053cf05480480758f401b614424000505ddd600028033bd00044815938002aa071340046080040f0d90f8800883e1480006,
  0x20034000e080396b006580802a18b314000433bfac000c08000c73d0a04805cbe7d1c0016a96ba800c2080c4f1006c1c804808fb4c021a0800af3005e2080c80801da70056308036d31dc4000c08005d54a762c804601d64000500e5820004e01cfdc008e097f1ef000018813ea044b4016e0d923000600804729003210806808000a329f600804608075a70009cc813a0803d73036d008034080038b4ca328804a0804eb502b6e483300917ceb00001c8042039760008208007573cd674802c080085d3c3d24802408003b94306fc801e1794400030518c600022082ba8100006c80240800f2509f174809c080bfa1000c9c803604629000380df6c000d00433200062aaf974031e0815d93001c6080341b5f58002a08000ad0a41cc805a0812125003bd0802a080019100bd0c80060294f001700495d000a06a1af0003e08005ab0143fc8142,
  0x801337146f4080120800a93003a14811a3f0408001e089923300003c8030199fbc0020084d5bb00008c80e40800841003e24800c0811f2d00157c803608002830112c080ae4171b400780809b2f0001dc860008007090105448042de19d0007603324c009c08006a100ab9c801e080a493009030800e0b353400160800f7f004038802c0800ceb0013d080240803a4b0006b88022080195101d21480300800b930b8adc803208046b1000920807e0f59cc000602a608001008075d901a838807808000a7025878803664f824000e05e300001608002590785dc802a080300102f280800c65cce8000e081ce4700118c800c0800b9b00e9d4803408052bb00c36c8120c993fc018e0ad210011208015f7001d7c817a08b99cb0000788044080f87700509080166403d4003e08001a508003b9033a4901060806d2701a10c84c801aab400180800c0b11576480023d18a80006080085f06b8b4801813af840040,
  0x25b6c00200350d4008a08021a1016a00802808013d50018f080560813847000164803c0800565086494802408005fb0a65a4802a080392903559080289094e001f208263330000b484fa08006d30198b8802808001df01abc88014081c5c7000e30800a080082100b1b48030080018d1e26f48084092a70900000c80180803a2b00d98c802c0235e40012045c6800a2080006d08000c7185c3d002ea1a498000e2195140042080044512d1188048023f78000c5fd1c0002803645000800800199080020906c25100040fc768005608012af004eac807618861000aa08001a3765f1c80ae04a4e00078039f1000eea167240050224674058208044db002170804e08000d3080010d0265b500460802921000dc8809c19f590001a0800fd10157fc802213f728001a03bc5400220801e3d001620806808176b300067080340800acf00205880082092d8001608001e700ede480300256bc0066,
  0x2ad7a8000c08025930068e080340804fa9001698801a050a640094080032900e7e482be08052db0005a081f406ba5800900a58380018159a18007e08144730024ec81a8199c74001ab1f7e8003a0800301028ddc801a080038f21d880807cc58ba800380dcc48000a0e03dc009208009ad08f36080dc08035bd074ef8801451550000be08027c500660c80180c242400900809b3500ad94800608005d1002c288036095645700002480bc9be45c0096080017500ad9881ce080316100b08481f608032d10137d080e008904af0000b08372080124106c764801c0802b6f004b548048080a86d0014dc800e080d513005fd8800a0800427004a94800e0ae68fb000008802a1ce634001608002b308006a100a909014c08023dd009ac0804c02221800120800b6567f8e480fc080085164fc4480120820f5700040880180800223032778804408001cf00c2b0801c08000bf01a208801e01c6a4007e0810409001d408036,
  0x8011fb1c66408078180c7000d0085f4310000f08174080208900907880f008007db04dd48801201ad24000801e6bc0060080161500aacc8028080031d1fdc34820629b958003c08455930004a080e208001c10de6548024080010101448480500806f8300052c8012080030566eff08064080dd9b000eb880b02510f80084080047f18fce0806401c908008008001153a92b8809a137ba4027e08000a3080027709d289004808024d701287880343d73700038080637701a2c080520802a8b0013bc83ae0801f97000fc080f812feb0001c30f408001208000c7029db4801a080264b016240801203a7fc0058100017b00bf0480121884d800020800af13adb6c803a24de300068080009d080033b05d88100940430f800020802969000acc802e092c895000018802a0840a7b0000b4809078ba2401226ebb40006008003b31a1f808070326e2000020921c401140800419005884800a08000490dce608014,
  0x116ad8003eb9455c004e083673d0000b0800a3979ec00080ab02c003408048a1039aa4805c043574001811ae6c00420a124d10000088094080080501ca108020080098507ceb0806008079ab010f90802a08008413c00ec801c08f36c100003c81f808010850f06b4803295843000120800d2b2672fc80120802135134d688040030588006e08021f50062cc80b2082ab2d000108834e6bff34004a02b1a8004801bc580076080071f74253c801408036370037f48082102f300066d5ffe400121afd00007a080063d2fcb2480420b6378000c0801741058510806408004090c5598845c073b30000e53abcc00163be4e800180800d2d3a5438806e080732b002014802a08007bb53112880182512e800ae352d1400040800529005cac809c037d94001a01ebc800d608004eb9f693c807a080006b080009d033b0900480c50c800f085a0c8003c,
  0xdf5d8001a0f1924000a0ce3a00042093485500000c80120800265077e38808a504f9c004e0801d4b006ac8802002721801de09a0bc01087d7f84009c48765c0048080010d0156e4800e0803c530253a8803a18eb5c008c08112eb00082c801e0800f29419990807e08006a30053cc8022189870004e182d9c004431ffe40190080854f00ca14823a08006cd002a48814c0804f07015b80802a08000fb03862c800a01bd38008a08003d1083acc8048086bd400140800dd5001d2c801e08019ab000bf0800c9d1e48001c08001b107584080c00800cb361cd40800e0800a211f919c800c0f008c00540803445000e6c8060080b69f00026c80220817d2b0004e0801a1277bc003c02f1d40052081de8d001a70800808002d70e8d0081480807b5f013e308048976da0005c080f69b00024881de08095890001a4831e08071e101b270827604c83c00480816c390002948066,
  0x17c1980018066b380004080551b002d60808a06f0cc00260802b9700d100844e0b64cc004a0457d0002203bf9401b00800b513198cc830c34821c002c080a729002ee48010b95bcc000e17cd8000040808c8f0043c880363eee6c002408004fd002e8c802091972c00c00800c41001ce48006090d88000a245724006e1d39f8007205069c003a166110006c253d8800060800f250246b4800808005ad0031ac801e080175d072b8080c6269404018008011d101621486de071068004208014e71b0ee4800a0869c6d000060803c0802051017148801803d6c800660803db50009b4804a8c964800106b800800080504c800580800373bec968801e080183701101c80667e79b0000863a6a001029e296400040343a4000608001e7013098804804f308002a08008510357e4801a080134f2cb2108004,
  0x8002590122a8809c08003590736a08220081d765001320849e08003051ccd34800e01e8680010258f7800020ca4140042080120d0123a0802a080521b00051480a008158ad00288c807a08093ef000298801e0805b87006d7c8136025b90006e0801ea100bfbc807e080044902dad8805a0f2944004008420ad0000548080080d9390002e4803a41007000180803ad506ee808012020db4006e080004908000bf11a081004e082be6b00037c8004080078d0ef82c803008008f902e284800e081e64d000ce080dc080033d02bc6880fe0c138e1000004808e080026b184890806e080061f0044fc8522054190001c082b2f7000138804408011270ae0b080760804625000e9480200800f5302deec804e08c3b5100009880461b162c00060377100030b58690000c8a3ee800267bf5ec002e321870002ac4ff2c005a80ffe800320cd51400ee19c2a800ae0805149009bf4805c0a3f94001e,
  0x80044f006dd480140800c8904fea4802a0a253000227e2e1400ce2aa7b000e408252a70008a880b4080cab5003e208028080d597000db0801a14399c000409c3fc0038080042700c1b4801008016d30010a480aa0832c650000508112080028d046254806201f61800100804f0900cc18803804bba8000a0800751c99f6c803008018b30037bc80261943a80112037e3c03ec080570501a47481cc08001152ab4cc801a080014b0e6990803c0800565cc26188010963048001e0828b01000294800e0891a990000408108080454100739080160ce70c004a082e4330000b080960809023001a14801e031ce80064080021d5aad40804208595cf00003c80300818bad0000e4805ca5d3f4004808004fd017e0c8070080007f05ba64800e3799d80018204f08002a08100510032e4806408012fd04569c800835e334002a0800d550b49b88004080050301e12080c808007c3003bf0800a08035990008648032,
  0x8178f100009880220227c4001a0800869008210804608000e3080059501b6cd0014b73ebc0028080004308000f1203815001a356d680112080949f000cb481d6096c98005ac1dc9c0004080030146638c802467092c0002080009708000df2f9ae10030080116302ee80802201f92c0024047eec004ad596e000ac02fad8020c0800745166df0843c534df80002d999f401c8080098900b3ec800a080008903efd0803e080a5cb0004648016080802300046880240800a57006360809805eeb001000802d1d000750816a8fe33c000c3bc5b4001027057c002408019fd001524800808018350048a480060800083972f4080060804c15000d24808a080029301c0a08028080092fb97cf08006080f035002c94801a080085d36d190805e238ddc00a40809b59003b0c807008346ff00041483300805789003cb481c4a27fac01a4081eb0f000a7c8172080004f05161880e4046230000cc94ba80006,
  0x8025f702937c800808001cf00ead4801c0800f0701467c8018097a66b00000c80180801e070032c480380800edb008c7480dc01a0dc00120edff0001208003590069b4804a5066d80054081ef7700031080dc08002bd0a9968800266772c002a7b3620001c21acc8000c080032b332af0804208003d10c4adc801408002f92cdfec802804500c006602866800de0800a3dc04ddc82880802cdb0c1ee48426080025100b910801208003471a601c8002336b68002408047dd000700801eba295c02a40804dfb013c5c808c024e7400040805341010e54803c27330c0002084f1ab0000a08018080427d03145080580800e952dbd008080be0000001c13c1e8000638e8e40038080100300878c805408012af08b1448078270a3c0040059a8400149cc7fc006a020388039e0801a690a9394828008001e700c42c8066080430f02f550803c0800dfd015fd8805c0802203001a0080cc,
  0x1e5f70002608035e7001a44801e0739b8016e0809b950022fc80a6080019123fc4080920800b035f0a648018080d433003ecc81a208e308014008a15a3000088800c0dc790005e075dd4002008d41d100008c800c0800f4f2dda24816e080003b08005fb0727610054080742d003b48833a08006df00732c8066080062b01fab8803e086c553000124802a38805800045a732000063d09d4001808023a701379480020800a310298608094080222100ae4880ba0806dcd000414803c06594c00e05d0e2c004c37dd6c00c20800ae50079d080ca100003d3b25cc8018d1328c0008084d89f000094806c080fccd000d8485b208025190006a081800519e0026a28000055f201cc01608001993d6860800603e3c400143874640028848cc4001a07ea48002e08037f706b10c800c6d32b4004808089db000534807e08020a10260e8800e090480f000034803a1465f8000c08011f538b8c0801e,
  0x80039704ada8801e0800071039fe4804e04683000783ff06000500862a830001c080660b8a2402280809b9f000bbc83040800abd00230480601567ec000806569c000a080047f0449e8803c081d4ad0000c0804808001b700f6908122095e01d00001480b4080fd2b0002bc81b6299f4800fa30d71c001801cddc001e0802ce1053cb88006150da4002408003d1282e6480120803eef061a4080024ff62400280c2f1c005063789400360582e000823458ac007494d3d4002405aadc001c12ef64016a6686e004ba08028670048e480080f203c001608006fb03b01080440805e490056c8801602c0c400c208011810440388286080139d003084802a08127df002a4880060274a4000e0801ddb004cd0801c08004ff054768800c159c60003208018e50ca22c8012047d880018b5bf280006c3060400704ff32c0066,
  0x24d46c007008002c508003e501917d00a28e833001aa118fbc00560805209023110805a082602d000a7c800408058d5000f6c802008010bb03686c800a080015d0800265022741008c156f5800281222080062080268100320c80100815dd900024c800608024dd02758880360800e952a423c8006080f9b9000870804a0800c770e0e54803a089da3300001880260e8f6c00f47a5554013210d1f000500813b11000410806404585800d4080247f0023c0801c3559f802c00800d1f002c188096bb79bc001217e108000c080708d0120e0806caaca380082165e34003001cee4000823966c007c080364f0017dc80780acca40008500ec4032403020c01680801625003424807e08038d50011f8801c4797f0007e3ba06c004a08000bf38500080046d0068000604d13c00060808ba9002520803c07d41800420804297002ae480080368240016,
  0x1b236c0048080097700b99c807e080431f0016c08084080038bbac9f8823e08127b7002a2480c89b4a54002e080038f02d87080200801543001eb080d0a180b0015e08004251d54d4811208009c7010d7080063c40ec00500953ee100001480ca0204f0001e0808baf0002c4801a071c20007c180000b2763a88362080281f01adf4802a8e5530003608005651d6d8c801c083934f00018c80b00a2dcc00061ea340005412863800401662a800e6dbc134010c0801d3f0022748030080dff3000204800c0802669000c6c80c6080085d007d108180137b50002002f8300018456940002e08041ab00081c800e080121f0a959880660a249c500001480520265080098a9d7f8002408004c10429a080128a088c003408062d50052bc80900513b4006e08000b508000df07c919001e19c4840256024210052430b3c8001004621800129b952c0038,
  0x3a0f74000e0801d7111326084b679fa3c00360341780084080089f053fc083001c6f4000cc08018850c0ae8802e08023c900488480ba0809feb000408801e26c1fc00b401b35400ae048ee80002080686b003df4803c077d94004608000bf020c10800c08001c100ea48801411e91000585ab9a0001e080aa15000fb4801e08020e708c7a8807274ac6c003608186b30000a880960800a6f008de48240080071304181480085fe87c000c58b91c00242e13b4000408027370081e4809e0837f5d0003c880a80a0c5800040ff120001839af50003208057230048f48064040dc4002406e2d4024c0bd53401f2503ac000020805aa90070ac8024080d70b0006ac800403a35c00421565b8000c0800463009150811cbb4be801361699ec005003b57c00060801087174580804e080454900055c800a0819f00002,
  0x801f75009eec8028080f2f9000bc48036080064932f5208008048ad0009a6a5cb400ae0803b7b018540805a5d64a4001a08ef92300003880540802419019210804c0802a9d088a8880260c44d99000004802402f5ac02020800445037680825a0800b9b004c24800408036ad01d5a48038081830b0008e4805e0800c9502abb880c05bff68010e08010af383ed4804408484c90000a480ae0897169000058802abf6adc00040801039034ee48042043098007e665904002008020890017bc82920800137080018d0cdb1900e604b514000408017d51461cc805002d0c4000608031d5009e4880220805f35009294809c08000533219b48116080037727c110801e2cf1bc01d81c2a14022a081359b0013f0805e08070510089dc80600800ffd01d70c80500805047000a9c8004081aa3700075c807a036e4800522cab1c00060814e75001bd8805074e0d80010080038b05a918804e132a140008080855d0044d48040,
  0x8035dd009ff0803c0802bcd0738d8803c0810543000a2080080805585000370801e124d8c00280a3e6c0084080063d00521481500802635001134800e0800dc9142c008034054ac8000608084f1005ba4806215866803400822531000f788030aa9748005008001e708004b100a3290124080875900c30080140397880004080010d00fd50805008017b900215081ea08010c900c5c480080807489000df480ca080091d00cfd8810a080236301bb5c80047423140014034204001c3812ac00840977e99000024807e0800653487e48803208012df011d64803408002959c5d3c818c2b1db401640804165003094803a08048b900049880500a49aa9000008801ea442cc0366080e4d300157082400a70500010080009d017190802408017f50236b880f05d9af800200a4286900000880e81f0b48004a08012b9024de480280800f0b03b88c802a080009702b7a0802c1fe038001c37419000088fc8c00012,
  0x80047fbc721080620698d4001c0277740068778cac004e080049d00b9c88048081aa91000218800a080030527a94480422edd60003202f12c000c035e94002208010030363608062080a0c90055fc8012080438b039e6880540802795001ff080b402202801aa080b74700184c80fa080017bd28ca08138246930012e031c24020808001c902e3bc801e15640800184b6a380072080341901427481fa0824b330007c0817402be58001637319400060801c19006960801e0800137d5c45c802008009ad00512c8046085befd0000788026091327f00001c800c080045513480480120351d0004808030a9006400809a2ed34c00560807d45000aa0815c0808a190003288132080d531002d7c83480802b3f00785c804008016ed00ae6c803c09c00c005408c03e9000054802608027b900a8e8800408039dd0088808018080002b08000e5177ed10048080006d08000831b8dc100020800139696484812408007370032948012,
  0xbf7140012295ec8000a08034ff01f5cc802c49d4bc001e080005952b23080422c5e5c02260754e000e40800097992bf8817c080394d0017e080282961f0001a080296f00451480123e7c2800061727b400228ff6e800500801f01123328801008005bf00817880ce15fecc00ae025f90019008014990038d080de12ee2c007a08083a70002608078087f0bb000070817219ff2c002608276ad000280801608015bb02fafc805a035460003809e0b0002a2c4a34020808024670d749c81740811881004a948258080486d034644800808106750006f4804e082c5730007e88006be0bec00220748f80024779850004208775070001a4812c080283f01c494800c0c282c00442be1840048080087100b974809c01a6b4005408045d902bdbc80a208084410001c080187853300376080420701debc81500868d110001a481446f063c00c6,
  0x20e6d4001a080247d05681080949df24800780801b25016218801408509a500029083e8080009d0521a0831a081a47f0000c4801001d67c0036080033d0dc560805a088434003c080758900033c801e080103f0041b880240e7c30003869b800004274b4cc00120804327002218801603b2a40110080fda9002fa4806608deeab0000408012081380100016c800c0800371004444803a0801c3311ce5080120800c2f32823c80c008066470008dc8092082c9150001d8806008b9daf00008881ae080011908001390b583d008c03f01c00ba60f4a0001c0597d800d4080016708001af011bc100700800fef008a6080b059320003100800bdd77a72080020817bbd00022c8036082c3bf000a108022080c5db0002348014083ead3000074803a6162f000a49d1df8005e57e2bc000c8658e402d027bd0c0156080006d07c338802602254c0058a4745c007813ad3c00a425906c003c,
  0x52970020e3b1834001e080094f0143e8803c4f66e00030080001f08000e5396f01000c08000fb01c36880801b0548021608000a7080042701e70d01a40800577024a2482b20803d910077508010050b5000060a7c3a700000c800809166c0016080127d04c548802c087710003c0ebfa800f408000c1098cd0808008233d5000230803a6f2b8c001e5c7e4000383f4190001008016e103d3b080120800cb90135fc802008000fb3dca5c806c7d2024008e082148d000bb88072447ffc0012cb1f90001e0bb86c0030080193302dbf481c2080010106ff908198167d0000f20804ed7013bdc8148080864d0126cc80ec034c94018011e59400b40802353004c3c81c6080b4dd002ac080260804e8b003cdc80280800649002f948020081b09d0003c480160800f070080b8800665cb7400cc080011542591c80060cbef8001e0807577002ae4800e2fd350001208045af0006948034,
  0x24768002c080ba790001a0801e0801e0b03c5fc809427c1440152080005355ef08802a080ded1002044807c626004003269969803c45e7a60026407447801fe082569f00012c8026080052905ca108010081dc35000390800e0795ac00189af97c001c2cbd34008408020b9000e94802408003a10100448020080029301276480520450180002375f94001e78fbc8000a1aaa14001aa8421000660800bc300417480c4080078b00d1648072081171d002c588026372bfc001e082b357000190806c08005f30075e88096032a7c06005bf8bc00d00800d0320e65c805008004cf0ca874805808003b904716c8008080011508001750e452d005408000e320d6dc8016080033d0882d880120951e830000248092a4cc500090665b90002e08000c1069edc80060803f0d03c108801a0800445010c8480480401a40064086852d000024800c0806265006b3480560483c80144,
  0x23ba70009caeee080500105748000c0801fbb082880805202f1b40014042404002208020ff001c508002081c9c700060480820adfe8000c5ef950001e024804000208010c90033108078080155f021860805808027b30008d080320804d270095d4801202c218001e0800fa71dedcc800c16f55c0094087d46b0000b4807a081f2050011d8800a0fa8e40066080032b53d5e88042233b7400a405bf24000408a2d1500006c804225e9c005b40e4dd802d40804453000990802c0a2d18008e01bcb4003208024d90313e8804c08000252b23c08098081e41300085080ca0803bff00423c8038033464002a080135715f958805203588c001a0c90e0001210f13c0004056dfc001408006d90dc324800a05a01800aa047f9c001015c4a4000c074cac0018080676f00048c8056081fdd5000410801c08009d99d855880f0,
  0x8001070eabf080760869c40050366b0c0124081a1b90001a4806c035004000208005cf042400801c0800af334eca8807e080040f0636e4805608001b102daa0800c0219280066021a7c009c107df401bc080017500b3b481bc080c24d009b748082064fb0001808002a138f46080aa084312300031c809402574c03d208016db00fcc0800c0800fb5033d38804a08cb55d00005c80040804423003e7c804a08017a500cb3880282d23b80078080135d001f08805a080819d0042b4803e08001f302d7b8801808009890132e8800c0b374000f4734f58038008000b5016be8800a08141070004ec803c2a6ad4000e080180701189080d208095e3000d6c8028bed10c004a080018d0a4b888006040364009c082c5d500008c826e0800509006c18807a0806983015b2480a808002d700e0e4808a0806fd7005e1080180800e270224008004080042d03ab188048080005908001390ffd99001208009ad0024fc8066080f4c3000d988054,
  0x26a38002e02214c000e08022e1004b7080160f1dac00608d65940120162c0c008608005c90c4cd880a80818f3b0016a883ac02a030000e081966f00010c80123f97f0001008008277023f0801a0829a6b0000d4800a02d408004419eca0000a08010a304cb84800c080017f00aa1c809013a34c015e0800e95001268822ca7a2400008080033d00a1b080120800427ab368c8078080014b012214801c081d7bb0001bc805008003c7080040f0063dd00180201c4002a08014e325d84080240800f0d038f68800c08d820f000020808e067c44003208008511ffbe0801208bbd400a608008cb003870803e0801c99005ec48028080357b00065480ae8d8298003008004eb004518802408008c3001aa0808629caec01420801dc515fed080600806857001950827608040f903726c8078080052733d25480b60807eeb00033880c008009051c014882fe0800c950327e48032080444b0409e8800408032ad01f0208038,
  0x487b000144147b800220800943020b7480960f8a180024204270004e02e14c00904e6744001e365a180024080018518567080061f203c006c13005c002008002c518668c81260801885000a6080220c300c001e0b00a000060d0dac0006041238004e06e52c00080800d2128b5cc802208006ad9a1088802411c3d00036080387d002ed4812c30d0bc00e002974c016e0360d0001c08000d3025998803c08002231aa9c0808442fa0800360bc3dc003c0803dbb01b96c812c90ba2402c6080371b009950801608002c533884480360801fb510d928803c0825600012080003509df14803e6af3c00012bc8894001e0801583001a2080060800cfb31ed4c80641b9bc4003e0f4d30007cad9538002c0800bf51e65c080f6090157900005c80a80276940136080051b0390d8818e1090b4002a,
  0x80013301890c806254856000520810d11000a8c80f80afe640040a4b314003c01f4ac00260803d73002878839c080020902fe10831e08004ff34a4348042080232f040c10801808e12ff00002080160817263001014805a0801039001bc08102080263b0c3e1c8098d7c4dc0168046cdc000a080a40f0086b8800e11fffc0016b8ae20000221ca54001608014cb055290803c048888001e5c8fa400e408005db0603fc801201ae50000c0595c800240800dc708cf70806604ce3c003208032590014008040314b80001e0800eb701c74c80060896b99000078803c0802443007bc080a408001f708003d7010359001008001eb0093a8803e080413f010f0c80ba0803e4100252883cc44bf10012608021b5080d4c82f40800a9301b7c4804e29ff0000180804243003d30800a056a9c0060080a22f00b76c80020800dfd021c28801e04220c0016080448301e810802a0802f7d01c26c8006,
  0x8003f100402080a42b58f800287d13a8001e080a55300a464809801fa7400360800313010d5082fe080138700393c834e300000360b468800c080a53b005ac0802608131ed0034e48040080027700ff9c8090274464001405ad940006baf160002e0802ee704419c800e08006a104e1288004080051b1075e0802008000e30438a080481d1a7001b0022190001c03754800800f8c7800360800dc7011704803a15fdc8001a02c4a4000a08000a708001a32614b1002a08014e702e6bc8018080d283005664808a08031f70009a8804e08025d908c3348002080060706854880960234ac002a8bd0d8045a08199bb00027c81e608000d3080013d0f4699004a1e7c0c00280282fc001a0800cb50055c08082080109312a86c80d80806493001284812e1ffc10000c14a158001208028210076c48082081a24500051080020800257089dac803a2ea7180044a5efb000222ddfbc0024,
  0x40e3c005c08002f95ddd9c801c0344ac00147738ac0034080038b02fe2c800c57fb4c001408975e3000034801608086d10048c080782ce5f00008521ec0004c0885a47000048814c88d0b00034080016700c678800808029ab0031888046db126c003e02d710006623c02400cc080160701675c808e080085d00843081f2080e37d000eac808408008710c2fc481c26cbe2000960803029001c5c80020816ba1000e3080283160e00008585a7000702a879000da085c88500010481983ea5fc005e080988700a11082d0080025904d8b0800808000f108005110109a1004610dd6c0002add170000607b09400180800f0d1a972c80c663d508002a5366cc000a080ec0b0016208020080013d0189e081300838c4b000480807e0a6164010809e618700000c802c859ffc006449ba14003808010bb001f64803ca2e68c0018035fbc002e,
  0x5ab14009c0801b65025c24800a0805d4f001c208008080132708c6b08004747888039e080dc4900163c820a036308001208062270002b48018080214915dda48052080001f080003d09e7c1406c0800133080033b022789000614b2cc000e034b40001004b060002c1068f8001608006d3033a8c801208009890065288002dd75ec0022044e50002c18ab88020aa9a134004e13a798002e02bb54001808ea4c003e08003fd206aa080060818c230000dc802a2ec54000460805fd50178d4804e029fb800180800e9504ea088026d7a54401020800503317e7880e808003a1012d08804e080c4f1000f3c80020804be9024818800a216f0c006c080124112e814803c0800dcd03f1ec806e080abc10007a88004030060007852917000304bf5d00060459d5000180808717000360804408002690e3e1880b80a9ff80240080fe9f0009d881520801807000b6c83ac,
  0x81363f000ed4813606e058008c080144d00128080e8088cbab0000308012086cf130001ec81a008009ad0560848004080483d00c98480120800595024360804a081342d002d34802408000c5012b9c80160801693002a188120082c189000078805008001df020a08809408011051118d080960806bbd006aec808c02794c000a2ac91800980801565003368801e2b5e4400181bf42400d60800cfb056970800c0802225003e5884400801505051e4880720792ec011e080605f00cb28807e0807303004f8c80ec080013d010b1c807236ac000036080630501f33c80280800647018cb4800208000a708004bd0346c1003407e0d80060360348001e080188f0ecb74805404391400120835cad0000f080201455700012020ecc0004041124009e128078001e080b71300917c809408000e308000f113f68d000e080028d39cce8802827db1800360656c402fa02a37800da129334008808002590b38748104,
  0x801d4b124ba8818e0801f1b00330480d208abc2b00002880fa0800b514ad9cc804408000e50f8a2c800c0805e07000dac801208024c5001060801803dfd00088059ee0005008008a501da80805a0800e5902f05c802e5544f001700800e95061ed0800a01e1ec00da021548017408017c9001ca08010080010700ef4080180800883cfdd10808a6c710400841e1e54004208021dd01d610802c0804a0f00adf8820e62607c00f208006410de9b880043b1ab0011c08ec18002408021130110f082b808000e908004fd030f210018040430002e0803be3002f9480540803e4100579c801e05a5d0001a08d46a100008c811803816c014c080510d001d0c803c08000f108d58c80420802209006328802208000b5013d6480080801a6b001b1c800a023550000c091efab00001880600804bdd0169f8801811d79800060800f95018a8c802a08037df002328807ac901c400fc01b3a402fe0e6280003e,
  0x6917c01de0806155001f98803c03189001263bc1fc019a08057ef00413082aa0800edb017244809208003c7867ce8804608000650800283031435001e08000e90509108002080077931117480600806857000cdc80429b85280004080004908000c16e7de1003602685c003205dfd0001c080cdf100025880182a1c680014026440001e9d1dac003008338cf0005ec820408047fb0032fc825c080abf10009e480b003e794008408001f70c41e480a20802ac5000ea8801c1a7480004408311b30000688022029814001e7a1258006c080cea7007da080620295ac001008004093f3ad480360829af5000b10800e08009f58cc9ec801218000115287d08046aff80c004a0808b5700083081c0080060716749080b60821b0f00029c800a0869a49000090800610890c00320801d41004d8080a008001a303a5c0800ecd179400240d037c00be3ca6e000c04eb3a00042553e840342,
  0x2175cc004e080038b00bf40805a08358fd0000b48014,
]

theorem S0 : RSFrame.seg 52999930000000 52999930997362 0x410400000110500114010514100004414414514414514504114510511515415154105141514414154514554105455544110115114544114051554505544544510145510414014150515504545410514504515411554114505515014550555504514555514515555515514514540555504114514514544515155510514515514554550515515515554114155554514514514515514514515514515554514154554515555514514554554555414454514554554514514514555555555154555154555515514515514555555555514554515515455455554555515555551154514514515514555555554514554515545555554554555554515115554514515555514555554555515515515555554514554155514555555555514554515515515554554545514555555554515515515555555555555514555555555555555555555555555555555555555545155555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999929991808 0x0 D0 7501 = true := by decide +kernel

theorem F : RSFrame.finOK 52999930000000 52999931000000 52999930997362 0x410400000110500114010514100004414414514414514504114510511515415154105141514414154514554105455544110115114544114051554505544544510145510414014150515504545410514504515411554114505515014550555504514555514515555515514514540555504114514514544515155510514515514554550515515515554114155554514514514515514514515514515554514154554515555514514554554555414454514554554514514514555555555154555154555515514515514555555555514554515515455455554555515555551154514514515514555555554514554515545555554554555554515115554514515555514555554555515515515555554514554155514555555555514554515515515554554545514555555554515515515555555555555514555555555555555555555555555555555555555545155555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999930 * 1000000 ≤ n → n < 52999931 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999930000000 52999929991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999930 <= b) (hhi : b < 52999931) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999930 52999931 RSData.cov b hb hlo hhi
