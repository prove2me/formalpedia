-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999773
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:53:39.709342+00:00
-- url     : https://prove2.me/submissions/7ea4f905-6b13-4823-8656-50db6f0b00e3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999773. Every even n in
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
  0x257f0000886aad30003601f0bc004e020148007a2f2edc003a080020909ee808026080195114407c801801aa8c004c0811471002844800208173170001b880340800025165000800c646398019408ecffb000040820a02a7c40004080051b07bd44802408b86c005a080008b0800115356089026a08025010456248078080006508000b302fed500503f2edc003c33336403040297840018080507700f5f480140800dab00205480300802ac5002d948012080ecbf004718801c0800dd50016508038080017f017bc0801826b990002a0d50340022080931100bc28800e0837ad1000044800a060d08009201aa14001c61dd9c002409c3e400566e96d800825735c400928dfb30003a0835833000084800602145000141c38f8000a03872400e06d30040066080006508000e907da29001e080010d00e95c808a0b016800d20800409016924958e,
  0xa0f9d80004a4d630001aa5498400580801c8100dd64800e080064900725080ac6ec89800e40805ad300141084ee1107340006094401d000028808e08010b100123c802408189d700039c8020080030500841c80220800e6b031c20804a080094f003464802a0474c80084b8d1d00058080dbc7000b40801424bc3800040805a67004950803c095cf37000018800ec609ec000a0807b710008b8803e04e41c00160801b4f1014c080660800e2f02baf48032080ee67000490805449bd18004c0361b000560a1b1c008208000d34d95e080aa08063410066bc850208000df5c29f88044132a40001e0801181003df48004080049d4b95f480860803325000d308070080b8eb008430802c081f463000298801e0827d2500021480100801ac9187f2c80360479d0003c03edd800240804451008bb0803208008c32267bc805408022b700100c805a08d5f0001e03a54c02d423ef140086,
  0x13b2280014080b07d000560803a0804d590074f4832c080047f004594811e08005d1d210c880cc0821a0f0006c080606ba9000014042a4800660707740016080059f0e38e08006ab7a640032080082101e5308006080156500154480182a1d5c00720816c03002b9080760803ab70061bc80a401e88c000a08a885300001880240800869c6cb40803224daec03780806673001d8c80040cc7140012034bc000360802273001c44803820f1ac007c0800bcf014bbc801e08000b3d4be90846a0829eb100010c800431f50c0066080036d1fe7f88036aae284002601edf000763d33bc006e442ca8001808e77510000388072ac094c000488851c000808001e72dfc9480840801421281f6c806a10a700002a0800755007b0c8192080374f0049388092081ae400de0800175049598808e0800e216c321c80260802c59006a408048119e300012bd34f4005a,
  0x8028db0011d080f008000e9080013d039211004a6c5dbc03ac33837c001a0800955c17e10801e08017f300233c801c0800be90021e4802c01b104001e2a9508001009217800020fd37c001c08004ff0046ec803c025c8c006649eaf8008c080016708005cf00ee710022234624001a04440800282ca76800260824d690000f48004871404003c099571900000c802402037c029402f1cc01ee801950004e25768c00a81f66f4007e0805a9500ce48822e08001510161e48102403648000a6071c400140817407001c348016080082722f4a08012085938100003c80300a105cb00000c8024089d84007e082da090007f8800808001b108002ab008ab9014e082802b00008480062d28e0001a0800a390123ec808841f1cc006208011590077788208081392d000a6880020807a110138448076045be8001808277f30000d880a208002a11947fc8030184b0c001e,
  0x8004e1233f7c800822925c02a60806c7d00048880040800acf02121084d68c3b3400163f085800246789f00096080285102e4dc804a0801393000d9080540802597000ce88028080279b0592f880240ea4b0000e08180cb0008148028aacc34000608136ab0000d8800e5f770c005e2a336000240802a89000dc8803c08009a908526080060800c7300ce348018055f7400141efacc004c080fd85000234800e080041b00422880a6105dbc0050176e6c0022080021d196698809201a25400460bb0980018082f02d0000d8800e080226310579c802e0814cff0015c0805425c1b800ce6fd96c0042080620900ea2880d00802287067e488006080a0df00018c801a082481b000628806a0813967000294806802a44c00180800e5d024b7481f001effc00a40801bc007c0810f070008dc80060992e8003c080474b00a8608074828aa8006c080032b17e4208238,
  0x5becac00242c976400780c0bd4005808031c30087fc801e0801619001530803c08b9f030000488050082b6df00005880662200c4001604bd80001a080903100fe6c8040255f0c003208052b10054e88034033300001261eb64000207f258006008012b900b33880221c806c002410d1b4002c080024b00eabc80820434100032080b03f00081481480d75bc007a080146f043df8815a080732100308485c008065fb0004ac80100e94fc008c88bbec004c0801b83005f9480120803821020160801a082996500028480422fdd2800540801c45003040802204c5840008233fd4001208bbff70000388036082107100160c804680541000600800685002eb080020811f870008d480404badf4003c080a1ed0001d48018080518f0005ac80241d9dfc005a082bffd000198800630d554000808031ff00457c80dc106ac4000e0804f8700c658c142,
  0x1000061109ec080120800b9b0041f4800c67c6d4002c2b81c4000a08a96630000188078080c72d003dc88176ae17cc01e012a9dc002a502ee800220805c3300060c8006080098f058c68801a04973c008208000130d4b20801e080016f31a574802a08002dd250b3081a01ef07002dc02e1080016082bef10006e4800c080387d0009cc802c080033b00556c8010082142d00033c8060085914f0001a4805a01bfa8002a0815b1d0019a4802a08053fb0018c08078700770000602a954008a0802a13001ad08006081a23f0005c4801e294fa80032cbe8f40076080015b9aa7d8803c08036070004208002080038f080089b004c0d007e2ed560007819523000e80800557002e2080fc0848a090000d880507370d8004208395fb0002448070591ccc003208001f70074808028c9a83000560800b6519253c803404644c0050b94ca4001c08025ab02d2ac868008092c3002fa48048,
  0x2198c004808028490714dc80400c5a2400060837327000048800e08004a3003424804215d3b8011408465c70000a0804e1466ec004c1d4dbc00bc02545c00f613a8d80016080052f3abe34800e080028d158e00803c206a38001008039250180d880a808a45690000d880069f957c0026080007f10f240801c0730c8008c08030bf0036b0832206d32c002a0800c2500a5d880085722e8003a082fde90001a48066080096b5304188042080013d1594a4802c0808c3b005edc800c143bac005a027460006c08607970001e88016080064101d8ec80422ab68800621be05c02f20801b5505847080b608058c700034c81b401de5c00200805f35000fd48006042650002808003597fb3c0801808013af001dd08050085810003404c66800080c0158012a08002331f7c64809832504c00a80802c8703b72c8234d40cfc006c01d53c0052,
  0x34c3bc000e08070910076288042080082100314c800aa05000000c097638000c082695f00057080560808e7900071c81ea080007f1fd010801e080103929f43c8036666dc8003c345c30005015cd30002e0801a2300576c83ec08015d700262c8018080bbcf000c04801008000c74361ac801a10b05800644c3fb0002a0805179000bc4805a5b08780032080906d00278c802a1cd99000c60d4f2402800750cc00d8080141b007824800e2d73a8001208d52b300001481120486f0001e3bd66c0026060718016008000530e03b880369e9f34000e1b0e6000060814345000f5c80100803481007c8c806c01c0140080081cded00017c80ee01d40002e8080564b0128d08042080006708000a32b0705001a12d3480012080bd670024ec80309e825c0022080332b000750805403fdf801d60e14340042080344500173880185fb3180072,
  0x11810c00c62c5ab000f404e94800c81e8ca801ea081cb3b0000e481048a30ec02bc0800cb9293c4c801858fddc003c0800713003e7c802a08001674e89288062bb7b04004608009070157c88054080060d0200708014100002920e4d88028080016129af48801a0807907004c2480460809793000198801a464d74001208043cf026c6080120862eeb0000dc807608001af080056501a25100ba0800ce302c7b480900c42e400500800949005ca4803c08010e7027c948036080010708007db01145900643d863000aa081fc1f000ecc813c080003b0b7b04805022c564030c080044303dc9482ee57487000040800223080050b006cd900780802c570006a8803c01c560002a9b712c001a9cdad8000c36ecc00082080085125b744803c0d4754003208034af03f9a0801299ac3c001608001df08002a102b23100aa0800cf70169b480d0080026914b9148002a5df18002e08048b90005048068530cec001c,
  0x8001eb2b9044800808164a700131c80600821b5f000afc802e0805db9001a40802aaea6a4005a2466d8001a0883940028117bc4000c0800c730ea18c8072081997f000378806c0f0c60002aa5a25400440606a400b208000e539f4e0800875e17000d2080006723915c818697826000220271a4004254fa080050c33898014208043f100038480aa08020e30024e0800c08041f9000568800a080064100302480c808075b900a64c802ec929e800e008000b501b388836405898001b86fe5f0007cd81e48000844691800060801efd02b5ec8046023c1000180800f5303d5c08048042030001e08000e9035f04809c080955d00495c801408009ad1b7f4c80520804f67000ed080b024d990003650a22c0046080020904cc38808048cbc8000a908c4c00120803eff000660800207b304001823dfec018c326b1c000c,
  0x21a10c004c08000fb00f114805403ed9c005c0810e070023cc80d852e374002a123e900010080033733de908038080003b1b7780805e0802629000e048006082abd5000318802406081000a402ce580058600588005c566ec001c007c2c000d20800ffd13577480c608029a1001590802008005770a8710844e08019b104e0b4801875d50c001ed6e348001808012af000dc8808008007c9c45bf8811847f65800180786d80032080468d00507480180a14d4008889223c002c01b3a4001e0809df100830080488d4e10004008001eb00d0508054081ed850000d881040801541039ac0800a089069500006c806e3fd430001808012d1002320804c08010c1190098801808ec31100004880062e0ecc005a0800ef90086e8800e08002591425f48084019fac00be01c128033e099d8bb00001c827c02123c016809bd45d000014803a08002a500bdc0802a,
  0x473ec001ec80c30001c0809b170002e880480855d6f000348800c0800233009e10803e0800301004c94806c0800419014d44801c17037c028a085e7690000508004a46658001408011a52699208040a89f60007808030fb0012f0809808018b900b18080b403635805bcc5d12000660baaa4002a06528000501b78a000640800241008148800622c71c00140806ff100ab5c801e3e5838002808001b70c9648803e08000890319348046080298f078e1080800e64500006080003508000831e082d000496a0a4001e08000e5016200806060e1c00186080085f02bf2c804408003590065ec80be02a39000380800397005fc080a6609fe4006c54b37c0042050aa800320807a65001aec80a6135018001a2daba4012608000ef08000f11152b9005403544000662ea324040e08161d700012880d2522bbc00241b320c00220800233008388800e,
  0x8011a700c15c806c39417c00480802f450284c4802607bcf80016171d44000c01a49c001208000d30db33080300804339000390803e08015b502a27480460800cb30c5508800c08022e1032670809808004073686e0800603320c00220c7110002c08129e5000428800c01b62000f0686b40014408001b712c568815004e1d800780803b89004b2881440804c0d00266083782976d0006409c1c800960815d8500051c801e0800251136800801401ade8001e0801a930850cc8064053094001e4d01a8000c08003d112be80807275d0d4001808016af002d54800608012bf02c0a0805a080d3150008f480240871bc00300801cb50007ec802604463800700836e65000408800c0800f4f280ec080060805fc5003e1c803c21341400de082d96d000180810208ab4c005435682c001a3f70a0001235e84400dc1268c40020889a14003c,
  0x806c550003c0803208012bf00c1ac80049f0e0400740307b400360a970000b8080871d009030801a67bee400e4088d3070000d4815408001610c2db481dc0801fa5000fc4801685dfb800360fe73c003801e53c00b20653b80066082fb6300012c800222a8e800640343b000065b371c00f008005a7027504800c08b4f2b00003c805c086081d00004c807618ea48011c0c9f1001860806a07004d8c81da080010f03239080400c3450002402fb38002008001af08001df011879001808000891678e8802e02324400a208009eb91ac8880240800f675e25d08068080dd9b002b6081980801b002fa0805da300029c802e08000e9011220809c02d498001a3a055c00160803b5300ba788030080245f0029b880140c49000016090c82f0000248006082e19f000b588036080c0d7002cf4802a080002f080009707d779007e5396ac007225810800782956380006,
  0x1d184001e080330709484880840812a630043e080120804bcb000e048006308730007e82dc7c010e08c78e3000018803208003d708004250040dd00d601b9780108085f8690000488380702968000c0800509259d60800a080bf4d00a53c807a04d7c80016080005908000a3041e4503b4081963900048c801404acec00340823f630008c4800607b2280008080074f002cc88036080044f004b2c802421ce3c00de8c5258005e080207d01cadc8008071fbc00460800a7b008130801a05e3cc000a08012410026b8800e080139102f6bc804809778c00ba0806ffd00039880280885fe500007884be040784001e08036bb03fda080040804d410006788014080132d001af080060b9da77000004800a080059306c090801a0802285000974801e73f4600028547590002008f10f7000010800c048db802bc2b164001b208081bb00683c806408005cf0035f4800202d190001cc11688000c,
  0x800dd3299314807818171401781cecfc052e08016db00eb8080780800977011f708038055960000c3d3ef8002a035f44002e6c14e8002a08014d501643480087d1dc400463dc908003e08032ed03e03c80660800b1b0042a08022080025f0bf82c80685eaedc00d236f0e80030080060d05b108800408008bd525c00801a080037308003f1019ba500280d7ab4000e2f0de0004208059f500051480220741480014020bf0003012a330013c08021c700109880e63ce92c050e8a3b10007a0219f400e43b1e0c02c40804b25000c1c803008013ed0101fc80340b778c001e07c7b80048620148001a38d6ec00187cbd9c003c08061cd000d3c801c080139301746c802c080138705fe3c803a081001b001ea880420c84cc000c0cb034002c04a7dc0010080017508001c104932d0012aa61c00092057c34001c,
  0x9914ac0020089791500004c8016080060700268880180800239306a9880140881c000162f0f1c008a080187718990080361cef0c003e475858004608044f90008f4803801a324006408017b305e68c812c0565a4009009a5cc004413163c003008149990009ec800c08015f700a72480e2d5b0b802520800cb50110c4806c0809b7700452483a20f07f80162080045d00aa048008080322900095c801e0326c8002a0808bff000ebc80300801b2f0b6c448006806348001808007130027e8803002d4d8003618cd7c00060802063000c80803a407ab4001409592c009618203800061cee9c009408000b5080011907c5fd007e082b97f0004c881040a058000100803b390156608008080d1e300107080580eb6e0000e080024b5e6e64803c05ac3400060806d610037008018081a78500121080220322740002080061f004fd880480889723000058801e,
  0x1d838002608030a9004d24800c057b9c000a080010f054b408018085f3270000308036080160f01b27c8008080009d042a7c8046080014b143598805a08011d100aadc806e04be38000a08003775ac51c80200800cf10011a480ac08208c7000dec800e2fe750019c05caa801a442315003d8080035b00ae00816208014bd0047c48038254534004223b1f8001e0bb774000c08001f7011354802e0269e800380813c9100195880401caad8001e083a74500011480200800095079f0480160c780000740c0cb8000a0801915024ef4807208001df032ca080560802e390016fc80107d6a24004ab3f6c000d808027b90adad080182f4920002a080025900e54c802a08613250000e88066049ea4000a069ee800140803f91000950804601e44401640800fd9001c84835a38130801c608090fd00b79c811608004cd0543d080960800dbd0dc38480540b162c004c,
  0x10f9b4008a0aa8035000008800425bf600008080001f08000890da111006c7e8be800845478100090080127d224410804264fb2c004001e02400aa2e76a800f40800595016c5081800800a9300c6f080120800335006dec802608016450054a08084080e71700200880183098d8004e0802a9d02da5480240bc75c01da9bd85000763045e4001406f02c0336080269f026ff0800a0803217000804805606f290004808496ff000140800c1770680034569ac0001415a268001c08004270f25e0806602f574015808018d1001d1481aa080262702ef708004cf39480018084270300004880a8083af8100007880800848f5f000328807c64b7b00006080773500912c8024080d939001a64805a0800943166758801e02eac4004eca2cf0004e50571c003e1232f8005808009a900511881a61dc254004803a1d40184080312d015c6c8066,
  0x80035f03ad44800a0823545000f60801a0800edb0010f4806c080344501bb44801819c19c002409260c003607685000580800083048a80805c02eeb80012080005304e4e483cab6f850012e02ff140318933d640118023c64000e2ede280040082644d0005e8805008406f70001e8802a5c0654001c050cf4004208017a51363c8808c2746f0000a0801fff097044802008054e9002b84800a0804043000ac880c20800b9b001a248064080975b00e5148024080314b00378c80322d48d000280820dc1000b408026080912700031c801083516400120820467000090801a3e71c4001008004bd037fd481ca08007cf015c0882f8080004f145bd8823a080804700059480d820bfbc00140802417000bbc800c084cec00040b08d40006080004308004c7056d61006601c35c0006080043f00b688805608011d70022b4807613b33000ba0803edb0154ec80141c5a7c000c,
  0x2b4c1c0132256ce000380804ccd001e50800a080a6f700056480da080c8ed001a7880ea08062ad00618480e8080b7c1002f04800ea43ac8000a042eac00568ec438006c08026810232708060080017508001e7057e3100060b239c00cc03626c004c080082700306c809e3c77a800165dd074007e074130003c4b7e180014100001108000b3247bb1004602efa4001409bb7c002a08030b9004eb8803c0285b000600809f3b0051b0801691376400a806fda400f6084237f0004088074082f51300050080780800de70052d080185d55a00154091f8a300001884caad807c009403bf3400c0080004f09ca2c80fe0d9900003611bfb4007008000e94cdcf4807828d73c001808093a700018c80545bbd740060a8585c000607e720003e08061c9004304803c3fd1ec002408028bd048514802e0807f13000a98807e2153f4002c,
  0x80004705210c809008032e90372ec803a22b480007a0cc778f00000480640923be30000248068080b43500034c807808002511b2b24806408018070ebdf4801a0803167001438800a0803b110006e480120568500048044c40004e080b56f00aaf4808c0802197035ce481fc0800067067b9c808a0800161080024b00e58103020800b57184ec480240800ffb44036c802201da900038080101f1b6b80802e08664ab00003c800c7040940006941a0000180800265007290803c0800d3d003fd8804ec0da64008aacd298009c095af0000808016550176e080126ee04c007808006bb007db4801c0f6bf4002a08015651aa54080507093600078080082700299080d00240f0010a0a8634004001adcc0084695f640068082e75900005c807273d440006aab239400e40b118c015c080a79500891c801e080014b00c5d0802602e6fc00c0086fdcf000104804008096310019bc8270,
  0x731134001008abca900009c809c080017551521480f0302e2c000e080244d0096d0848464d1a8003002ddf8001a0805afb0059848028139a7c00600c0cb40044080332f00103480280808b130008f4801e08009430164108002a82f24001c0dd42400f824b65c005e0800b8d012a08800e0800be90028e480de080040f005d708048519e80022e15656c011a080385701bc50802801c1a000020868f3900004480820806d0d00dba880b00800ce3001d38801695ee9c001a037b38003c0804789003e2080100801cf3020f408024276bb800200800cb9007268800a2a3e7c0030080098f1c041c80a235880002c60800b110ecdac80b2d962f0000c08006d90033d880de0845c3d00006c802c090527d00001c802e0372d8001807bfd800180b98f80026023104010e08011810044c081427bb36400e6091efbb00001080b208001610d61dc817c,
  0x8039bf02ae7c800e0c87c8005408023b1078bc080160800c2f09027c80122f9010000e0804aef01f49c80b2081cf8d0002d080145a9088005e05a684008008000e508003fd0146ed002e028d10000204fd6c005a08003ad024608801c0802507011340800e08814f1000044800c08079cf0007ac80223a39f80020159208008408089450015808076080f257002634801408005950282bc81180800e3b48ea5481ca09203801ba080005320727c80200fa4e4001008016af00a89c806804b32c01980800107155d4c8304359bec0024080010f08004eb016fa50162080001d080025f576cc1003c0854823000228801a080161500e2b48010a0c14c0006cab9a8001408006d90053c0801606ba0c00388801fc004c0800517003bdc802c0b9804004008197590001748002050950013208227a70002e4830608001910091c0814a080038f20662c80300800a93225f5c80527303f800300766c80032,
  0x4aba9000060800ec3067fe48034087c2cb00003c80020801c130c0c58801c0825ab3000f00801408000471331988022081824d00095480a403a2bc00460c5c40001ab6e49c00ae08018490012b080dc0804729003d388056193f4c05ec08004c10b98d48014080010f08006f7011d8d00f40808d0d0003e48024080085101011c805c2b1c9c008a080078ddadef0805208006b927938480120822921000078800e0c9f94300000480401988ac00565a3dc000223203f4003214cbb8000c0b9000001e65a19400540803e57035114802ebbb0c000de41397c0012083745d0001e080120956ac002c1d9adc001e0800463ad4c08800a0812b23003edc800808002c506c4e48030ced34c002a0800bdd4c1d50802a080503500064c804e080d5590008208054080156700140880f608022bd0007e481441725d400ee0801475170da884562322fc000208337a9000148804e080357d01849c810c,
  0xcec0c4000e086c0850000888010080433304c5d880ae080236b001074847a035c88000208008bf0d65ec80524f8d20003e111164005e0801247001098800204aaec002a1248d0002e0c2afc031a081dff500038080126ec954001e3a6a60001c0349080074080039700bb008042080008b04a7f480940800fb3117b4c803608024b50084d88044080051b00316080300808e91000200803c22290800040801de1002b80806c07c9980008080085d153c98801808036d1000ae8800a18d9bc0078080049d0097448002086f200040ce8da0008c0823d3d0003c880542a99e00076080440b04b3848450080385305ba64801e08003371f3ae880da081a11d0005e48138080002f08001f71596d503702493e400060800397008598801808005d1035da88038080006d0535488004080281300102080300803bb7000cc08032080ef1b00106c80060427d00046b18f1c003808066010027dc8012,
  0x35c59002580805a770025c0807e03cba407064d7cd800680800eed07a668801208003a90058ac801c18c12c000608007cd9cc0008062080006b0b76d480760800329006bd08002a4023c001277684800340252c00030080009d33fae0801e080000d080024b383c7d00020ea760001c081c26d0005288008c4abe8005e2c07b4004e080df5b003480802a0801f4b002e4480121afa1800c0092b68002008006f110e6288010080751f000d9880a20804e5f00d2548020020f3c0010080139f0241448008080c509007604809a0800ce589c040815e080075101157c804208001a3016700807e080b54b0032cc83c00800b7ba04e6c81f8ae22e4014e080f977000ee8801208002390f8c6480200825b7d00073c803a08002512bbf6080540808675001578801272930c014c17fec40040080093515e5ec80240801e2b0036cc8014087d06500010c80060a1cc0003c074a68001c0820671000750801e,
  0x1d508005c08002870119f080049a1a18006608011a5001be48084080337f006c248014080a74d0004648012085f3db0002a88028137838005459883000140805bf3007a18802808005938216288014087383b00011080040801543000f18810e0800493678c6c80068584e0000608002e300812480a208003731f6f50806208449ed000424803097dc0c004823bc34008a2508e8007e08004070692ec88da0800dc922a538803e082c023000a7c802808002cf28a7fc801403188c00100800cfb016cd48024084c90300017480060805d5b0002d0803c14e5d8002c0725e00030080111517bd00801009126000200804a81000820809a25eeac002488a78400320800107087dc08036a3330c00040a16c4004208002959c6c7880440437c00058b986b0007208004c70139448014080136d005774801208225fd000160801c081c693001ab880c24beabc005808087c7006f0c8002,
  0x800649022ad880a209e5cc000c082c43500041c800a5350c800060e022c00200806e8900734c8006b51ce00010069d80001e5ecb540006080b9ad0008e8800c0f75600032a508cc001c080017f024b94800c6ab1ec0042083635b00004880360210540150080085d03264c809603783001b208007cf00280c80b40819a93000124804c08002bd0288e4826405fb2c02e408f360700001480e8633fcc003008000bf08000e512636d005a01c3680014080125f005b9080280800bfb045ba0800223db44002408000b50463c4806412e1b400140801a8706c6ac80428a932000d80c02b0001c0800a21622f388032080134f088fc4804808019790a2814801201e62000220800bb9009774800c0802a830026c4800e0803c3500cde88088b1adb800360800a6f004d3481a6080032b914420814a09347c06120800fa100e5e880a00803ee7000ee880260801933000d64800a,
  0x8058a30005e4805e2284b0000c01fe78001e0802033000fb4809608001df08002090348f1002c0800713a1c4288006080378d00067c8004080a32100303c80060800abd037de880680d9ca80090049358002e1707e4005008009f531f99c8028286d64001a08001cf01ea7880a008011151769e882f008178c3000d588052080799301a5748072080010708002e303abc102deabb4ac026e0801813000fd8804e604fec001a0cb8e800b40800607143f9080ba0811f4004c0800035080010d1d2be5004e0801ca50525788054080028112efa080440949195000028801c0478e000b0088c000012080143b000dc480240804f630006c480060800b23937868803c08687b50001d08018081c279000160801008363050002408008080050905d8f0805a0b7a6c003a087c651000078800e0803bd1022fb480be080003b08004cd111e71006e08a6a3300004c809a44346000f008000170800067b8140141be0802a1d00a7cc84e60ff3b801560a9a9c00d2,
  0x100003b0af9f8801201a88c0012100000708001eb4c22a1006c080da15002298800601ff44001208008e903f1988008080002515b788802a080d17d000364853e0800b6f001b7880e0081a0cf000148800401d190001e08057ef007d4c8044080be750030d4802847ecbc0012080099b003e28800208bffad00001480462b15380054080007f51bb8080440a6b88001c1a3c40000c06d578000c032490009c0852b73000168808cb55a4002100821d5b0005608010080700f00bd008060080035b020940802ac2eddc00060802383000c60800608014e701d28c801408008db2383e4804e080ae9d009ad081146ad138049c080002b080045509c8710032092c74004008001c900ddc4800cbf1c54004208004c10037508030080a6b5001cb08036080078b0024b48026943fb8011808001fd9c14b880846c56a0002a1419840008080285d003364803c386dc4004c4eb46c002c0800665003fdc8084,
  0x8016d9175f948036772a8000a276351400d0080c595000534801e25932000c00815d45000de0801a08403ff00008c80a884d8bc0204bf6e6400222873d0001e0454ec00660541c8005a08088ed00972c802605d5f800c40800287046080815e08079c900050c816e70e6580064b93160009870999000060851ee700002c802e444df80008061bf800e808036530481f8820ccac6300046279594001e0275e800909d6758003c080006104a13080261f3984001c17723400900800107012edc80b60800a57ad3f208010080f8f9000f00803cd77dc800a4080c0d90005c0802e0801d41015e6482600814e9d0000d4810e0552b800a208003130072c480cc080044f04f23482ca0601d80028284d780002033fa40052080971500bee0804808006c50070b080440a1e59300000880780295e801a416bfd00034,
  0x25980001e08009710051fc800e0800827009908808408004497b8ea0803c09639800709c9cd8009e08003a10063748022691cc8001201a22c001a9cae70000608065210010fc81004b57e402ee08003d129aa68804401a38000240818683000e98800a085cd6b00009c80067b9558008408599ad0001b08060080010d080013901c7d1004a0811fab00059c8598080138b0031a4802601b3400030ccd760002a0800fd90d659480160883cc300006080682cb7900046ad53d4000c0800577007a1c80208ea5cc001224f928005208035a10050048048080006704740c803208009a304c85080586e6940000202bbf400280882f7900006c804408043b504db7c80b409c5d40118084feaf0000cc80d806d9a401880820a2500079480344966bc0002784220003a08007510081548042d0cd8800380245a8000408040a305853080a4080007f367fa8807e,
  0x80026900e5f0809cce348800b8080044500a7e8832608004b10082f480420e01c800300805123001408800c11e22000300800089053600808e08004a9029ff4804408065a500589c800a0800bcb00379880540800c07004320806210ed340072043a98003a076164001a1cb130007c08020c3001968820001ca3800961aeaec003a2939b8001ad08fd4000c0800a8bc0227c8030080619300838c80840844267000154800c794704004e175bb000280801e2500b400800c029cb8003093f0a8004a06f9a40118080343700072c80380d442c007817e9cc003a081964300183083921dc07402da06f048000801cfe8006c21b810001608001b12ae07c80323d0ae00124d22da800121bf51c0050080567500042480160fc7c8003c08033c1002370801434daf800b208065ad01d93480622a81a00010,
  0x83c0cb00015c803877e354003c080022d0e101481f808417af000134814e2a7488002a08009fd0107ac80b4c845c400ea080044301fc38819e0800281019c748186100001f080009d1fcf8100f20813e3700017c801c1dc24400c8401dec003412ef94002033ac7c00d20381c80030080122301e3e880780444f800040945f000620855ebb00007481f208200c30003e8800c080586d005f30806604d47400b201dac002cc0800b6f0102b88010080059901bd0880381a1008002808039bb067728802c080197900e7b080120801e891a636c800a20d1380020dbab0800463b894400060800827098ee08018ad6670007e080399100db248054050acc0126056ac0022a080a1b7001dcc811808003d716a514802408a9d2f000054800c08057e500c06c802c08023e3006724803c024f1400be1ae650005a081d14001421d3e4005a9c4b800018,
  0xd7b200030083666700018080142967c8003a080025710bb34801402966c00301ebe34000c02d7e4005e095868002c0806113006bb0806603019c006cdc158400a61dafc0000e80d754002a0800239007b708012881834005e08042b502f91080aa080069da5339481fc0800d3f04d88c80020800bcb2e0de0874408101bd0002c88012084fda700010480040803e0501a2448030046b9c00020801f0f045728802208268870009b4800e0823209000ba88034083ca250000c0800e023194009008042f10008548012048760002201b27c0050bf6444002808023290065648012467958001a0829e130005448004080538100939c80600585b4000c080004908000c7190975001202a09000a408016a900119881c80601e8000608041bf037f348010080011b00fce4802a080d50d0018a88042080098900cf0c801e080007f0257e8805c080c2a7006400804e0800eb702bf94804c,
  0x81048d0003e48038c06a0c00d20325f000580800065073fe086da0396ec00e208016450010f8801a0807357012874801c024f24001a0815ae10004188070084cf57000168807808004b11b57d880122a77c4002008000b5080085301a825000a3186c00012080006b0800161074c7d000e080090700260080640801ebb005b9880240504f0001808021e50d6d408012080048b6b77a480540800b8d00d104803c7f09d4001457d17400103171e4000e1f3868001e08000d319487c8046080bf89000bd0802c08016090017a8800a5c47bc002a0800949d8e9108036080ab73003c84801447681c002e081681d0010e0804e090adf7000054807e081d6bf0000a88006071bec007808009f51276a480721e58c8009008000f1285408808408006a1073500800e0800107025784801008028c1000b7c83ae0365580354499d40007408093b300d6d8800408013570021308030c7857000320807fed0006648016,
  0x1b0fbc0030080986f001064800449b3fc012c6a9434054208029a1004210800caea80800460800167151ecc800873b8a40042167558007c2bf80000568517ac007803d484006cafb254000616778000280800cf10035108090080019100ed908038080188f0372e08042d54b0400ae060ec0003407d2f800cc080016145cfc0801447a0f80028098da8000e0803a31000d6480160537000050935da00082081e9d7000654802aa4b458002a09999c007e0a435800c217cdc40274106d9403b60800097080010d0f9f2102a01208600126097c4c00040482f40012080003d07ed38803c080027700af508008103ae000067c73e400222baf10000c0800d8d6efc58800208104cb0000f4802ac3aba0000408d206b000018801808015c5067b48803208a37d100004c804608174eb000138802a,
  0x9ae7000040806053025c0880320802a9d003e8c80280801a030108b481f443783c013008d3df500006c830e0831435000230825c0805a4d021df88062080025901b034803c0801c09025f3c80763ae7b0002c0802867076238810208017e1044564806a08005810607808020080395b0049c0801639adc40002088b10001c08002650adc8880260800617437ca48004ac0fd400180ca68c00c81b16b40022063780045e0a037b30000148052080045d01aa60809cc13c08001e11685c00240800d0f08229c800e06c4b8007017509802840800049056060822e7303540012080139d382660802808002a50168f080c00800679009cf080241db1e800140800f6709f620800a080012503e22c801403be5400640801bef000a2c807e2cd72000a408015cd006128802408001150359508040040cb00138351420001e56430c0102085337b00006080aa334204000c,
  0x11f61000020802a5f033a7c802a1a1dd800300344680018088dc8000605a7e4003c08ccd0700001480a2080130d0e0300804e0364ac003428176c000c8426c4007e03b9e800661145ac004e0a93800020080227f002840803c0804be5000d1880280971293000018802608077a70008fc803002062400067aad4000a0b4fa80000e0dfc0c005203624001bc2e3ae80024080008308000a73318010674080048100437880280800dff00f1f8800808068590002f8803c0800397054c408028036150005a08007b5004bb4804e224ee0008c077a0800160524f4000e01a0c0002e08000f108001cd05b98d004808002e702b02c8002080228501133080305e8590001218421400181b782c00120803215001b38801208005e7007364802851b904001e080011b0137b880364492bc001e08000b302fbe080060845edb00003c8032,
  0x8001cf36e6e880442e8e30008a0801d5d00206c80340804e9100237c800636127800aa080b327000f3480dc04413c01d608ba9000c008000b5a3a930830094feb001b0130ab0004e2d5d64000a080543b001260809c080063d003b28801208010c9063054802a08011a52500b0803c08a09b100004880c80833245000268803c0254f000240800641032fc880ac4cd8500032d7ecc40082080009d0a7b6880060808477002fdc800c0c777c00300800293043a04800208b99690000a0801e087e10900008c8018085ae4005e0cfc18000c08000f1050460801808000c507a4f0800608012c100272480ae0800abd003ac880cc08a6f000de191c3401680800191026a84808406d5cc018c0800185080095500a34504ca0800c61171f7080ae0801297004774801812a2ec002807985400020800b6f007b5080540b53b1f000008804c1504b000380681a0004e40f12c000a,
  0x2d6db400c408000d3080033508190d0048080316d000a748146080a58005a286fe40124080388f0004ec817a0811b150019988018080118108b5a88002080094f1220cc80300800f6b004e948028c794c4008c080445300255480781c324400ca31453800440810e1d0000e08046b7fa14003e5f71a80028080b1dd005238838c080173318997080ba0c34035000004800a0801021019c68805c080a4d1003d9080300607900004080019101acb8804e080002f0a17fc804806681c003208000e3af1468804c08016d90e1c6080020801c8d0239ec80f0080e1890007e4802a0dfa0802dc0eeff000be080817d0004a48104be2ee4003a083785b0000a8800608017951390ec802a080094d0a2eb8809608000b3035f348032080026b01fa18803c0800d3f002530803a0804e8501fc1480020804549014348804608127bb000654800e543e30005e0800053080035b05afe500200dbc040016080083f04b76880080800355023ed88040,
  0x2a7e4000c084e10d00040c801c446afc00480800107056d84801e080130d00c3188080080806500090880b20807dbf0002948050082899f00017c804e067558006a08007510e9eec804a987520000602584c0046027af8003008001d3080021d00ea19008a08000b304fac480aa08002336c7f00805e26c70c04dc134bac005e08000612d88b080060801a93000b94802a039990002c080015d052b3880040800d1f00147080a421bab80012915b2c001eae4a48004e08048f700d1e481fe08016bd0ee3d082706b87f0002e1466f4001a08633290001a08040080001d08cb2080141fb24800283f5dd8002c080026b0ea530801608015c5003f248030080a3790019d4809c08132cd000204800608025f901cbc080ce092af4002a76bcb0000a080170f01611c803208002f50a3eb88094080f941002fd082f675c6bc009a084b1001200811d65000690802c124298001e,
  0x80518f000d5c800e08006650bf170804601d2140018154ddc002009322400780800209080027700a85d404e0800955069f68801608000b5080015d034135008608006ad1c9db0802e0993cc006c121adc0068691b140024500b240078adc5fc00100800a972d46ec804a341900012c080fd0f001778823208000472013548080080156500392c830618f5f8017408000614267f0802e024e6400da22b5c0001008360d10002a080b459c3b800382477c8002874c4a8002a080015b026334805a080022d03519080266077b400360800239cf59d8803c08031a901e4c08082080006104efcc806c0800a6f38fb7480c00393840072080097709708080d25a3abc003c080151f067b3c80d408057d3000334804082a484002c0d2f34000c3d1a1c00540800265300664806a0805c39004650803e08004550aefdc80a60399780020080951700192881de3cb6040284,
  0x51270000141b2768002a0921e8f00002c80100803067002c1c8018080051b0695f4801a08001c948ca0080100800463007c20c03c309d3800385980a8003008003e5013918800c4aa3800046080586f02376c8062080277700d670804c59a79800540800fad1ac670801e197b2c003e5723f8006611258c004c0950b8100000c803286983000221ce03c004e08039e5000690802604297400481152ec00120a21e27000010813c080a9fd000af881f808003f51a5038800e080654d00d18486240837c9f0000c4808a08007cd20bf30801c9733f8002c08015bb2857a0800408018a70179b8801408052610010f0804641f7cc001801df94004e100003b76cde880261eeb6c00060bd2c0006c0802a65086dc8804e08000a70800427031f9d0028100a04003e0802527076f008010080051700a7a0808c0876f8005a0800ce54cb0f480c405d21c0032ae6ce8002e,
  0x648f0401aa0884c31000028803052952800420800c770167e48010247c1400c60379c8000c0800335005be0804822a3700008080281f043300803a080d085004f2c803c0801c330da25c804a0d8e80005a1af47c0006080bef9009a4080102465a000240800ffd1bedd8802a0801d5d05d54c8042080059502088080680a0210005808000c703fc008156080189b068034815e363c0800be0806a8d001cec85a2080092f007958802406b530001c08000d308007bb0187c90002080043f08004a30081c5001c08949c003694ca1000140a12287000008807008050fb0054188008b3c2a8011e4c770c001a080267b0013a88010080a62500d368800e0ceda40004108834000e0800989038048803401eea0001a08005090c2eac8036080017b080021d0ad9c1001c0802a89001d58802a0804bf70013a4800808013d51e5684802a01d21001fe088441f00004c82800818f9d0003b4851e081fd4b000178804c,
  0x8001af043f7080d20800ae590dfb48082082a3850000a880560807c190034dc802e04a880003239bd7c002a080197901b7e88012c02b64000a080035baa4ab0c0140806d8000410002f902a1e080260b843c0094081ccb10008348012138e5801080815da9003018802008002ef0119d880303846080016080871d011d6c80620801505331c48808208013d90045fc85000803c2906b39c8034099c6c00a8b74164001a8b9e68013817b0d800040807fed007a40804208023ef0814d4801e0fd200010808015b50170d080d80800e59054240808c474ed800048cd7e000380857241000050803c320488003c08003a134db408018080146b00491080185ce4e0002a080232707c664802a08014e3009518801c080346900078080140804855014668803608000fb08001cf012dc5001201e1d8000a080004308000df080c4d001a776980007808005f309089080840809a5700a11881fe080e39f004dbc81f8,
  0x8014e30057fc801e080337300f8b88054a0ea2000300801e2b004b00800cb339580042080431f05088c807202a180008a080035500d3a4803c08005cf02aa4480860731f8003a1ea6740002094f90004004b3f0004a08019cf0050d4834808029e305899c803c08007cf0067c4838a0800337228040800c01e11800220800b510cb2a480bc02d5240088080183b00633c80326324e80064080275f000630802a080010128f104801e08000bf08001192ede2100189ecc100018080008b08000d30c3841006603d6bc001832718c00060804f3f000708802a026cc4004e0ccc18003c08012fd0013b0802c3498f8002e08003a92b42ec802629f030004618c33c002408964c700006c818c0800685003ffc803c08015652dcabc80020a8f3ff000008800609dd84002a1f4cf8062e4184340014748954001c0805ea5001644810208024fb00c888801401f8a00078,
  0x152f30001c08001610f71288014c76e70009c0800d690766a880343000003d7f910803637b21c0012080259f009000801e02d48c0096027be8001e08005ad02fab480080809df100017c80a2080ff71002578806c08023ad0c5d50802889ce200078080078dc5c3d0805a1114bc019e0801a05000900804e080ad5f002514833c6f516c0234082490700023481200800c070db0b4810e029598005c08007ed001cf0808208026dd0261e4807808002dd664dac800e08018d10017e08042809524000608005b3004e70803608003b9081104800608008f50024688012080491f00097c804205ac500004701658000e076a44003008346910001548004921da4004a080203301c7b080de08010f313d77480462c332800fe424cdc052e1f7ed0003c08000bf305c78801c0800e9b43d040805c28afc8012421f9c000320800a8505c8ac800602e0f0004008005fb076e908006,
  0x60c5f4002c08002f90800bc803c083715d000164817208019cf058758825a08006a131978c808e0f90780024049f80006e080312d0897048006081023d0004a8803a06263400780800ffd002c34805c080f9110006d4804c25a90400980374fc0136080023301393880c60803ad50025bc8012084d61d0003788036097583d00000c8002534428001e9735a40006b44a6000c60800ad900ea6480060c98c8000a0804a2300a98c80080803acd0120bc800a0802ae3000810801a185b8400061a6f50000408077a70004988050081275b000d2880069214e4009c08002bd43fae480780800cb51e385480d6080040f03df388036080671f00915c8036026a9000560800c4100b45c808208238fd000e4086e608004c15ede94819e6abb68000a08000a3a94b5c803208052150070c08034080006d0dc0c88020080787900a418802a088e253000094801007deec000c328dac001e1d81d00020,
  0x1e5a8401400793ac012c0800f5901fa0c80964aa1d00300027470002208660a700015c810a0802ea3004df880780802d89002e1880360c9c44005e027720005408004ff004668801403f19002100810e8f000230801c69352800ba27f84c0030081a78500204c8012080004f032dc0801408070c300c878805208e08c002a070aa0006208000bf668fbc800c3b3944005408044ab00b71480282b69ec00065ea1c0001202cfdc005a08004cd162888806c080023908003f500a051001e080b713000b7c85ae710378003c0824445000800801008003c700456080360826b99000114801a3e60c0002808005f3483ff0802c080020b675bc88018080074f06e79880040800241040260804203cc240048080049d04bce4803c08001072042ac80020801c4b003730800a08001c1080059f00b035001a871b28002486c14000ea44afdc000a8b4b6800020805bb10205e48004,
  0x8291650007488042086967300013c809c0800665002c3c8042b69338004608000670ce69480a808002a500ff9c80549828b40128090805500004c81960802ed3007b78824c084ef0b0000c0801a53216c001e08098c30003b0803601f93400340e9d3c00120800eb911bf38800203f394008a08001f38674c08010081c8050007208048acf8f0006817be40001c0801acf1289b880bc08002830cf850800a03512400b473f5b40002080021d03a19080480805f6500038080ea080124100a33c824609466000967446f401440806719014084821008938400a2080003d33fc588018024c680016080009d08000c1021625007208010e7004008801e05cc1c0030080002523073c8008044aac005e4b2e2000060802c3900ce048008b0977c01d80807ed30016bc803c16c9d400bc03b17c000a0e541000200232d00052080103d4183748066080cac9000ea080c6,
  0x8004a3085f5c8048080c5750033b480020801b9108beb0802808003ad257ee080c80800757d3573080f00fb69001720800935a2ba3c805401cf7400660803f65041d4880440801b6b1c123080164412f400a208000530799208128092ab003b208045d900045c8024139e6c0014080179b00b91480842de89c001c59660400080d1dc4004c595cd4006c08000a308001a32b4b750020083073d0003948004b216f4000e0800a63002998803c08df90f000020801c0800be91f8588803e52874c001c0298ec00c8080b5af000154801c08316570001d4804a16959800b2111d2c02fcc2a09401ae123a200030080033510ed8080260800e5900413c8054ccd4fc00404fd46c001a0817d0b0005d880d0082543f000768815cb29f80006609ce28700000c81040857abd000044803a080005908000f14cb6490080077be8002a72df9400181cf25c003cc7291c0012,
  0x800d4f724fc080042378e8001408051e3001eb080280800377901d4080421436c4000e08005571427208060082feeb0000a08018023e7005a6080305501bf4480ee17593800d40e0ce0009a08001990800373010d950008080512300e32c8042229fa800ac080410b0083408002080085f04c22c80940800bcf043044803c080013301edd4800e402280001808002f900c7d0801e0800745035ca4804001e75c011408001070780cc803608004d500bd0080f888dc9000220800607008a548026082c70d00008080161999440012164f10003005efb0000e0604ac00880800053519a8c84d059164402587aef9c01b60800a9fc3def8811a734a8c001ca1ca0c004a052118000a080013379517480080803b2d000a1c800a024cf000780800e2136684080442b4878003a33531c001a0803c43065cf08010043ad0000e080e41700032c801c080175d001164806c,
  0x2d88000280800a5702e2f080600e30100020326b30009a78e82c000eb33aa0007010000351fc20080180d4d90004e020514000c08005990a1a0c8050080009708001f303f3d505a0080659301315c8222cb21680040080003b045228800e20621c002208053db000d08808a080599f0017ac8020080037119226c803c3d21fc0034034704000608a2575000078800c9645c00120375780002a080406d018e94801e080003b08001a36a0a710084080179b013968803260deec00580801ab900c5f480020800c11001cd0804008051a10003f080b60800a7b03df7c8046080001111a648803c08023d503ba60803608017e1002b448024084dee100003c804e0805f63018570805031697000820801cb50072fc8176086c0001360822a090000cc82c408001e70482c480260801051001e4080280215d000240808ad10016c880360800529015b34800608715c7000030800e080cd2500092c800a15c1800020,
  0x80010d03201c8018080025f00aecc80020802543008e30801c082113700049880140825bd300029081120c6894027c67b3b400420808a7700369080243800003ae625880a408008a5003b0080ae0be3540024073114002e080077901590080089e38d000340800a6303fc78802619411c001808034630012a481b689fda004800387e0000c0801a17004b5880069c3c2c003402a0fc003e1ec9f80004080004fc843f080480800eb7038400801e96a62c0002080ef71005e40803408017230034688006080047f9cfdec80b407263c0032045380001615483c0030c70fec010208006b9352770817c080fd55002888820808008c300538882c0080125f00dd0880120cf5e4001e08701f90000c880900b1ebff0000088088d05a9800860809aff0001e4803a08000533de1f8800814fe8800527a648400925ba080002e08007cd007dac80e40f159c006e,
  0x25d600040080686301eba080420802a4f006f9c802408006d92e80b4806208001c9080020b03f5b1000c080410900045880060803d43037ce4800abdb5c800a808001151482a880d2080158f004884800608258850000d8804e05fc04003014fdfc00360c19b000060800649006f54805a5a7ad0000c032148002a030024001e084f4cb000048800808031b10330888016080fe9f001674804e08270c1000090815c0803c650227b880f04f30f801380800191076f3880de20e9ec02cca67f84004808029bf018f4480480801b310662a4802e080125300a84881047387f001920809751003f1c803a080e0350016088066039a8c00086c79c4003a08002510368b8801a6bafdc002209cb70001408042e30018e8801e1c6954003c0801a4d0011a480a2411d100022639f6c00b00691f401240800f954e699c80380856e6f00028c805e144f4804940284900046,
  0x8005d50064d4802403c51c001a080283f01a42880400ae378000601c50c005a084cbd9000078806665e4f4001a080086906c0688028080d973000108801e3aff7400540800b11003114809c098f7c00b438253c03a407c5c400540572e40042026200007c0800241b1fd68801e08027d107122c800e55af30014208004271a564481ee83951000240800a7f4328a880040800137047a00806e0573ec003a0228f0000284ae64004e0801d41003790802801bcc0005601d3cc002e0877665000048808c0800e9b25a6e08010080019100e880800c081eb15000df88006080204700a404803e064fa00078080110500f5f0800a26ceec01d6080013908ac5083de0c3514021c080166f14a88480720829bff0000588046240684004408079b70069a4801608031ff02e7b88012080028710af1c805608008f500fb4880401315980006c4e81c006e,
  0xbd150005a01cee400082d43f400060beb80006008000970f6f40803408000fb74f17881aa5f667c051e0227080018080254f02574880464ac88c0020100000d43903c807208139db0019888018080403f004e08802a2ce4a4003667f1c80192056a7c00c0080cdd30002d480340c62c4001e44b770009c080015108004a302ed890018080271700bad880240801ee30096008014b77ac800043eb05000120a70f4004209eb4cb00001880a20c4e3c00020800b2d0847a080166055bc000e0802f27002708800c080232f08a980804e0ff394005225a940001e0847dc500003c814a08347cb0002d080f20805c0f009e5483b4076264009603b308020a080035508005650049dd0046080058f0c2c288006080e7490004d4800e0ec6500058083b80006e08120f50003d480300802209067a1480280ad1f3300000c80180213e400120800871001fe0804e,
  0x822291000a80806e080644900528480485600a4001273445000221d69f4003e12d750027a080015d080046902d33d003ec73e4002dc0803a870291b8803c08007c905f1b0815c08027e3006928801e39ecfc0016080048b00fab0803c080002b080011bc91459003208205b10010b4800c08028d5000db480121f0858000a01d1e400a20801273064b0080961f565400140846ce50001e480580805bc900320480420cad58004a997cb4004e0800883015f688094d5d6200006031f2c003009dc2c003208031db00f770828c080444503ad8881b2080082300859c82160968a8013e0800d79009e5c809a08001f72358d880320801a3f01bb74804698ea880036080258100ad4c8002089e29f0000c8809408003a10ca4d0805c0800ae7002a588096085ed7d00024480163d5de001140833c95000198803208140530022e48010026eec002c03825400640800eb707b6b48078080307901db74802a,
  0xf83ac01c8345c9c004e08001a3011a908002080bc1d00a384802a080b22d000268801024124800500505d8002a42be54001608025f9080b9880260825ebf0000dc802a0801615007bc8801008479890001c8802c5a608000065207bc000c08009eb006be4801e080061f0eb1e0808a17c1d40022080260f001128800808001a504f2b880120601b40006080028103800880240804d0f002bc0801c08007f7003288811a080097100486c80540aa547100000c801208001d31bbd7880420800ac102fb14803802cffc0072921a70000c058958001c0623a0007835b3b00074080101f0030c8825e080ada500017c811208008cb020fe8800e27bbb401b008032f901061c807608172490000c080ce08024850007f48148b0408400de01aa4800e4027f90000801ea00000c0800161014428804c085ac830000308048083916d0003c0804e10554c00ae404c880024,
  0x8032750038d0801e0800ab55cc42480025b9c30000408054eb000e588024080006b08002a10249010002080006708000c52feead003402199c002c080062f019b1c800665d370002264518c00680807a11001ce48012db8698001808009a905ea48800a099bd8100000c801a6de9800004073c98000e18d5340036080d7210015d080ba0806c730002cc8036080100f00643080a809434000de0833f8300068c81b008013f90f53bc855e0a61c8008408090370031608022236c4c001e073f20002c03ad48001008000b308000b544ab29000e18b14c0090039fec002e080fef30005d0807a08016750017fc805207d2c80030328cc8001e080649300452480360802af1060c3080240801367000e88803609779400360800119043050803626aa14006208000ad1e62208016100034701d6f4801a08010a3065000809c1b7e080082a9c4ac01140857f7d00003c861a089c9250000388106,
  0x80edd7001ee480060433c800540800f6b0018008014081fc27000358800444e77000380800e5d013c60804e162b5c000a081cfbd00117080741abc780132080c59f00261480720808423000380800a11bb54000e085aa5b00013080700342f000322ecabc005a5fb8680046080010f06b06480260800eed05a08081c808024170019d0830c086f7802dc06da6000ae369de400220800139022980800c0892a7f00007880141a6e4001300802e19005a60803608818510000e480487043c4004e11920800424251b400381559b4003c04cb1c002208001d30ad718806208052c7011f2c801e080ba7900788880822b9fd4001e0801e71044ad8802a0a200c0018296b14000c080132d010b6c80e01c80bc001c298ecc002a080033d27a590801802bbc00002080931900053c80e80f68f404681d4174026a632cb8021c,
  0x54e1d000a808a91290000808070080003ddb432080e6a2b15c007c0361a400a208011ab01060880200802033136bf8830c08459fb00004082b8030650002e07a1cc006c080416b00d7348024080164500270c802a08011d7013b00803c080f8630057a88050083286900057880a0066a0800260265e400040874fe10000248042085026f000030801e4480bc0042080594b0003f08036080ae49008f4c803e271d9800ae45abd4001008001a3056004802a1a0f28001e08005ab04bbc480380a894c002e08001f3637dd0803050c0100026080112752d4c480708f3a9c006e080008302c9f882eeab3acc01de0d2690003024015000360800df30032f480080800c2f00b2fc829204347002700800a3900189080120800d69729ad48008b673ec000a082b9c30000a880360802ed30029dc80240803a5104bda4801a083e9b90002c0800a081c21700024c803808276c0004,
  0x8108430001288030148048001808003a905ec48801008010af20faa880660801df900ce4c8006024210001e0618cc00606a9d040078cac6bc000e17c4c8001607edec002c080001f08000716a69b5007c0bcff4000e0808fb300bc508060080022341d0d0803408336bb000618803e0d814c00160803121000d8080b008000b343c2e0800c0807357001e08801e100003505dd6481a282a028006808057070127a880180815a1f00026880520801c8d0014648036181b78005408080ad0058b0814c08011810166e881240303f002606ecad0009436a57800e6080160f014c8480ae0884ce3000020806c080006b08000c129dc69005208038e1035a9c802024428c000608070bb0002a88004065610004201d31c00080801ea10121f480ca08072d7000708803201f9dc000408061570071c480787a109c005a29f448003004612800842644b0001e3557340032,
  0x52318005808060730046f8807a080496d007c6c828002a5ac01c201bcf0010806a6e002827b30540072544c68004e080006b08009050260c5003e0800fa1470f20801208038d706e2f48016080121d02bad08008162a40000608008834be3cc802a941ba0001208009fd0074ec800408454b700018c810a021fa0003442c40800b66fda44002a08013df000b98815a0807b370006cc82d00807f1900549c800e087218008a0544b40316083621100013880080801fb50300e880220800bcb003e4c803823d0d4005408d8a4000403449400504ece84000a08002ab1498e0801a0804b1f01d20c80100800dd31e7134804817bc1400440484040090d33d740060171f4c0018080258101d1d4803608073ab0005a8806608039a703157480901bdef400180801345027e9c800a4f61e800b65cef5402c408218dd0005a4805208001910130b085fc,
  0x800bcb001364820408ccbe700003482882c1ed404c00800e4b028e3c801a0804fdb0021808040080bed9001800800c06d1280036056afc003808000970eca0480360803cb5001be0801c39bbc800120804bbf02ca9c80080b386400060803607001c5880040801b650265e0803208075b900052480100804801010e9c802c77e844000c08079af00024480040819fd3000aec804e28816800620800bf500238c80464bfe880054080f8ef0003f08060082dc4d0004b0811608163c7000cf480ae1a0d680016080103d576a448342080049301162883e0081c2670003e8804601eb7c002008004430877f480780b5c64001c0b0e14005a08018f5070530804403b9a80010080048b033c1880140345e000300800a1310dc008136399dd40102081e700014080006d021fe88046100000b1e08ac800e08046df00f5c0801c08094b500ce58800c08004b110b270800808010f1005ba0806c45a2680018,
  0x3e18a804de08008f9018a74802008001f3080075500763d00a6080028d00a0e0807208000a708003ad01563d00560805e9f001070802e433584004476e194007e0800f6b00155080340801849009a388054088560002c315a18009c0543b000100800067080006b467491003c081da9500007880267fd4bc003668c0c0001c08007bb009ee8800233379c002a0801a7d12e930802e081103b00470480c0080599900627c815c6a3ac4000c40c35c06f61015680006080044f080055d00a80d00020800d8b78c428800c08123eb0001f0802eaf4ed400080db944001e701cd8008408169fd000640802a08057a100034480240fbb9c001e08006a1127d188010080047f36ac08801a0c8ce4005a33dba0006c081ae030009c8804613d8ec006e08000c75c49e0802a08002e300f6a480ac0870117000024800608044230074e880328640bc00708e87bc002c3bb534004008001f70476348140,
  0x80010f08001b705ceb9000a0806bbd00092480260818307000fe8802408002650800745007ff1005e045924052e08009f761f36881d008008050040b8800c08024850006e0802a6e8ba4006008005ad0e698c80040810399000d4480e67b101800960801d4b00181c800681b0c000248a690800061fd0ec0046080743900e6a0804408016f920c8b8809a06b9940012080007108000fb265981006c0800713a52d48801804ce4800245dfb7003b608002f50ce15c812c082ce010003c484960800409080044f0087c10078080033d0a2e10800808001371282c0801c080006b4603c8803606f81c00600800b1500e604800e08569b70001c080480801ee305fab0801213c6fc001612c120000e0801981020264803cc9fb9c007008029d5010cd4801e080039702ba70805c08004494b4a48800c0815db70027e080042a1f3800c0080a6f10007088012080080f0480fc8048080c77f0092f48002080015d024da08070080051b176f4081f208019ab019c74807a,
  0x8ef488000e0804f6d01a8fc800a472b780056b6857c002e080150502004080c805f110001803ce80007c04be2800087724780040080074b0029e880360817d1900053480b6080166d0046a081ce048a24038e0800107023568801a08034d300a8048366045cf8000608028bb066374804c08000bf0453e480f208c0853000020802e0812b990009cc802c03295c0028081c47700011480020802d9d00a948801c0800a9301962080300800f1701914080969cc00c00020585100066d21c2400220800a4904aa008006147234001e085942b00019881400804429025cb881e608007270033f482ac0d4654007808001cd2003e480b40cada401bc020f84005e0800469004de88014118ca0001c01b738004808003730278b880243684f0004808003f54329c080900801619008220806c031ea80048036348003c08156a90006c0806201d75c0012,
  0xbb70f0000614f9ec0052080010108002c50c5881001415a898001602b6a40012082bed3000768801e073674004416817c007c080269f004f2c800e385910005e2688fc00780c2fac01c89d9e84000e080006504967882ce084f07b00003c802c0807ef70061c4823e01db98005008069c5021c38801e0801fff065494802224ec88006608000bf018c0c800e0800515024b208006359cd4007c048c6c003e08005950e83a080ae08034bb001ba480a80dfe3400343ce73c004e311df000300a023001d61f78cc0280ac1f34000e0802a5f05c7f88144080064d1a8180802408007cd0dcc48804c08cbe000300b454000ba0bf1cc000608000e510914080180bb770000810778002fe6aa73c0024087547f00005480601c4904003004a49c001e0805297000c60807e080010f080050900ff8500080800577157054802e,
  0x96c50001c01f0f800b40803745010e9080800800047036dd0800a8da824000e01eda0001005c580003208006fd008c1481865d629000ea45643c05da0e8db8000c081e6d90002108030080004f1455308014025628001c08123d9000e10801e0800cf100198c8018b32cec0014080b4670008bc809a08000b312ca9880600800cf7281cb880440b7620000c48a7a800100c3528004e080003d071154802a08031c7007d28804a698d3400046c87cc001e0801bef003ba0800e046cac012a12cff000020800b1501fa2480f05eb69401fc080017b08007e100daad00140202c4005e0802c690007b080302e839000c6025d6402de080e69500095881cc08118fd000450801410d4f800540803a270015a0802210000170b3ba480f60ef2500020080087126cd70800a0b43840002080026b00855880ba080139d001d5481a80be1dc00f2,
  0x89b2cf000060801e0800fb505651480380a702400600800f29030f6480ae080123100378883d0080015d8ff7a8803008e22a900004880240800c730137108090080144508c61082c6080451300067480520803f3700c6008056080d7cb00094c8046080025919c0088014080014b0891208082037f1400621369b8003c5717e000b40358a8007e22c0c4003a080089b020da8800c72e190002c062f18000408006fd004ef080020801f0f02c28480047ef8ac003208014b10b3260808808026150707708042021e9400ea08008bf0078488026080f79f000494802808526f30000fc83d4029d44001c90caa4001e043f80005408107630002e881dc08623f30000a0801608092cb001f1480a208014bd10b150803808010c1009c408054081e2ef0004588030085dddf0000b8801e08011e700f9d4802a31c13800400802e7900220880140d8a000048080003d08000439bde31008201c94400541e552c00aa,
  0x800c5b0036cc84644a431400160811abb000ab0803808003c70d2be0801c0981763000018803c0819d27001a70807a0800c91070e7c8022938da800260a529c0058080b08d000b0480260829e79000310801008057d102b9b08042080d3a500056480680c519400b82de25c003808016e5059464802e0a6a40001471f638000408025b10209d0805a036a2c02069205d001f20528140028080258d08954480080856d55000094806608007bb0274c0801e059efc00286a773c002a0800bdd4bca20808a08094670004ec80c0ca767c009c0804b1300b9f4819a08001a3080021d02f1e10258ad5f10000608d07400280802c81018ef48024064dac004e0804d05000d50803608003590800599007e9d0110495004003c39c604000a0801ab90f3e28812c2f718000b02e72a0001639ae0c00320245b0007806986000580698700030080007108000c73e61f10018,
  0x1ce76000c61f663c021c08128e30009f480062bd5300012077b94008413dc6c000a08052150009f08006080072701020c813e080002b08004450b4979000c0800a7bb0f130801208355990006b4802a04dd7800080dd648004608005fb01698c801e118da0001e0238a40036085fc8003265e504005805c10c022a0a3f1190000108256080014b03d76480d81baa0401da08000e3080022d10a281017a0800acf0029f4800c080009508000bf3160a5004e081a5ed0021488002d46cbc002408005cf61e094805408090310070dc8016024f48002c080022308005f3008c21010e08046d5000a6c800c7cc84c00301dd69400102bf104006208005ab0800727002a99004802eef8004c11db40000e03ca94001805776c002a01f5e000822c220c00960801183003cf080260806869004ebc8024cebb04002802c76c0056080d60f00032080a203babc040c,
  0x23380001e080e615000e3c801608018d10093188008080467f00045880880814287000dc8801e0801a35006fb480a4084d335000164804801b44c0082af78200026140aac004608001df0140e880663fedfc001a080006516cfd88004080d74d000c0080180800a1f0019b0800e0804bcb007144801001c2e4002a08072770012c0805a078654000201e328006408073f30174c0805a080dfc700087c8006106500002c057988002e01cddc008402c574001e01f518003609e3dc00f612273000180800611931f80802c080411504de8881f60800eed6d11cc81da0499c8001e2edc94000e0ad1d0001001d4300044057f380012c2ccd400540aadf4001e0804bf7008680804608112c0092020350019c0908e80044da40d0014e080170f0045e4808c0803437058a4481000800e5d04ef84800c4a59a40152,
  0x803167037c50805c0847dcb0002f8805a0888f7b000064840e080fe9f00203880601bbd28005a03d5bc001008039fb000474800c85830c0030086608b00012c800c08033a306fbf480420820509000120810e080028d02bddc801a1ca63000b80800b5d01d5e08090081497b000180805a080059f03ae24825e0800065080024b038851007a08e9f51000014802208034a5006a088032081259f0003ec800408006df10fbfc807a5999a802b6080017b0d604480300906e400aa08002d708007550063c9001c08002cf4709a0804e111dd40042c90600002608335ab000704807e254d98002203015c0002080042d00c3b080120ba32c001e17495000a808011fb0a12c082ee0834ea70002e480360830e6500014882520800653027e7480f6084eb170000f8801c026010007808b4400032077974001609a230004208006a108006b9003805003c0807063001554808a0d91a000cc0802b3f01453880a80afde8005c,
  0x90f6eb000054800e0800b9b0682a88004162db0002608c71c00180812f490000ec800605fb1800522a68ac00bc76599400308f70f4003c054734003661862800460801c8d0333548006080b8cd0098108036080484701a634804e08003b3003f48803e08082b1000fac82a608017770242c0803445532800300c9798000c080366106c0608008a01db000b80461a0010e084405f00018c8428080843b0009a48016080049d2041088014089d4050000a0801e1ec74c0094080020900ae6c80c00807a270009248002082aa19000698801002c3e800ae0a6fbdb00000c801a036ef8002a080016f4d434c8012b98af0000a08000e5080023301152d0066080017f09aa10806208022e1002fcc8004032ed4006c2206140048080122b065f34800c08002bd01a84482369e53b8001c0800acf00f5408032080048b0035b480420800959093608801208000b301c83481020800295c9829080d0,
  0x81b9fb0002e480284a9b74000e08003b302ecd8801808002f506dce8800a080094d0040d4800c0800935007e548048080267b015564805608001617061e0802265d8c4005a08012310202c883680800b29681ff8829808004d5006528801ab42f740046080037136da8880740cfd000054080246b021a58807205bffc002a0800b570037a080d0080f847000a8080c202d394001e080015b03d24080e408000c705c55881202dc1780022523c5c000c58bb04000e0a1bc000705ba5e00032039e54000ab89188006c093ce7700003080363745140002080461302e5a0800416060800360e0a54005a080015100cb2880261249f4007c08009712fb344805608003fd004e98800a08002ab00567c81982054ac00fc19c92c02462dccc00056563c5c0106080006715c5e8832c01f570010c03f4f8003c01d6a000200808d410004a08016,
  0x1d0e8012008247850003a8804e04d814008a0802aeb007308804a08012473ae61c802e0802ce3013068801a8eabdc004602cb38000808006a10b0e48801c99d1d0002c09cc6f70000088060082ea510002a8803a03c204001a02a1d0001e282884005401e19c002e032fd0008a08006d902a834807a080c88f001708801208003df03f94c80de0808a4100117880460655d40038076afc000c6b389400f60807895000808822808000710387e881b608151c300282482a0644b3c00820801feb0868f88032080569b02128c80160cd4b8002608001b7080041901f07d000a08329e1000078802a08007ed0ce72480147035040046083de85000090804e03f6240072081dcb7000e708074082078000a09e37c005a080005305dc00809e800a7400ca08013c30069f080660a6bb8900000c806e2494b800b4022a2000fa597ffc000c5c4e340038,
  0x3b4fc00cc058ca4004208007e109a65080ea03945c001208014b701474880560803d1b000a24818623d9a0005212870c00261fb61000040803af3001848803c08005db080065b003f91000808068ff009a60806408035e70730c8802a08009adc573fc809c0800dbd17dc9c804a186098000acae30c004808099f100a59c80b43e83bc051e080062301e790804cde1f9800b4082823d0006908012083729700011480560800265133d2080ae0800bb701e914802208004c176e84080aa086d0b70001fc80c4080004712b36480140ec47c00280800851064f74803208004490119d8801808010c10015388064080108715669080962148fc001e0801d4b00cd688006137d6c0050080172700325c803422d72400020801ac90060b080483876800082aced8c003203e3f801540818b9900009083ec08001df01ded8839408343e500045080080800f2501fe20800a61890c000808da0a50000148022,
  0x83f92f00047c8018053c540076081e8b90002d080320e8ea40004080421f0132248072080178d03324080860c4c8e700000480340325bc00240806a3700d6ec80480b59a401e6089a603000018805a0808b090004bc80180326340014048b5400600800c250021bc80187f666c0006051ce0003c01f768010015ef88034e2938bc01e0080019108002f9045aed005c080b8670018ac804e7a04b800123b66240036080280d000a48804818a3780018080189d002bd8814e08006850442a4803e080052f02cbd080f00800377041b30801008000ad080040703b0110030080a3790039f0805a65dbac00420802bbd0007388014276490006008012b30248b0807c132948001e6b0844004201c81801220802519005d5c8072033970006403f738005045f428001c080094d011b5082060471bc0348b811a4004e055838000c0512c0000a,
  0x17448000261cf08400220808a0b000ed0802608001cd091c84803c080065500836c80060219a00010080004908001190d740100a4080443f0134c8806a0830727000084802c08a985f00002c804008028070bdc24800c4a7fb4003808002090bd39480120804b1f00d420802842a7d00020073730000c01f9b800600cae0800c4071730007408d38802b60805e490002648384030b3400720338d0003e46e8bc009097feec00301938ac000a08000670b38208056053894000c0802eb109205480280ac29c00020806817000dd88136080142100203481883f20240108081716d0005e4802e08080ff004b608032043f4c0076d422300098c4bf20003a02697c00120809401005b68802605256400fc040c7c02ce0801e4d0059b882960ac06c003a0800af301b678802a0800ab5001914800e5527a80010a40da80026,
  0x1d79cc00060b58f0001a0ce73c900000482700800bdd212aec81620800e3b006d2880420801efd00a32481e00800347067c348084085b58500026c801c0980c400600824cfb000174801808001150800185025975001408386c500022c800a0ac938002a0801e2b0ef31c801e069708004e0801e7108fc348056080007f0e707080880802c2f087780802a0804aef0050f48276080f2330051c0809e08c609500008c80660818253000998802a1c2fac00b2220080000c08001bb4a749880860860c7d000274805a20d1d80142dabbb4001e0803d0d04bac88014100004305bcc0802a0964b400661ae2e000220800295439e84807208d6ddb0000188056085f58b00019c81420b0388023c0496d0007008001af2d0750804405ec88015a088dac04520a29f33000010806a8b8864003c460e2400120808c6f0002a080062ffcdc00260c17a80010802a5800180de2e8003c,
  0x801807007638804e080001108003f11ceef5003233231801c6080371b02780481aa0412f800f008007c329d2b88018080014b0ec9588050080009708002ab03683900187e59d8006a085ae8100009c804e0800a61018738803808000670bd8d8804808a598008a080a5a700861480ea080042707d740830008002a50800371018ec1003a0800a85007bb480489ee29c0044080013701594c803444396400140805047000884802a27dbb000644994880006148be400543ccffc00920dc6f0051a065e4400120812c13000828800610d2bc007224ffd8000604193400560816abf00095080105842b000022811c4006c0800d0f076534805a08000b37fa80080542ae0c80010080356501eca880cc060a2001ee469f64002a0800cb300703080701690b00008080239502eb808016080156b000aa480260800ce3002a5880902e0088005e0204b4000c12735c000c,
  0x80bef3000358804e0800e59031c0480fa166cc8022a0806109006aac813c08408a70000b48030031b54005a0802b7b0036a88018043cc8005001d758006c475c7002100c6f1001ea62903400e088e4fc006a080a3d5000198801e100006151e5a4802a04e408002c08006792450008010082f0750001e080360d7994002c080011b080048102465d001827dfc400ba08739eb000098805e56d39c00240251dc002401a06401160802c69002200818642b72c00420803cdd000c70819008001b10aa8b080c0080048b003750802c3b76c800ba898e74019808c96b9000034804c07b98401b80576bc00280800281080041b014fad004a01c5b800060c4c521000004801004d88c0002080632f00d5b8801c23118000900eb5600030081a4e3000600803e08057d30002a4802e08021e5006b58814a03b5ec000e080002f05fcc8807e0361b40052,
  0x2a330000608152bf002ff4800e061438007e08001a31a015c8024080a5d900a31c80040828ea90000fc8018047dcc007a0800f0d689b18804202aae4003608000fb080068500f92900a608086c3000384805405f5440456080085d00d0c8815c08ed1000d808005e7143be0800eb162740070092ae5f00000c8006080035b004a888020390208001c080007f03b2e0809e0808c170075d4804208092b900a16080e20a46dc00960800eb103f9308050080010f08003f103a75100660806b59005ca480280456cc000208aa0350000708060085431f00005080360930f40010080582d000b04806e03e28800a20802263000b5c80b2030660017c06f8d802880208b80090080089b00378880d295279c001002874c002c080095507ec94800c08009d900da74803a36ea3000600d4d3000247dfda8004e08006650047dc8012128ce8007801ee8800361954d40152,
  0x80032910b3e080d60805da300075c8116c7968800040800bc3007ec08080080b4f70037c08024080069d0041d880041bad700044085e3cd0001b88036044e6400460558f000260fd564001c10000536d8ef480500804c67004934807833073400fc080327b000c5c818422d6ac04a0081005d00449c800abe50a8000e053d44001e1000011c5e8508004122a4800202308b800406ddc28009208155c300014c8004081112b003f54801e11310000a2080001311826cc09e080191500188080181caf50003c06b4f8008a08000970f17d4801c01a8bc003614eb6000ba08016d30014ac804a0801ddb027988824008007d300cce880e8080017b049368808a0957fc002c0804b2500798480d849cbac0046080222b08d8a0801808018770626d0804208027ef09ad64802a080023900d3688048036eb8005a0f88d401048f002401980802b6d000a3c8016,
  0xac9213000008801002104800f80803b59005b78800a0800be90078cc805c0226b4001c10068c00060823c8022208008f913239c800c080004f0800493050ebd0032c250e8002e0929ae500000c804a125e88000c3ec0e000189ffbb000520800e75077c0481d40445ec019408004450067e483d208005fb02b6888012082ed1d00023c8024b1bf3c001008012b3031524802c08003d70f719c807805642c00041000035731754800e0804be9004fa0802e16cdf40042080033503c0c0801808a3dd5000030808608003b304e4dc808a0cc290015461ad78000c0800b47019c50803e090025500002c805861b15c019a08004a306323080160a6134005a05ffd004fa065d6401900802c35007344802ad3b738000208000a308001b70380fd000c1f02940040080cf9b00072c803c5beb940002080417b00f370801e193c3c002808023c90017ac803008002870ca1f48032,
  0x45d8800340801933000e10806204b314000a2a7848003808003c7012e98801c0801b23001f50805608002a13ddc0c8048080082301faa4803408004fd2793b4802405978400180633fc002008009a3003e24800a05862000680800b150030d08010051210008c08012712ee30880ead6bd9c01f8039cbc00e40b89ac003c08000df01b544819c0be434009e0984e0042c3a80e800161de7dc000c080005908000c721e94d0056080011b016168804c026580001e15cd8c004e0800ab55e18f880140800577080a8080420800593008c74806a0896a43000048805a7f419c008c026654002e08000a7091500803c08008210a88b880a208023a709e52c802a0805d170014d080240800305011238804a0854c1900007480c40804aed000654804e1b24f00056190f04010208048cd0083c0822e08068ef000c1c823e0800c41006f488018082f8fd000198802c081314d0000e0800c,
  0x596d04001e0800f290048b08060393b9000460c6624001808418c7000054806208003290cfbb0802a080267b00a2a4800408011631a7bdc800e961768005a08023d50a9544803a714990002c0801bbf0012288022080041b0e2f1480a40847fcb0001c48010080f8f900084c8018083371f00044480920801e95002408814e14dd14060e080c3710023e080100807a4b00048080a230f264001e053700008406d48800420ef97c005608003adb278188004080059908005cf0048c1000e083cb8300007c800608023030276988028074358000620577c00180824c5900011480020804b77001b5880040800617282600803002cb2000f00a1dc0007408000b30800295033d79002408030b9003a90801e0809bbd004a14805a06af6000420800f07295004800c3baf8c0024080a5dd001844804c083d6a900027c80ec0800bfb08710484000fb97c03a201b4080050082af430002d880060396d40012,
  0x1ca0c018a080013d027e8880440801c1308a4608010379e00004a0814009001bf4810608006d3231420818008003972f1ae0833e08008bd0026cc8016d4fb9800020801619000a6c800c6102f4006002209c0048c4fd44001e0519b0000c0822c85000088806c080e035003fe0807e08001990178948018080086910391c8012749410000408019db00a72880720aaa6c000c6ec274001808046e500c87c80962243100068618ce0000a081a11d00066c800c080045d14c9f4803028472400f60801cf301b2e88062080972b001fc480c6081718b00039882140b07f00596080091d06c704808a0801efd07e5908052080d069003aec80140870127000034803a080011508003ad013fb1002a0800b65068a0c80060808d5f00a290809008485150003f0800c080d7db000be880146f3890000a7b60fc00300802ea3000c3c803008000b501cd7c803c08006bb085494801808107ef001e0c80060822af3000078800e,
  0x80e2f3006404806a03bcb8004e080007132d7a480380809dc30001fc804e08c11000520804a81000f84801a080017523ea38801c177060002aac10ac000863bbac000408003718f70cc80601d730c00020817a01000230801c080358f00367880420801fe100399c800608e6980008080017b01149880469618cc003e2e5590000c0508a8002e0800ad902f55c802c051e44000608002ab03fc5880106ec688003686b1c4002a0615a8003208010bb4446d48004080033504164c80060808e8d0005a0805cc6bea8004c23bcb000c209504400060805ffb007b408022081cc9d000f248032080240503500880703d4bf800540801d23001dd0806008002873c05108042080025901a25c800c0672e4000c0800665017694804e06c600001e08005c90257dc8042101c400060080017b276a80811406547800c008001cd0402a881201036c8006e,
  0x5469c005c08014bd02f1ac801c080cb87001c44802424ee5c001e080026509568880143f5650001208011052f458c801e080035b3bfb9080100801ae30685508086067e64002a0801ab1000d908064201d0800b030c66800660800e7500277c801005bbfc002408e17c00500c02c5b000004802e08001850800287009949002c0800e6b005b60805a3abd64042402f64c009e0a636d700000880160801e17001ee4809e0d10000010080031301182080780e16f00090080243d0aabb0823c080112d003b4880b20800a6f0028748080182b6c00520800fe9350a30802408016a900472880140800d550956608006080336b01b5b480a8026114003a08001cd101df0806c08083b900f228801808015650a2c7880260475cc00221afad8009e0848240088a3590c001a0800ab52c000880ae080dded00019c8384bf8a6c002a2501c00492080142f0fa29480040832a0b0001ec8014,
  0x7ceca00078081cd4100023080481fb920000a080aa1500026481462ab500000c17bbc800340816da100018080060811bfd00138c800c267564000e2a7fc0005a08030850583fc8030080059f0988f4803a0e36e8015e0801c4f00178480e4080060701e37c84209745ac01d408044bf008c8480c001cfe40126081cc1300128080c4b14cf8000808007cf540778801c080009d080059f0473110014080f971000488804619e45c00080e9c44005e02313000424e6bf40024080008b0356f480300802b6d05699480482088cc00064ee508003008092e7000558803c08002dd00a350802061b43000780800e7d0c6ca0801cc8e0680042081437d0004148024080c59f00783c806c130b9c000c0283d4006608460cf000060802a5d38f4003608000c12c2f208066080006b080015b216ead005a08683db0001e0817408016e5000a6880500812c1d0044788156080157f0e8cb48130,
  0x80022301ec90803808005c90aa6c0802a13f63c005e0806e75016d108024080050b05b7e880022c0ec4003a01b7b0000208087c500bcb4800a0804b0d00055880200800617164e58803c539320003001a840027c08010c9009cc8819c08127df0002d0812227da6c00400800977115b248018106344003e080006d46cee0808a08000f100fe1480360804ed70003a0802802ab10001269bff400300aa0ac000e080074f014c508024080253d02f0488066beef74000a080010702a738800ea9e274007c080048b4a9f4c813846a94c0054080be7f0049ec8026080160715cc10801e080094f0146b480a008066e3000b94802401be9400ce048010005e080228700cb7c84aa080325900a920827e0801b65034954802808001670219e4801808007cf14604c8006080051b0118c8802c0800a7508fec0803c0d93e8001276684c000c02047400460a0080003c09427c50000188074,
  0xbe18c00a60802b3f0013b0802a08000b373aa54801e08203150003608038da063000100a7bb000720800fa30308348084080146b31c5cc8012739bc0005c080eef10002f88022052c2c001a3135d00022019f44008a0806bdb009eb883020d4704007e080025f018fe8802a092dedd000014807c08a0a510000cc805408009ef2f48f4802a4249b0004e0802e9d004554804802fdb4002c0800e570022e48012081cdad000878806c220d30022807136002460800c950d6504801008000ef2d44ac80500810159004ccc801e1ef8980012080e6f30028e481740829f5700006480160801aad000ae0804e1b44dc005a9eaed0002a1300a4004e0800bcb00aaa0800204d00c002e080033d0110408018080d811001350800c6b422800ce03820c004808017e102caac80e808014a100465c8162080d6e1000798802c090046b0000208064080008b04b2e881b008005150081a882c4,
  0x282d0001c08001f30079c880200804c1b0002f8800a08002e705d8048014085160b0001f4805e3f150000600297c0002053c60000120805f2702a97c801208012731ece0880485f9c6800220ae96c00ec24d2f40048080082708f0a48010080060d1c51d48042080580f02ab588054082d60d0007508020080275f02d5f0805e09840c005408046a90016d480200800b29008674800a080011b04cba8810e08080ab0120fc82a808004c786cc5c82dc01a6540256ce93e8001222f11c00020809aeb0017c080180806c2b016130801808009a3220ae08048080024b0115d0801c0813ad7002d48807e0806fa300342c803c4a8d04002c08047c3011e6c803408004a301629c805c08005c9130b44800a0800b23001e48808419425000da38a3d40102790ec800660380e400700800641006294802408002e30805d4814c033fac025e02fbd0000416e3a8000c08359290001b0819a,
  0x80035b7401e4803c08244990001a4803e08153350009e0808205988c001208031a90093a880ae8949e400e0081b42500076480540802717005bac81c007308c00189d77b4001208000bf022620803c0de7080002623744009c05e5ec00342b8984007e08021b300d7b8817c0800a9f0592f082be2d6d4c005801b14400e008c236500005c800a08003ad1e3150803e2692fc015402d204000603d0e000082f75500070080006708002f502d691004a08007cd071554807602769000200800ceb00751081d469f5180136160e3c00f60803d19000570800c10b6480026256cf400b48be01400460cc648007e080008b2be504801e0f6de0009008005571cfc8080a2080026b007ddc82ca1eb6b8022401c420000c0800d03002948805a0764fc007e4653e80030080013703d648814a080078b7732e4811808068590008648002,
  0x801a1100ef7c80a208747670000908024172fc803e03896f8003c01df5000344d1978004e1e0774002408001f7008d6c804865160c0062080808d00c230802e081534d0001bc820c08001d30095fc807c3a5d74005a0820801000210801e0800773002f04803886998c002a08006f7007d50809608010734d545481a208082000d843cb9001b208139d5000acc80ca07ec4800960800a9f0273e480660803a13002c4080080941b000287c2720006e080061100422c801808610e700010c8012062230003016c330003409fa4df000018807a1aa79c00ee2ffec800fc0803b23001da0811608e2e3500004c804c12d164000e0846a650002c0804208c9d5d00002c8004080bb4300015c8026051c98009008d6c8024c08e9700160080094d758c10806e080121f00796480dc05eb2400ec0801c13054ca4804eae1d3800b408011450011008016,
  0x8000710800151036ccd000c08058a9001b54801e0b6ec8002ac5391c003006810c0006080268101afe8804808014b700bec8802a080276d02fd24804e0801003007c38800c027720001e0801231092d3c806008048f700234c800e0800101537ae880240800137039100804c080033d040ab880740807a93001180808e0800ae5013c5c80fc080752500123c82120800049081ec885944cc1e000520807a9b003fcc809034b92400020800db7019ac88034087ed0003c08001af6637c88024080018500d770806e04f48c0006080383301ad588004080263f0009c0803c0899817000048809c083afbd000210801e0800655016e84800e0800b2901581880881378f8000e0801db3000b8c800a0800b8d002688801808118810002b88002080ed1f0018a4805ec391f800380470d800180810573001118805a080582b00347c80040801bc500bde48066080254f0019e0803c65fe38002c0805747024a70803408e3c80014080cabb0002808016,
  0x8007eb0ab4ec800c58311c003008314350006fc807a08001f7083770807c04951800120e2d6400f80df73c00460800611029dd8831408dcc6f00007080ae080f20f00088c820e0829f9900049882c00812b69003178805208001af01d8ec804216f71000aa08007bb0326a4800a24e4d8004808078ad007848807408032ed01c4f0801803f68000282dde90004e08179b9001cd48050082082500008c801808e611f00005c801c080051708c2ec8006b44f80003858ba70003a01c1040008a1921c003608008e1155ba0802e90de5400360800a8101f69882060e017c008a61b0e801680803653011dc883962027e4025808383ef0002fc8016080025917b560808a1d7cb40002b0ace800be1c5f0c000c08030cb02469c80142436a4001615e8e0004a080353300124c80b80871ec001a080082934eef88034080016f08001cf1037410002080642b0002848058,
  0xca73940012362a6000200df160003c0802be7004718803c08049550028f080160602c40002042800002e08001019e4864801408090af0006a480c04f807c00300848cd900010480040803e65005d5480a80806d9300096c801a234ad000060802f29000d5481140803d91026d2c801e08015910a9ba080167745c40020387e9c0072087cf39000110801e080303b01aa148054080797300ea94800a4e85c8001a089a76500001c802833119402901128ac05d608000a702601880060803bff00ea0480300801c81003104804cbcd18c000603aff800420803335007ecc80320803e33000eb0800408002ab0102a8802401af40002a0800283075e94802402bc5c001e0820377000c7880484e51d8002a080040932f4fc8008080563900341c8022080149f02e71080080803b210039e08016081c26700081c8042226d70003008008bf27f630804ac6ddbc0006080094f022a90800a,
  0xc264c00380cdd2c000c080144502303c802a0803c530035d8803a080501b00c9cc80140800b2d00319c805853781c01c80ae8dc02041da20400a40819d210004cc803a3bf5080038730238007c08001e71f85d0803e081c7b10001fc801e0d2d780028033ca8002c0809d5b002690809a081b97d00086480320800841011d0883840800f170f089081b0d4b0d00060080152b108010806c08002f900a5f880180657f80028080d033000c48802a080019900b2ec803018b4840006072b58003698f22c002ac1c698001201f1f4003e0806c5f002a28804008000c11fbd988002080d56500049c80a208006f12319d080124707d4003a080175d003738807e77102400b408037010004bc806c08023bf024a5c814c080931f00f70c82800801b6b00176484fe0808bdb002fb88002650d04004e0800cc7332eb880460800a7b00333c803008012b92ec8cc80320805a670123b8800a,
  0x3d89000420800f5900756c800c08016690324e4808008005f3075cc4801e0c22b800223c2b740042080da3f00519080f808010c1001a2082b82c89d0006001ddd0000a0804ded002ea4802a0371e8000603b5a4000c08034bb000b04801208022a30039c08098089e2430000508064080083f04b438803e1c777c00520802969080d78802608001e70245fc807606e190003c16fe180012082bb710000548048084063100003c801e878a4800360933cc00420868b49000168800c081023b0003008042080f877000114802403171c0006c75ee800320825417000c9483e80800469940b24800808201970000c480340801f49014e74801208002e76cfdc8803803c9b800c60800137129a2480d0a2984c000c185f9400603e4eac002c5e85ec00160a5120008a15a8e402408b97f400900af0ec00260816a150000a08012036fdc0004,
  0x8298f700048c801a0804c0f00a070801008c4e950000308050019e50012c809518001804cb9800fad6560c0096d65f1800860d495c00060802285001d90802a131c44005e01a2e001860813ecb0001bc8068113d74004608381910000d8804a08001bb072eec802e963d080002080014b080019100bbe50082080a4b90092408374bad02800b808422590000a881620801a2d02a7a4810a1dd41000184ce6a0003008000831397008058080059f033e1080180800283d6f9e080060804e67011cdc801a0803a5b00f0e080d2b6c03c019808c30cb000034801003282c000c02c7cc001454563c0040056c94000e041f90006402a5e801b202eea4000a1959f00002027a3c00100456b4007a081994500041880820800059137f1c801a06a7800282080836900f17c81bc08007b50761d4819e0278d800340800cb30140a08018,
  0x1a65ec005408037f3000864804e0800c5b001590820c080258d03a988805e7f9b0c002c0a3274002801ac4c000605b5a8009608062270019ec80c80801f4b000ebc8052080006b03d428811c2a4b7000cc080162500669880100800f252560f8806c080002b117b40803008006cd023fa08072080660100e004824c08011a7087c54806e0816aff000ec8801008083350010388020088505d0000c880947cb90000d887efd0006203d1d400120800c83062818804810d88800fa0804d8301929c821e080008b3181a882f4080033b201ac08004051408003608119050020f4802054608c003c2aac9c00121695700016080015d00fce4800c08030d1001704800c30dc74001403417400a8088b427000124819c08001df214b5480fe369208020a2c386400281f6a1c001808a1a400cc857ea4001848ea9c003c081cf5b00045c814c0801cb700745c810c,
  0x800623af7b50850a08018c70ea9248002021cf800ba08008e10a8cdc800cbac194002a1bab680012080044fb0bcac80d2081037f00079080160803d2d006fe4802c06e65c001e44dc5000280800fef079980800208146f500367480d208015d7144cb8801808bec5500003880220800241058c5c80960e8e48005c0800025080017b1c0e8102080809bcb00249080860d114c001c08001cd0a2b1c800c01d3ac002408006bb039a44806e0253f000dc130308008c081a25b0006e0830008002930161e0804808004e10aefb080ac032778003cbaa440000208389770005ec8178171dbc005408023830576cc801801adcc00200801003055b0480660801a5103026880ca08000b303c36c8068b21f540088080244d0028bc806e55ea2801a416127000a0080a5290005d0800e8756bc00520804b1f0013b080140743d8030c08a06c100005080121905d400524bc198008a,
  0x800373a5a9c880500803b23011978808811e99800560804133000f6480543f7084001008003c700632480320800dff025df0806601ed3c000a08009070432f080441bd0280016080096b322fec801a254af8002a1cb52400540800aab7f8e8c80460806e33001380801464308801728f57f4003608000f10911288042366edc0006080080f0028c8806c0b06a0012e08001af08e6348168022d6c0126086e84f0000b88024080aa15003160804e082b0ab00070480643b5d34008c04b28c00ca06a590005a0800a677fa01c80a20665b8000c0800d03032040800808003350451708070c8157000260800f5b29f8e4802e080180700187880780800815001cc8806e8db8c40280093bf400060807825000f908024072d08005c8c3db0002a0487b40028156b040032080b269009208802e0a053c003c08005d50800841002c4d00ae0c733800e4,
  0x2c2230003008f9d0000c71ffb80104318cd00070088348f0000308060080a76b0004b0804a590dac00420802443037f7880126ab4dc001802e04c001eb322680114654100004c08841e10000d880ba10d4fc02f608705430001a881a40800f95028fc080e80800b9b8a7d7080b608028df02dcac80600818ed7000a34800a080ec7b004050801802838000e6058e5c00280803533009e7c80960805c47024258804eb1914400020802bbd090278801c080f0ad006720806c081b9c10002b88056c2f2fc00426f4f780018b87858005a07582400960806ddb001d78808a080113936992c805808000a704e7148048044634015c0804603004d1c803e080137b003440808807485001be0800dfd010bdc8196080023b191568840a19cce4002208030df04ce30800e082123300007c805a0800a9f5ee3a08078bc5f30002408014bd000c28801e03f2bc000a,
  0xebba80096080051b02e4ac821c06a014001e080bc23000138805004038800041e1b90001808003f1010d4080300800989041820803e04b3bc004803d42c0028080d459001bfc80260a28c7100000880826af134000624e83800740c85c00042046bf4055e8bca00000a08001df14a9b4803808003f1243fec80b208000c103ea7880540802da90344d0805a08001e7007af4801e1e2e8000140b5073d000008806a080067f741a5c8002189980000a080035901fb6c800e915670001e0c00ec0030184a74004c080102500455480180261b400320807c930030f8826e08008bd02f7e48056080002b173e00800a080303b002814803c0801b7f02952c802a080089f003c60804808002e329631080120290ac002408007bb02e5e48066158268017c14b9a0031008000fb18444080421f9794001e080166915d380800c0802d430606188032aa73a4000a,
  0x801625007b4c800608053830130d88064080279503f2a0802015c1a000160802b330008f48006027df8000ca40130003808001190fe020809a0573240104080004308001af169cc5013809324d500001c804608a828000e080804100794c8064080619300aa04801a080039701c150804c3b39b800f80463d8002e2af9840036080351d00048081820804adb000d4c8118947964020c102c4400a20800049041230807c08803870000488006081673f00029480da0ce578004605aa2c003e083ebf900005080460ea9840044021e2c002208033d3071088800808002331468d8802223bb5400600b82cc0194dc5454022e08001cd455d4080e45f9b780028219648002a92c484006043a42400020866f00028029040000c0c3f180254055900021c050918002a0f7904001c0433ec00067b85b0003c,
  0x49f6a0012a080004f08001252eeda5001a0804ee901a1b8805a08005e701dbcc801e080c8cf003f6880d231a6e40088303fe4023a080021d053100801e08024430e13cc8006306d08003208198cb00166c8034085715500018c808c080118d06bb3c80060809b93006e1880a20da3a4004802b204009403555c0008027e6c000a080091d002e3880500800eed0ca68880ca0800f4d5cfae48044080098fb609ec81d8b0ebcc00683af39400583713f40080080031300841c81ae080017b144060800203445c00481aa8d4003608000e9071060800403c468003c080176301c1a08020080259d000620821017a88000c4080841100076880ea06d05c000808003770055dc801c640d1c0020081187f0006a4801c08002cf02e6d48002080010f0672a0805808090e9006690809008014bd00bbb081be080dea100082c80469d795800f208437050001548160090c6c01c28ad7a000b6,
  0x80b69b0004cc809664ced0001c080027711cda88002d077ec006a080045d022e00803e2f2de40054080c6cb0006dc80f008001d308002ab0197550030080046301595c802a0a0ffe3000008805a041954000a6cd38000600800a8b84f6c080660800683176dcc80844d2ee4001a0804f25001c48802226b2b4008c080079f058fb4800a53bf68001803dea8009808008e900fed8803a0804ac500a9bc8218080071f006de482b808036cd00231480ee01b6a8016a080d711004aec801c080041905d2ac800655caa000080801615018950800c075b78002e080275f0116ac802c06862c007c08097d90007d4815e08001f70165b081329658f400066469a000281c24b000300fd0b00066113514000c0814f3900360c801408c11c01060cffd8013208006fb1cfb248086022868001ccc66300026182fcc00400800b4702372482700803b53011f7c8092,
  0x3013ec0044a051f40028080195b0184d480300828e430000e480368f89b000320802cff002d7c802e1291b0003608001e703f4ec808a0800ceb81c450804e4513bc00060802063006048801a0801247001144801e0d6d080052080013308002cf00caa50078510ce4000694df58003205abd400ea0804d650007008354080058f0132388342080009d0ac93c8132080107b003710802208032b300426c8032060458009c100033500ad30803009f9d0001008000d38a1d7080060837d690001bc805068e54c000a08001510460b0809c080890b000348801e080264b0012fc801210699800241868d000360803347000c3c80140b95f4000c080184d019c1c805208000c1080028701d5e1002606bf44007848178c0106080079f02bc3880600800c6d01a2c8804805e218000c283710005a74f82c01024c1328010205877c03723068d002ac080139300f0d8809e,
  0x800dbd017a348282080429d00302880160800b5739903c80cc1b243c00920800a970ec920801c08014e703d93880844783e000920800d0f01688c8316080e2570011d0802673493c0022081397b000300801e1c21d4000c4412dc001e08008e100315080a408000ef080040700fa190004159ea00024a9f60800560529b4003c6626d4001808062ad000a848004027cb40006092c625000030802c080043f09a88880348f667000181e978000140801f39000aa8801e0953fc002a0b1aa800b20801ca300f60c80fc03e634001408000b302966c8016080040f0051a8809c080003508001a3110161002003f8e00052852354005a02ca78001a080210d0031e4800c08057130006a480160801c3d005df0805601fe34008e08122ad00106882f612272c011a1b0008033c6c8710006011851000600801e8901d0b080162c4d1400065856180072,
  0x8047e10003848008028f24007224bc4800700805d9500217881d4080052957b0408032cdb634038a0a2598016806852800902314d800ac024c000012080032b336c6c804408001af017084803c0804a81000c448028080013305cae480180f7b6c001a078de8007808001190165f880a009463800328dcc64000a0800923026e80800e0862e4003a08003cb08ebf08008dde820001e05aadc006c01a7a40034d60074000c29211c00500803bc303617c803a0cac3800120800de50035dc802408004b1461a24801a08006f700e21882c808848800383a75d800dc08001750190208086157c9404b61e27f8003409e700001e08016550077c480305319e4000c081a2af0006cc80a403d45400fa0e1e7000ae09fc9f900000c800ec50218000c0816df3000b8080040800e090024d880360802a970005c48080,
  0x81045d00394c804208275b100050880361db82c00060801d090008b08022080030524366c801e0800e9b049b3080d40800089042ec880ae08e5a400ba080207700093880220805149036c9c805408001cf080044301013500b408004eb013bfc804244c7c00008094cfed00001080fc182eb801bc08199910001c084200800b3f001d80802201cd34000c088cd4003e0800dc701a138810c08037f100717080361c5894004e08380b900010880120802b7b09252c800e45cc280058081136b000138802608014b102cac4804802cbac0016073dd00012083511300005481022d2328001409a4c0000460724800260801cf3042c0481c00bf9dc014007ed9c005a0800b1b010748801611141400062199000056080098f01471481e4080031d0ae0e4801e4dcfd00020061df0007c082a947000378803608000c733be1480180802a13000dec807407c2940004080183b00810c80a8,
  0x800b6508ce2c802a8542e000060830c8b0000b4804e457ae8000c0a37a0003c080258d018678801e0223bc006e08008050036b08046080115f18be74802c080aa3500091c809a0808c5d00349882c614f18c007e1ddaf00006081d7a30001048064080658d002a6c803608058ff006870804e2680ec004e08012af03bda8802005ed18004c0804ecd000a20800208003e505c4a480280800b472daf8c80120877a71000108805a04c764002a01da60003c080b819000168806e92fdec003c3172fc004808099c70021f4801c23328c00e4046e3c005a0800757006ab081b008001010ba9f085580800049080006db94c01007a080fff100035c80120813dcf002de8801e0801e0b00821c804003b8ec000808002d75eaf248052080e7610001088044080564b001310801203fd3c007208654110000e88012080655f00eb648078080006508000b5035e6d0028080176302448c8068080017b080045500c4ad00100ad2140044,
  0x23da1800845b412000242cba7800121902ac002426d53c000608000830e506080180808bd9002a7080220864bc100002480660801337049f20816808001b71fc1108770080cd51000350801c080016f03ddb88038855c380004080db73002040805c5de9380042032e4c006c0803a1f000454800a0809e2300772880060840c7500018c804a0800abd1c27d880420813ee500018480f408071830024e4801e0864300050a7b79000241585e8000408003371fdbe080140803121004208800c28f5a0000a940f5c00361db3e0008a0835bc001414c1a400460801741001de8807e02303405cc0800ae7006ea4801008415250001d4802c0803fd300038c808a4fe09800cc08222002160802501009f5c80422139d0002e080b303009204805408004c700b424804a5ab558004c08596930000c08014c38498001e8b60fc0078080e5370002b4801c,
  0x2980400d8a64c2c01ba764418042608016bd01e5348008061544002a08050350002c8802a01ad940012060b90003c08004eb0800593003ec9000c08000d3012760802e08016d30138e4804808001cd008334800893fbd400700809bb100171c803205dd600012080044927ee948058074c040002082a03d0000c8803a01e3cc001a08000491428e080240802a2501164880300e8628001608000350438b48008202054007e080025f4e4cc0809c0803eff03f278801c08000a703111080ce86767c003608009a360b6c8807e080312d01c8dc82b0bb3cec018cb98a9400060202c8000e0804831000d548028080009503bcdc845608001cf0c5730800e08000bfaf48f48006080074f08ab48808208696b9000114809c080059f040b0c8014080056500384480100802eb10029f4807810000291b0d14800e2d2068001e024d1c006c4e6c940010080a4ff00039c8006068d480008,
  0x825f330000788032080e4d3000104800a0387c0006e3400e4004852b434001c6068dc000e0807f1300068080400e7000000e081cd150009f480120814add0015408046086813d00003c80302642ac000e082fc9b000598806a08069df00507c808c080e95f000124828e08000e508004c7038cb1067e08322af00004c807208008f5008630802e5b80e400ba025800006208001bb05d97c80160413700002716804000c01b8e4005e080010f0800607013879002a08000c712573c802a0810b89001c508024080006d08001f706efb9003608021c701b90c8002080035f483e1880280802813034c088008081245b0007b88070080094905eed8802c02f540001e0829f8d00028480040803929004824805a04597800120800e870049d4800c080f731000fcc809e0c4450000a48dbcc00cc7342d40116084bc801cc17f3a0013e08052eb0031ec804e033828000c08001fd1558b08014081e41b0003e88066,
  0x1f3a2000221a436c008aaa0028001408078590028a08012075bcc00280800dab00a4f480f07f287c073203dba8000e09d154001c080a69100a4648012b25cf0001e0804db3000fb4800c067cd4003e0710e0009c30338800701d8818000621da4c002c085bdc00660801d9900092881020905755000044801c08001bb080031300c595000c08071ef00024c8026080095f0060b880840800bcf001df08024080c48000634d864003c06ce84002409649c0034092954500000c801279617000201149b0009c080505302462880660fdcb4001e806ab0003008079250002f0807c08001eb0418c8803208065a1000cdc834e080b4e5000b088450080010f080014b033b1900a6080026900696c800c08001b722a754803203c7d0005a01f9640054080fb2f004e4c80780800d210924ec800a0a9e30001e08005990038dc8078380a6c0006,
  0x80b213000374801608000ad02d000800c0776e800260808ca7010d7480e839816c002a12b4d800900801d7b00d338801e17a75c00020800313ae1078808a0994dc00360800977005be8800a2534f4000c08036af00a3a48008084facf00028c808208133bb0004f8806208001d3080037300dffd001c0800c31003bf4803c080024bb4875480f6030c48003601af1c006808033cb044b7c808e590760007e0801fe110622480c808001cf91fd0c801e0547b8008e0800097045aa4801416c8ec0060080064d003c04803614c61802040800a61009760848a080e68d00155480c008000bf09c03c81380801e2f0389f480120800f2900aa588006080f863000edc801e08003b900d95080202b0cf00028080024b01cb60800e0800595003cec8058080013936a26c80320c8a10003c0822bef000088801c080094f046c80804868b6b000321c87dc004c2be39c0002083f93b00005080360819edf00202c8072,
  0x8024cd00099480840349cc0022029fa00078080011507515080b0085390005810a82000c008005510178e08096080560f0008ac808c08001070407a4800c55417400283d3404001e08000fb019cc8800208a69e7000034800a080771b000f6080140823ab30000988030082db8d000068803a0802267032c94803e0843efd0000e88094080003d0c210081b81c499004ea0d97ac002483613c01280c7114000c0800fa7030ba4806a0801ad505fc2880a42ed930004c0c3678005c059f6001cc0801a511b7a88800829910800340803dc9000a50801e0bcf34000835c314001008000ef013b54801e08a440d000018800e5e111c00244977ac000608ea97900002880120f37840006088ee8003a0aa7b401325ace70023c080092300f5c8827008005510d0618832808435c70000a8800202dcdc00404a7b3400140805e8b021fa48078,
  0x8002570084e4803614d708003008000f1305a788024082ef00032364904001609f24000a423f4b800be0a8526900000c804e08013df0988e0800608005cf025e3c803e0a1a6800041dff70003c0801c2b003eb880b02e93e80022080e3c90042248044419ddc00be05a63002c40fade8051c0802b13003c30800205e9fc00160892a410000c0804408091ed00048880286577c8002c02cf300022cc563400060801feb097bc0804a0805f570040848024465b8c00280998c3d00000c802c09ef140010088e0c00b0059c2c009a089c79700004880420803ee1061bfc815c085b02100006c801408e2a4002a0806217007210809009839000900806f1701b23080540d7b7800460805c4d0125c480320f91b800100802ecd091f9880201002980036101e24059e51993000e40800511025b4880727ad00c002c,
  0x69afac019e08331b500065880844a05a000b2092064002608012bf0063b080b8065640003c0dbe8800802ab87800160801cf300174c800608005e7378ed0800c088f0800243a4af0001e08003fd024864800c0800727005eec801e0619e0006e106ef40072d4bb200258080424300281080c6c0f40c00424690a000ca05f2bc00b408001f70528b4804a080ac61005bd084329132c4000c1e454c005201a25000300683d0000208685400520803bff0023588012080f8ef0035c480061488480002a5ee84005e08097a5001d5880b008003711160988034080079d007230802a0800043080031d039da5005461cf8c006e0a62c802b25096cc01a40824feb0000f480160800047080042d036d810012bcdd8c00024da5f800369c3e54002e08014e70dcb90804e0c1f7400060800a67003f78802608006fd005374801c,
  0x802d49006d5c80d2383388049803148800141324900018036a0000280801bd1019cb0804e087d9d700003c807a08005db00d120801c08001eb087f78804a05a31c009a0869905000060800c0800035066cd8806208005fb0d1b0480340a26fc007208000f1070578804408223e70000d0801e08028c1004f8480061fb1d8000603d27c00c6080bed90004d0817e0800397072bf480860867e4d00009880640803cc703d5c0804a10fa14004208001f70c49d8846002f4a80320057f680004080109121ebe0801208002d75a281480d208005ab0804a880140803a2700a4b0800408060bf0003a880260dc70c0012159b68000c0801fe702ad60806ad9275c0002579298001e08004a908004bd004ead003408002ab00540c801e080006108000c104ea090012080022306372c80540800641005724802c08003ad0085e4800a0b8ef000ec080074f00ce48803608001610160cc82040800481094d7480d8d300cc0288,
  0x8023bf0451688044080335b000d10810608037a900078c818e080af9f00047880f6166a2400de08048070008208022080551b0003b4808a080644f0002e8801201a4b4004a080dbcb0006d0806a426954001808009f70017f48050081e34700022480040804a8102dcb480140808ce900c694802e100001f9961e08018080283f00ae30805408009fd52ce18804e0806a4b0032dc80980801e4905df4480121de6d800120803f370012bc81300801d3f03f90c85b2085e0690000f0812078ba30003804f700001e08280d30007c4801e081c9e700077880120800f7f0b2bdc80600894f91000034801e0803457031e888004080006b033c6080fc083e67d00013880125fc874002a081e9110001508044080df33000a588024080205f002b60800cbb5e180018055688003c080058f01f2e0801e0862c4d00004c803646871800880a1508001a08003df1ce0948004080005315e73c80620804c010008a8802a0e460400720592700022,
  0x8000a741d300802c02a3880028790b1800660801d4100084c801a080179501c13881b03ae518006a08230d1000c54809c08073ab0079ec8060080122b002724802c8343a4000608be565000028800a08002ab009bdc803c08072110038f4800c01fb24001a0800e2f007bd080900808f2d012e90805a0806b9300070c801608009f53963308042080010f017afc800e1366f000460801d4b0986f4808a08041090411f08110103870008808000df031380808008143d700098080eaae0f14010c43a81401ce0802f090362e8801a362b8400220800b15003180802a080701f01ceb480f06d8c0c01f252a388017c080326b0046908070b3b1700042083d44500003c800808025f7001204800a199098002408016d905856080380343f00064080692900a1b881560f6ce400024368980024080017b01fdb0801292ee7c00241828ac005aa4c4d003a8080004308002a10424010004,
  0x801eef009bec80420800a572e9cc08022080189d157164801e07a34000141fbcf80016080051778ff3c804a397be8004c0808ebd0030c0802a872b74000c215cc400387e744400f4080170f004b548012080026501a0288012036a74006c0bdfb4002c0800a61012274821c08007b55416ac82460800047080008923d041002e01d5ec011a37137000200291b00004080031300c4388006080187d001b0c800605811000120859c75000264801e0283500036081b18d0002dc802a080035b00507080a805c160000c0800a7b00646881dc06d3d0018416fed8011008000bf07bc2881240802851002ca0801ac55fb4000415300c00120800409aa06408086142a2c0018647b0400c4080139f0105e48090035cac0006626af000429e2bcc004427ca34017801f9ec044c7ee1ec0012080e101000158803a235adc0012,
  0x83dea70004f880de82bb1c000c0801bf7049b54808008017bf00143c8072057700001008102f50001e0808a081fdad0000e4800e0805b4900d5508012146fcc007808000c108000fb1afdc5001258e0c800403c6d680006135a2c00242eac94001215708000240800ce513dec8802c0800b8d00cfe080480eeaf00046080092b0102e4844a08016690049b0812008000c701275081380802e33085f808168365c70020a0804483009e9480140801b3b0a8a4c800605ebc8002a08004810042ac800c080a0fd00139480828592a80024082598d0002d08002027dfc0006081220000a0800a4921e07c80182c8a3400620800647007be8803c98f4e0000a087b31700012c803e4ef3b0016e0372ac007eac3778027c0801aab08c14082be41e06c004c07b9540068080020905f63c802e5119800036080142104b87c80d208010f3001b90803008715550000f08026,
  0x80335f000904800408012412bf68c800802ecfc0016080172300f6f080081d2540007608003ad080051b006f85007231881000bc51899800541f46f00088080049d4d9040804e2731ec080445c1bc00d2081acef0017e8805408000bf140d908096082f5430002f480060806f83000e88803e0e1344002a0800b29003da8801e32acdc00183f7a5c00421b224800280801e6d1625288008105b7800121547bc000c05401c00dc08055a9000d44802046d8e4001208051e3009d6080520a8654001a080065336783880b20800c910e0e2c8032080110b0f4a008048080013703d3108004080009d08001011d7409001e0801319009d8c80329c8fc8000a0800aa903eacc80080b2744016e08131cb001cd8835808004090132788006117a7400140800c6103253c8066451808002830337800481716a80026080115900136480ba1185b803fc08000713302808064,
  0x33450001e084da9700003c805c0a34ec001c080094f53ddec802a08005570c17d08096020b1402220339c0020c0f276800280800943013cc880080800463080061f004cb900d0080663b00064880a208002cf02ae7c813802076c0096081c70300067881c4080867500d3c0803008038d702faa0804208007f778b80c802a080687101394880cc08109d50008b080900800641051670802e080031d00b3f4800e080024b0617c8807208fbd6100004c80060817e7f000778806a0800d69002a0c804a082023700020080847779c8000c0d8820003a3ff35400900802735006bc48030080074f0d84a4807e029f10014002d7f0011207d7fc034408004cf00672480fa0f219000e0a9dbd001a208006410138e480840ebeb4004e080035f009fd880500800377043e68801619aa0c006e0833ba500008080100803d6f00222080360805efd010c448002059b700030348e300012d63d3c006c,
  0x25998000c08f0a0009c0800b1b3c80e8800e04f67c00d00826977000c0c800827f844000409a674013a05e9600024080006b080008b1a4ff90010080413300052880a49ca21000304c46b0013c08000c7017c888240080061700bef88042080260b010554806608003b30059e880140831dc90001a080062ed31400244c15b4001208021c7007bc8800a06387c00120a5ff00062080100f0135f4804208038410017c88078080a111000a48811e082cfb10000b481160800b892eb0b083ee01e63c000825e1cc0084080a1ed00ba4c804e0832953000800800aaf9adc00080800053080047f0341fd003008008dd0cf6f481ce0822e850000a08012022d9c0082429f4800b408067ab0041d0802a03e6ac000e08025b100e96081726f708c00780aa48400680804f07037f948016087a51b0000f08002080771b01950480120803745009da8803609a21c009c08128cf00139c800a,
  0x80664101563c801208002e7114f9080260816f130008a4800483643c001eaa71e000e6080356f009ae480f60801343001b88825008005650ab1f8805a08471dd0000b48578b33c24000c9034940052080356500f4688054090a800020080028300d0c0802a318154002402f69c005e0803607000d38800808011f534b9f8803433507000120801b3b0311dc80120801cb70024a8805c1e59b000b808000e514c100801e0c461400080850daf000074803409e72400b0082998f00071c80040802ab9010bcc802c09139c005a78cfc8002e2e080c001e080038f08005cf005f4100ce080268f000a6480540807f3900b3448012b5ffe80042080179505c7bc846e085773900018881a225e2ac00140993f4000a08001fd09e1d8800eb50cdc0058026f9400060640e0034ab86744000c080077902857c8016080028700edd8805601d2f40036080048b00ee30801c,
  0x3a8c000380805a9d0057708004080026b72ab48808008035b70034588052cb79fc001e08063c1006bb880780d2af8000208ebdc012a080006d07d76084d0080694f000b8080b808047cb000cf0800c788d1800140800347004510800a06ba6c003602e4100030a0f8300026080453104719480121b0680001808004814a58108082080041b02d98480322ea648003008130eb000ed88016058b3c0084d0911c000e080059f6a1128808e0344f40170082fb3d00016483582133fc00320800b23003158807855f5e8004e08043a5005a748052026358001e080edd900621c803c0800923002f4c82120801843000c2081203b8be000580800e27054e7080260517cc002a08364ab000370800a0a10f4007a08044d70003c88016080036d08003970067a5007e080004f0f23a0800808001334357f0801e571bd4002406cbd4001062f64c00080345dc0004,
  0x802027000d5c803208008058d9ed8805a0803f7d00c13480760792d8003e0802dc7000b2c8016080010f08442080020ef4ec000608029e300055080ac171ca800d408182350006b08036080033b01ca7480fa5f0c70000e0630bc03e808f1cc01ac076c6400460809b93005be080540801c990d3ae8803003f798000603837c000e080d7570006d0804e081a8a500125c800a436980002008030b9000d408034100001f3568988012080165500a284803e08009f5001b9880b4080267b0017b0805e7971fc032a08002b3006b40823601cf04004ead00780046080061f0598d4804ecb3a9000200800c2500257080120808a6d003d5480a2080064701779880102756b8006e8dad8400220901f800740500c001f008054a900156080b0082e943000280805e08001a500a584800e081f4930000f880465e719c002076a14c00160800cf131e210803808006cd19cb408040,
  0x9c89200078080227f00bef0804604304400d20800b8d0250808078a31010028a0814033000f148154080690b018c5481b24ca4d000400311d0001a01ba54000a2251f8001e0812ddf00039c8036081451b00030080aa08167630022ac803c05ba8400280800d0f001c2c8060080224f0010bc803008022e10e205c8138080035f1288d48026ae99280012080132d312b44802a0326f00084080cbff0009588012038ac4000c0614e4005a01b308006a0820f830003fc820022058c0318080a85f0004dc805e0801e01009ca881fa3e6b3400220800107ce1de0801e1177ec00320809025003a00807008009430203a080080988d0000c08000e50fe948807808002870800581006ba9008a33b284002817760c002ac0b9d0001e08b77c008cc10d54002208010a522fea8819a3727fc02bc0800209189c5480120800779032448803e15ecb40010,
  0x80067910a3d4803a08004eb003bd0854e08041b7031f9c800a08003b30d3c208030029100001e080112704200c8050023714017e330a6800b68c6d8c006a080275501a898801e067a1c004804bb7c00720800de5004368806e08017f500bbc4801806400c000c0800a1f008c3c812c073e4c007296cdb80004505890001424ec78009603001c00060801e25003dd08118385d40009608002330601ec801e1f0128006c04530000c80812371000110838208259870007bc80840805d950015248050080011b080093500e97500524a7a200018084cf000f008005cb0039f080ec2f76e8000408014710018908002092136100001480b201e5e80036057ffc00ec08aac950000948046039c480020080044500be78800c08062ad005a20803008043cf024f40802808002ab080059900a7d1021e22347400060d53f8001604d6ac00620800821003988800c,
  0x8009a302641c81f612a9e00026080177b0019b4800a280000541a84081884c3870002e08000490da784805a5f496001d608006bb0cc0bc8036321b68001006e9e8000c08007c306699080022b5d3c004c085ddfd00014480b40800abd1bd554815808001e700b56481de08003130090608018080380b0034508014080bc030043b881000801505000d98803c080079d008bb0800e05c28400120802a250012d082faade48c0114083f8290000dc800a0806109023be080a8082dc7900009080240800455080055d0055390006603f24007208022390455b88054080ca8d000e7080c8080068500d6a0800c082ef3f0007588004080082102b140803818e110006c0802a1d0dc7188088080179f050478806008059800020802417001334801c055e9c00020863d8b000038800a5bc8fc004808001f300a05c80f60854afd000078813808002e700f798800213657c000604a5d800b20800101080010f0372fd001a0800251151640801e,
  0x4faaf0000608071150007bc800e080183b0050f8815cb31c50001c08509800cc08019ed006300800808289f900011080280802209026b20807a5554b4008a203dc8022e2aca4c004017b17c0014080138b072a3c80580be9440012100003b3db6c080300d9aa000b0029300009c080a6bb005258800c100002fcec6f0804208017e10100b4800a04de0800d44bcad0001cc7b55800240aad30000608022250d7f6480d408000c10632b481420f5f8801b247cc5c009a080049d08c9a0801e11e38c017408000b5d6c32c82de2c6840007208152bf001dcc800a134658000c08040df00f510809c181c08003c080005308000b518c18100680801391021df0804008001df03939080fe1cb10c007e1a787800160800c830570e4800ec847f0001e022ea4009c0803085025bd4817a0335f8026e08008c31496dc801250bb48003e,
  0x93b973000010806a0800dc9002904806e08448eb000280802808008f9165210804e08066b900744c800e0d3448003a0800dd5001fa4803c0808957002cc48026ab31c0000c8b49a8005475ce800006080019104f3948018083264b00004c801808004bd08e6dc803c0817bd9001e7c80168911b0009e0d25e4000c080044f00af64800408002f9005bd48050080074b007acc803a08008330cea00808a05669402be080159b00741084b20290e40042080232f02b048805a080019900d96c800a5bc5c0002008042b5017380802a08023c50a94cc802408002933773148016c26478004e080260f003624801217ccb80056048a04004e08005ab0f20508030d3de700030072550004c0819e67000f48802c080076d12e000807e03056c0042080007f021980808e01a934004e160b480036080a51100192c809c031c2c035079699400460d0b78000e0800cbb00770c8016,
  0x801e170093d8806808016a902caf880be080309100258c80120800f6b26a7c8800e44ccd4001e080023300760080182e34b0000a08012971268f48020080fd3100071c801e028b4000340866ce500010880480255d806680804b0d001b38801c08001a516a4c0801a080069d03f0c4805403f364000c0806da500d03c801205b7d8004e08043a9029f2c80181c35c400d8019ec400a00801a7b01d48480300c393c000626820000aa1a7e0c0028080cdc1002c7c80740800a313eba5c802808018b3041b2c80ae02c838000652d6f4000e080103f142960804008006410502e080a40822ca50001288030059d08000412f210001e3b3bbc000601eca8002c0b1110001e080709100572c800a08018eb005580803c8c9fe800360800c774431248038085bf3900002c807c02bcd4007a2fe7c003100801b4119d760853a0800b2d1ec5f480122dacf8002c,
  0x20f2800bc0811389000160803007a440003a0a44e400362770200002081d8e7000194804208017d501eb1881060800d0f006444801204f5d800120801f01002bbc808c080276d01a5b4813008009430ea0e481ce08002a5055110808a0800bdd014a0c802008010a5115cb480640802ea5000e648026271aa8005214352c018c0ddf7c009808003df00b494810208007db008db8815608012b9003a9c80c60573a00210080008bb9df40802408019b1005878802204d8740020080033501142c8004080041b82a6ac803008002b3080058f011a0d01108b6cb4001208003970cf988803c04337000c403c7c800962f6e14005a01af5800064e8184010226ddc8003c080b1f50002a08188080175d015230802808006df0a3800801e0805123035b5c801293eca00042080220f000c24802c08049e501cf3c8154056484003c08027c5048f3c80f005d7740060266544001e,
  0x8005bf01049480a40805a85002fcc800a08018771fd0e8809c0800dc702d18080981425d00018027ee0003c08192e50003c880580312d8001a083c493000484804c080980b000f0c8054099f87900000c80240803c970007ec8008b51854004e0800185695e10801e89696c00280800abd006aa480201517a4019242cc2000360bce4a1000004806608420550001b88154080013704ca408282080aceb00015c801a0f44380024080081584ed408150082656d0000a0813e0804ec1001214810612c258008c0800101067c00800408008f5001b48800808003e55d8d68801c0800065080012502ffd1002634730c00700800907080c64811a68c010009809a9e390000208046d290fc000e0aaf2ff000008806a1de34400ea5f09d000aa62ac7400ea080049d10f98880240802ae300076084ba29a36c000e04ddb000a0080036d2536b0800609a1bcb00000c80200b39d400c6080dc390027688010,
  0x55ec0007e1452fc008c47431c022808006d323d3f4837c32d27c004443bb9c00480ee0c4004208089f50149f8802e02577c00c60487e0004e080a09d0071ac8002084dc0001c42d5d8009e080041b01357c800a053ec800fe09e30c00d00808963000bf481526674c80004085df5300009080240812be90003a880b0080206503e128807e0b4604013e08009f791c9f0854c084dbd30002d880040801edd01a790805a080a52900a02c802a023028002615824c003608005b37fb3d0800a080d4050006e480201204340028080025900aecc802404e87c0084080f8d700048c804e08083410001e0801201b4bc0132082179f000228804a01b6c40018080036d1f46bc808a0809faf00b900809a100104001e08000430a5e7080a80294c0006e0ad08c002401a15c009a0800da3023e0884a4080025f00f1e0801e32759400a8,
  0x818073000f108052080095f005f6480480a67c4003012d3ec00260841bc30000708046080049325c194806016094400440800151021e0c826e0803995000cc080320b3fcc000608f750003a27c63c00020805077008b88805a0800c070022c48004112fa400860588b0008808019970b148080d24d0d54004e08000679f7d4082e439d82800d8bae6c80298081fe610015788008080010701a888802a08029e30096f4800c081c0fd0002b4800a22f0f8005408442ab000120802a4808640002054578004c031170023608002f5007f3c8286080002f12f4f8801408002ab142df08066080e8a5002f84807001fbcc002c08002650280ac803c03b9b400160800bf549513880a23d81a4003e0803a6d001a38816ebb36cc000402276401e00a128c000801ff1c002a0800101337fa08030ada400001c0803e6501d8088030082d1ff0006d88054,
  0xbe4e3404620803623068410811e08005a70afeb4802a08001fd0783c080a8082689100033080060833b23000114809c01e6cc0014b25aac014861d364006038739c000e1ae4480004081e079000090802a08003770097d4800e063be000240804f67001f28803602854c00340807efb00c6fc800ec94c18002e0800f4d02a774805408027550054cc806834aa1400b405360c00880ab15c014a0803497000e28822a0800c6d070394804c46ab74003805be640034080052f69f5c4811401d10c01761282300046bb02fc0042080594b007c20800c4fa26800300800449022cf8805a08018df016b248014084734100005c805e08000ad08004c101569100380805671000b60803c5563a800840800ac100d8e080ac080051b013ba880301994e8006e03154c00180800e5d093c948036093040500001080601ebe70023a3bc1a402c22385480134,
  0x808da70038c0807e080166d00323c80b411c5c4009a08dc8eb00001881020800fe901314c80f2081260500124080ae080329902d1b480100800d8b06afd480060813b2f000528805408024410189308090458bb0008c0800827c1695880700800167218ec88122080059908008e1002d8d009a34ea80001a08005a73b554c802a01a2d8011e2277240038081485b00082c809c0cf8b4004008006b90afac4804202c010001eb843f4002c08023f9034a5c801c080a6b5001dac8050049d4400880806a7b0071c4817c080470f00ba44811e0800107080010f094fe1010e6ef6ac021808000d31b30148082202290003ebb12c4001c080031d0747fc802008067190066ec80c008012df0778c4809c095b3c038e080034708004190134e9000808022db001b288034208d70000226734c0010080463d04ae8c80c008006c5d442ac8012030798003c05a9900014025d380018081e6d90000f8801008003b91b09788002,
  0x4e5800142448ecc0300088fec02ae0806ceb000ce08066085cd7f00008c806c08016cf0009dc8006021d100040080043f084bd08020080074f0036b08012081e99100037c807c66a17c000c081b1810000fc80120802cb7000af8808a16a72401166ad45800820800067080011565c70d002c4d72fc00420467d80048814b3800164ad48c01ec08000f12ae0c480bc660a7c02ec08000e90123cc80900dc16401080a2474007208001f34ff8c080020802ea300304c80240800ceb00161c80780925f4006609c448001c299280008008435470000808022084e8c50002ac80620800841015518818408001bb01959080060801d7d006a448032080002508001c11b5f01003a080b23f003564800208030230013488024168dc0006667def4014208000d3027c30814408003550c9d0880fe0805c75000c14804e081f58f000f50805e46944c005054418c00220804c2d001cb08038,
  0x1b668016c01e750008a080061198a4a4801408017e9002f6c80280801fd300155480c008001fd04677c833c12878403028ad65800720803ba7001f6480ba5d43f0005e0800049080011b332335002c08001fd00e7dc80284b0abc000e080605f0014908006321ecc00a60800e870bc6b88096080085f91bb7c801409c1dc0024067cdc000a080110506f01880120805dfd0006e4800c082d493000564815801dbf4004608008a5affcb0801a069ab4005e080121d0387008090082a74900066080380840f610001d080b40800c5f1e7ee8835211195400060a1fb8003608012bf3035ac80ec08250b500008c807208020e700c050800a2e05b4004a92f8a80034080033da7b7a0801e24a6bc002a0819b170003f08038100008951fe60800a08051a1024fb480062c1600001a08005ab03163c808408026ad003ddc805208029c3036ae081b20321c4005e0800029202800811a08029e900c45c8026,
  0x8000df080017b260bd900185ae5480022288e7c0024080010706249c817c080760f008dbc80240800829025d3c80a209144e5000038801e127afc002e0805aa1001530800e0c0ae3f000004804610002d7144438803e0481c4006a027b280276083f04f00003c80860b11400036023204007c080991700b724804e2727c000b6080062f0177bc808e1a7828003008651fb000138800c08000c1080017f11fac1001e0805999021dd4804e5a9d680038080335b0153e8802208017b302d51c801e080236b0025688062ccec1400121a4c70009a080025908003e500764500b646ad50033c080007103870882d60d04240036b320600064066498005c0806b050002e0809a6f656400e6100003d506420800c08077590004888004084fcd90000c080140800db73479788058080022d006b88801a0801f39000bec80460800f4d40ef78800603a98c00180917040098064744002a0800377010aa88060,
  0x800fb501dab8802408059b1005290800a080061f015354801833197400b4085563900005480266b0eb8003a08000b384c6fc8002080002508001bb0e86c1002202250c0018380c64003c08011d10027fc807e080125f0039d8801a08006f1027ca480d208006d902dc80804608001b700e934814c080312107e71c80d2892838003a08380ab00012c80de0924d8039eabff8c00280801c270179ac80500951ac001002994c004e03b0a0004209ed8400ce08008270b8e8080c40800d130034f8800e0821a3f00149c80220ead3800aa08d4f9f00007c805208003df01f4a080b4080015b51b8c8800e080020908004a30135d5001e02fba000060803805003f3480180802e190104e4802408001910ea2a4801c7954a400980800043091244801209298ab000010813008002bd2d603083000800f470b7cf08072081402100018c8062316f18000c080970f000790801e080e1b50005a4802e943f68008a08380110000fc83fe,
  0x800463006424826e04eba001f808007270034b0817402d708000807fe9800700b4bb8000e080262701c92480300806fbb0030ec8042080227f007b288034080ca55001b30802c0804289003248800608006170047cc800a0444a80020080121f09bd6880782a9bd800600827cf7000068808e17aa5c003c080b327003e948116184ec800d801bea8003608032ad00444480700802a730008ac80361453e000aa08000bf0519bc800ad0e678001e0258fc0080080165515f17c8076080003d0b3d30803c094ae80090080692f0019388026323e9c01a2081ebbf0019c882000807b1d006e4880160800ed50db00c8054080052700c7d4802c080030102f054805808015250aa6f4805a0802b550029b8800c08000fb0690c08024080078b5283d88036028cec0182193928003408003b900bd6080145382e80030080074f012f3880fa080207d001dac8096080253d07b0a880200817d710002a882a0,
  0x9246f402a6080e3d100308880660800f25011cec800c08accf30000bc804c102ef4008697a710001c01a4780030080a8050003788056080c0190001648046081154300084080a40802e5b0265188040080cea5000c18807e08057050315e480141e07cc00040800115016dac804e080179b02cb50801816ba800090080003d08000f11045e1402a79a16c0066080010708005cb01bfc101e6027edc00ba0806f3d0003008062,
]

theorem S0 : RSFrame.seg 52999773000000 52999773997814 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410014414100404414014504404504510410510510514514114155154104415554515514515514514141551515555055514514545555554505555510455555554555555555554555555555515555514554515555554515551555555555515555555555555555545555551515555455554515555551555555555555555555515555555555555555455555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555455555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999772991808 0x0 D0 7667 = true := by decide +kernel

theorem F : RSFrame.finOK 52999773000000 52999774000000 52999773997814 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410014414100404414014504404504510410510510514514114155154104415554515514515514514141551515555055514514545555554505555510455555554555555555554555555555515555514554515555554515551555555555515555555555555555545555551515555455554515555551555555555555555555515555555555555555455555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555455555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999773 * 1000000 ≤ n → n < 52999774 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999773000000 52999772991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999773 <= b) (hhi : b < 52999774) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999773 52999774 RSData.cov b hb hlo hhi
