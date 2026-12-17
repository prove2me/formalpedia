-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065497
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:16:17.217667+00:00
-- url     : https://prove2.me/submissions/fb75aca0-7e8a-4f4b-8022-f16c26a8940d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065497. Every even n in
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
  0x80316d032d04800c0802cb7001f2480041068cc007e09d488004208000ef0380f4802a08f2e5b000030802609ccccd000014803c0d997c004607e90000440800c5b012b78800c08c5a000541865380006086e1410000dc801608006bb2b3f80805a09a5e4700000c80020b0f3a700000880c43d2fc0000c0801aab000978803e08058c10005848010080f367005fdc815c15bc1c002005d7b406c40806b8902105481b6080005308008c30320a10066081402100045c80060800b5d987198808c39c13000060800d1f002b3c802e0a9e48000808019330047f8801e1592a40054080a29b0075a4801208032770014f0800c0801981000dd8801e14c3ec00060801421006e90802e1a3f7c000e081580f0005d8800a095047f00000c802c082fa410009f480d02a8064000808007370649b4802202743800300801bd7019758802a031cd400140953d4000a080a3e7001668800c0800107014fd0963c,
  0x8001a5407100800c2b59a80018081a1a90001f8800608010a313ee1c800e029110001c2384e8003e08098a700818c800608001c9415a50801608068b10059348084ab0b6400720800b2d003dc8801414b79000060842a9700004c801c080e755003054800c0642b4007803f7ec00960f235801ee0800ae50022fc81a808050c90002f4806e0811bc30018d081b0765b500358309300004a08027b300245c801c02fcf400201b744400460800805249af880140801f4b05e1c0804008145ed0000c0800c080018d08007510097690044083b73d000220805e211284000c1d904c003c080058f5f2ee480420800dfd19041080260803a79000b3c80a608415e50004f88092080626501ef8c80ac080979300342c801a5ae068000c0541f0001662c81400600a1f6402a20800a9300cd4080fa08005170914ac81140f55a40356082988b0004b88030080058f1f7278801e09df917000014800c,
  0x81e6fd00039881f6080368f01995c80320804e1901106880be08026c30dc764808a08004cd005e38809808028750187588132860a5c002404b16c00220811a550031688024336d200018046830000e1595d400660818415000e6880284e28c800d84cdbc8008604b4ac002810a51400d208000b50766f880e4081bbf900030080c81a0e10000608029a70165a4802a0803e87003a7080580802333000c60810a08372d100037c84720800ce555168880b61b8edc00121c6468005a089566300002c801608004cf2074c88018080386f000a988014081f32500016080040802a9d02d04880305e4b38004e01d85c008408ed90b00003c8188080059f01049c80300800265019fb48018a7ba5400d8080089b001c8480220812515000900809c080035901c81880bc084bcbf0000b080420801613007a8c865a082475500048880521c81ec0002024670004201fc0c0022080375d0006a88054,
  0x8006d301534080060800985749d7c80960263d8005a16db64002a080041901ce80801616b9fc001e08b214500001880442543b00076d3611c010497bc34005e02df6003de67170c006e13ad38004208090250005cc800a09ad700038080890b003740801e0800bb9037a4480b8080033d080079f005ae502b879005c00322377c00006514ab400660873e0500003880101b6bb80024057780006256de4400a23f2f6800548abad0001608519fb00003c80aa081c89100181080540800503006b68805a080db91000e5c815a675840010ec944c40288103a1c0092293450004201b56c009a08001c100dba880300800841010188803808143fb0005a8801e0800455006ea4801808d844004e5367e00018d77eb00024024fb8001e0800a31003494800c09bf9c006402e86c00f01ac9c40062,
  0x80183b00114080080800e5d74e270801201db64001898f9bc004e0805e0d0007c0805a08093c7000344802a034d98006408660a7000150801a023014001e054380013829339000f6a3131400ba0803df30247d080240800f4d1c3b08804027007800541b8940002a3d101c00c6080038f124f20800e0800c9500271c804c123f3c002ab508d80008026b280028534408007808001eb080023b04597901b00800641004a8885400813429000378803226fb54003048e4740010915f6c001a08003a90087d0804204991c006c08007cf0befe4800c081a60900008c803a0802e250024d8803608711eb0000fc822e0805bd50005a08008080eedf003310800c0ac828001e06499c0016038d90005a02337c005c08b064d00001c8046073c98016e0800c8967221c8186080188f083a908014080644f020b48803c02ae90002208013810015248026,
  0x7def94017a026ae802e22a65ec005a9428b000100800d8108b5308032080037327790c80581340dc004210000c103eb688072080033b015f3c804e0804723002058805013c0180012a1ccec002a08015c501aea080340d0c9800240825213000150802a080002908000436039fd00300a37f40020052cc400042bc28400ae11ec68013808a603f0000788372086cf9b000084807e080094d003108800e0bb0fe1000004801608030cb000600801e08081530044f480144ad07401a8d2b7e403360805d95001fe080140800d3d0ce2e880180800b99001bc8802e0811e8700012c80480820b3d00132c800836ba64001ec11650003c0377f80034086fa3d0001b08008080085fd219a080120323cc000c080020908003d702cc2d00d2023780002208079570024e4808011dd54043608528fb0000f0808601fdcc000ab79db0001e082a66700008480300800139042c54802a,
  0x4a2ec0036026508000603afa4000e082bc7f000400805a080082901e9d4800a0802e3f0017588060023ec800a40859767000250813e0800eb700d9e48354b9f52400100800c95001c2c800c0d5cb4001e0808df50057a88018080c2e30005588044080132d001060800a081b29f0000cc802637e38000280802f5700069080c208007db780f34809c0817fd100166c82800800097030da4806c080314b000b94800608092ab00051080440800905190ad880340e3fa0003645f57c0018083b8c002a0800bcb09783080a40800d8700759880041cd820010a08d97c003c0819b8f0001c4801608000a7080016f081fd900fc08164a7000750804e0800e09140dfc8020272dd400f6130c48003644135c0364080013705d624804a0c8fe0006a484f2c002c080308500704c8012080758b01337080940a02a80012082e52f0000cc80426d98000018080556f000450803c080017f043cc880fe,
  0x8000b56147e4804a0b70c8003c08003a183fb4080124ad97c011a0200d800ac0800cb32c8a7080120801885003c0c80f038172c001e9aca70000208002dd0098b4804c07a10c005a427980004eaa8cec00140812605001574810808029a1004534849208027c5000aa8803a02ae04001e0804a3900b47880120f3aec000608d53d300001880420800fd90026348026080042700f59880660277cc00160806f9d0002a08020037760000608015c100b20c80040802ab90618e48018080926b0001d480200800191080058f00e86d000a0801b41055cf8802c0801b7f0153708060080235102ef908034083bb6d0003a8811008110c50000e8804c08074b90004b080180800d3d7b486083b0d53940008830c2100254a4df08017410aa200118080042d0cfbd08044033c98000c949c90005801ed20000c5aac680008b01008000a02e5cc006e08025b10c2d58803a,
  0x80051700ea8c8016090c1d10000308032080f66700023c806a080033d005f28801208004ff407a848024093b94005645cb80003a08040bd004bfc800c0fd2b400d404c4d400b4049e7401fc089da0f0000b4823c74341c00a208030df003b50800a084f891000354804208000f12c39b8803c08056b1000960800e08005932334c48196080018d74cc288044080004304397080be04802401280883aaf00001c806008020b10008848094072ef4003c1a694c00c8081b1cd000134805e0808d790094688122640c24001c31743c00188f0f7c00081408f400641577f40066027fa8006c158e50025e08002bd08061c819ad52e40003608005ab52249480940815cb50011948086030aa000a6081962100012c815e04bd480030256f2800664d6d7c0208080153d002e2c802c0812ff5000cdc809c8c380400760804ed700936080ae4b8244009c,
  0x147c300006080076d0730bc80025c396000762fedac002cba526c03f402f75400300802fab03c0cc80aa080059904960081a2a07c4c0152576c5800480800abd0099988106082e5110000e48024a0dc940002080016708004bd016a31007c0804969001de8800608003e530bf4c801208430550004f8811c1c6ff0001cd580b8001208083570002f4803803d10c0006088081f000028805a5cab0c001215f6e0007c080033b15910880060801e250007a4802046387c00e808002ab007b248032163cd800480c6418031608001c1080023b0602dd008a08a467b000018801e554e74004208023c90133688020094daeb00002880120ac1b400c008021350008fc811208003df0b2950805408002d700b0888002080025900feec807208182b7001a8081860428a40166089fa8b000018812c080001d07ce90801a083b7f70000c4800a08009ef0031c880509da608000c080033b00aa50802a,
  0xcef5400460800151080065b015f19011008006cd0246388094080001d0c33c080ae08002bd080063d00ba3d00e40800067080034703789d03f80a037c02b80aa38c00128b5338000c0811b37000200801803239000100807ead0003f0800e080124701a72c800c4687dc004631e750005c088724d0000588030080112d000fc8800401989000380800083080009d02a261001e09363400960807d4d000578801c080058f1f3140800c09e95800120cf17400203608e4000a10185000184bc90000240801a4d04297880080fddf80214052080018802f63002c8080011905fca0802c0800f590013e8800401f0800002051d34002e20d96000144d9888003c08008054a7b80801603e9c4007e080028d0eabb8803e07d03c001608010af380d90809c080022d0095e88020050398000c0e3f20001c08006658690e8802c0575b00018082fca700022080b8,
  0x805f5700039c802608004d50b7df080241fcfa80178080334701654882b23664bc0242080510d0006b0804e03e7c4000a04dee0002a080022d233bd4801a0804417001528800608049630004dc80a808000df044fe4804e94a7a0001608005fb185094805a0801b9d0051c0804401b4b800180800a63002978806008008270b1788819c0808687001290824033a350002a3a346400140802c69000b2c801c60e1e4001a06a258000a080022371373c80120802e030014d0800202b30c006a0985080048644e68033e0811aa100037480303584b4004e0355d00084094d913000028815688ae0401060856a890001b080740801b6b0cd7a88012079444000c0800a1f07213c80340800233053db4800203a640004029ba40001e14cd84002038570c00de18000171d2168803a080025100774c804e084e415000048804a08bc46d00001c804c08035ef01212c805c,
  0x800b89001d40801e080099b5de0c4802aa79c100018080008308001070a920100026a9d5c001c08294770003cc801e081e97700013880140800ddb04a1e081b00800d4f01360080ca08c97ff000024802008007450aeddc803004cf34001cd4180400082074cc008208015d70a3c80800209f8ca7000014802a09d47f7000008804c020c70004212644400420727680018080166f00f8588014222410006403826800d2080041b00c14480c20275c000064f709c00b802fc7c00380807075000f2c808289e4d00218080364f004a60808e080150b00552c8122080ceed001c40831c0845b4d00004880660802eb701b2c4803e08001010225408024080bf89009878800619603c0088080029300ea2480480801091000f548026080050b132400808a080f9410008e4806a07c72800e4021f3000a80804261000f00802a04f1c4007a0ba988002406dc90002879b4e00072,
  0x6f428000c1bccd00034080022301a3b8802c160790002432e91800544db180002208000b506641480560f7610023acb00cc03060bd310000a36e064009e35b24000640807e790081d8804808000a30258d8835008003b30156088052166e9c000289e660002408248d5000b18800a080010d2d378c802a080024b0095d0800c1000f801320800c5b0828fc801e08004bd0165a8804408007bb0055908010082c8c700015080368e7874001e5d5e980066080127d07a7248026063b9000041d70a8000808000c102019881361a868c006c051c54003c0800161029c6480b61c57f00090263f30006c0802ae300360881e60ca9867000004800611a640002802d3300080080037301a1b080b208006f100425480140284ec021001f6cc04f80800f6700f1cc8046080083f001f6880360800dc9001a3480060564f00048,
  0x10247400420800fd1005730801804c1a0003804b7d001860803ca700373c800c0801f99037594804c0809af70052d481800807807017f4c8096080017b08002d702e9f9002a082ecd300041480e0080112d00884c80180fa964000c0801d9f0173fc8042080046903c57880300f7da80036031f34003c60116c003008007cd5fbc0c803a081941b000cf0807298cacc004802ed94000808007b502cd5c80123e77b8009a0269dc008a08045610022e08002080008b080067f03d79d00a008007096345e4804a19faf8009a02f9dc00144cc2ac004e080587b000d7080a229b8c40084055abc005433b8f400163a4c1001f4923df800580800fb360a39883f26093ec002e047d4800d89d7f8800320804ad501255c8030080161500520480460893583000048800c03cb400048080195b002e50801208fc28f00003c80a21c582800260800dab02c18c805a,
  0x180001340a7508030036f5000c0080b9ef001f3080100806b2d0013b08014080026b03dd388012080079f003cd4800408003df02e49480020800907003038804008053fb000828803c08002cf015fc080503c592000825a462c000e082b765000380800c0b03a80040081fbaf001098800e066c14000c9af6c400100800fa30014dc8030b63de4020c0801bd70012c48076080007108000bf2da41100a227cd2c000c080065b00743480380800fb30059ec8012081755d000940803c08000d308000ef0211b902bc086d85f00003084165a93a4000a6de87000081eb800001008002e70067e080369fa23c00c60800f5b0027d8800e0801f4910fbec80120801639009938804e080766f00058c801e0800f470868d0803a0804031001ddc8066080059f003390800802ee80002a0354bc00300682b4001008002f5070734803808bf4c00400295d4001a080060d75cf38818a24815404ac08035090495d48004,
  0x1ee79000e60f45ec00120800ac15ac320807808000e51dbc1081c20805c8700199480d6540e400104080023b04ebc8803c08011a5015740803403a338004a08156bf00011c8078623aec00222e4970001e028b0c005038018c00160828a39000e588074065fe001720fb69402c6084ad0005e08002cf00b2ec80060b5ab800080845707000098803c08000655f08608010080a4c3000e408096080008308001cd05f2d5006813be5c000ac2d390002a08000ef01b3b4801813a25c0038428fec00285971bc00900802fed004494807e0800115080043f01aa91003602976c002c08aca40010027e1c009e08009eb047e90804622c62c0218020e64007208026c90010d08016034d340044185e240010080038b1f12d4813a0afbac90000088010153288061ea4006400060800493a12b608048724dd000080806113003d408018,
  0x8006c54606c8812c080771b000990803207708c01f80801ec500874c8750080571f0094548010a12b9c0014080163d000d84801c1509fc000601c47000125749a4003e027cb00004083189b00010880060dfdac001e086fbb30000c0802c080025f00e978801661f4f4002c9276a4002464cae400220800ae71618f8810803ca980006080050b0064a4800e08032090084e08022088630b00002480f00802f7506c03c802608007eb440cf0801635f94c00060804577007f68803c08002e3011100806e080254b01402c802e509838001811ae58000c08001e719668080481e8a30007856640000082271d0000a083e1af00012c8048080187700159c814a080004f0a40e88156aeb4cc0240080006d1e657c813e08039dd000c90802008000f1080083300f731001e1fda4c000a0802ba50a5780801e0828a090001a4802a114330003e083633b00034480b408019a3000ee4811e,
  0x79389c01880871423000094824c0d3e7c00701f22c4027e0801139099b788094081172f0014a08086039244009c03ab740012083b7af000058800a080244002ab73090004e080017b08003a90096e5005a080050b004a408018070fb000a20803611002d54801a08003fda867b8801c0bc6a000140f6aa8002a17404400a241eee000466fc6b401ac080198119966480a87711c400520800265083fb8801e080156b004e0c80ae08000ef08001150f075104141a5de802cc720050004c9e2938000e05780c001296fd180012080082101c55c8004080392f00048c803022b45c00661c3d40007e1679ac003008007ed29c48480180801df900795c80020801c45002dd080a0080184307f29080080801ac9000a60801e080446502503c800608002cf070bc88022082bad7000bdc802608003370d257880a808004a90036e880700801e490af578809008008a5015d988018,
  0x803dbb024d888036080123148bb8480360800fd10189a0808830da100008080753b011480824a198edc00f20800167010f188004021600004e080774b00b424805a2fe290001a08001751d425c804008487e100018c802008182c500022c808292d4c800120800ec304a3048014080cc9b002384801e50ff3000102f2170003604d5d400802b47c4002a09e6f000a2080045d4d4dfc80c60b918002c80baf30001a25493c002805b824003008001c108003df00b19d003608003c7080041b0046e1009c06679804da04f8e400ae0917bad000018803008005170030188026210b74005a08016d90103d8804e083005b000094802e041400001408011691c517880240800ae7060c70801c0807c670022f8803c080d2170007e080560e2d3c001e3b8c28009c0cb0c000660800a63001b34800608005570444e88112080378d016cd480f208002c502036080460800e5900b6c480e4,
  0x805dfd0003a880f0045708007e01e7ec01da0800a13011778815ebb486400b407975401d2080006b0a42508272046474003409e34c0032080286702ea6081140801105012ba8803418de90008c080064d6136b8800c08051a3002f608010080023b0800971006c0100060a04ac00540802e010366e480540a212cf00000c800208000a70be420807623c034002606b198003408000e501a100801408016c3007868802803742801700807db70006b88210080033d0998a8816c0810b250007b080260aed9400820800d2d013560803c08001a30542b8802608039790092d4800c08010b10db31c80a808027b3010ba480900810543000574808a0813aad00050081b00800503006f208058056a90000c0803a3100076880422a99cc000c0801051002544801205aaf8000e080543500c994801e0800b5d1c06c0803a080a715004a4c822e080008b08001910b2cb101b0080060d01d1f080688c51c0001c2c5c980008,
  0x8026dd0066cc800e08073f300ffe880460802ec30007d4802c08007cd57d46c804637a508009c019ef0001808002bd018c0080f6d6abec018c0513b400144f67ec0384b8a854005e082f6470005108060a69530000e0807b55000874804008034af01b744817cd1588c0006080085906f01080220804aed000c3c812c03d07400420802b970c1590804208000fb080011b038ed50018438a74000e080006708001df025cc1000c08009f7011038807c0800977026df0802408015bb0087a8800808284ad000178802a0802e9d06a8f4816c0809feb00176480e068b28c007e9feb90007e0996f40588080078d16583c802208058970092a0803808002511984d0800c027e08001c2b92600002136e2c008e2b7f4000420803f3d0013ec809008b5b070000548012a8334800420800ac1001ddc80569e79b8002e08000f108003010549fd00087277a400720800b513d464880460abc54d00000c8042,
  0xb7b9800100cab18001408029690006a0801ca123f80038a6a998004008001cf087a0880089f44f800540800aab0690408036080035504c04c804207fff000460482ac01b208021e900d8208048089e9000ea033fc400a608137f50000f0833c0800133037ae881dc2736800030282e20002a188af400420800cbb0725d8800c0cf7d0001c706908000e08062e901404480101b13a4000208143290000b8804879cb58009a3cfd74005608652bd0001a88004080008b3ab840802008054b300af0080280a23f0008c092fd1f0000288016020cf400260d28200018043570003a0805a11012114832c08ebc2d00001c80e4049d3c008e034ec003aac0783400169da4c000ce0802669000e2480dc084855100003c8026176620009c0802cef000538809408044db000cc0802408009fd104dd880141653b0002e,
  0x93a6340016262830001a08a1e7f0000448040082376500042c800c0824ead00045c8024080d8730026ac800208019ab000f9880700800c25004668804203618c0104081cc1b0000dc859408008cb143a2c820a05d6100036080021d44dfbc80ae080127d04d7e88034080038b0d4760801e07bb4c006208b97bb000020800a12c6fc003608007c90020a08008034850003a5a405c003232b9a8009008038b7000868800a0896f1d0000fc8062080371b00e3808004080073701d74880080827c800640800e270a5360803c0800d87030be8801e3fbf04002a0802ec100175880120800dff00158480149d06cc001041ea04002a064c0800360803659026364804e08002e70800329005311017408022e5000e2881e60819ad50001a485c02e166c009437f9ec01440800d3d177c54802c0800745002bdc800a0cdf80001448066800040800829073a70801a01a0b400486307cc0012,
  0x8002e3005ebc805608060bb001ae080360818c3500011c8018082c7a300005c804c01fc1400180804f190179ac804a08014710a9598806404d6a00020302ba00022025a34003225d58800ac09ff600012080011b05ddbc8018080092b017d9c804208001af07bb2880480803b390147a880480804219007c0880122021dc00784335b400120a3e9000202347900004080341b0057d88042ae8184004e0804639026ad88036078534002a01b438002c080010107937080183b2d80003c0faeb8002e081c73b00009c822a08079690004a8802a01d92c057c0800161013b7c806a2c479800500809c110062d880280801537098c288042080076d007b0c80b608012311a68e88010080080501ff08805c080003b08005c9044481002208ea2750000248056080654b003d90800a01bc9c00125ed6b800480800d1f001428800c23d150006004d7f0002c030b08004e,
  0x80def5000d08801408026050006808010080098900c8a0804456ab68000c08000a302cec0800c080002f08001cf206ff90076039e04002608034af017f30804808040df00c26080400b076000140a448800ae2d51c4001e08002810219e0805409c1af700000880ba3c8e5400480801faf00709480c6080ce6500609883fc0804a0f0173508502080020b0800283007c750002a456a8002e0813ae3000324804805a30c0014045a9c000426ab940038691f0400640800dd300137480141690cc0004080287506963c80060800d2b4d014880300e4648006e35de24000a08024f5006fd88020031c18004073dfb80044c79e40002a025a0c00280d86b401d418482400060865ee7000108800e620aa4004e90a510005a08016190270ec801e08001b116634081560844c930003948006080416b013aa880ca080ebfd003bc480fe0272f804e69b8a140010,
  0xaee8400220801f0f01b240807208008db0d78bc803222b0380018a4c7b80408069c68001208007c9099a4c83f0085c3350000dc801c05031c006608004275840d0803e05626c003a01f2c0008013c3c0002e51738c0030080207d0008948048062604000608b8a8006246aaec004c09e16c005a22555800180800b650028088014080051b006880801835f3b0001cc33c7800321bd49c003a08009a90255c08002020d8c001c080132d0555548006082e4fb000588806c0388e0000824d01000ac0800955020088800646b15c001a3786b800541ec310003608085a90127c4805208006bb60bc4080420802b4f06a91480845ba6c402d60808e7f000b2880f0080045d694488836c0805cc30006f0809e0d160c000a080033db01d80808408352e50002e880780800935103d28802c09763b1000010808e072f240036,
  0x92785b000028809603625400040804a1d019c5c818c080035b19edbc8078080111500155480d214f4d8012c08000292b7cd0805409dd9cb000018803c0801d710ea390802c11838800360800107011fcc80f6049960005a08044db019d7480060216e0001808001e7010670802a08003470062d4801608004cf0122d080b0080013302f3908028080fd0d000240803634ea4401746b33c405b808060f5000774800ec2c3e0000c04d458001208010c9000f34804201c5a0001e0e44f4007c08002414ec42c805ad72ab8003208acc40012080010f03cd70801808003591ef5808024024b08000c0800ce3028ca080f008006ad0f1340805208071f50068948042080219511de88803e09f6ac004e03b600000c0742580076277734000c080169f06ffe4802615d268003c73bfe000340807a1b0003a880060461940050088aa99000044802a080735b00e7b8805a,
  0x808119000840809e08018f51f8c5c800c08075fb002174812c0a0bd4032e1bebc803260800301032e84805e4a481000543b776800381c4c68002e080007f09b78480361c143000d4081275b0014c8805e0804a81010524800e542050002409d5e2b000008801808019b103b60880c0080c7bd000a288022080156b00b40c801a0378200004080cb990063a8806c0800017224a0080020872d3d0000ec801e4c204000a00800abd478680803c074328009608080c9009e0480e408d713500005483440851c8b00003480ac05328c00a40809301004384826a0d32b8002eaaea1c00f22d89f8001c06a6e0000e21bce4004202c0000040a5dc80004841d03000300800503007c508026080043f08005db009ac500580800e21003744806e082183f0005188024080084161abd0802208022750a77e4802ad913b80078080008b08000bf02ed8900ea080006107557c810a08001c100eb00830c,
  0xd7de30003003dff000d80801d5d030380801008001610497a0819408469e50004b883c00e261800fa964b0c0146080031300c3c882560862f99000024803c83237400143a7ad4000a081b9b9000e58800c4b92400026080258d01415c801808026cb00743c800a080229d003ab0800808003cb08606080480c3e90001e080563f0015c4801e047fc800ac082f1d10002408054050cb8000ca1f400003005f22000020811e990002e48046080033b0f807080900802bfd08ae70801a01ff540052080076d2f2ff883c0080652f01a95882e2080175d0024cc800c080004f080045d0674c5007e08004bd008dc0805608023c900162480c608005570106788178207eb800f0080008903ebc8802a8c418c002610002413c696880480276c8001e080229f00571c801c080092b005db48002047ef0002a080150b2c3374803483f94c004a0800cb50020c0803401d71800080de6c800c4,
  0x8c2e4000cbd6d54007097b504008a08003051770c080a88a741000c8316fa0002a080017f1732cc8010080089f00375c8162037188027641cc6400260818300148080158302dba0802a0800029080014b2666650048080098f01b21c801202acd800300919f800560801c4b000ed4804e080552b000dd080300800da348ac10804e080013701723480900800ffb379ea481e008003ad003f8c8042086d1e70001108070131190008608001cf09984483704b2ebc014603ae580016080179f0186cc80c8080158f000d4c802808011a100108c80241bdddc005a0800e2f47247080d2080058f0067a480020cb4f80084080127903dc4080d801b370000c37fb6800042114d00114080022308004810137b900c81344080094080063d175f50801a06c1f400120dcec80034080c3170002708012080252706978c80660810f03004b60806c032d1800380c45080084,
  0x377e8001a2ddeec0054085505d0003448006080030503c790801e0cf1cc0042034d30002e0804e1d001284802a0634e0004408003296d314880b20800125018d5c80600380dc00cc10e3cc001403de5c0006080329f015e18803606ac64000c020c740030080066513462c80e803ea6c01c402bce40228080179b0243bc816e080019900d0c0815c080b8f70081c880fc083fb690005f0805e0804e67027dec80300b904c002408005fbb796b4803608471050002408038080048b00c970801e08000970b630c802e0d0b78004217a53400780dcc440084080702700057c806e0e6ae0000a0804f2d01023c80f259d458004009023cb00001880c833fad802860800cb904a9048018080003b163aac821e0b3ba000906bc140000a7fc82400140800b038a2e94803a08000c70800277049dd100300801655001590800ea3265c0004117f3c0020,
  0x803001007f1481820746180108051b48003403d38000140808c8f0087e8802847491801209a14a8003245c60400f0080f8e700016c801c0800097088af480d20800b93005898818ec19034019c3800003b1812c801e080010f031038802008075f500045880c40800ae7015ff080780800e9501ce60805608040b7052d8480061402a80016028df400020800115019dd880a8080a4590001788334020f4000e61a5424002808009890175bc801e2d928800ec01a470005a0851ecf0000748066080061f00e0b0804008076db0027908206080e789003a2480760802a6d00e08881ce0800b298411f48014080046905a9348042a151b0002408021850c1cd8807c072a5000480800133017e80806808000b5018af0804e08007d3080eac8024156adc0034033b94001e300b880066082e5a30000848132081cba9001c388068080a2d1000388807608000e908001393654fd03d89db924008a,
  0x80023b8d0f4880020598b4001c08001cd00ef34802608276bf0000a08004590ec8002c08027af025f0080360802b3f001f64807e08055390003b88010080625f008b08809e0f6fbc005a080b6b3000638817a0378d401b024236c01f00c390c00324c7f9000660801645001cfc803408001157f20cc80120b29f8001408001df85471080a802f560005e09b3dc0002080605f001e20804008006c50043e080320811b2d0001e480521bab48001e080f07700326480c808000b50570948184084d7890000cc802401a30400e00f2b940114080726700087483de080049d85100882ac08004690050c080100802345000c60803c08096c1007e788042080059316f6d480320ba7c0004608236f3000b7c800c046f7400300acbfc00260802f0500d9708004032d78000c08015d7002c70801e073c14000811e114001002244c0098379a7400848209fc0118,
  0x4b952800260ad92400060805cbf00029080280814a2b0006008060080493d0006c0806208029ab021e54806a08ccfbb000018814408ca6001c808010871a1a508050419990006604108c00288757e4005c12cf7c001208019a300c4b8809a086f6a10000e481e833e264012a02bb6000a8126c30003e0808563000424812a080062f0e1180808403acc800d2080397d0005dc8044080a24d00619c801e093ad9500001080ae0800a85009494803a0800e1d6bf94080180380d00014122698001803a1c8000406111000020a57cc01320800f0d209f6885c28bfc7400360800f59120558805608211f70011a48006083360002208024cd000b1c802423409c000808182ed000e0c8036080a40f0018c8801e0801ec1020fd48006649310009a427bb400447f2434000a08002690ba1808138191490020a080b28b00135c80180800751010ddc8072,
  0x8014a1025a2880080800949006388802a144eb400302dfeec000a64ff5000080836a57000580801821a6900034080384b000d08801254e4cc00f608004c12d1ff882661f6d0c00c4386d84001417a16400220971841000018808c07de00001cb254f800265d85fc007c08000fb02721c80080823a31000154804e704b4800c00872cf70000c8801e080033b48cbb48034080013d6cfd74803c080472f009ec480440806601013aec806c1954e4000605dfd0014e0e94fc00fc0247d4006608375290005d080448c4f3800300384b800f60800e4b00352c80421087b8005408038a704dbd08054080016700ffb8805e18a1ac02060cdf000004082782f0000a880ae02e5b40060080f6df000114802c03ca04003c087aef700018480e202eea800743525a001a80254d0005003c6500018a53f40004c,
  0x80050b0b392c802e03e32800ea0801003134364804208002a507e7208032102f34001e094e8000de051094001e081df2700029880520853dc1000204803204838000040bd22800f2080b9a7008b4c801c085ce8d0000cc8018da4ce4002608003d700c760805a083afc30002e48048296d5c003c86974c002e08393e30000a88054100002f1638608062080763301651c803c06898403b8080570100057c808c081ee3500030481ba6b85d8008c045250001e08116db00124480ea7d7ec000660826f0300008c818008fb78300004c807c082d7630000848014082330b0000bc809008227b900112c800a0810d890043e0803c344ad800480800df323ac48801208376af00068480300df23c003c0800e7d2580b48078706b24002c080007108005cb04f8d5013628d41800063da34c004e080045d10044080d408038410019788046080ca69003ad485281e5d8400089e38840022,
  0x8054610095fc807e081f7410005d88016081355900407480a204edc80062052f940022080fb47001170810a0afeec012474d5ac004e08001d301d6288068080364f000e18800408009eb102a80801808db10004e0801bd90087b4804a082cd290000e0800a38bee4002c0802afb0031cc80ac64673403fe42cb200304416238002c080067906250080040801723006e88802608005aba92be4808408228a9000394804e0805975000de8800402c700001e0800dab7ecf3c8074080427d0053d480280800fa1001554805a081d839000078805c08005db6e26a080f0081dc0009c081bb2d0000b880420800eed0118c4801c0a3eb40030083fd0d00003c8032097d38003a0822d51000204801a06866000300802c2f0017808184080071300d728802a080156502b1f480260e4818025c080024b08004490181e10374a68a48007c08002230342c0801201b1d4007230ab780030127db80002,
  0x85ab5400042f742c0002067d90000a08191dd00198c8062080ba290085788006081719d000c4c8076524be0004208002578c5b6c801412df0c009c942a7c018608003a9013a3080e2080194515ae3c82120806d7b0016a881b00c84c80042088047f00002c80043e8e3c001208020510144d880449ae8b001f808002591dcc808120082abe70001408016086d69d0000fc8002021e5000040814f5d000198802a08000fb0bd09c8014044a3400040800ab5004e9c803c01a4cc005008049690138c4801c0800593c95034811602a508022809cd24500000880fc0800095017b40800406f04800065a1fec001e0800101080013d069511002445dd280012170bd4009608013910c18488054080008b08000c702ac3100444c0ce80004b297a00042080141b00585c802a34f0c80024456480007284936c00120800175166278803203f28c00f0080394100af3c8138,
  0x27e440006b0b528006c0883300070038d900044080a88f00015881a208003cb007c7480680800185024a4c816e08054350004d881300800329080060d009b89001e2e1fac00440801085008864803a08000c5229f208002080004f08003a914766500600800a1faf432c802808002abce9634807a2394e8035a3ac894002808000e51297bc809210000a3d4d2b0800a0809283000d74806e077bc0000608003771d142480282ad014004e52d14800149631a0009a0e715c01ca080007f080010f079a19001c08003350800955004f21009c048b880036080d1b100180c801e0803ed7000540800608003b3da27f4805a0fdb00003008001f708003b9013f210002a26f4c00960a1030002e080015b080033700a35d02126a5e50004008000df01a85080140a5d88007e81c4b401d8081a0cb001c8c8186080b17900021080320825807000094804c080586f000c0c8038066afc001060822c003c0800a6f002f1c8068,
  0x8013eb00c84c801a080042d07a5d082982e0aa00014151118004025975800a40813a990015d0803c3f13b8005202fd9c040a0803e6500044082501dd1200020058060001608001df05b4ac801814618400361acc5800200e5c78004202d08c0022091ad7b000030800603c6cc000e8e68e800040800287080051701332100d20800107080022303fa2d00ce08000df080024100ff21003c08016d904014880103d90c8000208204070004ac801012432c005408000b511517c801449392401740828bd300034c80a80bd5b40120082588b00008c807608005517594b0820008000e5058bb0803609b1440022100003d26dd80803608006cd1b258c81be08829f9000038807c18936000de089726d000024824008014b10042cc803c080017b0122dc80360ece800038a74d10000c08028070017c8805808000b508f86880020801675019e64808808001cd01cc5c806611ff5800da,
  0x8126710001d4807e063c18005c089e60002478a53800d254d474000c423d6c005e0cb0a0003c1109580042080006d0800071031c2d02c63733b800180803275056198804c03cc3000500800083676b50807c08011050212b8816417e0d002320800481182d54809e2491900112081089d000144818e08005577c7cb08006a8f26c0024139024001208002a50079d8801c080059fa4baa0802a0800a7f02c85c80300800bf5031ca4802a080062b0c6888801408006df047e70801c08000ef056928802c0801849000b608022c9c024002408008bf0079bc81280800d87022394801c0800cbb00782481923ee8d8009808001c905b9188006080214f0100e48060080336703e41480d2b4ae0800540800655904be081a80800089059bb08272080a86d00576480520829489000438800e08003350cf9bc80040804c0f00089480240827040014038f74005e0b8518005c16eb80005e,
  0x2a40e4006a114a20001a08001cd25af748018082c7e300007c803608003b300c190805a0890b402ee0800761038c8080780800455180850801c08000670552a8800c15294001a603f83c032a02d52001661fe324001e080fa9d000198800208016cf01a5dc80060801181004e98801c0801e890088508066080568d001dc48002080014b051f8080160800f470225cc80424670d0004408024a10047f88004080148d044640801e3a1dfc00060800971001c08810e08539570001bc8042195a68000e080098f02aa84805a02be2801ae08c3757000054819201c36800fc08004bd196a70813404418800120dc5ec00480800e710012d4800c240124042a080009d08003fd047aa9002cd7bf70002808437450000608026080041b0245cc80280807c8b00783c80500800e5d1120c4803c84646c004e060890004601bb1c000208000c50fe600803007e2e0004608171410009548060,
  0x802e1f006c3c801a030ff8001208008230084c4800a053940000c080214f017418803ccfff90003601ff14001e40ed980092080230b0079248112080251300dbc081640800647018748801e027214003c0276d4000a0463b0000608065570080ac800208000bf015be0819008000f1a2f480841c080022d195c6880600803d9d0070a88036094dd400b808003fb00e214803c08000f10127ec8002080035f02977080460803b1b01fa7c80121e7c80002401a7a800420228e4001e0f8778002605522c0060080269b00100c8006406820007808002e3017890800a083e9870000b483cc0841bc00120801e2b001c208086080b015007a3c80e237b09001380801b7300102080020dc51c006001c28c0012c33578003c0694000006b8312c001008002e7009114802a080143b08dd8080300848ec30001e0803e05f48c000c08003a900efa4806c,
  0x8010fd00a2148034080030122c26c800e74ce780018080bd1d00063880700846231000198818c080094d025bc0805405b9680014080631d009f70801238521c002e080048109b4908098080550700e740802208014991259ac805608a1da3000050803c236798001226fccc00649c4f440248094bbc00e4071ffc004608025cf0055c8806216778c006a08002ef015ab0806801baa0008e0808c5d000bf4815c0800515109c7480de03b790006208028c1002f5c802e08003fb0267308008080130d126ca080a2081479d0002ec804208001cf019ac88360082602d0001d8803608001c913f3cc80100805219000e64801408000e5014b3c8036063b48007c080fa1300054080062963f40024b530bc0428080041b0298048162122c680048080060703e2588012082824f000184807002b37400260efbd8003408005fb46f170801e05079c002417163c002a08000590995588006,
  0x80406101b8d4802408b1fbf00002c80109a9a34000e049d98013c0800427211ec08020058d800046080357d075e348038080085301613c800cb8e50c00040912511000024805a76035000b4080147504fc0881ac27ac3004da08048cd00200c803004e62c006c080ec5d001a54801608011390021a8803c0800a9719cf208006039e64000c070fbc003602103000362937840020080a55b001b948040190f5c007208014e70024c08060080019908004ff00ea01001a08040db00175c810e08251a1000f5080c00800191030130801c031c68004a0806bbd003f8c8006035e58001c0802719007020801a91499c006c0802b97000524804c0800925117684815608004d5082b90849e080128f001f5c82100800065076a3480140908e4003c0909ea70000148012080664700da5080060d92dc0006080102b00a208803a080944b0017f48092080042d6f7f00800432fa48000608015c1000abc8080,
  0x803b71004988801c08001750800223025c510032080258d00816480520800347975f48800608008cb076df48008080063d008914802203a93800800800fe900278880b2d3d184009c08004cd087f54804403703400607a3eb400880803b5301404c80d20803e09000d50815e08331e500004c804008003fd00fffc82ae880358044a7ca69c01ba0d0170012808004eb04fe20800a83c8a4001e0805b1f006630803219120c00280800b931e8dcc803201c4080016080f319001e6c8030082bb9100012c808411ebfc00060801af30068e8801a0823cf500032c800a28245000260809feb0011cc802a0ef1b0003c0805ca70006e8801c6787800066080033d46d52c801207ba50028ac301c400c40d1784009040bfe4009208038d50044508172680b74019a08083a70011c880fa47cc94013a0281b000300226f0000c0800935003d48803c6952400042,
  0x4471c0006080009d024d10806608008270f752c80880800065023acc803608001eb0a24388062019744001e28a1b8003a6463bc005605aad8009c0801511028190800c6b0758001c0800bc310fc20802a0800a31079f8c834404b93401fe2cfdc8002819948800ec080109d003fe0800a029fc400900800c730045e480200800167080068500f6f5003a0805d55004968803e0800313080037702132d0070113de400140800049080011b07a3d502e00807b8b0012cc800201c070002217c16c00440816405001e2c80640800fb30d37048074033d6c000408d3ceb0000548020bff5940022ced4c80020c78968005202d54c000c0801cf90027fc80740795f4002808003d700e31c80360801271000c18855e05220c005c019b2c0040084767d0002f480301abf8c001a08002d701da80801e08007b5068dac80180bba90100000480523311d0000e16292c0006,
  0x80016771ae54807e080036d08007b5004c4100280800dd50031b08008236f6000487544f0000c0800905007c4880d008002bd006108800e080050b0035cc81c808314a500010480640a5c6c00440800c8300606480420745d80018262ee8006a1d94b40030140904002a0242a0000808158050014b0804e9b10f40040080370700503480e05670c4005a080b6e10019c080240800e9500195880820802b4b0046a4819439330401cc0447fc02eeac7778006608011a50636b4802a08001f33cf918807e6ccaa40018072bc4007842dd4c00c011507401f801c3bc003803986c001c02ca6c000208017f329d2008006111034001e095e48000c536c60005a08002e30076c4801c081140b001a7c80260d0fa8003c080a8b50028d08004ae487800aa080588d00c5fc808a10bf80004808038ff01c8b081180ce4c000f2,
  0x92af8c001602c880009e08062c021404c2fc00ea3c5ec801e608448c100003c80b608040250136d080280adf4001160808957005b7c809a165660006c08002dd005d1880140800679004120800c080b3a5002a28806a0927ab300003c81f20879dd50000308128080012510ec40800a0810429000504801a0831327000118800a01df4c000257aa20009ccd9a18002a080569b0134fc80c0080413f003ddc8084082737300005c82ac0801e4f001a5c80a009dfec02f42dd8e40030045e640002050e5800060800be900e434805201b9d800060f6d5c0020080480b005fb48054076d4400060804021025378801209de9400102865b400086e269400760800a93756a9882a8080c047001a68823808001070ae31880368862fc003c0800cb9006864802408100730014c4800208013c300b158804694794c0068156854005a151168001e,
  0x20b5c00480801bd900159c80260803a63000dc08108080206516717080e234adb4012e074510007645d38c00a81277c4000e0afad3f000008816e03f01c016208017bf130ca880940802f75004dd081740f4368009208013f3205844807208082c700038080300807edf0006e0800a038f7c00500806485000ab4801c13f6d4001e0838a470000a8801e080ec210018e4801a0813409000188802e08008ef00bd248014080dc390005b4803a41391000d875c1e004520e89f4003408106910054548012089ae730000f08030080015d0d63b0802a08014450eaa748014c3a0dc000c04b304008a81bed8004008a3a800180800293335f8880200927a9f0000288028c668580104080a53b000e6080540801aa7012dd8801c0800133080055d013c81000608b9daf000024802a07b2a000b6021c4c015a0800329057f008066080368b00bc34800e019a48000a0221ac002c,
  0x80009704390480d6075d68018608032cf01140c825e080050b035070801e0801a870953948014080009d0bcf0c803a0800d8b121ba880321356040042872470003608004a3038134802a01c930004808008f923006080340809e51007ba881800929f55000018823a0810e0700039c81ec08134d700030c80d40801505000b84806c080120d00178480b49c10e4001e0800107b22848800c080509302fff080280eb7a000140e75f80046080009d08000df0178bd000835c8fc0030080a5110032fc805423b4a4002a20174000280802c2f000e70800608009a900a4c4800e0800683002cf8802e080164508e9a4809e0800ef922ae30801808000650684808084028318001e47a4cc001808051b9006ecc804808794d10000dc803c056d74004e17f3c80060080b0e10097a8803c08004eb00d4b08028080c6850007e0809c080051b00d278810408011f501b620800408b7e8001e078504002401a52c003c,
  0xb3d7b002a00831a99000270824e03da840046080305503f018800608010e7001b9c80e0080010f402b848016080021d0a48508072080c2e3005844804208009550284b8802c133550002a09fc8cb000014809008008f500d2f480368e3150000a12ff54001e080d7a700030080540800cf1026dd8805c08052c70034a0804627ed9c0038080538100cc4c800497b11400145360fc0010080253d002634802cbb73cc007e08002f50677008090cc6860010e080990d002b6c81980801297001b2c83480293d400123350e0005e080827b00eb74801a085d85d000230802808022750054608030043740002a02c40c007808000df08001df18818503ce0802a25000ca08030080277f00e30080100808d0b009ae08048019b9000188d94e0001a5384b4001608002a5165cc08006080041913740c805c15f694003a08000df08004eb03a4e9000e03a0e400707f233c00142d3f040060,
  0x17a0fc00300972b9100000c808402646c00866be4c0007608d20df000024804408001e7080074500c365001e080010701d510804692ad7400681b0c440028473ff400600811603000834800c37be4c00440382ac00220810c1f003cc0804e0801f9d094884867408059e300310c80940800a990f62648050034eac001227f0b0001e4ed07c000a080620902058080cc0800c770069d880a401d4a0021c080006b62dd28800a080c3ef00060c801408005812a2474800a08666c7000198801a216f64004208021950b19e080163767dc0002080349d009050801c0801459002f28808c080526101502080341332780006080100f00774c805c080c4bb003554800607f348000a0817c7500063c80ba08796010001208044058fa800160ab72c0096080299b00084080c808046810066108042081515100026c80be40515000ae08cf1c00a8080246b03507c805a090f2b50000308300,
  0x80011518220c801c080006d0ae0cc804a0dd390000602e594021408078950031ec80080d9cb4002408002c50184dc802e08000ef09efe880aa01f66c035e61f33803680800dc75e1be8800434b7800006080020924fbac800e0b01880046080031324a2b480c80becfe1000004802e3f28e0000608004690e4d2c8048080057740e93c804408000ef20092c800c1b87ec00342142e4003216ae4800100800067080009d3133c90020c22e58004c080074506a620802c08017cb001538800c516a7000103e0fd0009808053410359e0800613128401bc09e114011408065e30196e482be09258d300002882c4080074b17731080460804c730340ec8006019c6800aa080019108002a1015365002208003771c3ec080060815e21000b1c803c0803325001704804408075d900537480c60802dc70052a8808e0800e8720eee48024041ff4000208119050008c080226b420400060802b550bd330801e,
  0x8054b300353480540803bb7000eac804e0805a7f001d28801e1972a400020808c5d000ea88010059ad800aa073e4c0072bc456000c4080386f00502880200800119080052f00e3c9002a1c4644002e080006d08000a7082a29002008080db0144c8801608000f108f7cc808645e530000a321e940038080082312dda4805805cfdc002608003df020170803c2294f8007008188330015488098055f8800104957c8013a0805f3500196c806a080010756874080320800bb7064eec803a08000e59fd51888b2080009509fa14803809e286f000014800c0800d0103530c8046080002f7e8730801208009e3004d94802c0778ac001c09d0f9900000c80300801a6912825c800208008290b47b880344f0d100014080351d00f0f880240809635000280805401a91800060940fc00669f8900006c172528003a08020e7000fe4806e080240b0009b8801008003df004848802c08020470d742080660801bd700107c803c,
  0x5b216c0004bb21bc00020873dfb000068809c10adb0019279c58c001e31633000d804a680006a0801c2d00780c8030080055d0c426c801e0803eef0041d08066079f1400f6556518002ca75a000094b29188002408092cb007230807a080a141001054808239ded8070a0804aef000304808217aa80000214236c001e9c67c000400802d890036c0804808026350020d080440800fad079468802a174b84001e020e18000414b2f0001408016d300b6488006080035900c044800c87ad74000602dd18000a2c0cc400381bf694008a080c0ef0010a080285f8f5000240803491001e48809220c69c0010019f140014081526500100480dc029e14001208123e90002408024080b3c5002568804a08000bf4a1c7c811e068e3805c604b4f4001e080353301e5e0800c08000fb010d68804206b15c0064,
  0x8000a706ffcc80260812b99000388827008034bb005b8883b8085ba0f000138800817c9f8001c080003d08421080260800b656654bc800a043e30000202cccc001613e5a00008591910001808035ef076960809408002f513519880608e8678001e0fe8d400c058e1d4003608180cb0001b0806008008cb1772d08260080049301cdf081c808006654fd740807e080044500e11480220808ad7000600801215d7dc0024041cf400380af054005e091b78001e080c10300228c800201aba8005e080236b0127448050080095f2ec70c800a0801327021d38810e63696c03a8080065301e564807801fd4c00440801f0d00074c801e0800fd10aec8880060800e090c2a2c801c34278c001a0801d4b02d3e0808e0801dd705751c808008119750004848082080283f00180080e008e2eb3000040828c0800199018a98801e0219b400780800065064c14807429505400ea11a4c00036,
  0xdd20000223220ec00980800f4d664144805a08000897c00d8810e0800a1f00a85c834808002c573803480b80c276c0008c4a30c00a0081386b00072c801a08065390098d8801608008150c024c800c10000e3024c9c8024039d5c0042080095900229880683aef88003c083f767000520800405c988004e08000290fcc248062088ac43000038825e08149c50002fc819e0800a31019e80801066c1200014080061f700e08800a080032908004cd00f115002408000172400cc803c0cc5c400720800071056e80804e0800e75006dbc8272902300004c0804d810023e8814607d744005409192a500002c802e9e9c88003202c77c01607e7f44006c080082300210c800e088257f0000408012053ddc005231f1b80042080010d080014b03483d004e08008db0876a8803e0803e4100256c808e08002cf080041b00cfc1005602507c004208e53e5000010825c08ae0b900001880241d0670001a080043f17744c8064,
  0x804d510010048048023a7400a21f7c48001008077710085988080081405d000548801808001750cae0880120990b91000014800a16fe90006e03f14c003a0fe22000680800869270550802808016d300138080bc04814800401ad82800080baf38006608020e30cf8d4809c1733240036121ef8001208019cf02655481ba08001cf0e34f0810e0804337000c54859a0802c35002460802408028510041b8802c0801951016480801608006d30b21c4802608008dd0026f8806401c2c0006606db3c000815149c00700814327000924801208035990017a0807a092585d00001480be08023270a27b08054081a543000558800e098464002468a7dc004e03d768000c0818251000bb0801e08047c300694c8012080316d0005308078171fa00028052d100012080ae5900585c809e08001c9093290802411c698007608008efa7db4c807a036a28031c08009050800708068,
  0x800623021828806803d13800ac0800737001ef08084080327b05a2b880600801247022fc8802a1aa0cc0090080a85f00315c8008539f0c0024080f48b0005d4807c01cf7400300808ee700021c81f201fce002485aad5002880801b7309c04081800803d3704cdc080420801591189994801608015c101221080c02318d00074080063d0f94e8800411016000260853947000214801008bf44000e1218b8006008002b300e2d8801008038e101ea688018059fb80084080077399ed00805a57d71c0012040458001408039fb00160080427501dc00b20da718004e08000ef087ce48086080208913b07080fa045a8c03b024cca40010080285d000b64804ed501200038145a3000043596b8004408795f50000a0800c08008831ba0d8801209ee1c001c2513640078590ab403c0381c8400382586dc000608013f9008200805a,
  0x800119080015d0ed9c1003208532b100003484b6179210016008120e90001508224a5c2d8000c080458f0019d080d8ae2660009a09417c0078364e5400424b4c38004222b3e4003002a87c0048080085900f324801808003050072cc800e05fc78002e30ed840020a1417c0048080c9bf005d8c800a465d3800240801afb1a89508018080031d044280801a080479900714480185e48fc003c0808249006304801c080059f24b274809608000610954c08018029a30008c0804c0101d728802e289614001e08000df080069d018061001e0801d3502ae048054162b7c01a00b7ebc05340800bcb00211481de080428303f13880aa0945e950000148012088800100002080040803b530022c8806c0f30c0002c0802345001ef880040214200086026c7400246940cc0016080045d0d0b60803ccd1928006203448c000a0a7f10003226722c006a,
  0x80036d02f7f080f207faec02e81a16bc01e4086aa75000054806208001b72064d0808e0804e0b00033c80245066dc008408009710597cc801e08000591f18c8801408057ef0010408030080d9730041e0801008299570000c080628ea654024a01a8c800cc08015650d44f080504e7bb00084080041b04572880361deed4001008014e3020c34801ab2b088003408010f3029a00804e0801d21001f2c80121c7040007a08000e5ccef5c801e0800eef00145083ae28055c001c2e6d64003c211efc00cc095aa1700000c80a40cf14c02ca0bdd9000d208df73300001c807e65e97000700809d2700d890804808042f1016c8080245cdd38004808393530004388036bb356c001208f1a80066abf2c400147ce094002e45fee800266d69b400040800125138e348048037f2c006209bda0000a4bdd34002a1ae548003c,
  0x435594002a135f30000603312c01ec08002e70ed7ec80320800097036e4880361df284003608009ef11ab30805e0860ac30001bc80146d618c00300a3cb400460801b9d0d34a0802618e44c00ea08493f10000808058080986b003b10801816962000420801f85015edc8084937f2c005aa73d60008c08425990000b880d80565580246b097bc041a0299c8003a0dd1b4001a080083377f270804008017090e91f08048080003d9c1da0800c0831ddb00046880b608032c9005c5480901da1e400f6080025f0415708076152754006c0800595d706f48036081c2c7000120800608003d16cc6cc801803b01c002404176c000e16414000126e521400340d383c0006045768000e080222b0507ec80640810c5b0000fc801208000b50bd3608006081a9930005ac80549f5034001e032e500024080e7cd000138802421072000a8,
  0x3d260001e0815079000d8c806c0801a3f06b5148006086cb5f00018080cc0802b1302119880440801bd110d4208094080663b00541880842f11b0004808000df0239a0800608041ef0362c480500b04ec000c0800a7f2232ec800c0269ec002a0802b3f000ad080b80800d79056a0080d88dc6300164080020b080038f01605901c0080009705848882e8080004908006cd0677b9001a039b140010080040f07c0d480120804e19003b40805c0802c1706635880220a59a3900000c8032082b6db000a60800608079cf00944c8094693dbc00c80803d3f063c34801e312520000a080038f0355748066024a80000e08016cf11b7a48042080042703aae0800408001af432dc8800c0a104000860801a2f00ac2480a00806ae700405c800e019f580064080a577004b3080141b56c8001e10c95400062bd8a0007e08021dd0b075c86a80805eaf0007c48004081bd5d0004bc805401fe6c00320370c000100805d67027de080de,
  0x922f2c009c87d524001e0800c9d049e60810408066c50071188018080263f00d028802a477214001808bd14000608019cf0357288078088f1a900002880a0080061706cc78803e080135d000d2480460301e0001e1c09d4003814b6dc007e0827f2500006880240424f0006408001190425b880c20802983002744806003d5f4042c08053b9008974813c080f4a300018c8012583d7000381eb5000010080090708df60801202f934004e08000e9080022303be21002008001f301192080165b266c0056080bac1000578801e0802f4b008cb480160801c4f09d4a0805c0800175080029500df29001c0802a250156f08006080048b00c39c80180801b410ceed480201cfc24008202d5d0000e0805d47003fc481600808ac7004fec80960800649043698839208044a504f92480f0080bff300052c807e08005c903d5688208080a3af0004388188085fcf5000248800c0800139071e9080068af8540004080050b00a074801e,
  0x3534c00200804efb0012d4804e080008b0800097076401001805d37000e20802d1d004adc811c12e53c000a39744000080ac5d000223879fc000e08676270001f0801008004630399f0805404a658001808008a5003d08803008227b10000788156083abf700027c80a2080177b001188822a38ffd4038408005cb008bcc81aa0b35d5f000008807e0800175024464800a7174380054080035b00846080140801505003f8880d008026ef0094c8800601be64004284bfb80008029a58004c083db9b000060800c1b6e580008080027749be18802808001f7156a68804a080009506f94480060ea9b80028038c58001810d1180026080033b08dd248004080bd710002c480142bd5e400940803acd001044806c08013450066e4800c08002ab81aeb48006019f3800060801583002034805a18e058006021f7c804ce08399af0001a4801808004bd0183fc81ee0800e4b0ec2408136,
  0x8001af080025f01c2cd008008059f500032c803a080489700b0b8802c08004bd08005b30084a10006080aed1006a048096080cb9f0023c880220d15bc00389b783c007008004a3068364825a0801bf70066a0802208009ef01d5bc83da0803a1500071880040800043080005921b9a1001e0332dc00ce5747d8002403fd40000aad64fc00020801843000fe8803008019490086d8812c1b25100160146eb000240876ae7000048800608f6ac0042037fc800480819d8f000798805c08010e7010ab080ea727c5400040807187007d1c80083ab484006408005c907bda4803e080112d1e89e0801608003054f4334808c3f3fd400400802665000c24827201e7b801f00343c8015e08009892d2b34803442cc6c0056242f6800060ae814001c08036ad000d8c800608001614e16f880aa09c7d9500001c8018080157d00451480b2a839f0004e080103d04eef480420805f110068d08062034eec0088,
  0x803d7300065480260806c2b004e508042080386500073c800a0ae6a8008608057a9002c848052080219700412881ec08088930028b08060710790002c312aa801988bf358034249978c004e081070b0026f8803a08004c1c03294806c0803e81010b9c81380802e3300099c80540800d030089ac806804271c00222fae10005c080d82f000e4880ae083c7a50002fc8084080696b009d94801202e67000ac08000a33d88588054a51650002c9e3c3800a208001f701421c80a8080051114a394800a029490002a389424002a08043cf00cc788006099a03900000c802a348168001e2329a40018081ed6d00024c806c47795400300800b9b053d54801e048288002a08085b7000bc480ce05f5580118dbd218048c080f93b00201080560800be1055bbc8028080052900a8e4801a7b9560002e0fd14c0002082fe61000440802e09fe94000e3598d8008e,
  0x80163d0377e4802a0800f171f0b8880be06c8dc038a0809a5700d158814c080121d001bd0805e0e366401d4080490d005124801a0803761000ad880420814687002bf48120080021d02a1dc800c66b4d400120b09487000008801008008bd0026288018080099b0777a8801a0802777008ec480520800ddb001ef08020081ba390005b0800a028ac400123c0ca800f008006a10313f880186197b800060805cf90030fc800e3261a000f6bfc7dc007c02f60400fe2b6e40069002ae600052084bed500003c805c080652f0002548028d33284000c0be4040012611118000608006d307271480480807f3900648c8048080066514859c803029d9fc003002a534001e08023ef002b5080023ed2e4007003410400480800fb500186c800808049e70007b480245c608c002415e78c00220eee1800780818e830000a8803e3ed80c000c080325d001a44801c,
  0x801ec10e1628801c0806df700492080080810e8f0001108040080340f051510801a36541c009a080097711434880080822481000208808a0801bc50c211c809608001b1034178801e1eae8c000a0800bcf003ca8800610d5bc0008082b1a5000b2480060805777007220802808003fd4ee370801408042890008a88022080febd0001d4802408006ad0bfcdc802005152c0012613df800520f60540014080007f080021d1c83ed01f20317d8007c08020ab0649508210081428b0000f08270080094f013ef0826c036458003001cd38006c080b705004880803c0464d8000a78cabc0032071110003c08002092e6a08806c080002f0ae040800a4f14e400029ca298001e08000b308000df0c5bad000a084a113000168800207efc40030081032700049c808a43766000ba0c70f4001c64a97c003808018b3001d0c8034080017f00cc248066080a82b00cc3080da0713cc0130acc3d40038,
  0x236dc0000821c910000c0801ee30047a8803408000a3020190800601aa54001403ddec004e08003c704cee0804c080072701081880780800823033438804e16548c008a080078d0c4ba8802a06fe04076aab388000040504a800861892a4001008000670621cc808a0298f800489e31480024080083f1294e08030307800005a08016d90140f480060305400038806dd00012080094300744480040994771000024805c0800cb9707c0c80be0800f070dd430800e0853c210000bc800c01f16c00180800cfb0b9f54800a807f48002408001cd037b90802a0800829005724806e048880000a02703c00140385e4004e080290300219880e8c06d9803960f8a840026080189b0034608006254104009c023924007c08007e10092c4810a08002e30200308304ae16080044080004308000bf072381000c0800083020e8880e4143de00084,
  0x245690003c0298b800340802ff901b7b0800e0854c7300032c80420816f7f0009b081900807fcd008f7083024bb19401ce08043e1000e5082c214c8bc0074080010d01c24c80100b1684000e6a92280018058e280022080005304ebdc801e083743f0001c88074081449500089080063a185400120805803001760803c02a3f800460800f530011c4803002961c00260805381020290802e0807207005364803608001af0105d880ce4f382c002e0800f17640d7080440806a91002d88804c0800985035790807e511bfc006c08002f9110bbc8002097e2802c4082896700053081ce0802cb302b0fc83ae0808bfd001a08801c08003a100ec4080902b06e0008cbae878004c08056ff0002d0801e08008ef00558c8054081268f0001bc808c05eab4002208001a5cdc6b0800e080033701a63c8076bd01c8000e08265b500005c80640800a49001e6c8006080174100124880300b3d1800cc,
  0x800989268e2080160aeb1c001802dabc00a401ad1c00161ef09000b00f87500028080cee3003de0820008004191a7be0818657f52c033005104400040bc31c0078083de710000cc804202e63800020802ec3003124802813a7cc0036080cea7000cd88006853554006c080028d95fcdc801a02ffe0001c01f818000802b1d8001208aae9900007481362a7668000e64307c002801b30c004e0800359806c40805a08000fb1a6d3c80480f3cfc0002a31eb800600807e4100ef3881da080062f5ff7f481c60587e803d82d14e8005a080201103a5248258082326900090c801208002dd39bac0801227924c000238ace8000c08918000420801b830050d4805e080048b02964080323c3f1c000615431000ae08009250019e4806a4939e0005a080c7d5000dec800208096d100188880283910980044,
  0x88185f000048802a51ae0c003608021b3081b88800c080006704b9608008247a50004008887cb000090802a9bd83400323277b80022080564d003aa4801808012af167a548066080043f00a248805a08100e10003cc804213d3a0006ea328fc002821ad0400a40805c390004ac800408031ff00ad4c8032051100004808039230018b08022080b0bf0004a48044080c9af0059a48034331434001208a6697000018803c080b9ef000c608008080253101a1d08022063dd4003c5c8df4001208008cb003090808408483e500004880060803d6f02439c801e033ae0003c0801ca500a668807808005c90066a880c20805d6d006bcc80f4080763300036c817c05d52400c0089bccf00008c8148084d5bd0000e4802408033c100a704801e078600003808001d306815080040800a615a82f88044080026b6c1f0080280bc01000da08002770882d48094080076100753c800e2e9df8007811256800b4,
  0x80006508000970385e10012019e0c002a03f8b8004a504634001e081209500024880101b6408001812f078007808fc0c7000018804e15a23c001a578408001008001072afe58802c089f7e100007080220493ec00304bc60c00de080463d002af08012080074b1d1d5c825824b97c018808041ef00429480600873847000034806a3b7618005608016cf002ecc807802b19c02520b40ed70000088096084313f000044810c04a43c00500800167a987e4802a080002f9f5c00801006bb2000b408002bd02ef68801208029e3049a64802a080010701fe00805a08007bb0469748002080377500047880460801edd0dfa64802476959c00b408055ed007f5c80b0049a8c00400802807008c7c803217fcf8000608011630096a480600809c010001f481568f4050040208001c1b21fa480280846b4300042c8254080072768f1bc8030080b25b000374802a080025f008ae080400806ee901f1a08054,
  0x800d010097d080541177e8000471226000bc1d77e8001e0800e71003cdc80e874891400240800abd0038c4802a95808000e4080071f0067f8803608008f9022cec801e17efb00032080266900803c802a0b69c80010029a18002601e0ac00a205c46804540800419309f008146080164f00358c80400803ba70003b4800208035990009b080220800b230039b48044802b34000a08027ef057ed0816a080279b014a1c800a08018d1000b28802608021f501d1bc813e08ace170000a081a408000bf0ce33880ac0942c000300800293027ba0801e08000e507f5e48008080d6bd00025c807c0800607015d2c803e0800dcd007f608018080b79500017080160740f4001808017270329ac81142a588c00da08057b500759883301af75800402364a800380dce68033c0231d0013e08001a500b91480de08007bb0075e880340424b0006808014b7060700803401f248003c,
  0x803a6d06f1988722317234002a0800551005290818408004fd0067988008080011b037238804608057c501265480140a690c0018080819b01546c80520800071025a70801803c6c00066100002908000614a62bd000e10da6800100819f9d00142880728da9a400261c1a08001e081683b00091c802408144410007b4808835831400240800161c24ad4801e080a2130024908012049bfc003608005cf6b9e2080260633940034027f6c01c408095b10001dc80060800f4d02aa5885ca0804bad00fbb4801c080079d2146d4806e08002d7046ff0801608073bd00168c8030b5467c004e1159f8000e05542c001c11789400300427a400600801aff000ccc80360800923003eb8801a0623b4000a08079d9000a208030499d40001a056264001001e1140032314438002e4da59400480815b2900159c80483bdb1c010886ea7c001e0800a9f03abc08038,
  0x30f54000e10f600003a080576d0008ac800c30525c00b40776ac0014081830700022c80b2080001f08001b1085981014c908668007e08b725d00002c812408059d1003e1c817018ad9c0052080020900d7a080140800eb9005bb88474080481300451080040800445144e28803608001f798be24803808003c702e27c807c08001b10099cc801e01a118001a053e3c002208020e30db780806008000e508001af03b641001e234b1c008c1c89ac000a5207280078037338009685608c007ec42fc0009806bc30004608003e504f2e48012080049d008ca080180801a030a4f70808a9a0f8c003208005270347a880306e327800368488f4004e2330f0001009496db000030800e35b3c4003425962c001226ad98002608052ff00035c80040e9ea4000e0cc9c800040801f75019e30801203da0400261fee20002405e7080118,
  0x634ee4001218000070800061771811004206ebd4001e2641500036080185500807c80020817edb0026c08030ce7760001008008a51ab5c080181235d00036019fbc00f2080f02f000440807e032f3c0120080064100b18c8016080467b025b4880548f6610001808001f3204600807e9dd70c0012ac1820002a08009230481ec801206b7a8002a08001cf074754804a0841a89000380800a4bdc5c001805d5c40084080004704bb3480061567380054364c80005a0324cc000e08013f9002db0821c080a17d0018588354086a02100005080540a68a05000008802e0c849c0084080010f08006830110c50014064714007608004550f3ed0806c08289db000e28805408003130075908008080026b0102208012080064d0176bc80361f0af000be08ca6c00780800e5d07922480060803e2300349880ce0857dab0000f4802808005090cc2ac807208100a3000a68800e08013450077cc8088,
  0x80011b29fbb08014022108002203111c004214aea000680809c65007ff080d60833a5700009c80bc1b5a1c01120803d210012d880ba081c70b0001a4802c09836c072409fd9dd00000c807a0695c00060072b000028114bd00002080031301576c801ebd2cb0000604a5540016084f59d000168804e08002d702d4d48054080170903cf8480560812ca30006288072080ef450000f480280801c4b01aa9c80200800cbb6832e480880d8d74004421af3c000401b20400440815ba5000334801208000f101647880600a7048004c081c24f0002d0801e081231f00012c807208002a5193d70801e4f1a0c001a07922000041963080044999550003a081058500012c808c08093b50084bc818609765801da4f076c04c2ab0ac0013833d99000180800047080049303e4a100220803023011fac805a808f3800380e399800360800f590028fc801c,
  0x80d171003128802ec35cf40032080100309a3b880360ea584005a0800509004b68805a95882c00540241fc00fc46996405c2080250100ae908036080074f00665480480197dc00620800fa302a230803c5ac0e800107d0778005a0235a400840800d4f008dcc8078134afc00a20802ae300b418801a091acc002a557f80002a0801d7102f8cc8006d140e00010a0a7000024080020b5e40e88066b3088c00f0137ba40008080309500fa6480dc080112700201c8020081230d000db480060864380084aaf23000be241ddc00320c5710003408004550037f8816e2a170401760aca60025808005f3007a508288083af990000a0806c167b58000608007d3038c148040080833f00b9ac8006080069d1eeeb0800601aacc002c1e56740010084c94f0001a4802c06d60c004e0801ddb0c6b08802e08002950665ac8006,
  0xd8f8bc068212a2a80014163cf0000467f0f8001808001dfb6d55880066d6cd4007e081a1d1001ad080501776500064080010f133548802655aaf4000608071fb004ff08052080254b02f4548018151614000e3e4be00090080179b10f78080300632e0005808026d50174f080021225dc00460800e9b00ae60808c080095f5ebd488030082358b000548802aa9c784007203c9500058080017531c38080240802443010ed880020bccb400544570ac000664f28000040801163014e9880081b2978006a1cb62405be080172300961880240800eef1ce2708044426ae8002a080006d18c4f48010ad35a4000e24b068002833ea18001216578c001217ade000780805213002a30803206ac3400760803c0d008220800203b704004808018eb02528c80be080a4270001b0806602057400ec0805a8500e7048012,
  0x601cc00a8031bdc003c0945d4004e02cbe800702aaf0801221ad434009608025ab009ad88172080010d0536c481528e66c00156061b34005e4d7918003008001d3011e0880484fd1a800440818ceb00026080060522f4005208002a131e57080320810e47004394801605a72000840800167080050b00a7e900260878e8900004480280801181005d24804e0800dc7011760800e0817cdd0003148022072f00002c080a7930001e882440810edd00522080b67a3b6400820801591190cb081461dd364030602a6b80166080da5f004d0480b44329b4000203f760004e0424fc003a559830005a0a611c004a08003590082b880224d984400a2478b00000208006c5028a5c8064d1ada4000c080178d1e2a0c800e107800002ea467b400081b3afc003c080bacb000134805a080386504a578804e0800d2b0189348288,
  0x8021b50b0d4c80580805815000d74801a0800e57002318804e72adcc00062415a00024694828006009d8c8005208263e1000084801a08003f5062e0082fa08045f700125c80be08010fd0f4dd080900805e7500129080080801ad713a1e0801c03e508007279cac4002c1378b40028136824007e0801d7b0085e0805408968950000a8803c0800a7faa8f80801a08008c300aacc80046b265c01580678ec027402f72401fe08006d3310dd080620dd7bc000c08004c10046dc801202dfd0005e08329b700051c8042044f10000ea01834000c03934c001e080067f00e50080220817a7d000414802a0800fbb3ab94880023c3274019608007ed0076688156027f240080099581d00001c8004120054006006b6c400cc66336c00ba3424c801fe11c214005a7fdc88003808021c7011b78801e08014a1337e34801e08012971684a08012,
  0x8c1e0000c083319f0001d8812063e5e8036463be8000c80249d0002201ed8c000cb8470c000e36f958000a03d8b4006604a9e80044080a6e7004cf0806420f8f80126080ecbf000abc803205fc18019c78b0a0002c08017ff0031b8802e0805c7d0026dc80120830ffb0000a8801a97e2840022064c500002042d3401f262e888008210a7b40264080063d006bf48018080038f131214802c08045ef01987c8006469d38000c6e2670004e01a4d4008408fc3c003a080159b003468805667e2d400040802f7500a68c80ea084acff0000308318278ca000189c3210009c0f739800b4080552b0016b0818c08041f301d53880a808003e500b5c8800e1e9ecc000c08016b500d01c801e042b4800a808025070006c880060861ec00ae03128000300800329006fe0804808004e10bd6d08012,
  0x8030cb0008048030080bb43000a1481100802345003484804603231000a8080241701194080081090d00006626444000407b24c0380080279500090480d808039ef00058c80120802573004378800a0800e090015e480020801ad5046af0800a02be6c000808023f9000644800a08fd78003e080006107a6fc815608001510f85f08016080037113d7fc803c08002e712b8a4800608009f706e46080cc0804f910006d88206cf3d6c0156494510008263260400120800fa10060488210080033d01b828801408f7a0016008009e34ba9e08138d24e90008608007370e7bfc804c029e4400080802ff502417c802404e694005a068780000c08133cd0001b8801c0800b3f002550803c08001012e7fb8801408034a502d4d08046080efb3000234801a0800d2b004b1080be0801dd70650dc80ba0800427012a2082c6080680900251c8016080746b008dd8801a080be090003c480061006b8001837b218000c,
  0x80008302b5cc80380e7cc40024080259f001a2c801e14bbf8005261230c00240801349032c4c81040821f5300016c81cc0b292c017404338c0018080035508003fb01be1d004a09ec1450000108042080420700106c804204d878001e0800eed00238c800c08069a3012adc80661007a80058080023b1dfd488038046da800360801b41009d0480e81e0d2c010a0508e8037029038800723bc544001a08018670035c08030080121f0018e080423dbb6c0022080c0ef004b48800608066f50054cc807e2a2d30004ac3bf2400d20c2a5800a008002c50f3f1880620d54b4000a0375c0001207e93c002008373eb00013c804c08007c319428c800e08009eb022ef8803cd7e9d000064c88b4000c05d82c00660836f370001c08066080f3d70046cc80100801039084ef480b4083b88b000654802acd5498006e15e9b403fc0549bc0154,
  0x9e3eec00020292100088080383300762080bc080293f002d088052080002f29744480e0acd354000a0803dc105cc70808a081aad30001bc800c08004eb02e3a4810e17ea280050081491700038880300a3c48002a6746bc0040080035f54d77c810412c74c007e080049d218e908120080037700725082f8080002b0b166080020acf2400361f7d70002e099aec006c08090e900753c80423f2508000c08183b9001c20807a08021850008e480164ea08000a40801cc90056c883b808003fd8666b881d60800c61370b2c80180804b250101cc801e0800b99002ff0801c08005d54f4bf8804e2cb4c400120804e7901bee88050080222b006f2880068f4494003a1dde5800b61353a4004208000293ee978803c0317900064080f7a5000618830607f28400260800ffb005170802e0802b690023f4809208010b10011b0800a080ad65002a0c8086080944500025080ae1a8b2c004c,
  0x6c5bc80168aad1c8014c080d2bf003c1080b8243de0012e0557440118084edb700003c815801fce4004e18af7800280804601001ea880065d4614004203214800140800089080031d01e041005a0800f310011b4808a080e7e900027881020807f79004c7c8016080c8b7009378804808c6bb3000018807206588c001e08001df04a748802c080064d4408c0807875e0300222080e09f0001b481741f813c0004080eb31001b848012080325d003288801e0e8854003c080008909990c807a1fa1500154080031303cdc8801a072934046e2d80d8006a4cb3b4000e0801c3300a0e8800408002870074a0807e08003fd086874802c0803139001094800a0800eef001308803622ec0c001a066a8800ac08001390155408030081f09d0013e0803e08018350009c4835e14c80800626d16cc00ca080025709b8508006081681300108c8014900e2c00d2080127104df988022,
  0x2c3064027c3bb194003c080135d2feb9c80020800293007fa8802a33e074000a080df5b0054c0808008002e71ab1c0802802e1d000021b4b34000c080092500505c800411a32400de42fbd00020105830003a08780fd0000b482c604cbd002c4088a401000068801608001399ed234804e08001618c8b00801a08006830c460c802e0801db30a2030802603cc7c004201fba0004218f07400660800af1264b9083a80d310000780801565000fb08004081d6f30002b8804851796800380a64c80016080159b0044f480240806c77002c7c8066a10748008608713ab0001c4803008030df01c48c804c070eb40024080122b0020ac8018080008303ca7480180a3d94001e088039900012080300800e6b6a5180807208007e1111b3481ee080336b0004c08028080146f001110801808031b10006c080480801b59000cf0803208068990003ec8006085ac00028080019906153080fc,
  0x80507100060c81fa0b642000ba080a5d9003d7c8030083268d00019480a608119e7000540801e0807f3d008f04805416a31c003c08002b34b3ef481ce084c021000078816208165401ca08997f10000d080300806f2f01c7508048999700001c08000ad2d1ab88014066620003021d9c00154082317f000198806e0950b400ac083d36100056480fc08026d5001bcc8174080543b00f75c803208b83db000020806c51d6d80024a06300002e080022d04fa1c806e6808b800280808333000fa88018023b3800a41cb8000192b5bacc007e0802d49000be0801608001b142a524802608006657b996880460348b400f00376a4003e1a308001c20258d4030a080154100c738800c0800f5300675080628dfe14003a080245f010c08821808001d34447488004080002f09d020802008007091d1fa08046c5970c0032080061f0028f0803c0814a1700020880580b10480036,
  0x80e72f000c508040080244d012d5080244861c8000604af64001401a494000a08001070161a08060019aa0008024c6e00046cbec14008c04eefc010eba30e0016e7d52f401d433137c001c459ffc003e622228008e02352c00181321ec00a43ac17401060809ac30003a8806e0827d2d0004dc804c0bf9dc00cc080125f00204c8014081381d002d3480300802f29000ddc81540800527d1f9f4804e080039704a3d08044080235900f6e8809a3684e4001e16dfb8006e08023090095e4840608006654c7e50809808004690bb06080d803b8d0002a08002ddbc2ef4806cc8c4a4016808000b3090a9c80c673cf78000c5fbe5000462001fc00121b006000180dc8f0000208026f50015dc80a608008dd0097e0800c086148001a5509b40010082b0ab0002f4803ca8f48c001802037c003c,
  0xd32a8002414dea0003c080368f016368801803c138003208005d100433c80460800fa3329f588006043a04000608003fd017190803608007cd04f71c80600fb5d40006080357b0813a880fc08027550015c08024065598000c080003505da20804e0800815002d0c80660fab18005404905000780f28e0005a080065304d0f4802410836c000e0487a80088d29a38017008116a500078880ea08024d7003af480487d8424004023ac9c00200802b3d000a6480524c91d000065a1314011a08170710000f081ee0b897fb00000481fc1ca2a4001a01a788004c0800851006570807e084b81700003c806c0800ef9007dac804a080afb700021880100801f67012fa8812c0800251010e308054b0ff58003e0801e4f0db35c80221e5ad800027b3b6c0012086bd8900004080540720b801fc08010b14723e080a40801acf000e78804e74d26c0006,
  0x8004cf006864807206a008005cab6f5004f05a561000201642700052084c17d00027c80740d4fb402d4031af401ce347ee0001a28db2400349b60c4001ad9529000280c3240000c1a0ec800260804121005b248018023fbc001c080045503f1ec804e08020e7004f6880202a8a280034080085304a6708002080055d0626a480040807151000324807e0819f430006d88012057654035c0803a13001d2c800a080011902386880140b0dd0003408003a903ca9880386788d8016208067c1000704827c080052715820482be08120d7000100802e0995dc001e08007c9128cb8800e080701f00c1048016082577d000420803008003df0aa040800608167cb00015c80065d0fa80078108dc8000608001af03b13c804a4e1b080210083bb1b000328813e055924003a08006d30a40588002080010f0e18848018187544003a08013d52ad4a0803c,
  0x837c3900011483360803fd30063d8843a08043cf000634802408012af005684801e0809e170010f08034083284b000528803608002bd018a5c805008011fb0029bc80220818643001a28800208001b1040c54803001d0fc0052080035b23ca30800e03a49c001808003e50ce4d4802a0821f47000230800a5e949400480b7144000267b118004608516b900005480300330e400061942500002082427b000fdc801c08019a902597480502941b4010608098510017e88494248d2000420811851000254800c08011ef04ef3480400641dc004208008e9001a40803e06a7e40006022c7801aa080e5670028348042080155f10e6e082567ee2d4000e08005f3002ca8803c18a760000c9043e80022a08f540006027b58003808008db010c48802208082b1014c4c801a073cd000040801c0900721880241b3000000e080185500209c8036080052916a8488004080112d0209108042,
  0x8005b300489480a8b1f01400100c7dc4005ab46d50005664d624001c08f04eb00005480380800409013e648046082de53000930806c0ce0e8003c0808ce9008dc080480800481134fd080260802737002554803a2a1e30000e080189d00b5ac801c084c94500005480300800f07111f84805c0800175b91efc812c616e7400460889ef700012082ba0e69ec00280800a630641048012083256100004880786fd8d8004208054b300419480c60800a6f09ba48851e08057af0050fc802408008290c7d5c803c097f9c000c0467e4000a48d230003e0f10b40046064638003e08014e32b7024800a5ce75800360802f81068f34810a0800515004bf880060804fdb000d0c80121302880034080001f08000f11caca1003e022b94006013de0c001e2c38b801247175a000209e10a0003404b9780006083f1bb0003fc8036080019101d28080e66790340130,
  0x800de5078d048028333cb40014383b94000608031b10023f880545369600010080096bb5800080d463125801fe084ecbb0000648198080037319f3c4803403df2c006201ca00047407c8b8000abad62c00060801625057f1880c62fe8e4007e019b30000c08002f502eba8800808045d9000358802e996234004e0802597004410807e1346f4004a0802ce1020ec0806007190000040806c31001818803c0801b83000d8080126d80e40054095a0c00060800013717618c02c08079d5000ad0803009b450003a252a74001e8dcfc000980812c47003c7080060804bdf0027f480540810d5300061480240800443027b2c817e10b828002a080121f3d758c80f801ca5c00d020e41c03ce0800989020d6883ee080008b0aa34c80020801fb5000848805e08013810060248050506884000416ee7c000202ef90001cd1c3e80002,
  0x80341b0412808008ba773000fa0800d690253d4810a08000e506d23887383011f800a608003e50d824c8072080189d00100880441714c0000a080010701bf6c800802e7a4003408007f703b394802a083f54500012080120812c13002274805a08013af32e21880500800ad900b068802806fc48000c082984f000180805c080f38b0004488042546ba4003608002ef03857880d2cd455400eaa0d06000100888db10000c0803807639000163559a400060990fcf00001880060821103000114801418a4ec006408042d30096cc80323f624800f60285dc0148080621d002b2c83422f6e98039e28abb4001808004cf03d97c808e0809b9f0003f0800e052c6c007e0800f5b2cb298801c09fa20001452a27800660800ef936b5ac801c080033b0908ac80140cce4fd00000480580868c2d00003c80a8080030501ce3c8066027240001208006a300bd54803c080146b02a12c802c,
  0x8d3b2c0040080260b03a2e4807a080363b00d25080041af1d802c60830d4900007481b6c42370022e084f5850000dc80360802cad0019d8809a3fcedc007409c1d4100001c8042a63768012002288800400f98b8000609c864002a081f745000078804401c72000100816b0d0006c08024081eac7000168803603846c002c08f7b4100005c80f001f2a4004c08004cf0313148036080f0670021308036090da7f0000248024080086902b0ec8038084e39100020c80420805db9000b68878c08007f702533080340f5958008a02ba940048081de8700008480246827ac0020080041b365d348088093790900002480b0080021d080069d00b63d00360ccbe00018028750002409ef8e10000088004080fa3f000ae0805c01a8b800420800859015e8c803a082d697000390800c080103f1ee088802a6e520c000630c3a8002a080018d61e57c802a200eb0006c156cd8003c,
  0x800f7f005cc480380805f95019fb4803c08022390458e4802820b584004408023e30175dc80548c9f540016080e005002a90800608000d3080026b07290d0014080028308816c807003b01c00123e42e80050138f0800e809b2380174093420015c0800b9900aa88813808035ef002718803608003a1088dac800e08467b10000b08438a44740002448c338000c85606000465d26f40014081b15b0006a480180f52f4003a08a018009c7586d000e608009d90440bc81a4050efc008e08006cd4961a080782a0f30003237a35c004652224000ae0800d79201fb481e00eae1c00b0080258100100480b8b9691c0180080020bb413a4803808b1cd900005c805408046c700703c80662daff0001c032508001e080d2c700075c8108031aac00a808029a10013ec800c080074b08008bf00285d007a118f900004080006b079728800e7844bc0084,
  0x808dcb0009d080063413a4005208003f508a4e08014080010f0d3af8800a08002b3ae6cb4802405cd0c002a08000a3149ad88014064460000a0807f4b000dd4801e02f2b00062b8745c005a080008906abe8804010e2b8017c1128a0068e08018e5000b7c8084081ecf700072c800c02919c01200853bcd0000e4800c0860a6f000234804e44799000d42162480006080a2d700319c808e08004270bfca0800202be8c00120807271000598802408021b30a16908006335aec0006b9552800400800bf501ed08801808148af0007c88048080393d00d8188030080105104fff8801401a510006008005cfba0f10803ccd58f8001830663800968f998c00427fbce803b437405002640800bb96a8d88810e0800ac1023ca4812a08f89800d80b4918000c080507700ab90804a0800e9500e284804cbeaab4005408005bf04b81c8014a286440028,
  0x13e81001b208007d31105c480160801e170065408032064334000a08000250802c8800e08062950080bc80280808353002f7c80060803143001b30800e677354004e158fa8004c2b4280008c090e08002a08028c105dd5485620802ccb017c7080060802f45088c8c807e08004090152e8804e080029303de54800e05015000580800b2d024ea08020080125f001ca0800c1ecd880018080142f00de38805281c0cc02e8204954004a4b35b0000ccfa328002a0800a1f01425480a80807f6d00166c807017061c0030080091d0146f4800e08006790c5668801c62c700003e06cc04001c68af3c003218414800580325c80066080008b080010701b565003e08001190800209049fd1036a114e34010a08014bd001198801c4557f000b40804193005f58805a088fb190000248008080397900123481c0193b3c003e080946700039880541e860000585413500020,
  0x800b7b0595c8814a081672f00023480209475b406e4a786e4007e0805903000d70806c08001fd1a7118802a08023b1029054800a080065502a210801e0806ff7001b6c806808ebbc0018185174000408003a900c9e480060800277011340802c02e7d8004e0801387016274803c08000a70685c48072cea4d0001008003ad0040b080860807e410033bc80287fa82c0024080f2a7000c6c803c4f151400120800209193590800204a4ac0046490980007a08df30f00004c80480a315c0004080708d00c30c805408794c900009c807a080085300a83880e4081b9004e40818b8007408047bf01b9e0803a19cb3c000e0895a91000110801085821000a4080109d00c128804608073850002f4832a08065ff00a7e8802008424800421a00a400280ddacc001808051230004a4805a085367d000090805608000e3974e9c8058080026501203c8056396b480060080f521000208807c,
  0x8000c7aa91908044080002bb389188174080017b07e0208178080002921483080aa2b1adc00040a4239900000c803e080101f014048801e0801f99000d9c80460800c315cd9f0809c0800713194cb8811c0d4fe0000a09cf3c00240559ec001208011150011a0800e081c693000a1c802408016e101ae0480521fe34800180815e8003c1243b000500a0247b000010805808000fb0824a0803808424f30000d080060800eb7002924800a21d5f000140834fab0001588024086ee6d0000a08370081f12d001680805c044b7803ea03658c01cc0d4bbc000e08b974f0000408040089b3810000c0800c083258d00019880320368cc001008000a3312edc80020802fab0a0d608064080514700f3a880122649cc00260816fa5000148802e042d4400680806c5f0032bc80280acd4c000e24aed0001c05d5e80008080298f0df9888022cfa80c009e081a173000c08801c080cf3700015080b4,
  0x81f3630007e0801a0fba2c00f40800af3011ebc80960800871c9d488806201d51c014808002592ecf5c8012080059f02b1a0802c08016af00a6a8800609f3a400ae0963207000020813c08005274d371880a208003f101c85484b214b880000a07ad6c004204d5c8006e0819d87001e4c801e01d87000962534540136080019100fb5880200800595004588807893f1e8000463e100000e0803c0d0022fc8004080224b00744c80ba091c591000018802008001eb01470880641cbba0017c08006490862b880940805c770014408036080141b004674805c0800e2738ef1c80a608093ef0004b0806c4e0be8025a08058a300876482f2088e241000060804e08000b309876c803e09bb501000008801e03cf340012dbba3800d0148bd8004860e628001e411e04003e0800f590a9000801e09137c0010080309100120c800208004550519e0801c019ed800020dbe54000a,
  0x922680012397d7c001a0800f6b005290846208e60e9000014800c080378d000dc48060065d2c01bc087ea91000044815408008db006204801e08011051f6458802a0800a576ac0a480243e02740002083d0d90001888034080089f0218108018080e83d000180810e0c3984001e08000e508001250c6af900060800d8b00753c807e100002b08000430dce61008a0c1044007208006d3002ad88014080028103a400807e2b39e4001e080f4850067188004080103f040bc080fc080829300bb3881460801e130019dc80908ece0401aa080033d00629884267f59bc000c1960e4003a0800425026a30802a02ce44007e08005932a6660800c5653c8002a0804789002fc4801a08013d5046f008058019830004a035684013211ea48023e209ea400200f106c00044afb5c00029d5cb0003c08002ab01d3f8800a0598bc002008012bf020c14802a1c22f0000474a1380024,
  0x715b0001a080a4e100055c8036992dd000100a9110001a0812337001edc80040800ae700ab3c80384f04d40046282dc80080083676f0000588046053c7c007a0801bf700a988800439ccf00144080008903f52881f4080041b0800557005fe102e0080e2af000de0800e0449ec002a9a3210000a04752c00200b6504001e5db3e000460945b40024020c94005c080f04f00204480364b3e9800040802861001aa0805c080026b03fbd880cc08001af00ad5080a6085f8a900003c82be0987780228080036d0800779004c390080080060700faa8801c08001bb063600800e08003d7009cec80460edca800ec0800a850a11808058081041b00309080020800a1f01778c801c02847c005008026c30050a4808e080032b8bf3f881e204637c006008020ff000a6c80220800bf55b56f08048080035500d080801a5866b4000408002b300ae3c801208002f5231de0800243000c000a,
  0x19aa00032097f7c002208000c502a018801a0800b8d03eb848012080bcd5001e2080d2019db4013008093f700024c801a1d00a800c407da60003008001f3522300804413b6b8037c7e708000846c61f800ae0743340110081180d003d04802801ea8c007a0802c35000698801c081683d000780802605523400fc0a62d4000c08064c100059c80700811c170042fc8008080110b00718c802a080065b0791e080f00800065047c00802215d824001422625c00ca080166f005a00800c08f5f8006e0e4f14000608000a7268d00805e34efb400aa0800c610043108346083587300030c817c794a6400dc7a03dc0090086ff4005002bef40046048798001808010c9004cf88086035be40046080034703de608030080078b0d854080680800dab00c8b0820e080047f003b4c805408022ed07b51c800816d764003a3270a8006c,
  0x80031d08004430070a50002055a48004608034370063b480089322e400060803f7d02b150805e08944b900002480f008006831860248002028210003c01e08800220afc74002412ea9c0026108dc0006a2b9a7c00020804121003638800c080201d00103080280804333000c0080a20802485054f848068112d74009c08002dd080040f00d3dd0012080018500ca10809c09d689f000008803c0838c410001a0816cb32938003c0800d4f03d710803807d12000040805761002298803805c018000c0801675008b1081e4ceccb800f6080b8670006cc800e04c2400018106330000608a84f1000034803608012c1319898800a07d28c000e08000ef0800463017a3900b40803ee101198080be09bba4700000c81e8082f3c025c0810c1900042c815e086c41500004081ae08125a100147c80420804d2f01536080200b09e00046080363700060c803806c97c00de08019450dd6a880346580800030,
  0x8005270099f4801e08a6ed90000988078178678002e084699d00030c81b80802f8101804c82020394f8001a0800b9338929481300800b5d01a4e482e408227b10000d480783f7cfc001008001eb26d48c807a060ae8004625719c00203a7edc001c0802d65000e1c801e080163d007ba880260801d3f1390ac80300800d4f002b1c800602cfc00010206520002008001d300e320800c11bbb8000408002a14737c0805429ebd8006e05075c00d227c57801180800c315808d8809c082da0900021082e808006f70755a0802008000c10838a08042147364007015f78c0050081c9c700023c80e40b0b1c002808014e700f3fc808aadc25000ba7713b40032080062f01dd8880180a9348003c08008e101ac50800608002a52a55ac804208d9a0003c0800443041a288082334f14000831442c007804c71400b808492fb00044485d0080013709db8480fc,
  0x81a123000570803808004c1019f00801e0808d41000c94801208000bf031520804208a141700001c80e2bbee28020038eeb800eea4d60c025208002773ecbf88132d7d00c005a08001d3a995c080260c4f2400e2080833f00741082d0080353b01917080260782cc000c08071ef00167c805403811400880806a67000d7480123b2890001e08001e7b8320c8012084a90b0000f0800e10a7ec0030593c84004637c578001a08000e90800607028cdd003c0860ceb00005c806453dec400a4083426b00004481980dab9c01020807c8b0093e882f808008bd004a28806828e778002808005030063a8801404eec0003a08002a10cf864803e6474700148088a40013408001070187888004082cbdf000150805a1faab40014081517f00011c803a4b0f000020674740000abcde340044a4482c008e0800269007038801e08001df00b99480120805789000ac8804a,
  0xbffc5c00664e7b5000525d704400f608022630628e0812205684c012a1041a8023408004630413a083780bed7000ea0802659001524800e080092f00b7808006b879fc00429db2500064324a38008a080663100063c80020800ce30018b0804e9e25a400420800f0b004cf08042080057700d4e4808e080012516c710800c080023b20e18880321b7d8c0072715b500006051b2c00460800139010cc8806832541800421fa6b40100080161918fdbc806208004a300b24080060292b4001e042b7800be08018d9135d74808c081e41300025480600801039011d6480ca08008ef001bf0816a0805855017ac482d00802d9d001fdc8040080015b00bdfc803808009250267ac800a080144d0011e8807808227cf000138801a080084111c2f48018080a49b0019ac800608032cb01d4e8805ea0374c008a044aa800784b2028004e0807735015054801801c014001e,
  0x6a1a0008a01d31c014c6e68fc008a080033d356f6081740800061051878824c08013af000fa080840809809001678806a0806bbd00af2c802a080092b01a4f08014080009d18bd9880b22e2c0c02180bf50c006c14dab40010080061715519c80180572f4004e5c6250000c2eea68000808204fb0002a88028117588001e080142f07722c80080807b350003a4809671a4400042082e5e90004fc801008002cf03152480720b062805ea08115570009d481080348f402100800b3f1176148048080028d00c1b480341998cc00180800c4130f8948090080142100d3ec802a084224b0004f880081d1aa80046035a5400a87b6114004e663990003228ced40022080018d073e48802408276b3000ea0802a0805bd5000294800e165410000633e294001c083bfa7000144801a08000df0b0288800a01a5bc0006080b8c10056b8801e0832fed0004ec8050,
  0x83be60005a0800b3f00663c8120900fe4006e08009a900ca708034ad9778001408013c3016600804e05fb4c00a80805cd700085c80120800239246e508048080058100da2080040800355007b78801a08016e50bce94803002bce400520800dd54c536084ec635358000c08d690001e080114700612c8092080145906e0b080060801b9100216480900855f1500004480dcdaced4004a0bb4d800121a91f400b20803e1d036210803e080009d080015107808d00120803f9100e710800408020b10021d880440618a0007807355000d608005bf17f9ac801a0815625000230805e0ced3c0512aa9d5000c0033cb000180221c00010080003d0860a0807ea4c61c0012080050b3df800803204055c00468ab190000e2b8a3400ba0801525279380801e0d3f3400240801cb5006c0480100800095035034805a08002770129a880500782f800160800c950c56c4801e,
  0x80008b0800265030be900900846a8000e22cb14003a0800065080015d0d8a69000202f71c0058485a6c0050080018d00ddcc81e4080028389df6c82e4951874008a7ba870001608095570002c4818e1618580142080106903abfc806c080387d04f92c801478c64c00c60800623051b08800a080006b05562c804a154130003a9d302c001a08000fb00f9988144130b40000a8c325c005a248208005c0356c00036156b9c00100aaa88b00000c803c106d4c00180b639400562daae00256028b3c03b4b69964002a028068003208005770a9e4c800c3b3b4c0022080009d0781f8809c080017503a800802625c0f4002a1bece0006c01a938002443b4c0003406aab800aa695384000c080553d0121e480120805539027f88801208030bf0252f4800aa9455000180826599000720807457ec18004c,
  0x80164f048a3880ba0801af3002d548026084aeb7000038833c087678f0000a081da05f06c004c08011690bd6b4803608002f5004fc8801e2e511400380805b9700049c800a080105101141880780803bff024018802a114dbc00620802af10083e0805408007610c68c880dc25a040005a09e67c015836431c0034080069d64cbfc8026080802300c808801e36670c00604e71740046080001708002b30e742100cc4f5d9800540800a9902286080300805209000780804e1c029c00060203b8002c0805a0100428080a008001cf106a4080ae08016a9007df4818608005db02173884ec9e460000200800443018d4080060816f370000dc803c080010708005cb01e71d000a087c3f700016880a4abb860002e08b39f300003c80080800f0b63f9a4801802a69400120db920001c080d7a1002958803608006fd0448748014085a4b10002b48088084c9a300005480c217ca400024cf95a80018142c5801d8,
  0x8004ff02e20c804a0865999000110800a06849c00320c46b800120800c6d02e2648034080097700327c84a60800c73137bc0813c0801fbb01aec8801408000ef080018d12e121009a080c7f9000bdc801e2f5ef000440801f7b001e58801608a7f3b00006c80064ccc500066151f2c00bc23c51c00de080098f17c93080160800737162234801408004070bef84806a0e2518008a0823b8d000084800208a9d2900005080be08015c504275c80a208007cd0038708002151ba400126faa980030029798002a0800d2100298c83ca0806b2d01da0081c408021b305b8c881860e885c010c080448300258c803c083bc0b0000cc806608008f908a0f080187b1c20001e081ca7d00080480240803745054ce480146829340060021dcc00220382b000620803ba50013348012080083f0102988040dab2a8003c3917d0002c181718000c15e5a0002a086eaf7000044813c0800955001e24801e,
  0x801f85001eac8004080095917e3ec8042080114701bb288014080010d13f16080041998d8000e082f59f0002cc801c047004006ca6875c00480815aed0013ec803685b450007228b06c00060800335006c0080540800095040e78802a08000e5043044803c08004a30594fc800c08473a70002ac802a20f9a00014080c0f10043b8801e043a74005a080485b00bdf8800408001d3014100803608001610609248060080b9ef0001bc80208e28bc00d60801223000d0881267d7cfc025404dc5c045c0804eb5001f7c80160801f9101dd90800223b384005a3792c800241e21700052080015d04137c8096065640000c01fc0800780803d6f0005888006080fdeb00030c80122fc658001a0836f7d00032c80360daf78018a08007b501380c800608003fd006ac880144581e00016021ad400180418a400180805125022674800e06657800f603437c0034,
  0x8008ad257f38801608000e308001bb067bcd004208004811deb1880200803277000988803422c41000de08137e700042c8030161244006e0e56b80010a2040800d20813ed30001d48024080cf9b001a4c80302c5b2400063967e00074579bc800640e391000184a91c0019e1d9f04003c080058146d2448314080059f37733c819c769aac002a08023330425e881da6973a401c80801279005b74803208046cf0009d0808274ca54001883ebfc007a828c28000c080358f00b2108006241a240018080136d0275b4800c080362300104c801c0800107030aa4801208000610837c0805a08008db00a9748068080040f003e24800a066b280014081735f001a8080d80801583008cf0800a01b4a4003c0801931068574843a9e76500204080124701ca7882be08211a90010f480c0080b76d0007cc804e080f4df00037080400803f5f00039080440802267007e28800a080374f000bac8020,
  0x3076c00060835261000220801eaa72e400062bbc08006c5192c0002e080a2230009fc82e408005b300638c82ac081c80b00016c803c01d7ac000c299614000a8671e00012082b517000084806c081201d000f3c803c3000003996a74803c08000e9011db4805a356880001408027c5001e28807608066b900c8ac817c0800aed429efc80660801b37007cd88216080c5d70047bc8088023604001208000e908001af0294a900360888cb700006c8078092634014602c3e000220800af1ae61ec809601b7500062254c0c009608000e91ccf00803a0800d8d00246c8018bb509c0012080060d0072d8807a960d24003a08004a9136050803008000bf076cb0805408002ab011778807e080af5d00075c813a08001cf23a0b883ae080103901f1fc806003e59401da7a06c8005a08000fb0ae014802e080002508001011401190012034c5c001e07d92800320800737014734805208004550123908014,
  0x80151f16f5b4802a4ccaa0001e87a0bc00180a1c4c007202457000b608000610498c4823e080085335b90881620800e210ac374806008006f100336c8078080230b023ae4802008000c50f5b7c803618df18004e228c7c001c2d6a2c003c086d0c100003c801e080009501ef00806208001f7007414800608022ed000830803a050454020a02ec680146080004305e2a4809008821c014408002b32f72848066034238007008003d706c9d8807a0801ca303df6481c80baa7c02740802bf903fbac80560803a3106a9d080280316e0001202496c007e029c4000180800f2908019080320871a190000a480160cd68000800a5f8000120800853689e6c803019898c00646420cc000608030cb07bf18801208022630025d4804e085728002c080107b0a297080ee080565f0056348012080004908006fd03057100660f150c0228a7274c003c0808dd300ac2c8008,
  0x8694a300008c800a080002f077880800208331c900010c80160801e13025bf080320e4fbc00640800511003024802402f01c02644bcbc40344029e4c000a08f346d000018801e0748bc003e080016708d2c080b40800cb900b428800c080138108d1c080fc08387801668aeed4012e080080f046760802208017d5000dec8002080937300a4d8805a0800a8b9a121c804035682c00300806c5b000234800c0801d39000804801a08000b30800139048f0900700823a2b0000a88014b6e370006008c5d00270117a9001ce0fd52c00580a52dc006c080e19700012c803208070570024b88058083f7a30000d8804a4684ac00580803acd0677dc80186a8d5c00540d002c0072091d869000018809c025560040a08009497a00b480a208001f301bcc88006092c84001ec808c0001608012711755cc8062b9ce90001c0803a27012498801a0c0608500000480400808cad0001ec8018,
  0x8003df19e06c819a08001a3047f808154080b735000138836608dd8c00181b69b40074080aae90009a4805424a0fc0088483b34003c0801c2d00171c80741eaeec001808000b503061c8012095978003c051670001c4719180030080062b107628803c0318000032080485500c3f4806018017c001008002a159b62c801808008f5003eac804a01c08800880802a9d05d648805a1224b400380a650400be0802eeb00106880300806227001578803e020a94011806084c02de035a8001c008028df0012008008085082d000050800c080035503a508803008004c106e2a8802808007c9007ff8807a353aac000608022750da8d8800a0805a4d001c74805a08089110124e0800e13f3c4007e836f18009c0c7bd002bc08959f50000d8803c26fa6000140801915000fb8801212996400dc080015108004a301116d000c1615ec003007bf3c0008,
  0x80144d0011988280080006708000bf02c029010a08016070185b480102ac3b400240e5c2c000e0800151080062f00e72100040815fa30000a8800c44d180004e08001370800425013b8500980cdb7c001c4fb0fc00420767e800180800b51133ba880240800119017280806c080009503eb688014084602b00008080b2111714008c1bae7c007042d19400a218816001a00a3de00384029f1800124ae32400960ab7b800f008009eb010c888234080013901e800804208ed24002e1225e000120997fa100000c800c080141b016e248078080050302e2248008080125f340c9480420808495000260800c05c5a8000408014a10033c0801e01e444003608001a30179e8800c184980002012b140009408002efc11808808a08003d724a6ec809c0800bb9816bc48030cf4074009608003370090c081148479680036080295d05a8dc80240800a99007cbc803e0800b895bb5f8809a,
  0x5789400200802777008f5c804e08000df080029303f1d1025c578958032c13bbc0001208046c900c0c48024052fcc004c45a04401020213d8004203183c000215d510001c080017b0cb7a8804a08014e300169c802a02eaf00010080078d00861080300800125032a308006080463d0232d480360802a2500e6b8801a083307d0000c48012347140005a85e1c40058080033589ad8c801201c998017c250840002a08089f500233c80540399d4025e038d880082080003b03f0fc81942a8b9402f40801fe70056cc810892e66c001208260950001c0801c149f8800142b5160001608005fb06630c80a801edd4000c08019150036fc8030080302300ca44809608000ad05d840800c9ea108003068b0c80026080267b000754800a0803ca7003e2880180808a49000a98800c0802b2705e4a0807e08000e90611348072080043f16cbc080420804d6b00dc148002,
  0x4ad38005808055c90022f8802a522fe4000802ebd4005a09356000100336c0009201eb5c018c080073700314c82ca0800e5902cd5083306d3c1001b00800a49006d70801c1232e80026d6c8ac00280800301011874801a0804d95002bd8800408e3e00006080a75900042c809640e7080032080137b086534807e0801229000ed8805812a8d8001450761000040806c59000d688096188c64000c4b67a4006c08013eb00acec8002810aa8006411e1400018080587b0216308050080f0710009d080460802f05076b6c810e0264480312120c9c01a0080058f024964801608010bb3127f8802408040a3000bd080680c29e0002807065000c608027730376a48020089aaef00005c8048082265b0002a4803609f6df900000880720802029008a2c801067806c0018b3a75c001e12622800d202139c001a080191b002240800a,
  0x80078b00d8fc8026080043fb583e0803a029d9c00480490ec003c08049e70044dc8084080bbc005039f914016e0800e5d2689a080e4085f25b000068803408000a3b79f30808a291b64008608005fb0454d0805208004a3080067f0037d500360450c0001a0d5704011e080002f0d0e30808a08072d7002a0c81743703d4000c0801e710010d4802a0451f80026120224004e080077904da80800c0804a1d002278801e3dad7c0034118374003201d72000280821071000330801a066ea40028080049d02a3b4800c0807b4f00036c810a08008230026e08118080092f918ff083ea279f8400480807b010053c4801a071e2800240a8b30001008005cf003b10805407b0180080080010f3343a88028080136d048f78802009d76d1000008804e5eadec002a0803acd000b788028acea980074080076d109eb08012080021d08af2c8010080403f002ed4800e0237100024,
  0x8600000420801529013dbc801e0f4c40001eaec43c0022ccf6c0000608024c5000c6c801810e0fc003608001c91c7388802494edb0000808002b3009dc0801608392d100048c800e1220a800160f1af4000c08028c10c2c4c80060800ed1001818803e446114006c0801e0100472480180804c402e2080095912052080ca081b4150000e480ec080364f0004ac81920802b7b026110803a5e6ca4009601f29003800523100018150e80000a0f273c001808001cf016fa4801234b6d8004a0eac8c00280196d40006080260500ccd880200b99f80046194a3c0030080274d041604804a06f6b8004e8a4e14003a04c6f800b45b5090001408002c536a53880160815d1b00087c801e11eb60017008024fb011a80848c081a8cf0000e88024085b63d0000a0803c3e4ba8003a14c40c000c0800f6b00b0048018,
  0x82662d000060803c080279b006af880e686f2240060d31f3c0042080ce470014c88052a620cc0038080b8a500474480e2281280011408002e70169688062630bec063608001cd03ff58801608082d500459c800220e6180028065e38001e08001c101149c801a0a01e9b0000088072198e0c004805b4bc000408023e300548480246c5ab4001a080b7d30001408072080075100caac808208008c30223988024d78a700008080c491000b00802e0c897c000e0804b0d01e6e88040080e1ef0004f880304232b800a40cc220003c08203810003c8805808010390290e88020081576d001c78800a0806c2b00318c801408051b90011848088a0fb5400440807e55002f5c8018080098f1b8d74801008045ad0004d48056019ef800820d9ac400b408000890399fc804404b6bc0006027ec800a202b714005208000650ec64082760801acf002cdc81fa27bda00330,
  0x65b20c00300800c310251ac806e287c60005408165b90021088036080c803005a3480821b0c4802f0029c9800f4030cc000f68a83c401b20801aff0af030800602c45c001e081c987000208800a0801c13012714800e37206800a8b2df380070043fc8004e0d8a8c001e080004910a910810206f7d400309daa24007208001070103988038057ef800482f1ef80118080083f033e2880020c28dc0042020e30005a0873ec002ab0f8d800cc2569f00544069108034409284000cc01e548003c0807d1b0054d080160aaa6c00060848731000078801801d328000e8bf8140034080003b080011907146d001202be60002421f558001e080560b023dcc804208003ad0055c88008080043f6927588016ac112400180f73a40092a032c8003604c9c4004c1e17340012,
  0x4960401b0080804b016ef4800a01a13000262d3a3c00160800757221b68802a08000b302316c80443e824400480f70b400a608011450901e080540803f59002a78801208000e51ae8848054080112d0287f48008242e3c00300829ad700044c80280825499000ec4801e08020ef009e708054080696500ac38801e080068300b97c80061beb8000620c559c011a08016db0a584886e20e529c00a808005f374ca0c80300803367000b34801e0aa628002a08413b900003c80020802acd056780803058f660003608005a700c01480300800cc700ce14801c05a74400780807967009ccc810e080002f080022d0aff5100e60cc934001608018eb012168800c08002e78a510080360804fcf000954801e09bd17b0000188002054754002a0805347033a0080060800ae5404b34801608004c100c828802a14bd6400920830d9700053080f608016bd001ef480c430c03c002c080057703e20c801808010a5022234807c,
  0x8164170000e08012080187f00e53c8016080217300d9b0803808969ef0000a08028388470001414363800584b100800600738780086c7160c000c0ff1f4007809388c000c0800bfb003c7480340803ad5004e548060019a64000208000e9080021d0bcaa100fc0ad618007222f9c40006ab504804720d58dc053a24b3a00002025a5c0012080854f009f88801208000c502d9348022aae53000260805cc90049fc800408073bd000e348008080010d0200a4801c080014b112164800e08012b9045238802208004c700390c800c080159700738c8018a8993c001e080f01f00153080fe45ba2c00160802069059cb88014147800001e185ac4002aaef37000160faf44001403179c00060800335007d508072ba521c058208471650002388090084f3ab0002d8801008f11800123b26ec001208009490bb620814a0801d95093e7c8044,
  0xc041640282081814300102080428ead3c006e08021b3009c40801e081f7bf00008c8030042e5c00de01a0680166092574001a03adf80030216ec8001c0ad070004408772d5000038802e02c15401140800da34d93c48020080fe9f00012480460e7528000608010e7003b7c800e0801c5500d210802a0ea5e400180d0c04000608707b100004080820800053a4b0ec80180803f0d004c44802008165f7000334804602db40002a081500b00075cc008222a7c003c13504c000c080018504070c802a0aec90f00000880ba0832bc300076c801e03806801fe081e55700035c806c0802851015cec8334080305b005b8c83480800f250075cc8006080d4c5006ed08012080c0ef00072c8030080c29f00030c803608000b3016500811453e5a8002a0341940012080052790a1a080260299ec002e068b6800120800287080055700e00500020731f0000a0809e5300123c806e,
  0x803a2b0304f880a2080401b006fb4801208001e70c4770811c1cf2b8008a08021fb052394838a78f11000ac080138b0157988018080005908000b3121fc9005637549c0058b26824000e0836b470002f0803401b9a8002c044410007269c784001008021c705025c805a08005e701bf78800608007cd06765c8104085419f000314812008029ab00623c822608014a100238880ce30f634004c08005150065ac8012080015113e60080120800e9b2090f48020080058f524d5c801008062950081fc801a0b2bacf000008813c28e8d001160814e7b00029c8130088ad7b000024815e2f8928000cac4530000a120a140038081f13b00026c80763f1e0000140817eb50013a8811202a80401b008019510025ec8068059b6c001608001192ce728802002039800062213b40004035c7c00844bbf64002408002cf122d8480da2bb4000046394e9c00ce08004270385e8821a,
  0xad820004808702250000f08002d1404c004c10967400025c099000120793b4004208021e900a1a880180aebc4f0000088072080077302f9ec82ecba32f400360800373b34810803c080020b514ff88036077c1c0060080f653000ef4800808534c0058080d09f0004ec82ca08000e90800277024a0902e8097ae8005c08004a905f5f0801e095b98d000014808a080554f02162080406ee0e0005a41bc2c001e523e30002008000a708ed9080184aee40000c34ba4800c01d703800be13ef5400aa023368003a0804c61003da480a208007130124e0805602e76c000c080ea850001cc80220801aa71562e8801e0800eef070d1c800e03e0c000660a1519b000014803c08015c5003b9c807608886070000308086884314034821d7b4000621b6f800280afbd8001e4a7d2c0036a9e090010a0804291017bac801e63f8600034,
  0x841029000320819078d980016a40a06c011405f0ec002a08000d308003a902c15103fc083a6810000c8802208037ab00912c800e0ab63c300000880344adf30003ec0a04c001c406e9c008a0801837077b388036080043f60914480962d66f0001e08090170062f4806608003d70138d88012080ae2b00c3fc800c94644c000e6c0830008808001a501b660805002db0000180800239008990801608010a53556ec812608000c1be0c68804408005ab011770849202e96c002405c7f4000a081d42b0005108084080050b018ee88012080a061003a8c803208000f1080022d0104c100103a206000364f54a40036b150e800120df4940012080954b00048080320807a4b006c64802a080db8000a46d8a400900802e2d0029ac801e277938006e0806e3300c41c802e080006522a6a0808002e6a00046087ef070000248150080089b0a28ac80ba0610800008080033d0bd7d08028,
  0x46689c00c80802fd100526c805a0800e170027b0805808002d70d35c0804a0800e09001e2c800a0bcd480066080cc5900093c80ba0803457001068801208014450238bc800208d2fd3000050800c0ae148000c43e100000a01be64000807130c00701f182c003c08007610432e4804e080150b0446e880480818ed50000d880060801c27090bdc80320787a80036080946700f68c807e1ad88004b008001cd08002f5047ea10022080c8b700015c812608001b7080025101fad10536040334000608005c905ba98800a08005f30071c4800608b87800088b27b80006080d17d000394804006b58c001e657120000608032d10004d48024080010d080077300decd004a0810d2d001ac88052090ebdd00003c800c080011517f79c800253f398000405da50000c08263cf000ca8807a1a30cc003a03a2f0005c0802cdb00aaa88058080d3150031388084056280005cbbfb0800180806a9300b58880fc,
  0x82f5010009988042096c8c001e02c728001cce04300050193b70010c0805c75005028802c0198a00018083104b0000d080040800067467f88801a0800f0d48f9ac801605bc980008207c380066c73e0400540c93f401a43804a403700808e750126b4817614f7700028080001d951060800e487f34003a0819ee50000f081b82314a000b810143000260802c690005d480100800dd501c3bc8002080004708006a1049c01000a0800fa701cb24800208013692557b8801e080036d06286480ca080392302c748801a4a48a40012149fc00054080f35f0025d8805a16506400b408004a302800c801e103f4000060807ced00ee6480160801073026fe88054080042d007ce080240b1cd8003008013f30abc78808408001d3036510804441631800100c6bb80036061b3c0042196278042c08f1c0002031d20004500800cbb5c52208016,
  0x80081500410480300800125233bec822a083aea10000b083c601bf1c030a08354a70001b0808c3e7248000c122d20005e08011a1178e0c8036064f680018080115f1e334880440800161055000801603023400241afd54000624cd80004208003e5094674801e18aec000028d986c00063a3ff0006020ee1000420802333014dd480c0080931f001214801e0804dcf005030802a08004eb005024804e08033f101094080b42289e80046080037728caf4802a0800a7f00763880d808000e50800119033a690002201484000a08002bd005a908012080590300119480d40db60401860803edb000d18813c080029566bb2083680800b6f016a3080ee0242c400242ea3640102080030541bb788026080adc300193c806421f264002a08000c1023700806e400e64000c3d6694002421b18c000a181f5000121dabf400920801c2b00261880882d8e0800f8,
  0x8007732173d48018101fdc001a322f30003a081ae03000084801e23aa8000846ff01800c008062a500163880140800167046f10800608001f30800607009f2d00f408052130008948008472f34000a01cea8004884a6680042084dbc001e0c4d58004a0595fc000a080030100ccc08044124d78018a1a5944001201f2000006129c8400ae080005908000e3124d890020080103f307d18801c08004c7018d20812008000135735a080ae08b41c05ae080154300119880723029b4001c0803a03005c94800812d8a40004080177700afec800808021c70a148c8022ccdf200068c45cb000069cee0c001208006df013960804c08000b518829880020800185041dd4800c080348100052c802e01a6700002080016fdb1d0c800c08148d300136c8010041f34005adb35a000c808115cf0017308060080006785edd0802208000a301a72480140aa6ec0040,
  0x805ebb000b288060080239501db98803c08006bb02eaa080e025d0e00012080102b01589c802808006551145f48048a9935c0014d92cec00b40800dd300165480820818cdf0000a88048151db807ce085ac8b00009c80241b9ce4004a088dee7000080801222cd2400180dcc9c00181fe664002433d3f40006080094d1458e8804008001df1333f88026080082319630c8024081402f001c9480340a8e1c003c080dcb700030c80320801d4b04d030801eb7b9fc00180358fc002e288408000e08013f903fa9c801e08001c901589080780302c0002e080016f164f04806208011590072a0808208003051fd2d480500801871144584800408008f9039024802401d7240002080d32100359880361ac074002e080139100636080e01368e0003a08150610001d480b608227fb00034080ae08137e100088c80d81d4784009c1c0b74010203827805880ca4a8006a,
  0x800175501d90808e0aeaec01ee03569802920aabec030201bc70007008014450a8c90801a01d984000a0aa6b80026c23494006a0802867000948802608938ed00001c808208a3b0700001880320804297014f44801ec017a800280803db503cf18818e01cd540016080074f073f8080307414e00036c3503400240802c9300945c800e081cd11000350803001ef1000d008002ab1ed6b080200a38d0008408044db000368805807600800260498a402560703e000509d6e400010080009d08000e90209a100060804f3f008d5480680800463025f5480dc0812ed1000804802c08044230007c4841a32a0800226084074700036c800c08044a5000384802a08001a300b5988080087a975000028800a0801f39025d648062080075100fc70802e080062300555c80081c855c002a472a50006008013810019f0802208bcddf00006c802c0810c670026e4805a08007612bb9a08004,
  0x2b3680050711038003a029484000608000c101c848803c07f5c0006c080451100af08800c550ad000080817fdd000a408048134bd0005e7cdebc002a080035b00a6e0804e026f4c00060801583024b8880180818b3f00247880060803d7500095480900804e2b012c9c812208003370088e880360199dc000a1b0a98007e0800a750c8c34801a0800853001b2880960805527001c1c8006080159b002e90809402f7480074cc4be0009c390238004010564803123a4904015211c66000f0081690f000e80827c08002650637e88024081e917000140800c0ff548000a031fa400067810f800980803899001bf8800c0a14400016084c5670000e4807e0805387003048803c08003712a31e080e601fcac0028080387d01217480545d0e7c003008025e102b56c801e09a5c0001a0d715c0018b2129c00be8665e00038,
  0x801db310d33c805a609e30000a371f4c0060344a6c001e67d1000054022de8003266512c0132198cd002aa080004f036a74816a01c1a8002e031b84001a0801d7100c90880100800c9d4696c8801e08008710af794808c0821b7b0002448022080ed5b0008a08056080161b0c42ac800408032c9002acc803647340000680dbe5001c80800ae5164f20831c080065b002cb8800e0b429c00221972f8000c033690001278caa4000c01bc840056049ef8003008002bd01c44880721e4c1c0010075084002408021590087cc801e080138b0163e08014048248001e4e2b340022080003b0800137041ef900480800061097f68808c0805d650059b0807629418c0096032448001a08003f53b5cac80d801b7c401740800295080038f0224bd013608016a900ee80807a0800ec30024648022020f8800841f28400062424d9c0412,
  0x805a1f02079c80f80801139003ddc801803d42400606687c4000a3c42d8009274de3c005a080011b5d5800803a0837b1100015c80780800db7804f9c82f604dad0009a9e25e4003c02f0340030d5bc6400605aa41c001808086ef0026dc8024b292b40038080399100040c805408b234b00001c803c10e19c01560800e871fe410823808068590096c08060081f83b000c008090996ea0002401c96800140d379000120801a231ea12480341215b4000808034d30028cc802e74d1680114081f859000150802609a8d400d2080003d0566e0804c080305500058880f2036de4023808003ad00b0dc802a1874a0001201c97400488b8d14000e08022910cc7708018092a5830000208168375b3003ea1a17c400225119f800cc0804223000a20807a0829cc30000dc801e0808ebd01103080f408013450019088024080001d131dc0803e,
  0x7c7464004804a60c0028080d45900732c804408005d5003214803a080008302e0508020372170001c0804eb303dfc880d209933c00ea186cc0002008047ed02c080818a4280dc006808ef9bf00002c802a08009c70ac6788268081f1090001688032080dff300017c800c05ec64001e1b7f40001208131ed0006a480e81ee334006e08027b9005090800c08091ed000268806c080045500350080888d651000ae080107b333f0c81e846222401ba1c61100026080006508001510f4025003a080033d00cf90800cc93ee800020801607001ab48016080089b0029e880c89176080028743ce80284080247900e6e082f80800d3d06a170800e9359fc000a2f76c000060d2bc400240250740024c9c87c003608007c9018a08801408034570030d0806c4c8ea80006126b5400785e571c01921c9a0800360800d6902c62c80e20800529080074f003409010e,
  0x801567001c90806c08002f901d8a880a2080175d06c8d48640080082318ad64835430822c0030d6fa340006203ac000207bbb00003008001f3012e608016080063d05814c8002129d10001c0802351006e2880360815c8b000444805608006b90204e0800aca9eb400140807e730013c48072c2aa00004c410f2800680847d7d0002c880240800e2f0011308054021608005a0803bcb000574804e080d235000178801c1bb16000cc07a0280030048768000208004b100f19c803c0dd10400060801d99012f208030080045d00b6c0804218bf2c0108bfe124002a2b4be8005408044a503e63081fe386ec4029e08009ad054c78808aa6125c000208003ad00ed20800608004fd00341c801213c15000c4ac5d0803440832437000820806c0802231006058806a241efc0006080092300dea880120800043059afc800e08082f10001e8800c080013901e6708042,
  0x801a891303dc801c196e3c000e05dcb8022008064670015a8811c051140002a05e0dc0018021bfc0090a4d074001c02414403a4080075501d32c801c084364f00003c80b60c8b88001c0806f530021c0817c1b19a800a008000c102857880148958a0000c08005ad903598800a0800445061f2c802a0b77e000a44373c8000408001d38b5270803c0833d0300046880d202e07400320942f79000010806402afd800ce191b640036185b4000701180e00054080003b08002bd08a1990018080a913007e4880d408004cd12fc20810e080320900058485e208003df0c1700800a25cd1c003e080ea710038f08052080060d2177dc80ba080102b0072d8806e08003b9145f648052071da8005032b7c8001c18000055502008030762f60003202c71c00340552e4000c19f77c001a0808777000c88802e0b5c8c001e080a4d5005c108080,
  0x8013c3291d68801e08002690198e4801aa2bbb800125043d400280806d270153548006072408003c0801b830080a080386a47b0005a0801afb0010b4803c08000df08b60480f0042b24001c0800259080030502ebb5002a0282d800fe08005cb049e7482080aa8fd100000c807408036f700074c81540804be5001764813a084ea1900006880964105cc0016023eb0003c1000017080006169aed9408c0800d13035a2080125ba38400520910c800320804bad00cf94802208189010001b0800813cba00088153030000c08c7a800180fb508006c022d7000300d55700048080033d02a000806c0800c910029b88156080048103e07c823c17248400640bc2a40062082138001c026ac0001e090b10d00003c801808000ad09dee480aa0800bf5009080803631fbac0022088dceb000030802408000610984a8802024c3680046080062b1391c480080489dc0090,
  0xb33250007e0c8c1c008c080006508000ad030e45001c08001af0117fc80ba0800419003db083f0086d177000150802608014d513045c80ae0b37dab000008803601f934023e080560b013320804840f77000240803b21018858802607d3bc00460293d00038080a187001d8080221d56ec0074d09f34001e080582b0285e8801c3a1460001e086a54013408ddb1500001480b208022910025988038022cd80060080023b01b00880220849ae1000114804e10000491f46e8807a06fbcc006a169e000014a7aa58005e081dff300060c81043d1494005e080107b001668815e10777c01c85e205c00f4075024019a080009d08000c7104e3100aed492f4007608275ef000f788020080f1a5000238800a2e853400480801c2b007bb4813208001f3007260805ca3f7f80046082a1c900009c80380800edb4ec95c807c08010733d860c80500800f251c633482829758300004,
  0x8d4d8f000054801408005d1002b1c809059c6ec0040080094905450480a82c33dc00a4080006b59770481a208003a1414ed08242040ed400480878739000034806a446d78001408013af16b680804c0800b5d001ea880300807a110065e880a20807033000cb480860804e19012418801e2d4a0c00220949eeb000018812808059210003b881fe080739300b92480a001c1f40002080df01000118803a0212f40036066e88003cd02cf000260835a9500008c801c08008150173c4801e0800c3190c150803c070908003e080281b02c2f480120818e33000248809c0801181001ac086120802fdb00077c80160800f0b6236d080141b7da8005e0a30440072044268001a16df9c001e478b88001c080004908000b50b460100086e5cd000760e9db400782cfdb4000608001c9080033b0136f900240873c00008080091d0228b080180398800010080024b01326080f008150e300228080d8,
  0x2255280084aba20000d80800175011c1080c808017bf000dc0803608004bd28fd548012080107b0011508286080003504c35c8284038d94004e339c80000a0802beb00db9c8020090c69d00001c801007161c006005ff4c00e4080f08f000114800c08003d100bdb4814608001d300dca081a8080422900243081580803be303a9a0809a37d9dc005c18e18c001e069ff8001e08134ef00115c80280800cb952f3ec801e081611d000f90804e080187f031dc480ce82de8800180801a4d00180880120803dc1015a54803608035c3015ed8806a09476400ae080026b04150880681f2fc800f00284c80064082ad003c208e96b3000014802208023f9068058802637c45c006a0901080020027bc8000a08001eb2c78c48018082d7e700045c80560800293af9ee8801608009c7062c34800c1b20ac00801486fc00840d4d94006406b8a400063cc5580072,
  0x7e8a840054227d0c000808006bb0c7c5480520835a650003908096042f2400fc40ec0c0026080766300b20081ae0498e4025405625400c40c18fc00d81d35bc00140800dd50513c4801e080003b049a20800a08006ad0e1294802a0800d810638e8804436a97000de080079f01ec7c80ee0306d801ec08001a339ea0080ba01c44c00180300cc004429302400ae1692c8006c057020000c08006cd0103788072080cce9000214800a08005a706a7d0802acfee8c0062c68b88016807a1080370080429d000978801a6ed5a40010080021d5459ac80140817bcf000154801808020330017cc802e08011a709ccc0804a080001f11d5a4801c08097b1001b3c802008044c90004848018080004904a5e480046304ec005a0813447002dd8805c4db03000600a5af00082080c773002454802a1fe6a8001a080156702ef94804836abdc0016,
  0x215ab8007e08032e9008ec4809a0809a55000228802608008e100c454800c69f5a401246ffb7c00860831d8300020081960800ffd01488c8300080d15900699c8056080146b17fd88806a0802be7001ca480620800ae5004eb0801608215470000e480260416c8001608202c00267416a000301cbc40001e03bd940036080016703cc68808a05982400884c8324013808016390ba0cc80320dcbe000460806ccb000564809608027350016f88014087e89b000140800c0291e8008808000c7048798801e0800529005acc817c08419d70001e482520821c002e00804cf1000300803e15a5a4008e020778000607d124001431292c000608009ef37091880240800923004060803008000f1080011b014481001801ff100094080061f064cf88014080a7ed000500805a080ad050017d4803a08fdbb9000018803c0ab9600024132648006e0404b40064191de40054,
  0x2d2c30000403f49803c606e5a400020800335c8fd98801e406514008e62f940010408004b100a1a8806408000e3013b9080320800d8d05605c801615daa0002c08089230030b88022931d4c00d208017f308c6a0800c07dfe80090b0b158001e0a0b4b900000c801a0800a3d0429f8805e082dd8b0009fc800e0d01e000301c624000520800097083994805045317c001e0800727035140805a080480100039480344ea56c00420500a0005c,
]

theorem S0 : RSFrame.seg 52065497000000 52065497999516 0x451440000111550115400115510000455451015451114514400000111004411004514400554404400004551000440444411111004510000011451550114440011110110015415511451004550451114550110451004404510440000011004440554551000011110004455400110110114411455515400440011451510011551550554515555504415555554555550555554404515554415454415515401555555515555554415515415551550515544415555555550515515555514541455455551554515555555555555555555515555515555545555555545555551515555555555555511555554555555555555555555551555555555455555555555555555555455555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065496991808 0x0 D0 7622 = true := by decide +kernel

theorem F : RSFrame.finOK 52065497000000 52065498000000 52065497999516 0x451440000111550115400115510000455451015451114514400000111004411004514400554404400004551000440444411111004510000011451550114440011110110015415511451004550451114550110451004404510440000011004440554551000011110004455400110110114411455515400440011451510011551550554515555504415555554555550555554404515554415454415515401555555515555554415515415551550515544415555555550515515555514541455455551554515555555555555555555515555515555545555555545555551515555555555555511555554555555555555555555551555555555455555555555555555555455555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065497 * 1000000 ≤ n → n < 52065498 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065497000000 52065496991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065497 <= b) (hhi : b < 52065498) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065497 52065498 RSData.cov b hb hlo hhi
