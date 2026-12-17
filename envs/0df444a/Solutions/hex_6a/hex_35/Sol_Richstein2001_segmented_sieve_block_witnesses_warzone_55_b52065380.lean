-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065380
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:42.353586+00:00
-- url     : https://prove2.me/submissions/48091e14-9aa8-4a3e-b422-5301cbc51fc6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065380. Every even n in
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
  0x80051164532080a208065fb0056d4806a0800425b0deb8800c08016a900dc508054083bedf0001388044144a00001003cae0001e080184900ba6c802409e784004a1043680028098748006002cec800060578640018080022308002f501731d004a08009710e0f48800601e0bc003008009a901bc04803c02e5bc004c0806631000e64807804623c0006080652f000270801422ed4800880800853c01ea8802a553fec002608007b500200883a008000a7020ef8808497bf3005d2080009739a954800c03b39c003c08035710022e4804c16a82c00360802beb02641880980800dd3085ec880283c5e08006808047cb000388805207038c000c080023b01806c800208015f71e0d28800608000431f08ec800408000974f8bc4800e080038b0504b8805408009fd034cd080428cad04001008063c1003aec801e0805c51000930808c080092f0ba3988004b45d9000720801c550b3d9c962a,
  0x91da800940802b6907fb9080660e03f4003608039910145088212080015102cd2c805a0800dd53aa9e080160614f4003c36a86c00b49ca4dc0050081991300170c83a20853735000050807c0801df5056bc8813e08476dd0002dc80320800d01002768801c2563e000082b2130002e080169f0009e480441fefc4000c714adc004c0801993002a6c805c080fbe90001dc800c1e1474010203f478001c080092f004650808a138f5400600813ceb0002f48036080003505e2f080720801a1100b4cc84745664e40066089447d0000188026325d24001608002b3053820801e04a52c007808004a90081848012080033b005a90803845da6000820809a1b0001bc809208017d50f89488024080373f00a55080720804c610009d4808a9509c8004e1e23b4001c467eec008c04d9ec00a005b974008c12edf40084080032901005483d81fa044016e,
  0x80b629000590801008040bd003510808c2f49b8009c57cec0002a0802527046bec808a0801d5d0041c882163d1d1c003c080c7f90044a4804008137110022448024080095508817c804a080201d000718802408014b7025af0803a0801c3d091fa480f60865c6900015080de080136900f29480682c5e1c002202646000320800745166fdc80220800943001de8810e11e8e4001a08008e130b93880e808001150624a8803001f09800060832bd900050480a408092a10025f480460819993000498800c02b5c0002c0805e690002d881fe0800455008fec8022a550880020089163900002880a2080e35f00487482800800f5300cd5c802608005d52b97d881c201d09c017a0802da900fb6081bc08039fb001a08801c4443f0001e08002f511b4948078099c3c0086452618001008005f30405d88050061738001608003b300840c80062f778000423607bc000e704b60001008001a32c70c08014,
  0x80317303ce3480120801aff153a2080080801ec10018b08004330c78001e0805f990264b4800e082097b000b508028080036d007860801898997000442198c8009442d680001802bb90010e08003df0074c480260800185103b28803a0b9cf4002c560434000a0802b4f042d08800608259df0007148066080065b211fb08030058ef000aa08137c00104128cc0086080061f640210800a0d038c001808000430c22148066080648d0018c0813e061a4c01f408030a90271ac8048080386f003b0c803a95abb80008080005308005e7030bd900dcb4f0f0003278c31400be0199b002be08001070315cc827c486c6c0006080191b17a33080560800d2b00b734801c3447e4003608a5a0005c03bc78003c0800b6f001d90802e0801127402b94804a080a1fb0022c080b80a10d00014080869900eeb880ca0808e79010dc4802c15902c007e0816f510001408288,
  0x806ebd00b45880541ef35000600802831001570801002f0d000020802a89000ac48060080c937005704807c26b314001e081b0370001c8802a03eb4400c20801bd90111e0809608000fb02cfa4805e1220e800500a44577000008801c01d2e0006208011450047b480040820e550012cc80f61221a80042080082100869480144f16d4025edb628002c401a908003c05fd8000a6a0e0cc00120804e67000f90806c4a878800022161e4000a080017f027360806c29740800f0a8ed78015e0801b2305977c8016222d80000c0806661001a28804e0800161068a3c800205b7a8001e080070900bb64807c08002a1a41444800c080d27900012c8072080076d09d21883b0080da5f000ad880a252491400120800943a1e8d0801808008bd00b6e080a0080a0bd00e3a080f20800a99001a4484380800083080056504975500102247b40048080080f8e719c8002231b48000a,
  0x80332b000ce8800a02ac6c002c08001df00a71480240801d710021f4800c812aa4002808293c50005dc80260286f00010080080f086c708018081d51b00102080060801d7b00096c808a08059e30063c080500800a31002aa08042080114700b9748174081c8fd00008c83d208248b90002f0800c598508000a0827d6d00021c8054091fbc00181aa984005c08121730004c4800a081fc7b0012c0803e0832abf0006ec80e2080018539c000801e8dba5400c806c89c009a03d500000c0840219000108808a05792400122fc9700086a7f59c015c0800377008744802e443670005408009d90042d88002106c3c00420813339003020801c41e8d8001808015290046088056135e9c001650e1a0000c0e7e5800b608053450117bc808808004551a06948162082736d0008288042080007102bc8c83a21f6800000e325c9c00040817e150003548038080440904b3a4805a,
  0x80796900c5f880460800fe9001f2c800c052d04005610ef68006646f654005216e9d800562d71cc0034155c3402dc080ac390010d4821204dae8002e125c34005c03488c001c77c79c0018080162502febc80120809dc30003488050080049d22067880300b07a6b00000880281c3758003808013d51b9ff8806cbc60800010080864d0071a0812804153002740801c2d009b5880a2080637d009a2c8030080149902955c802008000bf02a0d48036080c98f000428802e034dac001a900808000c01f5d0003c216598004c029fa000021b28e4005804f4040018080020b24cb1c802408d21c0014068474004608002c50e25c084140831633000138818c08001af0cea0080a22bb2f4007a0875287000038800c023bf000060800f7f00c2ec80368fb0280276073ea40060420cd4017208003734424888008,
  0x809445000280807608021fb009d1480fe951e68020e08001b100ec94814c099417f000014809008058a3000b0c80120246a00064240df8005a087e3730000cc8024086643300008480a203dba80012080275300156c8018080016136c51c80200352cc0042080052f005780809a91248c01d4085b08d000084822226d5a0010e0803ea1024804800208001eb01e640801208004e100304c80664adfd001d80801f990022e081320800d0303c3b480aa021ed80090080bd5f002d888016089bf63000054800e168b8000420356e40006027a10007008015670010b080120801bd7000fb4809066e124000e0422b000243724780028446a18001e030384001e0800dc7004da080f80800bdd001610801e1c234403126ab7d00036078a0c00a80803f7902a1ac800a0800d6935868080180800071295a10801e080031d00933c801a08001c1033fe080123be334002a,
  0x800bf500390c83ae4a998800688be7e8000673b5e40064102bf400d8080079f6a31dc802a08004d50047a0801a14c1bc001e180001178cf7080042160a8008c5419f0005a0873fc90000ac801e0800e2700b7a080d0080254f01248083c2085436d000034811a3d4738004c3f4e9000a20800d8d00b76c800c129e34001e08001070800265051a99002c07da40004622368c00181b2bd400300802f29053cdc802a5feb300044538f180052080021d00cc6c807a08008ad1c7a7083ca573d2c004a131ee8000a08002e73734ac800e085e7ff0000388084291290002208d454b00006c808c0b21d400d80801ff3010e5c804008010930186e48006040608000608013d535c3ac8008080522700227c811e7e7c20006c03f91801d427b82000800801597021be080fc08000a309b848803408000df0394808062080042d3716bc801808132eb00014c8006,
  0x962f40308683bcc000c080a9930062d480401a68440012064a7000480803a27002520801a0804ee90027ec805a08007612e6af8800a0802443007ddc804e08000f1369d08803e0800a8b209edc8034080017b07df7c808c083f98900046c8084b8fa14002208007ed006240801e08422c300015c81280800989044144820808005a700291c800e79f61802c8080017fb04d98808008017090010a8809a080305b006b34804208006bb0066c0801a0800f4d0017b480060368800018091450b000010804e0801591000bbc80782ad1e4002e1885c8001408363f10004c080100800259080039700dda100442c493800be0800fd9003bf48026080ce0b000f50801c11284801382d4e4800d4080001f080017f0c8481003018000131b6ca08076080002b08006850bb86d00480800c316c870c806c080499700441c81c830516c006c08008ad01cfbc80080800ceb08e5bc802a080099b010a00803cc2ccf800600800d690046b8800c2a71500106,
  0x800061080021d044f1100120800371082bcc800e080098f15245080120830cd10000bc802a0c579800420800067085bec801208005290042d0802202549400b69c93e0002e0801d75084fe4803c08a3d9300003c80bc0805c0b00028c80e80e44bc021208012b5001ae081ba5c2b54003801bfc403d00812475000b34803872fa9c000408cd8490000848006080074f0063d880021ee8fc0060d5ae5c00a2d7e1f0005408091c1004118800a9171e4000664ea3800480822ad70001f8805a0800e3b039e9480981ac22400281a472c00500c36cbb000004808a4377700166080096b448e3c80b40266c400e4526a7c00360475c800620800137049714800c08160f7000184803c0266e40006691b28000415cf00001a08233fb0006ac80461f0740003c14b818000e0a8cec005a039988006408028d5056af082b413f8b80166,
  0x8196d30000e481049a123c000c0686bc002208af5f1000018807208004270d59fc80085f27ec0180080015100d6cc816c0802d4d0011c48122084549100003880ca080023b03e454810e08a9a80206080254f00f8ec801e080032b03f28080f420cc28000c872280014429eab8002c0a86a00078827ff0004608772b7000054801e16b1680012035fac0012080340f010320805025d300000602480c001e0fdbc800c408000a3b15df080c278b47c00580800f290086f4807a0802327003118801c3bd09000489ef4c0001a3a2d8407de082413d000090800e03851c0022080146f07c7708008087dd650000a0802a080038b8efeac80760800167023820800e0801505003914803a04df10004411f878001e080268f016274801c04ebdc000e1079680024080096b1d3bf08064af600800aa08058df010d54807e99f9b80094,
  0x80013d033358800c08002591db450804c2417880036080018508004b100bea541260485a0045808311f900037080660800e353dcd2480240a41ac0034081762d0001a48020080313900407c80700800119015c3c802c081e143000124811208000650287b880261999ac001c080141b2f571c804299c810000803154000b208015bb04662c804a16c88800102d3e5800020802c590006dc80241e35a401cc08064150056dc802008006a300dc6480221c26c0006001e7800068022af0042a080051703c5dc832003091c00220266580014488030008a0800257012524802a5ae0f8000a066324008a08000e32cdd2080320802e570043ac8024080125f0257548028080c80300033c800c3e655c0066632940000608026650af02c80140bef1a1000004802a08001673f5db880940803b2d013f5080b494096800320800ac101109c807808001e70b9d4c80820800b293625b08072,
  0x70cbe400180219b4005a08086d1002538800608018a71f27d4801803768c00780bd8dc00146d0aa4004601e13800180824a33000408800c080094d007a10803003c630000608003590147848048080711500189c804808028df02f034801a0a14d00010047610003602913c002a0804ec1000690801e024b94002c1fa03c00dc02109c028a08006d3004ff08018080460104064082f491ae480330080009597a51880be080127d2b5e1c809e3448400028083b2c300045080429689040030160d940006320b80001e82290c000e04d2e8003a080213500506480843a316400080803df302f56c800c536fd40028080155f004c8c805c299fd4010c08009350a9cd480ce082ca6d000778801608008ad4b0b7c801808084cd00051c800608106450001e0806e0800049069ab4805e05ef0801aa080020b08002ef00d1c5000208850ff00007080b4,
  0x8000fb08001010e25e1006c0b9cd8000c974d700048184ee000640817add0008888272035a1c004c080098f44457c80a80a93ec002608019ed0157c0801e4a996c0022080827b0027c0803c080b76d000468801e0541440054785acc002c0808077000e8c80344352ac00320764c0008a08083210023248174080013301a5b48046019ab800380805855006bf8801208023bf0f0824802e08027ef000c1880780811351001b7880f696dfd4005408009f5d9e0848006080023b032988800e0802597000e2c807608006a10391b080260612c403d266e3c002ee2e06c40004080999b00f174803018bc1c0104078ba4002208002b306cab080da0999040078084b51d00004480160539a0001203228c0032291818003a08007db002f1c80081604b40016688698000c18d6b0002a01f88400b0032e2400fa0800a8b0053e88036,
  0x8011fb014a40800a26e26c00080264d400460800a9f003db0802a540ad4001a080359b0098a880fa074f0400200802735040cc4803a105ea00008088b75d000110804c08001670a38d880aa0d6c3400e206ac20002a08002cf00ff8480420810607000138802c080f87b0018d0809401e708003c08000b3080011b0b3f1100c2080023901333c80180821f190014cc8066080089b09e2f0809a08032b702b014808004ad14013202b3e802161e506c005208020a10042488042100008b1ef384803e130aa80052326a24011c37de7c0064156e4c00181ccf2c001a08012af054620802207f46400b608e750016802e060038e131994001208025cf061b60801279226400720801b9d0028388032080036d0ac25c8090ab8f44002208085eb005e50804208005cb247104803612bb2001d6022eec0046080a4ff0003d880140216800030,
  0x8001fd10a10c800623169000140801933001ee880042ad080004e0805c0500c68480960801733005e38800208117df00011c807803914c004c0801ecb004e9c80540828e110008f4800608002dd08003fb00847900320802e7900217480240bc8fc000a080050b036378802c082674f0008e080a226992c03f00cfd9400f00800137013f7c802e080005320e200800e2ab65c022208eac6100002080f408603ef000108802a13617c00c60d1b380060078a38001e0a0b00300000c800608000e508005cb013291004416d788004802d66800ee0803b71037854807a08002090e0498801e6ef4ec000a081640f000168800803aa680018082f8cf0000b8804837d848001001bfa8000c0877225000030807e081c3610011f4800637d6b8004e0800ed103387c80980e3524082018d53c000ea123a000460800d55003d448002c487900016081814300057c808a0d9ad00068,
  0x81f0a8001a08000f1033c4480a00800665518b5c80300803bd1004584802446c7dc000e0805671003370802a080275f002c548042080201b0683f8801c080002908002d70acc210006080033d0d863c809e047078001014f448005a082cd2900072c805402ea1c007e02232000e6037f84003c0800ec300659c83120801ae30990c8808a080097748ce44800c070ffc001c080b62900066c8092085458f0001f0805a0a6dcc00160807e7d00fc3080a408020270325a882ca080582d026f54802e02fef8006ebd247c004608020e300a4d0803c08003370045a8802401f950002a08019b5018384801a08000df080055d01b3b900400c8a48001468d4c0000c0833fa7000158800a0802f6f002424806c02bb54001205476800360803571000da4808c6f442c001c08001a503a17c82ba0802a83061be882500800871012af8800646dd2400d4c6efbc005207a550003c0805c47006fa8801e,
  0x299ce4003621f3f800040809505000bd0802c08254f3000088808e055854007e0800b1b04998083de080f277001be4812c09207c045e080131913b8308018080160f04a980801e01e524002818000079907d4801a08004ff006640800c85fb88001c304d70005425651800020947a4004026a33c008c0805f57017c9c80060800bdd0e8220804e1bb11c000a090b06b00003080320e0edc003c0800049080004f407a8d0034080013900cfcc81220803161000a18802870d448002408001fd10c4d0806205f51c001010000e510bb048044080c19700259c8010080f8d700024c808c08004a9010c4c809a07b2b800920812a2d000484805abe8b20015411f08802ea080074f02fa8c802804013400c21b4a5000520802e01003ffc83e60b3fe00028687750000e080148d13f3c48010080543b000ef4800608003477963f8802c0800853002630800c09540ed0000288058,
  0x8016930020a4804e7dd5f000660801169002464801c080296f0027fc80122ccce8002a0802bf9001ee48008082ca4900008c8034318414006203135802d008000c50133a8801816cfe80010021048000c15c210002002b6d0000a080049303cdec80125bc21800080800e8f068588801ecc5ca4001c12a08c001a08004c7003680804208000a7067e1c80941fd25c000608370df0000d880ae080279b011fac80680e0e9c001c080069d047c348096b4e448008c080028102fda085e6080092500ff3c80300800101045a8c805a54fcc0003c0801f0d05aaf8802a08006532d05648026019888001e04dc8c00707b429c0012080f4db000fd880368412fc00bc094d47500001480342f01cc002aa8d128006e080018d00f19c8006080177b0f2620801c08014a100301881220ba59c5000004803c0e78d40016080472300834080540e9028001a,
  0x49806c001e5a93f000380800295009a00801008008e9077520800ec6e05c00700396fc001e01cdb8007201bf0c00440801e250007b480f0080014b03d06c805201ce7801ac08279ef000ca080be0804e37004314807a0800dab0011b080ea02c554013c08024d90253bc83c00801583080cf4800e080025f09e2b88004083e63f00030080600801c551abec0805c0c7268008408005990056808010080232f0667e0801e0812c1f000e7c803e0549e800300c8428002a080605f005b7c807c080c51b0013148036080036d01ba5081ee08000671c1aac80160800115024558805408004a903c7e0805c08000a3133a088058080ac370090a8801408a3500028080348b00bd00800c99ff48000c080055115ea90803c1e0558009e061f9400b4080ab190005b4800a08038e30010e08044076828009088dac8008e080a90700090c811c10fde4019cd70ab403a44ffbd4000c,
  0x8001a501a784806e08001cf13e6b0802808030fd0115808084081b3530010988002cf139c006a080210d0dff20807209842ad00000c80f0083b2c037e080017f5a65a08462080295d047bbc80c6080136739f0f08060080b9030001b080062356a4002a0800a7b07db5080380800a97002000800608029bf0032d4803c080063d004474804e056060001e0822661000094801210b580002802751000620801d1b00971c801008006fb00d1f4803808d1b75000014800c0800c91242234800a284af0002608006a14c43d4801e47f6f8000c193bd0000a4643ac01c4081a0a100043c81e05fe43c054a08004490079208050080169702e780800c020a580022187ddc0026021448005a080049d00b35480160800a9f0023e8803c0801de100948080aa143dc4001e915e3000a0100003b33279080180801e7100a98080901981e000120850d4001e0800a4910b3008020080028d20b9c0800a,
  0x8fc8100084070af8007008fecc9000018801e081f5e300024c8066100001f082fe080240800989037758801e08041ef03b2a4804a08016331d5d98804611589c00780d439400440805e730063bc804c0a6c96300000c800e4ce8b0000c0804613003b488004080015b0122d0802459a52800b4049440000e0833715000094801e0863607000148801608130d9000b04806e080086918b5a080340824de10000a8806e08005f300a15c802e080020b027e408042080684d00138c80082722540034080006d0677ac80561643d80022b0844c00fe086eea90000588708632c680156048ddc002208001193183a8801808000b308000bf238ed9002a080017f080020900b2d5000c020b2c005629f510000608072a300022c80280e50bc00360803d0d0409f8803608013d900174c806608000f10137708026026a4c006603e8b80028d8e718003808006fb009f3880180851173000098801c27b5b00012,
  0x3b8f04009a84034800a2080022d29a3cc80060801271041118805c5b2b50017e01e6840060047964001e745ba80014026a7000340810a7b000fa88030c9c31800ae083b923000144803664e840002a08020110c7254801e3302700014020c38001e08014bd0af03c80480363ac00100d12d404343c0b3c006408003b30181bc801e046a70004408144ad002ca8808808007d3030ac8800c080916100a50080660800481008634804808185b7000204801e08022bd001f3880b0080157f00156880303aa8580060159628003637a9b400180806803006944801e054110001608015bb016e0c804e02b1b800141964e0010e08368bf0000f4801e080b21f000f68806608021af04a17c801e083a5dd00034080360800185018094802e08004493693a8804e082a7c009817f324023424362c05c80800ce300390c801e080eeab0060788014,
  0x8005570044dc80620c1d1800460800bb70217148048dabcbc000c9779dc002408001330800295040e0d010206c16800e601c69400820d7748046208000ada4e67480d208000470e3d0082be080450500114c801a080007f08059080180801fe7003260800c0aee38005808064c7002e988020031418005e04f62c008caa6854001e08056e7000598802e0800d810018fc8014080be79005aa480240808eaf000244802201987800440805d67000490801220957c001c766f14001a0710e0008a6aa6d400120800b8906b1e8801808002770090c8804c09b82002f00800b51029c00820808001390b3e508060d7dd50009808000674ff600806608013870083248196080003b10fcf8800621bc4c000828cd6c000608008e12158a0801608205450001a4809632863800b6023d14007e080041b74366080f0081b59f000440811808002dd51273080020800a6100ce2c8030,
  0x801369082d70807208317b70004d4802608bc38700002080783d7590005a11763400ac080b2010081cc801e08060e90004088096080038b02b40482d6024270019a081ab0900067c84363cb1f00032080357b0338e480160800e1d0032a0802617b784000409ea3c000862c474001c031be4005c0ae95c002a0801aff00b73880160800ad9064d64801a076ef8002a085d1400643ee2cc005a0808b070115c88020bd5af800040803661000a8080920815ae100065c8178445e6c00b60802fdd0020008184080007f3919f88044082a4d900029080ae2703d4000a31f500006e1f31ec00e48aae4403de182fe000720801223022d0c8036baec5000101a319000b40800b7b1e2ad8806e08026c900205480100800a7f007ddc800c080ea3500023480a20802ba90688b0802654d5d4001c080001708000254690ed00140271dc00fc1a0d040028,
  0x802c5904de14805c3e013400220198a800240559b00020080280301b2f080160e6904000e02edc8006a08010870018b480c620f568002a08014bd001a9483020829b1500007080fa040f44007e0198c0000210a32c002805121c00320800dd3002c788118085b64b000138803c080042554b2e0806c05eb78033208071cb002af480ae080bf8d0009988016080f7bb0013d4801a08007f700656880460802089000a1480182f27dc000806cb2c005815ba6c000208008270481a8800cbe9d50002408b99cb000028800c099790003a0803b1b00ae248048080006d080031d0548dd00d408001d3007eac807202f7a0050208000e508000e90109150084022d34004e2cef98002c05002000300801a0504ce80810e08e87c004680e9f8000208a2e40006081a2db0016588034b927a0000c0808da7002da88038cb67b8001e08ac91500008c8046,
  0x74f33805e0080035b008d48801a08a3e7d0000648054046b74000a1809a80060159bb8002066e9a8000c94d420001208035dd00195480280806ae700042c8096a3b300006e104aa40034081048900051c8012080ddbf000138808439f2d0000e27e59c003403b84400aa044908008a08defaf0000748052022b000048025d70000609d6c4100000c8006080009d07498880560bad2400cc08e264000604fb28009a0801a5100795c8030086c08300009c800808044a502cd9480661d62b8033c0800f07061c6081060a266c00060748c800060803ed700089480600801c550021fc801408008bd4f318480160819dab0001088050138958010e0800137121edc800608001c1105b608390602c00000c0e9e48001008095f9002fb8805a0970bc0072080079d050430800208000ef08000fb02c6d5001008002090800313016b850048030c540024,
  0x8002c50f1938805a8d40bc00021cf780004208021730031c480220800a632441e88018080028300f73880a208001610468848096080800b000258819a3b93a4004e0cec1800e20800e7101562480140397b40004032934001a080ae9b00206080f4080009d01eb28800c6e74e0005a08002691145f4804e08d742f000030807e080d16b00051c8446080048b00e638802e04f6740038083ca250003ac80dc081ad4f0000b480664ebe38003c080009d02d480801a7195dc008208000712976788098201098014e080a5e90006fc81448fa7ec0002082e8f50009b081080800b110025a0801c10f9080002080a4ff000c6480464449a800361bf36c0038078a240046080010101bcf080142d64e8001802d5d8002a080359902356480c002617c01f2076de00046cbf994006608001eb008058801e05c60400da0f0c5800161c42d40062,
  0x749cb4005a5bbce0000c32a9c80088080019102311880120800eb100203480567ac668007e14ca940036080025107f90080641874880008080118d00e81884e06173a8019e0805675008c448076a5fe4000242fa6780024080161b004a7083aa032a0400600c138550000048040061854000201aae8004c65dd80002a6c39fc0038b998ac001629c430001e0800a3112b844800e4dbfd8001c0800125210f00803c0806be1000288804208013913c9234804a07fe500006069d24000a1433d0001a04ee2c00a66c705000120802135007b3c8006080040f12a6208024028c08003e0298b401f00a4ac3d00000c837461b3d400960812931001aa883720c0aac006008000652e8e0c80529005a00008059bf000120800425081e2c80160840f450003c0804809b0d0002a0802b8d0062948012,
  0x8010850011c4800c0802f29000984806e0976b07000020803a0800a9306ffe4801a080056504ff18803608e8a40076080167500636080ea1cda840294080160f004c74831e3f18480006c4251c013808015830033cc811a08000e901ae08803254c71c0042080115f0090508040a320900056cdc13c008408113c007c073e6c000e5bc3e8003c0808d850086908042036a84009c0800269006a0480a00800853002d3c802c083565d0000bc80100800ed102c66480027e5b78002e043644000e08007730321a08006080026b04131480460805afd01b2e880069a8a8c00f8080155f00509c80422ef1d800720800fb30018f4856232b0e0028a23c404002208044a1003eb8805401dca0000c080010d4de428815c08018eb003030803206c10c003401d9ac000208007ed0041c08006121d0c002e05bd58001a084a95900006480361ad0080012,
  0x1cd1400241ae58c001654dcf8004408003593c1db0800a08083e901575c80120c1038002a07b87c0036080d0850005e880440809dc3001390800c080158f002bb8802e27162c000c06eebc011a02bb900050abdcd0001c4a194800507a2828006659049400040e691c0018081799f001974807e08001df01a6b88042b1852c000608049e1002328802a28ceb400080825c67000e7480040800199080035b0185f5009608a48970000308024088c9802788b587802ee0801acf0015ac82dc08372c025e0d2a28005a08046390106e4803a082db51000660803c08007550484c8800c08004e12b5930800c08b8753000018802a08000e377bf5c800608012530a0c088014080179b0087508012082619b0001dc800608031c30030408036189104001808025e10335bc802e08001070800655015ee90006483d14001e0801f6701db80811c0727780096b4ddbc0004,
  0x8011c5000c94800a08001c901a8388032080085d05071c802a1202e0000c1651d800181eb94800280824d310000d8807208002ef091a7c803808132ad0007648010080616f00024c801808005db00fa44804a01a9b000dc0cb92806ae079e54000c1010c4001408000d308000df06d92500a808000b365c86c801c3350040020221864007e0804db1000b788004080132d0127b0802608001b7019244801c4bd26c00180487d400ce08e2e0009a08114df00368480020801085010808800608012cd000c4480340546240032032a100030080d4890005f0804011ccd0006208020630b440c802e08001f3327ed0801e0845f0d00009c8048080ede30006cc802a58e7500002080007f0c53e4805a067558003001d318006408011a53eea70802a080468100086480140803b3900454480600801a21041ec4802a0801d39002740845c080c6f10003c88228080554f006748824c0801d35001be080ba,
  0x13e0ac0034022944000237c7f8007c0800d811afd908072080b8130003548006080c905000a208036080166904989c80201ad304005e3021d8011c08b971100004080e83a5c30048207d0ec032a091b0800280874fb10000d8802c7cb470000a54564c007a2549f8003019b8f8003c0802a6d00d4b08028080003b0df2c08048028e300006a245cc00300808e73000bac8032620ba000ac5f3d18003c0ad0700026b28ee40070080001d080008309c235003203ef80000a04fd1c00300801efd00138c8074088790d00005c8004307914040a0362c8001e487d5c0088033264007208024b5001a88800c08009355874c08024089cb75000078801808008c327916882ca73d85c021808390890000ec8010080205f07998c8002080015d04ece0813e541fb40012080ce7d006740800c080018503bee8800408001cf2d8d60801a,
  0x3a0bd001e403e92800600800dff3d39c8802601a06c00a808040f90328ac809a257388024c0b730000e60801a4d02201c804606cbe80024057ea0000e08206e100013c8046cc5c2800621baa44000a080b4490005a0808a34599c002a080001f227dd881ee08489bb0002a4805e8b0da0004a33e8dc008a019d980012080016153567c8028088877d00009c80020806c8f000dc080160811a4d000ad480620800119080017b00cfd100520800ac110f1dc80741605a403c6b4b85803b408f4dfb0000108016080040f014c4c802408145210004ec803c5caf6c0048080f3590002dc801208019cf02337080260804445002a5c800a08006df003450801814cbe00024489a98002a4d376c000c08011a1001aac80420373f8001e08001fd08004c100716500181d17ec00081cfc3c00f408005650780cc8108081515500225c8002080b179000550800c0806c65002e588012,
  0x8165010016f882840800925b41520815c030f68035e91d60400860ad32000820807f79001ee4806e081e1bb000740802a0b578400340cbae4004e08000e5040c68801488fcc0002221786c004e0c5be000120800f5b017bec804408001fd00be3480b408007b500b0b4802a208ac8004008ac91f000048801a0986853000014801e3ed4d8002a02b8dc004c0800cb3002c7c80780800a1302b8b481e672072003d2030564018c26085c005009bc54004608002955086c8803e68f074004e0284e0003c37bb7800420f5bb4003c08217b70000748022080004713e768802008001b10346e88048080017b08001fd050ff9002a08169fd002104800a08000c50800119015b7100080a9d200028080229d05ab70805604255c005a080a7b1000250816c1e39480020aab958003c080013d02a5e0807e080060d793c04802257096001b26ae40c0006,
  0x89c1f4001c090cb4001402a25c000a080068306447080a81bf4e0004803ba30001a081621700014c8004080ed9500062480620801a110016d0801806ec20001c10a9580012080059f62d7d4801801e0cc00085f1f64000a08002f50a3dd0800227e42c0046080175d00ac2080620acb7c010603fbd0001a080065b0339dc801c080f79f0031a4847402b65c048c080028701056c8020116efc0082080098906dc20803608000d3019be4800c08003290078b4803e09130b300002080121b55e4002808003d7003da48078267474004a04f598001e08515c003008016ed04e9c4803c0800c5b001634805a08538550001608006080263b000c4c8010080413500207c80420800a9f1684b0801e19871400a80f5fc4001402752c00700800b296959c480260800161b2fe70807c0634380056080e33900047c801e02d9d0009a0803455048414808a,
  0x114a08003c0800db71ace20803c0d6638000e0bcc9c007c0f25d4002a0818f610000c0800e099274007008013bb046bcc80120806a3d006a208042097044001a0801dc5002af8801608017a5016e9c808c068b340174080035505a5e48012080149f000d1888263692c4005408004c700f0e4801a08000e90154d0804c08001394ec91880081eaf18000a1e852c009e02ab98001c08002dd2a8340801814787000060800c9129229c80200800ae53d04148036220a980036080264b055abc80100804fff008dfc800808061cd00187c80120800d033ae1e8805814ec98001808000890348188024081104100063080960292ec00386389b4002e08176270025f88048c7cf3800140800985228dc08046081273f0001448030080112d0a862480b60802bf90009b8800a0800f31003894808c5b3f64012009e5ac078002cf9c008208001371f4e388014028ff00036,
  0x80398b00329480ae9afb48001e08016d92c4ef480380816c6100016c80220858eeb000048802a0b98d400a4088a091000044804e0800757001eb08064080047f2926688012085ba9300003c802a08005cb077bb08002080fb4d001ab4800a0322980030080064d03e98880084a97c8001c08006a3002b5080ba080362300fe7c803008010bb02ee84801e0815d13000840805a080279d0800dc800208013af0012f88046080052911d1d4800e08003a90153a08066080e42b0006f4803a08033f10062a080360cbf04010a080819b0009e0811408002930127e886de08002cf08003fb01405d0046080015b39921080660809c3500054c8008239e1c00a608003ad077d18800602508c00182428ec0066019c80003201a57c001ebc85e0005a141fa4001c0217bc0006428dd8001247f49c00020c9d40003610e5e40034030d2c00c0a00ecc000c096e4f700000c800e080b2490002988010,
  0x800fef0351c0801808106c9000b1080740800c070038f880d008d7e2d000018803e08061c90068b480760800841007fe081223d8f1c004c0cdb9c01c2080006d667d408006080079d00306c807418cd9c00520e8068005a0669e4007408038cf0275b4801e08067ab0069b0804808000c7080012558c3c1003a080020b85c85480560804db300116080600537a000ea0804b85006134840c7933bc002a080119b1802a080020dae4c0082081a53d000828801447fd5000ea991ff4020a126c68003c0807d1d000230806c0896a7f000088800408075bb000e70803c089f8800620801d4b0d168c800a080051b0389a080a857c4b000380814287000b60800408009a305ff888018064098007a0803ae50025c4803a08005f30f4f808020293440002e0800059157b9c802a01e75000062568b400540812ec900093c805c088b05700002c8204d8aa2c00fa066468047cd08650002e,
  0x8003e500708081c2081aa73001fa4806602a870001e53c82c006c08287590001a48020084f4b70000ac8024033d1c006008005510cce8c80420801999007df080662009d4032208017c903f540831a16de640126080062f0d2ac0803a080a0c0036050160003202ce9c001e38954000240d04a8001c2b7f4000566404d400040801a050d68cc80060806faf0006008038080035f004ab080a00801bd7193a7080cc0975780090343cc8005608001612ef9c480400526ec00ae08064f901d85080a8031ec0021208001a559d2ec8048080151710d35c80be080065b044cd0811a019d1c0216081fa690008d080c8d099600070080333500fb4080080803b71003cd0806694b5ec005a0821035000370800a2946cc005c516a640064080729b00096c80020727480018084af03000038801006271802fc0802bfd001bb080461a265c0042,
  0x80016704d250805a0800d4f00216c801447771c000a08036af081a20804432f7f800580800029230b988006082bb4d0000cc805a081ef0d00040880ba0ed33c00a44075c4025e0d7b90012008004fd03349082f40814227000c28812008026350005f880160803d1f002d54801e08b9e0003c03a3f800300800d0303445880300801ec50c1458802008000710277a88016465534001210008c3002c288008199ee8003a095f940036085058d0001c8802a08095bd002c94801a0429a000840801bd10ac538802e0902dc005008060110004e48010080b9cb00147c805636b9b00070080c4370006f080300801a89123db0801e080002f48f684802c085089100002c8024080094d00242c86a808016cf001aec80240800851003a84801e08018b30b572080040cb5380014080876b0053f0801c0af008002ad2ceac003c081390d0010ec80544e38dc00540f11dc003808031210028848016,
  0x85177b0000e4801a6766a801b60327d402886637e40048085bac001003ce3400020813f6100200880b2094e13500000c80480800e4b02ea7c80b608000e307cf288034167d60005608250e700062c80760830023000858800608032cf0031a481aa08001f300b6588032080010f097d74801808001df00aaa4804608138eb000138803c04c2f000560809809003a0c804627c018004e08344710005c4808608c3fe300007080100800b9b00dfb080540716e800aa08086a700055480dc6b4084050c0899ca7000034805a0b12500024084b6d70000c88048348fe80006080067f00a2c4805a1dcdf800600800757bb9f588040080001d3a50a880064a904c0042080fd67000258804e0f597c0066081198d003c008008080410901dbd0804c080276b019b48803229d5fc00b82b24a4006804d554003cd1646400240392a400e2080645d0026d0801e01e00c0012,
  0x87239d00002c8042080002b08001c132d5010046080013d06159c802a25aee000020d90b4001211f918010808111eb00404880100816a41000bb8815808001990f08788100080048188dcb8805a081e62b0000b480ea21f0f00074084b17f0001b880e44fb26000fa022c7402b208002a502de2881bc0800469080050b0063910056686114011408014bd17a46480180801a1701361c8004080c4f700183c8020188ec40006087663f000028800c08002e30d5d608010bca780000e15add4003c02b42c010026baf4016e0851569000090800808000ef4b1c00805a0199e400280800ffb17d3848014087c697000044804608004c70036a8818806437800068189a4001608001fd01a7008014080bdcd0005d8804c7869c0003608054490259ec80380800679009bcc80100807897009ce480540809d3d0004a480020ac19800308196680004033ff0007405e88800360801a1100aacc8268,
  0x802a9d004660801e0808c890076548006080eaf5000c38804808039eb032618801208003291fa62480de0480f800282f7d080030080042700ab78800c08004cd079c208008cad2900366080048b0031fc80340858cc00c61ec9300278466d60024c080089b0128d88064a46040001e0803d43004554800c0815e3b00012c80021620280016080020900b1548006080085119e6f08036229ecc001208017f30097208024496cf8002002a5a80126080cfc00060821a2b000dc08030148f60002e5420dc0050097bd4002802316c005a4d57a0035c0800be1001c58811808ad63f000048801a09dc4c040e07a70800480800337050528803a684834000c0808867008ebc802a08009779dbfa880420803c5b01f94480320801f0d00565080341c0ea80018919f68004e08009fd0038dc80065a98100072080002b27b4cc801208035c3000ca88002,
  0x30b804009a0928e0001408021f5000db880d808083690003f88028080013d08001a50ae9a9402608079cf00a4a481ecacc6ac06940800281009ad480027e33f8006c0f0a70004c080364d000cd88024431610000c0803cdd0013f8800c08114610015c0801808295b7000510804a0924f15000034802ec63d20000e0cc74c0028081034900309c800802595401b008018c1099cec8030080163d00346c80120807225000c408034051c48001408007f700d9d0801608005e73093e4802608002d706a2e88016548e14003808003ad00502c800a08000c7052488807208086b700131480020804d650134e0801008025b1077100807808001012f6250811a08c2ec00c6142cb0003c08027e3009678802c08057d301d780830a080a7ed004a7c83c6080090500222081320800aab001524801208001cd028f38802408034910042308048080072701ba8080080803d190111b0801808087b30005c0803c08038dd002168804e0800dd5037d0c8066,
  0x8000950219cc838a4c63b00038080305900f6e0803a0804b4300045c800e080043f00f2b0802a080102b001c3c801008009c701188c801e857fa0001e5781cc003608002f572f798805024d41800c468d5d00002020b240060296854000c0bad9c001e0801ca3189ef88004080999500033080080801a7b003e60803408010870104b88024951e10002a0802e0d000a2c806e7fd9c000ca08579710002dc804406abd4006007b76c01601a28cc000808015670021f4808e083f3af0000788020080a553003308810c01ad6004da08235b100063c806ecb44d0010c08024af023e3880480802d3b0010c8804408013df16c7e0801e08000ef080014b064d5d00d0914fdc0006080011508001f702c8390032c45df4000a08003c708008dd003a8100142a58d8000408006d90084f08006050ae4001a08000a34e56b080d603927c000e0855b41000268806608008bf0675ac803008036310047ec8024,
  0x80206309d97c80e80ee8fc000208022e10081a080060802bf9015e3c803a01e8a000061f0d1c007401d3e400400800cb30f17f4800808001b11a464c804e08000290f8980804e036a6400160800c2512b358805008011c3007148805e080013901c6a480120800581005a4880268faa84003001a2e400c44832ac0086080e2cd001eb8817202f33400385fe64c01a8777e7c016e08016f903f858817c080195b1aaf80811e08036070070bc812e0b5a2b700000880ac0801073088dd08072bc4084000208000ef07956880a0057558005c08000b5267350800c080215b026ff8800408c010002c54047800a245b0540064080c3070040a480120809f4300cbb880420801faf000ccc800c51b2ec0098cdb314005a0b96c8001c8612d000085966c00078900ad00036027634001e09c2d8007e08018350012dc81560802d1f00410082ce,
  0x800e87011ad880380800f0700a2888004080327b0663308006080397d00480c807e0807bf10006d8802602f98c000608010250025f080100801ba702ddb0806ea375f400062e7368000a0800611042f54801e080241905b068802008002bd016018800a02d7140026244028001219fedc003c0456bc003c080492b009f14800608125ad000b08802e92ee24036008002e70d506c847a0800425019398808c10abd000180800125636ac08004183e28001e03da340024b3de64002c0800a7f0b7ff4806a0802507001a588068964b9800060800ffb01eb8480a80800d2d0dd4ec808a08025d9006838801601aab400320b1bb7500000880067c7ddc002a050618001208324c500028480040804325003ef4801a1a298800cc05f260006608035c300104c807c082112d000114841a08332330000d88362059b24004c08038a703a05c801808004190973d4801e0800287006ba08056,
  0x73d48000c0800be10268c080240ad1edf000008802a08012b9112cf480820801b83132720804a05742400ba7e71d8003a080013d08005bf01074d002c8f9c5400100807b5500603c80566f9f80003a019c5c00440801c55028b7c807623f8680162969da40048077eec02c6080642b000388825e080002f6aaaa481060805a4d000330805a08000e303f114804208006a100ee38806014734800780800883052098804408001a5080045d009c81002a0808ba30019ac801c08049e1023cf4805005f7dc006016d134003c320aa40072023db8003408071e10003f0803c0809e3b003348802c0840c1f00010080340801bc5000ac8804e080018d6a4e2c80200800977412db4800c08008f50f13cc802a1039f006fa1461e4000c080111502390480f80233d4002a0800d5538a10080060811aef0043dc8004080539500395480da08051250002f880ea3a98ac003a13941000600808617001b908054,
  0xcacc8002a05ac6c004a080be0700214080c608072e3004634805208200290003f0801208037030111cc808a0831a8002c0800cfb047f0080100801f7b0ccf6080a208000bf84963c8006026190000c08008e104c3388086080166f06ae4480c4080007f080022d145d3500440400dc00900274cc00820d1e3800600b39280054080acf7000570804408000a334af08838e080bc41000b7c80541a17a4003c24f8dc00aa054c98009a01b5dc007408bb4750000448010118f14002c096e99d00001c802e2699b800148e3820001e01a28400de0a4518002a12b9140144209da402e60f0f00001408020ef007e68803a06e1e400325800002dbd870c04c8ff988000e0800167026fa4802e8dc4b000120804d6b038214845e0804d950180b081660200f400060817317000be880600800151078d98800e8a8bfc003c3c949c0006,
  0xb24dc001e0a6560002a090fda50000248012081165f0000d88044080004708000df0c03a1003413f00800300207d8001e08079ab01a0f4801808001b702784c8026056320006c283ef8017e08014cb05aaec805a080044f0bd7c8806c080540d0003c08044080352d0014a8804808111d3000a2881185115a800c210c59401f002eeb4000e099ed80096090e8c00900e7b7400f608001eb56174080b8076f50001e08006fb003c0c801e08001b70316f880480253c8005c1693f00058080013704092080d40800443c9e90883ac04c7a000063e958c00d2080295d003c90800c08062a50002588002164a8c004c514efc00189bd5c4001a0801229021058802a09b52bb00001480161b79380062126934003444fed400f608000d31fcc8080320803229001b1480c002d5b400b408000e50ebeec81ce06dac8016e080e9a10004b4800a,
  0x8efb80004080240500594080f20805d3d000a1c801c0801da702ecec801a1df0500016080013704a40c800e081a4b30003c8807e0804a7d00355c805e085c155000210806c30ab4800b408002a10b53508198080011b39be808048080069d01401082b408004bd0061188064080246703edc0804408f44f300005880160806fd7004284800e08008330294d080540801645002ea880d821b8480174080f3050010908198035d8000160808f4b00c9cc8066059958000804bed8017ac5c174002a01a9f0005408052bb0006f8802e08000c70536c4800e2c1890001e08004a387cd1c800a08025e10024c08038080fa7b000230800408000a7431cb880f0065e08004e0804e3d001b3c80025c4bc80012352da4000a0805a95000b10800c0e6f5800541a5e3000f0afeed00048027ba00030080032b00cc008074080a5a7001d188540126b98002e0c81fc00180800dbd003d5c8018,
  0x80d94f00079c804208000e94edb80800c083898d00005880ca278dcc0042084877f0000f08032080017b080068500e115002a0804627002e88803c0812b7b00382080ac01e4f800b4087060100006082d81fa83002a6081ed4008a243e5002620814be700018c8002180bc8003a1afdfc010807ceb4008a080002f08001853a3591000e081be650005d4803c0321d400120a1378000a4137540002078ca0000a08009fd002304801208000bf030eb8803208005bf01abb4801204876000662c3edc0048610cb40088180000d5f4c54808601b5d8003c080059f005b70819608024fb00882c837e08005b32196a8803c0303f002d80802159025660806c0820cdb0000c880300801337007e28802a0808bd900b374801c08013450026c4800627bf7000260320cc0156358ee800580800c110096d88024085f19b000060802c0a814800060800fb300433c802404b2140036,
  0x31a38001608071ef01aeec80320833acf000428806408007cf00bdf0801e08193db000b4c8024683694000e080099b003ad0801002919000560800eef007f04803c080050b99fac480d60841e0002c1448d800d008016a9000ca8835001e6c800a614910c015e0800b99011cc0808a08033250205ac807008029bf01f3bc80ba082071d00016880da088d81d00005c8204051e240012080be8b0002d8802e08003a9004ddc801e737e2000200267a0001e08003b32b5b2480160800c83017cb8809608002ab0aa40c801e220b9000f0080006108000b308da51008c21d378004e1835bc00ee309d2001ee080582700038c81b4080130d001614802a08013f3083fb880500849af500039880cc080049300cdd0814adbc8fc009a08018370041888018088d5b70000a8809c080e951001e608090080004303d740804e08003fd00468c803e080e48002408005b3162c20810008052270328e0806c080008bca40288002,
  0x1c1ba800c0103148002e043404000c206b8c00420804801011cd081ce0834d650001a481a608183f5000878802e080021d011e44808c0885c4000a080006d08000bf4c8cc1002c34e328005215af140074257204001c081cab700152480060805e2100457880447446d00064080357702ef9880d8333a98007a11083c01ae080023304a44881387d00b800b40800ce5003270808408020b90014b8801a0802e6f000514803a08000653345c080140800a1303a388805a09cb24000a0800a99112530800e0bbed8d00000480160801091167e08806e03619c0042080045d33b5a880542ca700023a01bb24027c09b59dd000014801e776bb800a00800373025008801e080cbd10086c4808a080f87b0017b880aa08016bd0312c4813208009ef12f190825c0803fcd00c1f880540800463092490802002dbb00082080076144edc4800826bf1c00602dd5640028be3d640002,
  0x8210b50001e8802a08018a71f0a54805e0803a130483d88474080464500f7b08026080015b021e9c800a0808dd300033080240809103000fd880020984adb00001481fc0802d3b0149648072080e219000af88020a9cbb80060080024b06911880460800071080047f05c97d001e08004b1118c8080082ef250001834c64000120801f750a495c803a08067cd000a08800e081cf8500028c8024080085d332bcc805a0eca50003c08007bb05bad882c8252858019a08e0d010000148018837154001223f900003a08005cf62f28c801208005bf427578805a09a990900000c801a0801387060080823408172070005f88052080092b313b8480080800bb7043f7c806408051e3002ed480f603beb0003808008bf02e54080e4080076d0039b8801e0450f400ac080881900d5fc800813283c0064080189b006ffc801a0804d1b0018588058106368006c0800043080008b03bf11001208021a1099bf4807204ca2800a208035bf0014c480320dbfa0033c,
  0x8073df00028080280811c230000f0801208003a1062e8c80e6100e40009a094a8dd00002480da0808f450014c8820a082b03300012482a60fe2180004080c83f0003f0804208032590382d480840ad97c00784389540006080078d6868088018080118d000cd880200800925a519e8803c05d580004208006d301d09c801c08003c78c3604803808015bb0011a4809615639800f408205330000c081d6080040902b25cc04c1e147c009608001c9009450806eb40c6401320821c2b000eb0800a2ca114000e0800b15095660800416c8d800380816c670000e88010080263b0039a880de10716c018c08000ad805cbc803e01b78800de1c9ed4009462442c0072037890006e3d024c0022080139d09789080545a06a800c60802e93043ecc80960804897000ff0800208be52b00005c800aafce4800140378d0001c0677280050081babd0003988090172a480018,
  0x80004908000950dbf01002410474800c20f0214001c086950300003c803c0367a4002a02dab005a608002bd0140f480200800de5005e9c80360801df900140880829b748c002c0800d4f222b248018080d4950081d4800608007c90969e0803c080c27b00981880400801ebb02d648804e080396b00099c81d610d7e0012c0802fed04da088022327edc001e083c78b0000488006080006508000ef17271d004a0804eb500bd58801808011810073188084084503b0000508064080003b08001e709ee090018080108521181880127de49400080804b43000a64800c080249b06f01c806004933c0082080085f024378820c0803517001790823806d1a00180037ce0007e08a416b00003c801208000c708001a31ec901002c08004c70097d8800c081e39b0006b0804e0a93540060156884004003123c002a080510700462080180c2d90001a08011590063bc817208052a50006d880bc0800199047b6081e008027c50070a0801c080006d0cf9188014,
  0x80d783007eb4801a080425b001b68805a26dcc40024c2923c000a0800407007ff880ae0381fc00062c2a400002080033773e094805a08001750216c88058a29798000203f2ec0006080069d003358804c4afa90004e0a9884005608012af004778825205171c0102033040025229c92c009c2bc15400520248400020080018501d500802e2916fc00fe158e2801f20825ab300028480120f9920000a20b41c003008002ab00cd5c802a08031430171d8808a22a334001815cc6c0026080dd0f00066880e8087da53000048802a03fb3400302f136c004e0800115468e58806c080020900fab08002080025f00d96c8066135e80000a08391c30005f480d2080074f0277c8804e0801d87021da482ca0803f670006a881aa08005ab57f2c480268f7298000cb370e0003c0800061080017b19fd4900183ffa1800181a0e880004,
  0x8005fb1194e4805a01afe8015e024fc4006008016c300206c801e08005c900451080d61674e403120800821006cc083000b01c0007a31801c00280c0ef4000e156320004208001bb00ebb48012080ed550017f88036080ac4f000184802e0802cad000f9080060800f530057fc803208000e91d9b00805808003350058b0802408029230177d8803208018b90028fc802208003ada754a0808c081187f001aa8806a01be1c0038823384005808573a100009c80386e32f4005208000ad029040848626badc000e95573800482b5cb80240080029314dcc881a255b9e400660fe35800360801bd7022cd4800e081f93d000070801808095810002c08024081f97b00017880d23efe340036080bac1002438803c0800509002db0804c08012410160c8802a080144d0012fc80ae3d7088000608008c3026b7480261b5ff000be05e65c00e6197c98020e080955d0104348180,
  0x800745004398800c08137e70017108164080b2c7000488805e0d50e4000e041fb001d808002f500a32082520800617005bd482240802e5b00720480880800d2b00285c81f402591c000624f7d000285918a0001a105c5c004e0637d000160800125032f64803607bc18007eca4f04002c08006d90074ec800604a128004603429c000e1d2c300004080d0e70003a88020080041903ab888018777da8004c080da1d0001e08048438b70000c537be8009e08b4ebd0000ac80e482d534005408eab4039c205c54023473fa9c002a138b08000abf51c4001e080065b003e888032080976f00635c8024036ed4001c02133c0090093b65500000c8044168c1c00ac0800c910039848012080358d0021c080721676ac000607e9f0001e080215f10d22c800c08004a901f23c806c080025f080038b023fdd00301fbbf40024,
  0xdc62c006e080cb17001ea080ac20d8580024113880000e08003770244348012080040706784080fc1dc998002e04ac9401b008000ef08004250408e500680800047173b4c80f4939e3402ae08005ad016c28807e11c164002a08051e3009d18801c01b03000440800d3f002b18802e08008f902c6f480140b7c04005808045130017f480840801cf301a604807e08010a53daa90805068d350001e18f95c01f8080f49900076481a20801307276de08098080470f004130800a111ef400560813d0004608005d1a2fd8c80662bc63800081fcd680022077fac0074080df99001a2c83cc08004550a75c480240802543002014805e0cd200000204c2dc00100814e670017ac8084080024108006470075b500565747c8000c081ccc7000190810c08014d5029238800208005273034dc80040800b6f07c55481140801697001fa4804e081b4d3000f48805c0800a9900b77080220800071080015d0ceae50012,
  0x8001af00aca48042092a95b00003080563631ac023a08004b18c311082e201be74002ec6bc1000c6080caed00027c810e08034a503814880c0a6a0580024080008b08008cb01b6c10084045798001408000c7080059f0182f1011808485b1000360801ead247c000c081d17700008480061ba0800078081045d0000f08048956700005094a120004e08e8e9700001480400800bb7013794803008003b30653ac80142be1040024081059d0030ec8006038a08000408335e3000120800c037848000c0c3f3000b008085db0002b0809a0b71bc002057cf140090965fe4005208001df020f5880c0080821f001e48826a080062f00675c825a0806f83008650800a0efd3c003207e178002803c46800f63213fc024e073840013c080058104aa7880323119b4004217c6e0005e08001df022194807401eab40030034c540042080018508002f9011589002e,
  0x80d51300111c800801d0b400542cf62400101a16540048080044357a224806e0800329170638801c10e75000729d410c02120800b1146c0b8802e1aa5c4000c082a0950000b4804a0800a6705ab00801211d73c0034082bed30001448036069198001a086151100002c80d608285df0002e880360802e37016df4800c08001750a598480180802069000d8c802036d09400c6080e72f00351880400939c4f000018807408079690013c080a608006b9016c8c8524022d4400189c6efc001c12c714003e081c1ef0005d8800408004a902e8c0801a08008bd00ec7480361c1d20005e1c0a9401e808010f11c627c805a08009f70730a080288d6d50003002a0f00050068b7000b808bbb19000060807a380ec40012082dcf50002788030080095504bb18805e0825e9b00006c801808064f900bf94801a0804b2500042880ee080654b01f50c801a08023d500072880241e3550005e,
  0xb445400f0080f93b00061c821c595ab40022080041b035b988024050010003c08005150401b8806225706c00a608007cf17e0988032a9943c00a20802ce9001180800a0801ebb000bf4802a3eefc8001e5903040014080046901fc9c80160699a80062080064d00515c8076080187d011e6880260800b2d0146b4814e056f10010208005f37564bc83c0105324005c041fe400ee0800061059e9880f201ac24006c080571f00512c802a08185cb000248802e06456c00420800185119cb8805408016a9017940800c080016f08e00880a808071db0119588014100003d7b17f080961af8dc00060bf90800ba022844001e08017f5002008801e09d0b7b000014802208016f7002a7880ba884a3c00440800acf07bd1c800408005297b741c804ea111980068c44828003a0ddde4018208004fd00bde0808808006f704d79080e60801bef07dabc81320803a6d00cda083ca,
  0x15d434000208c6bcf00006880340800013377400801815633000203d2c5000460a73dc005a064f500170038c9001ba0800b15010fa4806c08000c189feec8072c71340015cbd39180002080bfe1001664803c043844006c0455ec001208ae9000ba186e8c0024024ff4002208003e5041790803224844c0040044bd400360819b2f0006c08050cd232001b608435110000dc820808032cf019d34801e0805ffb01d53880187c5108001801a2c80032081d27900139480880c441c00080211e40016080775f000318825857fc180168021d9800860800af1185a7c809c0855c730001fc803a03fba000323870bc001c080004308004090c4be500800817ce7000214804815ea140048083c3b90002d480e208007c3028560810e081a5a500009c80864ebc78008a080015d00e024801e08257a5000f288034197dc000b6,
  0x8001b1bb9d1c80069991c800120802543001b3c800608000a331ec488068080183b006a7880460801d950c1134816a080049d00fe48800608015f700da5c8496080071f05fa60801e204a140042cca9200078d188f0000c01c00800140803e2f000590802e080063d018f5480682307dc0102080061f04b140831e3571fc003c0800713227854800a148968005c080089f3337408030830960001e52015400a0467874002a029c70006655cf5c00141cb5fc003c3ddadc00340801591010e84805431ef9c014c08016d92c617c8046790b3002b4227b880016080136900f15c80121f87f8000c10b42000140800d870333c88018142018002e080024b3d20e4804e3794d0002a224a5400301a9f3400f8166afc03100803833002c7c8032080247f0855688094935880001408047b10008a8803ca758e0003a,
  0x833c400026154b94001808019790adadc80b2080d4dd001c20802008072f500022080a80804db100a7308022084a53100006c803cb0f5bc0036080a4ad00103880b6082fdc003002cddc00ae080061145440080be0801a69001c2c80c837a5c4010208000f1014ff08096080202907f2c484ea082b1210003f0807208033b90018b48150a5c83400180592bc002a0725b800560800fd101999c80300862e40006a53a90002e02da8c00200800751022d8480960329f800460800f17002934801a080043f0045c8807e0800d8d00691c8010081429f00182480da080215900897880160800df3006234816a03c098002a08a2457000034830a08000a7080016708b71101dc0a5aefd0000088276acb58c00420826d25000068802e0866bc90000b4800e4bec300010080a7b90004b0801ea3bc5400c874f6e4011a019b50002a080164517c95c802e08000e984d32080301080c0001e,
  0x80040f04e7a0801e03037c006c029e04001e0803d0d002a70803c080063d127b8880542b4c3000c6d93bf400360383f800100801b7f00bdd88030080475d01fe1880e6080147102384c801e5049b00054025078010608000c123654482d815289c02bc0800f7f0b9ebc81141d855400e60800a851d8820801008005d50027c08104080110b009878804c0800335005820800e080ba65000d2480065af3e8001656e074001a081c0c300069880400801afb003c188002af7efc00104c746c00980802ba9003c7c80420a72c0000403214800480ec8c800ea0607a400fe08037a3000428806c8cb40001ea04095c0350501fec004c316e3c001804a3dc004a0800097043ff080707a5a70002639e4d40046080d29d005838805c60f440000a08001510cb48480420802881019fc880180800223029a488086a430740016,
  0x80314300332480cc080521f01367480480800d2d0039e4804a01b7c000300870b55000020801c0800061085548806e11060c001e036bf00052032d6c002a0366d800068194bc002a0801c4f0011e880bc61904000b808000a301fbf08132cbe31404bc08023f90009e480660ca8d800147a5780006c0ca6880064043c20009808019b10f317080060800ceb01348480300ba0c400487d367400820800905004290800e1e0d4c007212ad5000840807057004c1880540800751027e00803a2739b4000c1f770c00680801369018d64800c0f2c7400460800fa101a400804a04bcec0010080055701abbc8008037804001e8ef900007e16d67400240d9814001232ff380004087b3dd000090801408002dd0104d880107a88a8003c2731b0005c108b780018745dc8000617dbe4001e,
  0x2d22b00014085d9e3000028807008325df0008b880aa08007eb06922c800c58864c0094080049d8f439c80320a3cfdd000010823808001e70468c08020b796800102a5ad5c01c0087212500008480483637ec004ed1b6b002121cf3e4002208002f5285b88803e1120340040270d140138085c9150001a4806e01a4a0008e4dd36c000208381bb00020080100807dbd0001e0800e0808b91000d4c803a08026350c1b908044080a0010001b8802a3b7974005234f41001041c4228001e05cffc003a01d3e801e20818ba100068c80f4118d64022ad64e180222441e8c003608003372bb0b88010080071f0040688050381d58000c08006f189c0b080040800fe90f5a18801e080006108000c7879bad033803c47c005a08175e5001f288010085e78003602adbc002a08004a911389880320802bfd000514801e401ca80070080d4a50010f88066,
  0xbaaacc002204ccb0001e080115f01044c804208021dd01d1f0839808015bb01a72080180388f0003c29ac28001c0800a1f0e70c080320fd29400a0080177b00a29c80da26022801bc0807e35000850816c083e3d10000a8808c0800115010300803c083d6930005d8806a09c698100000c801a08010fd001b80801208472db0000c4802e0800043043b008006080415901cb248012080013905955080180803dc90043e0807a0800883062ce480120832a8900012880120b575c003c080007103820c801c0800fa304134c80420800dc730d2f08036200dcc0048081012f00120c80200805bd5001ad480420801795000a1080902219300016082124d0005ac80240b618402d80a314401ba09a038006220bfb402680802a1d0008dc801a08000df08001372127d10052080037302418c80d406af1c01d2445200000e12562c004e980168004c08002c50150f080180801ec1001c80809c0800281019788800c,
  0x2d4ec00020801e4902cd50804c0800907142368803808077350001e88012080abc500016c807008047cb043f1480c80802ce303ea04805a05c5c0002e08003f1254acc80500800301017a348252080045d009ee0823e0800acf22961480182b9a640006402a08002a7919f4006208157670020f0801008139f10030f08032080580f005dbc80ee03b4f0000c174108001e0605dc00d208002cfd48278801e0e0244022e080db230002a0805603e6540036080037308005a70040190012611c8c005a032f50000a0804549001194803608015d71608308092080451303451c803c08070cf0006048012124b5000063fddd400d6abf5e8011c62b640020e1fb924022a080064da488b0808a080051b016184803a080486b004c98818c535b3000b008014e70046f0800a0803d6f0111fc802c0455bc001c08008dd64cd348062128d880054a916c000ea08071c3000e6c800c,
  0x711640034083364300012c80181e878400185075ac00420802c1700094880240aee70005c0803bcb0003b8800608182e10004ac80060e0ea0007c08000b540fd28801e0828bb900042c801408018d10009648246020af8030008218ab0000988010081692d0006a880da0263d4006a0800b930294308002b9f564008a08029a1007f188126080063d03699480d84b775c00fc09bc6c004e0803daf0003b8808e489504002a0da4d8004202ac3c002c03dbc4001c06ea3c003608001d301a4d8803008c5b15000018801e28acdc0024034d9400145d5d34002e082865700027081ac08001c108002bd015239053a0800eb91c555c80160809a9d009e58803e0828cf7000d94802e0802b4b00e100807204947c005a1112880018080a6e70002b88006080229f01a7248030080121d0026c4806e204170000a08000650800107067915007809e79c0006043e600066,
  0x34cae4006a0800a670238988014080023b11f9e0801601dcdc01460804b43000e4881680d66480340080098f42100881ee08152e1003014801e080033b0cac4080d01a12a0001e080d2f100066c807e04c308003e08005290086ec803008016db003a94800c08c15a100008c80d61af5f800300db2e8003208009c700d27c801c08004c7003ad4803e080146f1826b0801608000970a56b4805a0801931051870803030627000800801a6b004ab080185193a000a00696600024136b1800d2080174105c2ec84280817edb000d3c80760800185a920a8800c0223e00080110aa0004c08000171281488014061ea00006081232300037480102fbb24002c32a64c0072080260502d3288282080041b00e86c8022080009d04851080509be85000780801a0500092080761d9ba400960c3108009e0dcc1c008e07ae5000600800c9d0014d083a80801223028da0800e,
  0x462d8011408002330065d08080080763300751080ba03c8e4005e33cf0000560802f6f012cac80540198bc004208000c501d6d885d416e180002a07e06c0048080019908002ab04494d0032a24778001c0808d37005400809eab32540052174a20000209052c005e803ee00056082114900064c810c08148990007d4804405530c003a08009f70047a08060023ca000320801e010ce6fc801c08054a9001bcc807e08043c7005e98805c083f75d00005080780ae56000e40806f9b00087883b80890c010000788044048920004c02b1280194080431f002de081ae070674003e080293f00089880660800c957f3c9c8034080008901ddfc805451522c002452cf2c005401aed4002c0800cf70389cc801008000a308001fd10374d0042136680001a08072a3001234803a3f7038007a03be0c001208036af008a40802808001cd087bd080d40800773012ef88036,
  0x11f3640036080095900a338808c0800b938d6100801c08713890000488002080046950f63c8054080044f006e5c80e208000a3cbf1a8807e08179ed000dd4800c080118d007efc8210085686100003c83428f86e000380eb190002a03766400060800acf00743080061251d400f0080134300c07c800a49e270012208000e308411c80060800f5b03098080340800d1f0012d8802a08002f505a0e48258236904004a0800035c4dc80802877e050002403184800060801aa700803480840834eb900009c8002080091d01fb708054082f07d00012881262f7b840262080042d013a5881c220f034011a0800397035e2080b4080319101af5880803821c8001c08008f9003840801408038d502e298801808010af003d2880be6dcecc001a08030e5000de88066080066501de6c806c86cf2c0036067be8002e3f357c00500614a400902560e400420d6f88003a080e81b001d64801e,
  0xcd2d4005a0a53880354080f35f000110834e039224001c392a6c00aa0805e2b000958801e7fdc8400344f36d4000808011810017e4800a080582b00036080245d95b8001208021c700a0bc806208095e9003890800a0735b4002a080017f02d138804808188b9000108801208039ef041e2c806608000650800445026329014a379f5c000608190f300061880f0060c48005a0800f4731ac0480260800dd3330088806603a304002a08019a30531f880ee084a83900003c803008018430158f48126081b1c90004e080ba080166f085dac80f00805c7700053480fc08081af010d4c806e05ca08001208017e90025fc80960ddcc800d2081123900040c81560801693057b98805a6e9d440052080244d006480804208020fb0a865480380801f1b001c6480400a51140020080a52b006cac80a208001d305096880840800bcb0b9f8082440806fb5000a38800608001c108002650122dd0044080abaf0001dc800c504ac40064,
  0x8023a700dd4c80660800c890c8da880180800a99002388804818eb3802f60a6cdc0084ca510c0028038c3400020c9910002e0801169004674802a038b80006608003fd00599480924b00b0000cd4b2c801a408070c700e83080a0080003d0c99f080a408010c10caa3880580808c1d0024488002080069d0c269c800405a114001808005177a589c807859808c00080800dfd000fdc807c0829a370003e4800608008210099488036080275f048ec48104135f1c011208008e117a06081b808fd6c300001080e2071a54008c14d27400b4028fc4010c4def8c00740803feb014144829e080355104a91080186de3000012080048b01a5a4802a080041908004e100d159003065830801e0063948003012430800027383a4000c431f3c00120808509004178800a38000036acb74c00c080628d0015fc80aa0f49180010582198003e3db4f400c0,
  0x5b18bc0024083ee5b000054804a6b8af800ea081bfd30000c4807e08000c1080015b42165904c803a628043002158800140800355046de080280791700018080015d00bfa0805415f768005603806c001008637c10001d480060801fff05f820802a10da0c003218d11800101045f8001a7524940010080010d08002cf078ec50102060ed0000e0806b9f00557c802e6a00c800020809a4b000a3c80220801e950a173080e019aa700010080267b002af0805669e2f4003a0a0650006e02d2a400840f27c40120226ea4002216dad8003008014bd0315d881940800dd5076d00848c08007cd00771880100807a59005748801e4f17b40036055ce0000208003b3005bf480160807525001ad0800808005cb2e342080fc080014b0be408804c07aeb0000201e67c005a085f699000028800c080023b007e80801c080008b0b73188066b7f66c003c,
  0x8023c9004638803c50b8c0003e019834000404a18400300826d05000264802608055e7000730803408189a1000288802a06330c0086030ab800a608001390133d4808611e4b00028087a2610000608096082cecd0005c4805c0eaa4c000a080026b12c9d880549e0d0000380800ffb2442d080660800745002a8c80dc1d01e400f0045edc053a080004f0506b8814a0802b6f00d6ec81f4081c9d3000104800402dcb4004208041e7009ab0802610ac3c000c06f28400360800a9700422080360801a21001e4c805408001eb4a79ec802a761008001227104c0016d2d03800065f7b34000ed49800001e0800f5b07193c800a022770000e080050301a23c8082318a5000740a6f17700000880420804d8d00134c80820230a000026f124400104e930c0042020ce8000e08d567700004c806a085c98005606d63c001c,
  0x95983500003080685ba30000360800565058e5c83b8080690d00c32484aa080001d08002cf1de531000608026b30cd56c804e08013930445f8803cb9ae7000080822b130000a080120856543000044800c08007b511167480300251a4001808000e5080035b01946d001c1816a40020472b04002e081538b000300805c6bdf28008e080049d3ea1bc80320800b7b1aa628808a995764001603c64800080800d0f29c138803a0801357002cdc803c0800ce50228b4801a0803707004e688060020d28000408000d3b3325080a80801d7b05a0c08024088a50b0000a880500803d85055328801e86f32c0004082ad5d000d1480120197d000b40836d69000168805a073884000e080010f0800223013a49018c080043f0064a081d42b5d28018c26c4a0058208072b3000f4c805408000c701f79c8016056bf8000e08008275104e48004080132d011ebc80066b692800060805777014d848054080a9c1001524801814e0a4001e,
  0x800a9706838c8016080217d0245b8800e088f9c500002c802e0804c0d002670805008065f3012a708066080100f303f1480e408009ad0029a48078080535d001324802a061318001208010c118cc5c801625f75800060bca3c002c0817e250000f4805808056ff02888480320aae10000a083a9af0001a4800c080371b004fa4801e03b2f8006e91a39c003045211c016037254c0096080947b009a80819a01baf40096080694f002720815a080d8cd004284803e0802185012110802808008bf074220800c01dd1800c802723800a60803dab01313482ca08005290575b8814c08013df00e08080280803bd7044cd08042080074b034bfc803e0801c3301b8b080a201c7cc005a0800b15033ea8802408319c70000508034148338000c08000970625b080420800e6b18d314800808022f70007ac801e1728a0000c0801b3b04e77880644cfa400020082253100008080ee02f01c00301a8eb400ba,
  0x8023bf00e340801e0800bc318411c80b608085f900264880302e2bf8003408002ab060f90808a0800aab0c0234804a06f4b8000a0802ea5002afc80024b149000420f238c002808000c719583480720808e150005588104bea99000d20800da30024ec806a080352d057fa882de029c8c0018083256f0000ec80160800029233ac0801e1ccdac008408007db3cf84c828a0805e1300266881c801b4a8000c75a1c0001e08037df0750948046438708005c0923395000040800c7212b80004032b20000608003df08cff480380800b990035848012050680002a080040f004ccc8096883100000a08005ad008994801e08000c512fcf0806c08040b700a8a882220cc9b403080804c210003ac8036082a52d0004588022081a94d0000e4802489ef740030066e1c0008080143300a8d4805e0806ffd0007e080c8080215900d370824a080016101a16c814008064c900724c80700801c8110b3cc8074,
  0x800925b8969880269ece0401d4080388f0005b4801e080260f016af88142080002b08001391a5585010a1efbb000100887ec5000090800601ec6c003608a0e19000018801e087f6970000248108c387fc00e008001a30a13548006abfca000280800745044010806654f4d400840804789002ebc82be08016cf000c008182080a26b00026c804008865a5000054803008079ff00204c803814e49c010605d2a00026ad5e2c004002e05c0038dbb2c400ca7390b00014077218000a08008ef094c8c80c0080396b05394c80740d382c004201bea8001208222250004b4801224572000dc082066300034880f81e7ad800a208015d72d6b6c83f608034190009b8815008005d500381880220a49c2900000c800e29f198000408052ab006a80806c608bc8004e08092bf00020480149352f40004080003d0f2c34810e080028da9e240803008000bf08000e99425a100fc1186080114,
  0x805c0f00f57c801a080d7fb00316080580471f00066080050b07dc1c805a0b2890001801974000ae191d54002a03f750003c05e5d800ea1c7694025e0821505001248819e2ee114046a14514800302521a800300f9628004e06e4bc0016b15850000c03b5f80056082659900005c80540803437006454800c114ae4004c0f6a2c0032080253d01c610804808001fd080025102d9a10024137de8004c080132d012300803608021e911de7c8024d91904001a0ad548001e08519670001cc80540e50cc01785bffa401a402a42c00cc0800a490c4f8c80300a7491f00000c82780244fc001e180001727347880a811f57800420809e6f0020fc805aa3c630012408000c5080011b02adc90048080358d00ad5880a20ef334000816b4fc001e09ec38003c0820900010080035b005f108060090703f000030803c,
  0x825d390009148018020cd4002a0800593050270804008001e70143d0802a0803605001b6c80181884b4006009719400200cd5f7300000480344fef3c003208077b9000d408030037a600048084b30004203848c006c08029870005ec8028dad74400240803bf500426c803c03aaf4009e0dfbf80030080089f0376188040081cbc5001638801808016af002658805408000970817b0803208002ab082754801c080b4c1006234813e0804b25000e58800631ddfc004a080023b056398825010042800a40353f0031e0800685d5e32c80e40805e850009c48034080012508003f5019b6d0024080058f00de84801e1a00a0001408004d5128218800605c74400a869911c001005bbcc002a0802773004218803241567c0018c3b614003c047b7c00220801c55057e2881260742bc0008020d140036080082901ba90806a0662c4000208d4580052,
  0x73def80030081458d002628800208048ef00080c801c18d584003e08003d700f3708028180000b9135c0804408002a5040ca8800408006fb014df080c008009a37f833080360804f3f00240c801a080402b003490802e02466c000c080111504fc7480622a258800c608024790162448042081627d0000f8804265bf6c005223f520000c3a8708000e43a77c01a8360b4c006008159070002dc86bc082a20900007c80ac08227c9000a448072182178001a080a1e300babc800a0226e0001a08028ed002bac806c0800d69001b74802808009f70169d4803e053408001e03346400180802b6f002474800458ad24000c0801db3000b0480ae2027a00090199800006e0819a3f00113c800402bfa40032222a88001208001af06232c800c4b581c00242b47a40034566814006c0802975003d8c8174085d51500012c83061bcc0000080801ec700d1f0852e,
  0x8071330036888018081cf4b0002d880584f7d480048080154101387880541e1440002a0801fe100524480321fa108000410668000682462300016408d8c00da080042d05b430802201dc4c01a008118a900197c8004094491f00000c800808177950001f48012080207d0086f0801002703000180800b5d343bc0800e212dbc000c586f5400e408040bd02026c84bc080110b343dec80b80803d3700c56481be0bb460005808011fb0192f080a84ecd200012028c8c00ae0989a0000203547c0006083cd270000508034080a32b005b3880c804aca8001c080e02d0001e080441778a80010080538100d578801a08013af0cb7dc802828000072d6dec8002080060700407080100801f0f026e50808408003a1aedd28805c08003710e4a3080169951e4020c5f2a2c05d60801693000ee081140ef158006a080052fb917ec80060800b99013f388066083666700039c8012,
  0x8091bb008340803e0a990400a60800b29498df8828a5c0d7c005e0800a9fa90a5880da09649c00ae0804e670304b880960199540094080224f00c4ec8084080121d00b6ac81fa08000ef120ea8800cdc15d00028080041b2a1ce0803002c880005a082bef50002948036065820001e0814d370001bc801a08066f50055f080940847f2f0000488092080089b01259c804c08000b3013c2c80a4080655301396c83ac0b1894008a08002571464a880241848f0005c080c8d50039f8808a0801505000e5c805a07f3700016080016f01de5c80e60803ae1001c488052a61acc0048104934006e08015d707cbe8802e0800161268a7c805c0800d2b00dc9c815603779802ac0800cb3008e708034080006b02a0a8801828d71800183c487800c20800161052244833a2e1d90001409c9f800100800de50147488078028b780024174030001e080195100594c80320883ab9000050821c,
  0x8005d106933c802008000b508000c1017f25009641e540003a0854ba1000264800c26b5e40026292d3800a62969dc060e080064782408080660844405000064801802b90c003c7df81c0042080017f33605880340a1ca0006208001912abe9480cc71c4dc01800800af1001ab480340800d4f16254c80120bcd7800020824f89000d0c8028087ef3500012c801e02f8c8003e0814fef002dc480c60857e330000a0800408000a79b4f488018a69638001802f988004e01a874014c0800eed01b2b48154080085f077bbc81520ac6e8008225ec0c0086080548f008e788004080006db1b0a080ec0b32a8016c087090015675b5d4012e03b578002415cee0002a0dcce4003408016152ae7cc807801c2e40012080d1d5002df080260802359000f048024080bde300023c807e08003b9396d4081de2439540038080074b013ab4804c0800611d6fca4801e,
  0x2b1e180324080444b00319081542f68f800240817311001800808c067b5800047b096000307ea680000e5c2b1c0018a1b9ac001e09380800180b47480006080494500e5e48028033e4c002a03a9f8005a08033b900756c805c75d2ec0258086407b00005c82e208001f792c45880465a6c84008c144a9c0030080b6870001e4807091044c00180589d4001205ee000006ac5834002a019aa000300800ac103e340807809a350003e3ba39400b21df550002408098b9004a58803c50b530002c093988002e080386f00060c80240800137080014b0131dd0012160a700042080064900345c80c6031f800008080dfb50063b0813008001cf0d743080360806da50014ac8036080060d003a38803c08065a50087c0802008020ed06b180808831e1b0006c0807e35009bb8801a1ac81c0006080142f0915288016,
  0x80049d0917f88180770b88004e01bbe4001c08008bf00297c80489ffa5c0008082b5190002bc80220800823066d80804e0801381007c5c800208008db0294e0806c28a288004c0d03b0001e0801a69077ea480180804453016434802a0800c730bb4d0802412c348001e0dfd04005412db240072080033505c0a0803c6cf3a8000c382c50003c080c01900052880120800a57004dac809c0813f19001584801e08000df0800623011101001a08029030029a4807808012b904b8848148b416a4004808005f313bec4818e109160004208000830c211c8018aadb14002208000f108001c10a4689001e0800779b53b54804e2724f0000cb930b8003801fc180022080529d0023ac800808003d701192c812408ac969000084818c02451c001e0803275001c68819e1fed8c00020816d33001ac88012483734000c08635c001c0805d79000f6c808c2ac17c0088029e740122,
  0x8029f30025a4800208002ef06a730803a984c6c000c3c234c0026080103d00446880249ec75000361c7114000c09c11fb00001c80420800833aa74188166862e0c038a080541900088880ae3ff294003212fe9800340800c07134e80803c0800ddb0131288014220a60004601aacc00140e7694001eaed67000180598400018045d100052081474100210c8008080634100db7c80049e892c000c08004ff0898bc8006080024100af5080180800b47008280800e1cf7ec000c08940ab00008c80120f413800c012ea08000c080a3fd00781080a808000ad0286408066cf4dfc001c084578700003c8044080fcfb000fa480061ce0980046083816b0000cc800e080002b0559008066080acf9008d048046086cb800200d91f8002a13acd400120806d7f005fb0806c081eb23000c088288082332d0012c880f6c426ac04380fa1ec00ba,
  0x801079007f38809e08021b300071c81540800a93064adc816a0801499000d0080ac855fa8000e08000bf08001190d32dd0060091ff4002408051f500cb848004083066b000144802408001a51b0bac80c6080399b00109880540354000008058d90005209905400b0061eec001078bfac00741782ac0340d4ccdc00200804ea101ea1c816c080826100969c800608001fd0075c0800e37101400040801877002b8c802408001f715f684807202c4f0017408000f1080023901e3a9002608046790006c4809c08174eb001e1c800c124814009008095810002148178b921ac01e20800823c5f9a8801603882c001a0803d1b000d4880160a4cac003e080560f0004308058775860005608301ed000254806609500cd0000288154d7fdc002a0080963d00018081140609d8010863ddb800305e9638003001ec18007408170150003a08030080048b003dc0802a08027b900059c801c,
  0xf33ac0072082c20d000298800c52d990001008052a5022fb0807807aee00008407dd000ca08185b100012c80320824bf50000c880180e408801b40800815a51e00803232c38c0048080160f00455c80f6040220067206091c00220c3a38002a08038050005348014797d3400b2083eaf5000048801e0800e8f4ff0d480060800d1f002010807458fb9800220a9e3c002a0803afd000ff08050269710004008007cd00e13080124fce9c005a080747b004d28800c080017b205740804208011c338e26c805050871400220f99a8007208002a501004480360800be1001b18800c085d34100021080320be96400540801885000afc801608000f10ed0a8802c0800c110077e08126080f4ed00052480d8080087100fa0c80040800617658af4802a020508002a0800c25001e0c808408630c5000024801a080020b01407881980804f8102d5a882f20800c410086dc803045feac0066,
  0xd62ecc009a08104bd001f08803c11e80000321000043398b6480420800e090018f8805a080150b30c6d4802808006f108715c805009bcec00b21135b0000808002a5008c00849c08001f3021e588002083f53300031c804208018a7000ac0801e0800bb91dc5fc801e0800a810047a8800a337fec003262bf7000060802ce903148c809608005d10b414880400850080078080366d0005e880c2030f7c007e6baec800cc7f34f0003008c4100016087f63d000144803008005cf0170ac80140f260c00a00a7f94010408009a316be4480700b0424002401d37c001ebdd0b0008408517c900007880261d5f1c000a0800883014f88801e08091f300ab9c806808060ad00029c839a08060d90007c882221eb2d4015c028d040036083d78d00054080060803b890187d4803c08000fb430b2480140ed23c00520803a1f01f9508014572948000c022a300042,
  0x80f38f00039c802001fa8c006409c44400600800209038d248008080018d024794808491c27400180800b4700982480820b5848020609d58c01ba080008b080048102be79010a0800cb9003034812c3ebad4031052e5c400181f06ec002c0804c7900214c803408172e7000d2c802c088b48300001c802808002810322d4807205b380007a081c46f000b9c8144348f7c0016115968003e0802e7f0007f480600804879003f4480184c5b5c0016080010f080061f00e1c100300801b91064860811410da480032080014b080016f00d1450168080283f06cf94800403084c00260800bcf0607708028062ca0002c0815dd90011788046081e00b0000848054084a16d0002ac8042047b5000e40a5798010e01d0ac01aa0a780802040802983004050828e08027a701056c8020080003b044aac8004087670300006c80627223a800600a97ab5000008800c080170f02e9f0805a02d3340018,
  0x156774002c0a453c0400080167502a2f4829008003df0148f48024084f33300026c803c081b34f000dfc801c08565c01dc08024a1000854802428fd8401180800bf51a1954807a9517f0004c0eb27800360803dcf0071948026080044f027a6080182204b0008808000e30104a0803c084908b00016880020802e390076b4803a08000df12bd30802a0800133019b24804408b5f5b0000148022080b993000390801e0838809000144800808001af017824800a08c432d0000908074022f5800700800397113d4880260b98b40040088506d000114810a02daa8023e08010f3001df480bc154c1c03f4072c8400980445e4002e080026b1a5c2080180800a31014d90801a04bd0c005e095700003c0800e75005d188038cbf6d800045267d0000e08012730046c4801e0808d3700029880040409500098089d44d000080801c080d5230007988026083e63f00008c805425e6c4001c,
  0x24704c00224ae0e0002c08071db00102883c00801de101241883364f07ec006a08000c508001cd0d7d49007a080671300059c812078e77c003a026fa000b608004cf64d8f48096199498002808000170800167121129002c08013eb0250a0801e0823a8f000efc804c61d7e40032544a98001c16d9d0002a24c78c0020080892700fb148064022554000c08003353dcb54804e3442e0000c0832621000288830c0806700006246c9c055a08001a55854d08018155840006a0adcdc0012080480b002f88801a080399b01418c801c08113bd0002ac801208001cf00acf8803c3ec4c0004e0399e400420918600038080033d6653508046239cf4011a28b8d0002a08027d10098c4800e0a9a80003c032c4800063dc57c00360800427080092f0040910196093c60100000c80540800955005e5c801e0801ea103ca808002069c94008e0800e0900d320804e,
  0xb6bec005621eda00012080345501a1dc803406372c001e029b08008608001cf00b70480ba02a9b800e40800be90022308046023ebc002a080616f004290805408070f90008288006080601100f5dc800c08015832975f48084056b1400cc080016108001bb0700a5000eb9b71801e60278240028080023300df8c82b80d78ec0038080066503175480b80803e05008cf4804e0831aa5000360802a08003d70454ec805a02ee48001e080037311640c801e080040905e8608018080011901bbd08054080f0c5003cd8808008001910524688076233454004208014d50027188036080411100045c800e0800239013730800a1500fc000c03f774004e08001b7111a08809e0801e1700c314810e18353000700828157000150801e08021b303873c806e247258001e057ca400124ae2c80030080f2930027f880280f3f1800320ef564007c028bb4004e4ac1300086,
  0x8088a500ca208002770ffc0046c25a70000808006bb064d008012080002f1126dc803408005cf3723848006d4b33800a20801ca50214bc80e4080013900c1ec800e0800dc7021940829e14199c01e8080298f0aa104806c0806a6900443c804c080a88f00282c803808017f301250c80ae048838023e0800b4700d7048018080019908001bb01062d000c08008efb3331c81080606fc007a0821de700019080300280300010081c8530003f08090485f10000c080160902fd788002090b2c00b2080003b0800503047c710044080743f01cad880400841f330000d88074080477102e060813c5cd948006e6ec7340240878d2c025846418c007208000670c3bf8c01002bf98000c1ba98000601212c000a203519c00806f75ec001608001612a5a3080260cdf6c004608133bd0000d88024080058100441080e001b650010e04a504005e08001c10237188006080113900141c8060,
  0xcd16c003c08002390800277020e350010080b9ef00048c801e08017cb0a305080fe024ba401320804e1700ca70808e0802e03000bf480180800a1f001e9c802c032eac008808001f7023e8c80540a377c006008003c700ac748152080018d012d70807e044614002a034c600012216134029e082471500018080860c7031d00000482500a9fd400067dc23800547540200062080346d00373480345db88c002c083704500065c800608000d309f6708024080b8b7000848801c39cb1000e611ab8c000409830400120808ecf004128827617a8f401b20805dd700380880540801e070022a0800c0804ee90003e8800a08001a30251ac80360a5dc800aa05e90400240808cf3000e2480760fba0000725dc00c00de14e4a0036c7d3778001408001b1a083e0803607bac40006080be5b0022d8801619dab400260800a9f372fd0805414b0780094,
  0x44270400380ae9f4003c4e002c002408002393206ec804c0ed7ec003c08009fd0ded148018080d0a300107480fe0817d0d000218846202c8940070100001d6c932480bc57484c02460800a1f008260801c0803307015888803e08022ed08a5ec80a8081d159000f1480461a9af000187613a00012589164002a080417b00379880180801297002268803608002ab3682d4806c080597500111c80d4080010d099f4c802e0277b0000c02fc88002005beb800060b243c01360a03e000066dcf8c0050136b3400183f7454008e0800b650025f880f21f717c013c073eb400727fb58806c008052bb00133880680807a15003d48800474bc500002080135700251c800a0800ed5009948800e13eeec0004080d2790004a48002080035f02bed080181fcfa0001c100000d4ad1f88038053c48007e06565c00640569c40008,
  0x80150b04c440800e08019a9051794800c0803029004e5c800c04f1cc001208015250054b08046031c2c00c2080321d0022c0804e02d04c0142084759100006080fe0807721013a8c829a0800de7009cd08396080045d02dfc4801c08006ad14213480b4080010f080016703b1b5000c08001f71f167c80840295140042080003b06cc0080120805e390045b4801808006d91292f4806208006f7105dd8802a1c504c00a808fd2fd000014803a41c3700014046ad8005a0803d210029b48046179208006813d0d80006110cb4001e2ec210002424276800580800c9111ab58803c08067cd003c60844431519802ac0802605001b008186bf1d74005a10000470e54408002820ec4003008fc2c00961550b0003619cb6400340800d2b0037748050272b8400307797c4000a080005303aab8805a08000bf03bebc801a812d20002a082e1db000244801808061570011548094,
  0x51783c000c08085a9000564805007617400304d0944002e1add50001e08001df04c704801a247fc0003a0805aef000714805a08003733bc6b88024080179f0234f0853608021f103c7cc825e0800655002b58819e301bbc000a08013d501d058800208b32f1000064802808014e307ecfc8014080204d00e114809a41afa8003c0996f0002631cf24000a08055a900f390801e085f525000054800602b78800b608091bd00024480a232d1b800a60307ec000c0e3274000208002bd0400908078080650b021f808106080b2c3006ad481c808cb69300003c83ae080094d006468815008011e7063618800c08000c5013fb0803c196e7800260801e251a380c8004725b740032060ce0003c08000df15bd38801e089636500002c80de0802f4b00571080540800139012788800cc094f000360803be1004e0480222e764000cea6f9f400d810000436fe7bc803408000710204248066,
  0x8006b9002224802a7e0ed8001e290c44001208020c30eac68806c0805419000ad08004083228d00013880120804ac50014dc80080800577411ca4800c080d103001b44808e080146f00150080d436fed8001e08c3a330000448060d16e4c000a947898007808003470154c88008502d18004c84e370003209c2fc700001c8010080183500369c80120801381001de88014099d3fb000020803602624c00e40801db701070c800408017ff00681c80080834cfd00019c80460333480014a2f2e0004249871c007e01f1e00090068b40000c2a1ef8009a3d1cf402ea041320041808107990003308006cc3dec00060800233962c88801805b728006e7c3c54004201e208001809f3c3f000008804e08054eb01327480340803941013c8c80869582e8000a080008302b2e4800608e241500001880b44f728000180800e59380370801e06b0040078,
  0x800409320280800e6db89c00040802897006f3c800204fee8000c1513400030080232f08656080d60801bef00422480d80800b7b5580848012107ee0007e080043f26e32c80180507540342080462700bfd08026207664004e080034706f8c88060043d980072037b4c0042083a459000260802e0800b5d027e34801203d26000062635ec007808de3400807a180c01aa0431500268283b00019a45b6140100080569b0007448012080136907c638801e03981c002c49ffdc000c08dfee3000044803c0800ec30220e480a8080269b021974806c080038b041f1480040c98f4001a0808a49000460802a0800c8300182c8082080e575000af8805608032e902e864804008009ad00c09c80020803c4f0003c8800a0491dc0036b0773801920802f51005ba481bc08039bf00089480260802ce9005ad0806a01fd7c05ca081567f000ac880de04c0740008,
  0x7774ec0006080026908005a7009e41000608000490d749c80140801eef0097f48094143a6c0014085d72b000274805e080010d044400802a084b52f0002f4800608088eb001fe080440b552800ae08005292b15cc8010430e6c000c22509c001208060530002a08006080098556183481ac02a2840030080015b00d78c802a1a86b8067e2f44c401682a2f54001c0688d4001e08001330bd1f880205910b800407cfff8002408004811b0c0080545fbea800060453cc0072080026b12c318801e08001f700b40c803663cfc0006e08007612e0ab480ac73f41c001e01c470000608068bd00486c803e0800f670010e8800abb46dc0024083f9410002ac8020092a83d000014801c08003293eb4f48042080cdc1000630800e0800089080058f02ec1d005a08051a10008608070080091d0e31c0802a8dabcc001a08a75e100008880c40907f0900003082c07464d001c608005270e00ac8012,
  0x7293540012080f34100015080181a82c0003c0800ce3059b38803c33e8500056080010d0127f4804c46d07c001e080036d3f03f08050080d16b007250801c26ecf8005c080009d080037302dc41004c081a44f000bb8808c033590027a0800a4900ab9c8042080009508002a1035b39022a080018d1386a4801ea7bd7800760329dc00a80803c17000e4c82289ed03c0102d67748002a09fc89d00000c8026942758002a19bd54004259a980000a05376c00e60809247001a6080244545c80012106204003c0c1c0c00240801915001a5c80040806737000b94804808085630002dc803208164fb002098808a048bb4006a0d70d000140833c3d000308821c080071f15575082e008072cb016e308030080253d0051f0837a1db2c40082082883b000138800c039600004208030b901fcd4802c0827e950004b4803c2f5504005aaf652800900bcee80046,
  0x77d70006a0338c40048080065301032c806608005570082e0801a08002f501700c80041b3a4400260825e9b0001888066c926fc00224af058007808bcc8300001880ae080097107fe6c80323359480198080083f002468813801b9c800426efd64002e1dfb68000e114ba400463e4390003c08000b50b7a08800e1a56dc004c0802e0d00591c8006084cce700022880a8080033706bb3880020802b4b0076048022080a37b000a2080c08129a0000c0800d0f393048800627e514000e0973e6f00002080ca0800209080052701c015001403b654010808016551608f486f60801ab1062f98805a6e99d40028080060d06c3548012087300003808001fd06e8d08108080b8f700b3808066a420540004035c940060086c6b900003c80027accd800940800d8b1dd6c0800e03aeec003a08008a51daa50800c080010108002ef03dcf9003001b6a8000c08001c105eb608006,
  0x80247f012888801a082556b0004fc806a32bc20003211740c00540801ae30cc80c804eae1268004ca9d8200006080e9030020dc80500801a930050cc80c439ac74004e0801609007230803e08001c101f41480160ba408001a08008cb39baf4809a080047f00a5c0801a08002f910ddd480a00801a35028af480500800e71002c0c806403300c0048bd98040050080081501534c83001331a4057a0a80c0000ebf38b400724a5ac0000a862fd4007208018eb01a508801208002dd2d0ec4802003047c000a021870003c984be8003208093dd0005cc80303a747400de080151f0441f8800a08001c11bfd4480420861b950000c080180800251009cf0803c037a580006607e8400540a2b9e500000c80081541540066080008901a43880840560000102021b84011e697a400048080003508c730819a080101f0fba048388141a74006e,
  0xb9f6c025608000ad080010734fe0100380ea950033001cd50000603b9d4006404ed2c000803d714002a6a1eb80046c4a0f40036083ada5000300802608069a3000d0480c4080206301766481be48a7f000100800bf504b0f08080022a90002a08001f700733c8012080183b027de8805206da4c01560baa0800781a28a80048080cb3b000198807408003970a8f208058080004f080017f17cb51002a0800a7515a7ac819a0801ead00f20880f4080006d080033d03f9c10114080004308000c703eaa90134081aa530007f0800a17571c001a082d33d00026880ea061984001e0ab6c800160800c41001734812261cda800cc08137c30006b082980746a000b021acc000f6072ed4000a0800fa3001a4080360800c310336fc80303550a4006c080215907dd0c802a0804e37029e08807e08012b307ff2c8060230bd400e602a7c001140800647061af8802806c8b80030,
  0x162628001e08018a70019b4803a080e0f9000108800e0cf07400520800d1f068f5880060ab66c008c16bc8c000a0800aa900f6908036080098900fa5c8012082955b0000c080264c5d240054157ccc00d61241a003200800e8700c9a0800a0801d8714be848002654028001c20727000fc085db8006e277dec0046080023b14b590800c029cb8003c02412000023ac9f4001816557401ae0800b8d0083d0839c082eee5000a08803e047224002401ac84000c0801d950092b48024081144900392c802208020b10016b0802a0801cb507035c800804cd54006002db8400700800c7336d74c81980800ed1063f3c800290440800660802c23040034802a0801e8904460880100808461007e18826008008291deb08806a08042cb0061d4804e01b6d800440830037000140801c080925700031880c20800cbb38a1cc80a60800f670405a88090080030500c13880b6,
  0x827e410007c080e2081ebe700038480d2080411502cda880300800773004368808c0800511020020800c0802089009f388016080f0cb00026480060437d000020f86ec002aabdc280028080033b05596880060800455312ec4813808042730003fc800e0362f0008808117f7000b40801204d70c001a3c6e08000a080024b080028d007525001a0cb020016c07e198000e3f75740216031a80025e031cb4023a08000a308002c5068351012c4ee7b8005a0805ad301583c806a0804d2900b7f0804e08becc005a080370301e36080080800371071110801e095eac000a080118d01b6c08014269ff8001608008e1020a5480bac4d6e8002408018d9005e5080060800647061f4480660835d8f00010880240813913000930809c09e60a700001880080800dbd67b0c8853403e36001aa080004930418480ae0901023000010801c3af578002a081ca150001d48006080085d6a9cf8804818db180008,
  0x80023305271c804a08001d3010b50805801d10000de0c7224021c03bcac00140f7d5c002e0a774800202b7348000a08000df1d2eb48050086a91b0001cc801e15c09800a208002f9080031d009fa504c008125990001ec80325adb700040080028707cd70806008002090f75f08020026b1000ae08cd0f100004480d60213780086080728f008a4480b20309a8001e01db8c002003754c000608012cd1334b0804c080463d002ef8801a15d63c00282757cc00de08058c7004f9881ac0856339000280800c155308000a0818b3f0002f48020236d1400181960c4002208297df000120802a32df3c0014166c34007208091d90001c080040801a210ec328803003c708011c08027170c8360815038000021800005ca4117455c0812880080146e78002a19466c002a0800407026c20801003f480000c01e588004e08014d50047048086,
  0x4cfdf4003208007d3002390806a0800d1f3013bc8020401df4006c081702d0001f4804e6825e80070080033d015f1883c219883c00dc08001d32d07d4809208060f50010a8804609d890f00000c8038094a9c013c0288fc005a08006550e2c208008b5a0b0007e036334002e080673f000f78801208003a101d784800e08090730025d880120819331001b94802217fa3000780801387071be081760817fad0002148142080003b08ff708044081b8170014f880240801ce10b57e080040808dad003be880ae775134001a080038b234cc88004080084112960080240821b45001548805608f074060a0c9888011c2741c0000408004a306da2880060801fe70364bc803008382eb00006c800808045e300bf2c800455515c000e0b75180046d9f9140020080151f00143c8030337bdc0066055d2000580801c2b000930805009ffbc7000010802232f25c00020594b80022,
  0xe6820002a0480b400421c07580054d9fc2000300800b9b02f1c0818808017cb283030801e57949400c4c61404025a2b06d8000a08049e10250448002335a200016028a7c004ec48648004e080051100b43c82a003d92c00bc066db402524e45e0001808053ab032db08040313bf0003e3f364c00221854f0002c0332c8000a080283d01c16480a80801d3f1a430c80aad2d2a00030da2e8000340800dfd002aa8805a082fba900074480080800727004264800c322bd40004043ca400620807621000430801cdab03800120802dc5000fe4807a0e5e20001e081167700116c801c07131c000e08002e70e7110807e059314001e080a493001048820e27b3040038d585cc0004085b5400540800167054cb482281f037400720802069024d688008085828002a080fdf300031c8028,
  0x8007550040f08064080020bc3dd8880f8502148001c080006d080016702ba4100180807d090056d0827e56e7e40034ce83d400060287a0007e22587c003cabb1cc000e0820539000350802a95176c006608003a11383d082c2589fa4000608012470025208006086b8d900003c811a0800fd103a4a08014080a5e9000cb8801206744400465885b8003c08045f50022b0804e17649c001a08453d70001008040080074b22c38080185353b0000808009c70017c0804e08005ab025f04828e1ff118006c08001b7047f9081680800241008f2083a208072cb0007e4805a0dd1f8001660edb400a2080baa10013f88014082c7d90000b08144080018d03785880360df49c001008208c70000fc80d8080565f0025d48008080049d2a143c8010080f69b000174801e082dad30001208024080556f00cd0880060d3eb4000e0806c7d001c90803a9883bc001208c9880012080c0d7002eec802a,
  0x9fb1a300001480d0022a640042a864080012b419bc016e080594b0165188020080014bd3164880280599e8001e7be6ac001e1c8bd00062087e6c002402db24002409e3cc002a2e08c8002e0aa964003869a93c00049dfdac0048a12e6c0012080018559c7008042218bd4007808144c10002dc803801ebcc020a0264b801fc08009a901b99081c20802fc301d22c8026114c4000704603200032049fac00540c5144001e08059b1001aa8803a01f65c01ca01f31001800800fad009410801008019510011d08044081a9ed000e6880be02b2840014080015d0650448046050778000c0720600012080010d0447cc801a08224b90009c8801c080266907437080500801c8d010cf0800c08006a101919880220670a400660834411000438806c08006cd08eb30809808008bd05e9c08018cd8f500030,
  0x861add0000d880307a7fd800b608003131a939c800c080074f03251c800401f3d40054081ab8b000114808a02c79000080cef8000660801aad001e148144024214008808007c96e123482c00803a7900068c81660612900012080912700120c80d4080027700eb04805208034010007e08006080bde30003fc8030057564006e080f409001dc8802e080026b00ce6481bc080033b004a94807a0800653277f908046080060700864c80c808016d9084a1c804e080314303ed5880400c0ac80002101924003c089431f000074807c0801723002b44814c0800a67005104805493f48400060829b4b0001b8803408136f900015080425655fc00a20815fd9000618806808006cd0029d8801e83ddc4006408003f503e1e4806208007b5003bf0804c087315d0000488108145ff800bc0800377073190801808001330c0c4080123393140010080028700c21c80b060d7bc0046d6adf003d40359780006,
  0x91d7c00078084564d000150801a183394027c03948401c2080084100286080ba08839c02321fbe8802b408036cd0005e0806a088bf0d0000b4801e08001bb031a10803e080f175002a4c80120802ba3001090800a08006bb0853a480181fd70c00120807861007ed8804408000590800119a35341004008002830320408080080017b080023b00f341000a08000c50540cc8066080004708001f303cde1009c081510f000528824ed1428c005a2a645800040a1070001e0807e35000f0c8012080119b00bd90803e0801127000f2c802408005e7002a9480040801c8d0145bc8086350b28001808025b101f988800c0905a1b000010801e0800de7044a7480d6080113900238881a001b0e801544b5100033c098ef8002421dbc00002080b7050003ac80160800a630038d08074026b480090080a5c100017882a008017270037e880c64aafd400067f2f7000240801a7d0523d880060802c4101106c803a2174b80018,
  0x93ad000280800b1b0100e0804e086823900002480aa0542b000520777cc0102731bc804700800bfb0034d880dc228510003808001a502f0808018028790004008011fb001e9080724688ac00500ba01c001c080217d151a1c80086c8ffc00342377ec003208002e300f3e8803408032b7004f508012080026503f0fc801408027c50f48bc802a2e735000300805747023c30801c334d5800c82d734800d208026ad07dd2c82b80b73e5b000004800408019c70e162480360c43800002025b4c0042ba7c28014a0811a4d00283c835a0c6e5001ae08fde40018082cdf5000084803c616a6400240803a4b0066b480603eeddc003826c4740046080771d0036d8801e0356c4000c088ba930001148002080434f009d10802201e95400369bfa6000080800f6b016df0802a062dbc001e098b00000c08000fb2b23888094,
  0x8ddfe7000020807608004cf0a01dc81f4031d3c01e0040054017a4d406801200800c9d003338802e0a32b1700000c804e137fa000420807a0f003d8c8084080116f001cd4804abfee400046043ee400785d15cc004a168a300048080a1110019a0800c1f206800286b2398001e080009d0783cc804401a8c4003a0bda80004253a75c00720d039801a624af7c0228081d47100022c80120801bef0012e880ea26540c0252080b46500332081440809151002b8880600a98c80004192c90004224716400865a470000343281580024080089b23a690802a048aa4001e08f4c0000c0806929000468802408003050050a080b4080a6cf0043f88008080753b00a55880040801a2d11aae0808408021e5016f3880920800c6d29401480ca08001af0ce8208030203dc0000e080035b00433c80be0856c8700004881c808001eb0145c88014,
  0x1618f4023e08001a33fe4c0804a080549d00f724808824119400ce02e180005a0582dc01260802a2500f680822005d3c000ea6d650c001e0819945000150806e091cd550000448006090fb800520844dcb00003c809e0f58b80006080307100061480580c890400c008000fb0157ec803003da340006080010708001a50a8b4100f2083adb700008c80ee4d46000020080008908000df082dc101d849521000440805d6d0029188022094a4c000e0809f050044d8809a13e7d40014b6128400760212a002000801da5043a2083360366d4013c01a8ec0002080349d048088800c0800f0b0023e08010061bc000660ce634002a9a76a00030527dc000c60806283000834803006b8a40086080078b0163e880881acd48000e080c707002d7c80826ab708004426a070009413cdb8001a9d2f7c013c089ad6300003c800e,
  0x986138008a027b0c00040800d0f003fcc80780801367020574800672d0b000200d9d5000660839e0f000674810c76bf9c0116086cf130001c080704b01e000d47ba3d800662c9d740012112af8005a080357100575c80280807db700039c806c0805e7300666c800808059f50201ec8042080481302835880040857a5b0000308024080ecbf0001c880567dc9a4014201c038037802ccb802a60245dc0014080240b0021f4804c98fed4003808020ff0cb96c8072081e5570001488028d7ff580008162188004208001a501704480d647e008007a243064007e187a1800222f5fa4008a01df70001408000f10131088016bbd52c001a0800049b547f8803a59f514000208004d5a651d0800a0c5ae4007236bc88006226e85c002a0ef8a000060801a2d006d24800403d76400e608e35e70000408042,
  0x80010708f4d0802a1a828c00100800a7b05a504803e080038f004f608034c6fac800380859c3900018880828a2364000e08005f329b598801c08003c76d2810800e08006a10d97d480300800d87002914808209bc70000c14f8f8001a080fa2500058c8004080089fa78b8480740800b1502056c802a0802b55001a2080700808153007a4084040804d29000da884a8080335b00d998801e080610900b18480124a04d80026330dc40018064aa4003a08021a10164e8804e2e14cc000e08124cf000e2080040800d1f0c5ad8802c080002b18d60080a20567dc000a08001371e37f8801a05e5ec003cd8967c001c08001d3012fb4803e081dd130004d880341acd6000746f63b8002a31108c00ee042fd80086080952100038c811a2be53801180807bc70057188108658d28000c0800061080007f436c51008c044cc801120800313c882cc8288080015100c5dc801a7d41300084,
  0x80043f00a8b48018080178d058a7c804a0801b4f00be30801c0b5ba80026088a51700001c80284b978c002408c4c9100002480240800bb977388c800c022d6400441084840046080006b10572080300921c000f008449270000608038082e5b90000d080220800745369474802c0803a15003b84804c080041b67f44c863008007d3004f2c81a002464c002815db8400e01eee6c000c0bb2bc001008395110001a4802ab39100003e080036d05b6c4800401b6cc004a08003c70bcaf8800a087a4d900006c80380814899003344801e7ab468007e089e6b7000094802208016b5082008800208000c701912c801c075f240060b14ca4000608001f7096d2080121000047069a2c80b612917000b4049048005a68086c0078641c5c00840802225051c4c8124082ac400c60800a13090d68841c0721d0009a08006cd004134812e08004639aeb608130080cae50006c08038,
  0x8021a1000d3c8030080011b022c6c804203aeb8002e08000a30c78848014080033d5568a4800604e548001e0800a7500170c80280a896c000208061910003688070acbf7800320800aed0a561c816e08002c596bd8880482737e8024c2a107003b408003551d1058802e0894a4b00002480d859838c007a080899500b1388154080e893002340802408001af098bf8802aa4004c0008089620f00004c8006af18e8005e0802e070041f4803608a060002408001a50ef778805a0807d7500033c81500a638c000603a45800301cabf8000e2ba57c0006080042d2462f0802e08001bb02787c801a2bb6a00018069070001c0e7c7801280ae50800403a8f4800029d41d400b8026154004808033d301d66485de08318f70005d88060080134f234fe880fc0801f9700bdb0801808005b300e8c080c6097b74006c0800a970135c480a0080416b008a848054,
  0x22cc9c002e06ac0800060806f8f000294808c08006077fdf3c803a08037a3032880803c07a4d8006e0537bc00040828849000bac800808000df0124948028c93e34000c0856c710000cc8032080a7c90035388016151584001e0800241812b2080e00884f9b0000e0800a18c96c00060800853071400801809b610006008afb7300009080320805b2500aef48028080016f017f7c80180dbf54000c0a2fe4004808013270028ec801a1e8a500064136458003ea204f4005a08086990002f8805aa175d400280809ba70001a484f8081ba3900008481ec0811e87000444813e4084500114c9db48002008012af00bf1880480805d79001ee8808408058b501ab9080c4461ce8002a08e60e900006c8030080169f199efc800808005990e8f348010082276900089480264f8778000c081acef0001c08036598f2400360800371011548804237e854000c080def50003348018,
  0x80055742d3e0804418b66800300853329000328802a0801d41003674805420947400be080052f0fa2c082ca026f0400ce026db0002205ec140024085d0f10000fc803808008690026d480ae0499d8002208125d7000c54801e0800053070ab8801a0818e7100073c80720f13a001320b945c012a08aa3d70000188290af33d80004057fc0006008089d1000600802408018d1001b18800e17aba4007253fd08005201df04004a175d8000c408208970000a882ac080110b019fe080480800f4d002df08036946e9c0108080116300609c804a08000c5046700800c08000e304898880069b99fc000c02017c001201aae000227a8c8c0012080095924a54880b4080023303fe7080200800a3104de3080be080010102e26c81460805435000398820a08082b5009fbc801c0684fc054e08011d10336e080700805bfd0030c0801208015cd0130a480020841dad0000c88012,
  0x803db5011874805c08002ef20bc04802e08008dbb33580800216efec006c08002571cacb480301fc094004209f140008212cbac003808083e700024480343e643c0012080006b09d440c05408070bb0014e88086186e2c001e0815a5b00071080a208010390171ec807210c498003008593c9000058801e373c6c004217e77800d20a5bfc0090080597500079c82381bd1f400020804dd70038b080a8080002f080007f316a0101261095a401182ad76400f0416afc0326349478001c08009eb13ba2080380804b7701a2d080100cd7d000205736d00030036970003a082033500042c800e3a92200064025098003e08000e30e3d7c80a0081ae990020dc80c608006f10a7eb083a83a2c0000ae0806f61008b5c80429b0760003e0808d0b002d8c80462e2b880086082e7c30000c48004076164002a08002651747b08002053d5c0046,
  0x21c6c002c08138a70023a480100806c2b000624801a08000ef2281108010080019900a230806208021350abb3c8034200000771d7d48012080035b0165c0800c080df4b0019c880360803f6700063c80c6020370005c0aa9371000008803a232284001208007135d02a08026431864002473027c00901265e4015a08006bb0277c880240519f0004a080060701ca448022117a08008c083f03500004081b409f9a80038080078d0049e88030887b7800101f55880044083e44d000160807e08003d701eb248010080dded0067bc800664bd38003c0800c253d98c0802008025bd003080802e05a234005c13c75c0072034a78008a40da8c000c080015100a8a480425b1788002a0800af103a7a4803a080026b311730806c08006c50085688126080346900960c8330080cf6d0030e481ec072f9c00c25c31d0002e0c1944008a0830b210000c0820a08007ebbd630c800c,
  0x11b9f8003c08000e52539b080020ba83e3000004801c0800347179f948050034724002a0808b070090e080524aaedc00180802f8100200480320801087000db880540854a4b0001008010080017f00f660805c07073800280802ddf000618804e111f3c006e080149900fda0812c0b48f800cca01e9005b60aec0c000608001cf1113188032038cfc000a0800cb307f080804e0800269629e44804a0b83f00088080003b080031d05e2c100200800f7f098800803ab32e84005abc8d5800060c3714002408006b9012da4802008002ef076d3c8016080051108007bb00337900060802a83000564800208011830070e8804e080022d080026b014d5d00480813ad7000efc801c080089b02394c80e4024384008c1071d400226b5c800020672940000648e234000407da84008008092ab0014a4817a0f0ed802e8db1828000a08004cf003aa48512047e1000420292b40028,
  0x85ca7900002880ee080642b00678c81920987d8000e08496f30002d4807e0465a001420947f9d00000c84520804faf002578808801ffc800da066c64001203c050006408006a3002508802c080045d00a1b0803a080dd1500053480060800be10208b0802a0803d9102a9cc802a0824e810000d88066110f34003802c45c001608005c90365a0810412377800420f04dc0042021970003c87c72800f4b7bf7000e60800d7981715c801e0802363006b68800662756c003c08268b50000ac80466c9138000608018d7177c6c801e08013810960f080680829b3100068080400805a7f00ab0080381f1b3006220828dd500009c8182080011b0a188880520806401001ca4800c08051110023948012080004f0348a880140804e5f0029c0803401f2a8004e085d93100015c8050080292300a6c480120870feb000028803c0800049438a0080b20c1cec004a08a9e800b408cfe0f000020810c,
  0x8034570007f080d20e959400421132b8001c019950004408001c90287f8804008012bf003b288044083c961000160801c1316b80012043bcc001e0811d670001388048107e0800080801e2f0aa91880040801eef00f12080660802eb1001224818008112cf0002dc821c6722dc003c080253d00e964804a461030003a5141f400020e3ae8005a0a493c013c07d8a4047a0806b89000cd8802605ec1c00846d84c4003a08049e100117080500804ad5007870800c08e8e800066609f4001610d640003805431000540803f7d000ab880060819865000094803475ff6c010409f132f000014816608418ab00036080480800cc71f1fd080200658f000060815e9900101c80040802881003294804e40a6a0006808009856499d0804e0800dcd003a4c80462b6458002608193a50022c480340800d4f00291c801a08002a1069400806a080048100447c801a,
  0x3648c001a0ca20800460802d49002c1c803ed8662001660800305080078d00548500a208006470035708138cb166005d070968000180805b0f0003908032081fe850000ac800a1188180018080062b11a7f880200fea3800301ea0e8000c08019ed004ab0800a4610f400200c03225000004815608091bb0002f0805a08004a9899a648072084958f000248801808071f5000268801204040c001c1509e400b6081666d000320803684e94400240801f1b003c64802a0806d25002908802e081746b000594802c1ec1e4001008000710a527c8002080026b08003b3008481000c0cfce8005a08003ad0187dc8030080d1810045c4807208006cd04fa30804e0860e510000ac804c080eaf50007d4801408002ef058ba48010080092319683c80087dec9400340800e5d1bed6c80aa080fdeb00023880187a937803a2220594001810fcc4017a080179f007f3080160800053a847f4807e01c668008c,
  0x828caf000754803008011270a3d54800a100003db330d080208df4d0005808016151e4740801408007ed009cb8805206ba54001453d39401020e00d8001608059ff00333c801abc328800dc0800b9901f410802c0a3360900000880120fdc3c002806acd4000801ad04001636706800201a2888001c5fac30001e9476f400086d3894002408000c70732dc80a80800095080016f0bec55001203c2a8083eb31a8c002602c660000408010c1003a68801208f18c100003c800e6856b8001e01ae1c0028079614004e080df330002708008080091d00d160804e2214bc002a08000df6d669080d0080090775fe10805c22d878005a081b5570009ec801e0821df300011880587673880024bfdcf00008c1802000b4052f8800423837ac000a0817f830004e0800208f0c19000014807c79182c005008824c0094,
  0x8009f7077620800c085eb7f000028805a2e372c003608b1f230000b8800a0819aef00156c800809b05400300295f4001208017631b4e8080160806cf500029480126ebf50000c0734880012080f49900027c805008008235e4cfc80900800dfd0033ec804e01d5d8003484d290005a08026650009b48002212588001008000fb0800259013f39000e080063d019f0c808a08745df00003880a808007130026488034080197901ddf080c62e33bc028a0405b001680c08000066553c5400de0bfe88001c0f3e40006c5cbf98003208018130092a4801806f9d4009a133320003808007610028d0819e14a79c005e049c38002a0bb8e4001a3aa39001a408006a1033388807c0867ba3000030801e7f08840006080ee19001428807a850a6c0028080068533f0b4862a0800853a992f080140cc7b80040ce1f180044080004708000c50b30e1001e,
  0x4dab0000a0901533000054803c082a4970003e4801e0800dff0077e8801a08035bf0010ac800a080003d278ca0800e0a34a4007e0805a5b018598805a01b0a40022b56bf000680800209006dc0804e252d1c00a8a5b894002a0801c1300a7808022170004002c0826e4f00011c80287736f400240802e9d000aec80780801777000bac82ee07ea800650080094d00ad20804608007c90075e480120aa7f0002a080748d01ab44805008006fd004d6c800c080092301f7bc80160800f6b0118f88054080219501b930800c039dc8000e08000951dfbe4802e025bc0000e0803b5f0191bc8018557a7c002406e2340054b938c40016020d7800080837ccf00047880242b42000022d2456c005c08001e7010a548036081720300171881a808012d12176c880c00802a97000618818e06026c04f608001f7012b408156be871400120374d00092902d640036,
  0x2d7c8001408061c7001750800c0802ab904c108802294fa9400500800cb50168f4800a0c4ec0006e053c9c0030086e4d7000074802a0a7e100054080dbcd0005388022160cd4003e08001a503f808801001c27800840800db7023e208032078b8c014208025e10058f881400800b03049e688042080032b027f4c801c2625540368080187f1575ac8184080116f005ae48074a3605400280808f990029c480241626b4003ea6c078003c0a29655000010802401bb68004208007b501a44c809abc19f0006630c384000c266a84004408082b1001c34801c143db4003eac2fb00124103ab801a00ad3080022293334004e080d09f0081d882fa080d10300180c836802095c002201c860001408819370000888024080346d0059308004280000b181f38c0365012f400b6080ad5d003790800425f2a800780800233013e788014,
  0x80004f2bac00c04e08412e10002a4802a05cf30001c08016d30168d8802008361d50000c88028190848000e019aec003a0800f0d003ac8804215b1cc00320803a1500095080701a3b5000840802abb02bb7880780801c8d001698810a0302d403d008075b9005a84801a08000ad0601d083648fe7e8013a984ab4000c870cdc0024080562f02cb6480165680680006080014b08004bd027ffd001a0213e8001e67c13c00060813ae30001408034463f3800120800e1d2ec50c800808098fb00745c80160800067080009d0ab1f9008608007270a8b44804208042730431488046081b7ed000a8c805408000d34d72c480aa080295d0470208028ccc4b0003c02422800144ad890013c08091f9002aa8824c0379e000ec19ec28007c100016f0bb11080180800269041ee08030080046300f78080540802f410092e880f0080093500256881b2079afc00dc53c04c025a082e00f0002088058,
  0x8002876328148026035458001e08025cd00715c801e0837141000230800c080187700ba88807808071fb010c58802408000c1027fa0802e04fbfc0014080a0bd0033dc80c608042430012b0801602814c00380802a6b009754800c03931c003a080258d0492788026582304000427545400b608c2880018386ba800660803f370036c4826e08050fb0045f085940805897001248801e08002390092048012080189b003f78803808002231aa968800a08000b50800133083e2d000e4b4f1800042938e0000208016af01c51c8012082b2950003c8802a0baa31b000004804006c6b4000c0881ae50000b48020080e1cb0001248096023fe0001c08044590008e88032294f14006668b3a8054c08002950158e0806402caa80308426a7800127169540034142e2400c201a8a80028080b4bf0007988048096e88005a161304000e063008001c0800c6d0021f08008,
  0x803983001a608060080096b00a66080f60805077000db480542a1c84001608000c70e9520808a9bd9fc00540807eeb000b94801e0800557025c088030080042d0a11a8800c217a70051e0803079002b0482fa0800151043ac0807c1342680048566b98002602a194007010c05c002a08013d5001de88006092baad00000c801e08001cd02313080540800df30024488026206d7c002808000ad08000bf0277a5000201f4f80070080052f0046f88050bcf3a8003a08854510000548042082af13000090800608003fd02cf1c804a08013f90200b080180c952000520830b87000054801e0802027043380801a089266900008c800a081923700043880209ecaf800ee080006508000713e3c1d0014080783d01a05480a005562c004a78fee000be0805c1d00075c810204f860007e022374056a080067f002d9080623e7dac0024080043f04ef4c801e0802d9d016bf8804c1ecbd0012664b36c0018,
  0x80033b02205c80628b5800005208039dd00bdb4809e2e142002ee03988401b402973c0002080007f027da8803008c8b800180808b2100f24880f6238f9400d2080dd7d001b28800408001bb080028d011cd1004824966000ea02498401b8bf13ec0010adcfac00120802f0b0610688050080066558f97880245b5710000c07ad28001c0803b53017820809008056750129c0803c0800d0100118881203ab0d8005004ca68005a0801d1b00418c85d6781da8007891f658000a0655140036080092b02269880140800e570028908040080df5b0003f08006080f9a30000e4800c0801ab910e21c8044080120d26cbac800408838c00200804c4b02cd7c80040804eaf003234800c02448c000e06afc0003a080009d01cc5c8066cc3c000030080d2b30022e08114945ca80006954dec008608131ed001d2080e8081bbd70013b080180828c130007208080,
  0x82648000c080652100563080060674bc00120802a9700c880801e02c83c007208003cb0069e08030cadf000082349e3c002a21727800200475a8005e08016d9003bf480060800a9f6fb6a0803c02a948004e080070908c7fc80440822f21000154804e0dab780054080050b123c408052080f02b0001d4806008441190003fc805c07a62c004208072cb001a2080f4080341b00091880440bf9f000ea0d0fcc00300808c3b00b6b48010ad256c004808000298780ac846a08006d330bd088136081a4fd002274826608000e30322c08024080e6e30001b880300800ffd096818800408001d300e610806e0df9fc001c080055701a5a4801e0802149002940802a08052090212f4802a76cab800240806faf0008708026069fec000a4f0c50003204de84006a08143c3000468805a7f869c004a113a700004081b3ef00040880d20835abf0002c480b405bb3c000c,
  0x19900c002408010a5004114805805ad1400b002dc74004c08017b9003bc480141736bc004608077b3002e68805c059e3000100830af30001b08042080701f00252c801e0434d00014081468d000238806a5a774c0044080178d0032d480960801609005de080160e487c009e080ae61001198816224992c017a02bc0003460859ec700027c825a088f40007c01ad78003c9056d000c805d6400022041484002008014e70a15cc80182b430c009408024430050ac8032080358f008d8080d02300a00012085e00f0000fc800c0802b27001d4c803208012730206c08016084bd8700024c8038081ae310001348042080187f002aa080a00800305044a6080ba0d3374006e0800a7b0291d0801c08001a30a3848803221a7e400a2080365300fcd080221db7f40120080010118c1d481b0080035f08ac5485be08009777ee9d0801e08018c1000bc4800e8509480018,
  0x2667c0012081aa5b0003788060140388007a065234000423f45400b403a8fc000867a47c008e47f3b800142cdc80007c050418051808016f900dc588016019d04000642c2a0005c080410b01a1b8804808029e903038883160802f0501ea448044b69b04002a0809cfd0021d0801e4bae440012094450007803ba8000300801da71abc6080400800a972ea1608024080017508001a508a409004408010f12fc590806a81e8ec00268f981000060803af3000afc801623c5f800200b9248000a036e6400ba080065b5d9b108068080008b69a4e0803a0c8b2c00de03ebb0008401b3d80018047508003808005fb2860a88012080e09f00083c8048080b31d000a3483700801ecb00455484680817d0b000aec8020b3528c0036031108004c019fe0001a08ea2f3000014801e1dc950005e08002f51e4ddc8014,
  0x8009fd3b2cc881fe68b5fc007429080400340800d6901971c800e089774700002080780809bbd009a308090080c24b000a10803408000b504e5e880f22d59d4003a020850000e0802fdd0a5f1c806008008c32a9824803c0800be909dae4825c080039717462480260834961000148801c769f800044baf6b800a0081d9cb0001388014080258d002e308028080025108003df01b541003c27c46800a40800acf01348080e203a73401b239c2a802226aefbc004c061e9c0096080317f00111081760802429005d4480160808f53001428801401fbd000160802c230a2ad4806c093f6c000c64a1fc00b40800fb502eac480140bed33b00000480100800e2f19c50c801a1d7f50001e47f45c011e080280d0019c8802c1951c001de0802afb067b54833259fce0004608024cb0a89e481200809f610012b48038083a73f0000c480180412fc00240c163c002408020c501c4bc8004,
  0x8011830103d88034080dff100171080d20da4cc00b485019400321d8c40034808000f101cc70811a0813bc100299c800a599478001a0795f4000a0800a7500b22080480800c77113fd08066113ea4009e70e3f80204081a78500110080ca08000356163a4801209e718003c1122f00018338160000c0985980024080e98f00384080120816a5f0018e4800e080017b05a8008016080035b08e71c801a08026ef05abe080360800de539250480227f9890005c0801795001298815c94898005aa28fd6400140826ecd00068c800c40ac2c0072080110b00498880580808d5b00f6488024133d70000611af0c0024080394d0194c48018185e44027c08087a90088a4803c04851c00440211b4002a080002f080006d054c41002203972c00500808335006d1c801e080990d000c20800a0b5a34000e07f5700018080b98d0005c0803c0235e80280,
  0x3ca30009c08140830001d880be080040709174c80060803ec300531080ae080037300a16480f256f1d0036a02ffdc0044080097700a09c806a08e980004a08bc76500002c80100ed8f4000c0803b110099848098055cfc000a089e46100003080fc16abc801a008027802980209880032081c5e900041c804008001af02cf94803808c284004c0800e8f0da28c800e0808c39000b008006080975d001234803608012710cd0e880040820ac7000a80801a0801dd7049d448022046548000248907c001c0913ec004a080129700cfb8806a0800223008cf4807802b59c01da08005f301134082d808003d1025850802256ab64001a080042d008458803470fef0001401a9a8007e15b95c024607f580016c0800f530c75a880420800f4703366c80f20802e19023ec080f60800b1100227c80180800a6f824144803a080017b2cd7b0801e080062f009b648008080421900290c8066,
  0xabb4c03c80c5f42d00000482820807aa5002068806411cbe0002c0801d410011488064198e40000208087350002448084080015b0152ec801c13d4cc001208008410098e8807208009c736c924803c080101f02ae648008137464005213ace8002a0800d8b035f64806e080016100c2c88012080a10b005e64806476c22400600801a6b064c14802a08002f501b468803c0800337005fa0804e081a0a1000ffc80320800da3005fe080a60800233008c4c809c080364f0015cc804408018ad053edc80460607f8032a080050905f5bc804a0256a00006089c36b00005c808eb439a800980800a7505d0c881ce08079af015ecc80e20e64d8002a081ca3b0000fc8012080015104b690808c080152900156880480802627001058805a1702c4000c0804fa902ea3c8088080d46900486c80260802e1f0031a0809c0801b23047078801e0ec9fc0054080981500097c802a08895550000508034af9608007456bfa00018,
  0x8007ed1198ec80a437384c06b80800cf763f6fc802608849b50000388052080075103984c80380800d2d04987c8054080e67500439c8004080325d00183c801a080654d01205080820e0acc00920801a51009ad8803c080007f08003770cedb1000a08000b303e9f480ae2ac2a0001a08073bd001e148004080076d16b324801a08362ff00005080287fd0a00018da667000c609ca74f00000c8060080035b0b841c800e0800aa900de98801ecf9f74001c02d294003601e978002408006830203a0803e4e5e0c00c6080139f002d28831608004a90ae3e484266e5c20016e08008e10049a4816e080085f166b188014267f40001c080011b012b58803eb64c14001008b0ec001408cba53000014801e060518001e080045d03ae94800a0801ae305494880440614b000160801b2f0152ac800e0dfbb8004e080317f0053ec80100807901000984800e0846105000070805204ca6401be121f10009a,
  0x8007eb0562e4814e172308003808201e9000238803a0800aed03128480480800df312b8a48024,
]

theorem S0 : RSFrame.seg 52065380000000 52065380997830 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000005551000400445410550004554414055551544555450411551551514455155551415555411514551555511455555511451554451414511515555441554551405455455514550555555455155551555411455555451555555415554551555555455555551445554454155551554554455555551555454455551551554555455515551515451455415551555511451155551555555415451551515555455101511555511415555151555455415500551554555451555411545555454554551551455455555551555051454554551555455454515511555515455055551415555415555551115551455415551555551455550551555555455454551444555455515551451555454555551555415455555551555515415555555555455455555551554555555555555555555551555555555555555555555555555555055551554555555554555555555555554551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065379991808 0x0 D0 7552 = true := by decide +kernel

theorem F : RSFrame.finOK 52065380000000 52065381000000 52065380997830 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000005551000400445410550004554414055551544555450411551551514455155551415555411514551555511455555511451554451414511515555441554551405455455514550555555455155551555411455555451555555415554551555555455555551445554454155551554554455555551555454455551551554555455515551515451455415551555511451155551555555415451551515555455101511555511415555151555455415500551554555451555411545555454554551551455455555551555051454554551555455454515511555515455055551415555415555551115551455415551555551455550551555555455454551444555455515551451555454555551555415455555551555515415555555555455455555551554555555555555555555551555555555555555555555555555555055551554555555554555555555555554551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065380 * 1000000 ≤ n → n < 52065381 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065380000000 52065379991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065380 <= b) (hhi : b < 52065381) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065380 52065381 RSData.cov b hb hlo hhi
