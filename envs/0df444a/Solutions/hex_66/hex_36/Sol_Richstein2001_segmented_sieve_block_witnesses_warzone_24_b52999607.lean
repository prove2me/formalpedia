-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999607
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:59.91776+00:00
-- url     : https://prove2.me/submissions/7947d3a6-2320-4fee-94f8-446144c4efa3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999607. Every even n in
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
  0x106aa0004a0b1964001e0807af5013c30804003f69000120800161080035b05841d0002478318002e1a46fc001401c27c0010048dbc002608001cd8e0fd8801008008ad8e98a8807a4d44b4006608b658002403ca100046082089d00081c802a080096b15f090806808c0c1d000020808808003a10b13f080c20800b11001a748702080366b022eb880a201ebcc003c6a43d400048017d4001e08151bd00031880c208048e50046c4804c08701d7000024803608073ab00024080427654d400060800137020df080089927e000340800dbd008a48804a102c2c00100398dc0002068680001008006dfb7f060803c08009a3011808806614a7bc005a080026900d81880847d95e0000608002390dee1c801e08003352a2ec880180cb808002a9f2034003208019b1004af0800a080035f2190b480542840ac00380800d8700c8e480240801093199eac9622,
  0x803ad500cfc8809407800000a844c310005c9c4618003408002a15deb5081142ba148019408001e7080027701c6c1000c080c5fb000248803a08006b903ac44802a080215f08f460803815b030002876a160004e08007d3002874803280b5200018110b30001c080009d080082101baf900540852ccf000150801a080261506ac84807805d4e4014a0500c802da08068d100029480185bcfa400720800b1100e31080b4080b73500022880200c37a800340807f6100480080440291f803241275d0013c08002e71f59788020080064d0693b8800c08001330cbae08010d9b0c0003008000c5080017b07fc210014053978002e071c4c003c080a207001f148006080411502c7188012084e7e5000084802cdd752400061c7090008808067cd0027c08012080078d42213c805601e670004c17e2780050080274d0582b88346a84704038c08005db25978481545efefc0126,
  0x806efb000a70804e080275f002c74801c08015b50048b48006209b5000500a54a97000010806008686150001908064080191b0750a8817a5f3514002aa2d6e0034808011c3160e9084c80800d8d001bc0803808000e9d45490800ab44efc000e020c20007e33e1f4000c0807e7900056c801005dbdc000e0c0cd000308194d000220cb48400620b5b38002a3c6fc400101ba404002c4a862400781e8f6c00180c22c4003608010c103503080885dd800005008083b90002e080d20800ab50228c48022083686b000198808a08000350887acc04401d0a40048080007f02308c805a08006b9006928801c230ca00032d5449c002e08008ef0019e0800e080025f01369c80be021e28001408002230086e0809608002dd0271f480520d3b300032080024b00f9c4805a08125470002a8800c080016103032082944989f8029e080727100071480aa,
  0x17a24c003608005ab00c480801419f88800400804f91003b2880060800709c68e4480aa72a708003c08000e5be1300808808049030037b080a80800ad900a3e08012088591500012c80140801c3d017494803c2a529c0016423ed00060080026900ad1080060800be9091cec80060800b930125e88018512418000608486400f008402970004ec8044027a34004086e314015603610800140802ba900d2208108d241b000040800a9f001f0880261395d4000408004c160a62c804403152c001c0800223013a4c80260800ac10018b880840804f090028a080040802ff5002658801e080c2ff0001bc802462f9940228080083f001fec837a0809517000530819208063eb022e04808a4d8228008a5557940028ca461c00309dbb7c0038080328d0011b4803a44f6d000480839a1f000060804a0221ec00821542480006223d94000811d25c001e,
  0x8127f7001e74801c08a11a10000b480121cbc6000a208015cd002544802c080043f4e6cec80180802e5b00088c801006303c00060806485000708803c08000b53c5190807201b78c00602102dc006208010e70097288022080df090011f48030080041b00e4848012048fc000960800d030bf5ec800c080028108cab4804a080baa3005d68801e9596140094080021d31c3a4812e0a0aa801a24095b400b070093400ca0c8eb0003c04d2380068092258029808049550003188264080134f06d83080303b1c90000e0a8b840006277d98002e080078b0178ec801e080038b134910804e0805b0f011ed4808c0802e1900095c802e08001e7448200802408001cf00f6788014635710002e01ae8c00260801e13006908800c0d1510000a0812ed70006cc80140800e71003e6c803608000d308001611cea4901fe08135e90026ec807e25eef0026408018a700464884ced2197c0070,
  0x46a2c00ba100001dc025e8809608033a108452c8064022e54013808c044900003c804a1bcaf0001808005cf00574080040ee4b800260802a2f00853480580800407006594800224b4b8003c080002b056540800a080226304e354830e0da5f00082080303701ae2c801a021e78004c08550c10000c0837a0867c250000f4801208004e108005110050a9000a0dcddc001e323f2801fa097de4011a4d73d0001e01a8c4000a95e3e0000205e4740016857c10002c080a6f7001538809a08042910064bc800c2e7274005a1269180018043f680002200000585db9480340965940066081db6f000210806e080943f0046fc8060862f7c001608008230f1a5880140ec380003ca531280052080876b001e84807e0801f9907f5a880122daa0400540558cc00bc080013d04435480d20e5d8005d05371600234080652f003c58801e,
  0x63deb400240e1cfc0036461250000802cf600036080451100581c80182c497c000c080135741c56c800c08004bd1059a480669d961800720a0e6400ea0d5c7000587904a00008080b53f0006b0801008007556f939080300800aa9142890804e4a4714062009396400e208023a70009308068080ee6300016081d808025ab000ff080900800fb305e7d08026022c34003c08518e10000bc8012080115f0123688094121440005ab964cc0092a15ad8001008000b503fb88805c0800cb509d130801045525000140f7898007c0800347092b50801a08010c10022548082042318002a080058f09612c8012080024b00e8e0804803bf10000241440400ca080016102a2e880246d3ad000e42f76d8005630c19c00be080802100a2c08206080139d00119c8096080e5cf000b38817299a77c024050c70c005408001070ea30c8050,
  0x8004bd04dc30801002ffd0005408019510533888038752588000a0806a75019adc80260825f150000888028081333d0014e880060801c3d07ef0c8008329414004e0f4c90002a0800503975b74801c0f32dc003c08008590079a480120800239042f488068044398007e0849ef10000448072080018d187ee88102171e8407b008015f7026314800a2dd8c0001e080c43300072c80d80842ef300006c808ccaca5c001c1f55dc00560804fcf0007d8802408015972079d080043bcf28001a08006d3006fec80120800b6f0020b08058080015d015900803c080060d0093a8800c16203000240730f8002a2d378c003e40cef8009c08116ab001420803603d6cc00eeb9c508004e0800373080040f00d80d00de05b68005b80e1450001a0815b1d001a54804608e7100072023d9c0030080224f0142a4803209d10fb000008801e08012fd0753ac809c08011ef0334ac81a8,
  0x80085d88af048012080049db4217880020d483c003c02a88c0106080018d08002dd074dc1005614833400d6080020b3533b8800208216170000748012030440002e01ee7c00486d248c016a0800551415d80865a08004690aa9fc801004ec84005a0802e93004ff8802c080286700272080160802ec302c39480908368ec00080800f4700322480105b5894002415ee8c003608052eb001350801a01b32c002408011a73332548142080e1610001b0803e01f474003a08199cf00018080029deb1400b206931800a8b3edb80048080033d095b68806688499400861f592000fc0800e590053488016084c28f0000cc8026080058f308270805e02b43400500834ecb00023c81aa080045d07544080361c066402f808000e30b3b5c804208006a31672e081580800e5d1051f081e404dcb80158042638000a0a815f300000c802a080f583000210803c25a3e80014,
  0x2cc650001808065c5000b80800a1efcfc00020f2e18005a080170f037d5c802a0800a3903c3e0802a08bcfc0006080002f0800161357a0100406040800006b352cc0098080020b0131d4808225cbc000741442080042082122f0001dc803a05952000da080733d00b02c803cbb088c003c0832e8100024480d0080102501995c8072cbf6b800240aafd0002a0800d55015b94800c115164003e936b480012080024b00ae2c800c0801565003dfc8006423ec0003a080267b005124803e0802a9d004330805a066724003c080023b08003b301093d00580807bd300ee74803208063e900047080cc01bc6802e008071db01b1c88060019e4800d80800be109df0883b008002e3005f388012212b1c004c3782ac0014082b69f000af4801008dec1900005480c804d2940006081c7fb0002f880120824d610004b480f404c6140012080044906bf58803208384c0064,
  0x2df9000aa3a8454002808031430011f4808c08191150003ec80720800e35003e90801e080075105294c801608008bd0051a88024080baa10029408078080022350b1d0812e3d26dc0028357b6400324967c00016080201101faac80ce0809743000b18853220000055a79bc801808025cf000fcc80ec1d464c004e06a1500060080044501d050802808020890697e0801a03befc001c080279500188480140801d9f005eb48034080037705ccc4800e5ed978000606ac0c00f4922e9c0024080b2c7000ce4803c0809e170052bc80d4080dd570009dc801008b2e3b000054801e02dab000420eb20c012c082ccb7000114815c0801dc5165c848048051b7c000e080153d0144d08036080625f00421480de08010c1024538802808004190da178802c080b141000380802208004a303fcfc80080800925001cfc8028934d4c03660809ebf000690831e043a7c00368201e8003e3c13e4001e,
  0x20fc8000c4502f08021008002330c022880660802a73023d0c80208aec0c001e0805683002f5080ba07c38405aa0800101080024b033f7900020800bcf361d84800c0800e7d06581c80ac0802a01013a7c803808000d30916cc800ac74f70003608000710a7d9c80aa08006a1237af0802201ef8400500804d6b002114803404806c00120326a0000e0802c9f028234801e1006d800a608032b703b58c8074080cee3002d7c80be080059316ea38808008058bd0003f8801c0860e8f0001e08008080069d019850804204bf74002202fc5800140803e1d0003a080280542d0002a092d240032320de8003a08256f900053480065ad99801ca080404500a0ac80cabf223004d620a0c4000608047e1031d68800c0815d63000e6080700802cb7077d00802408035dd0167b880900800dab002568804208060e9000a74803e0801c090356d88028438258008a062d9c008cbb5d1c0046,
  0x8009250021b4801e080aabf0006c083de01fa640422080074b0265c08004080316d00352880543e1510007e24314400180eaa8c000e082afb5000838803408a86a300006080240586380066080038f04047c80480a39eb700000c80080800b650cd5bc801e9075d0000c0747880018100002905c67880cc084d71900011080100800a630a6290809208414d90000bc803608e2f2d000020802e08025bd0b4bc4803008000c501b96c80b00e9cbc06d2099760016208034910247f4807c01f254002a1b0330003c080cdf1002ef880320809a4b00e5e4806c0800f5300244c804c080059f003fb4800c08004a9008c648012080005904f09880060803b9b0004148096084d15f0003908038080b39b0060e0802a01de0400460801147001980804809369bd000030804208035c3000834801808008dd0109d48032252028002208011150013148048080063da36e84800e565e8800061005f400281d7f540086,
  0x257c80016036bdc000808005fb00437c808e0813b490000f0801e934b6c00866bd1880058d83f78003208068e100128c840e08015052b2e38805808001cd0095e880480814c1d0001688018159cd800260800e3b00279480ba021cf801e6b99b9c00c6080443b03a33080280fb940005a08088d300b6f4809636eee0001208005cf05b0a48012084db190002b8800c080033b050280805a0896ac000894969c001e0801d7d137d8080840804577011be8840e08046030014e48042080047f0308f8805a059a1c008a0ccb9001680bdbc0002e080004f0a64c4801a080089b0081d0802808022b709822080240800059094ea8801408f1100016080094f0087fc804809a02c001a080368b000500800a46cf44003009a82bb00000c805a08009fd06991880481db2a8000c08011d1000ed0802408005ad51bc5880180803cc7048018801201c8cc00080801ba700644c8004,
  0x80dd5300421880b6080055700f28480580804a5d0007bc80542203d400720800a57597a20812c067e18014c083499300055080ca0800175080082300bd0d00201e1bdc000a0523080006036ccc0014080097130ebac801e08919450000288040069c180008080156500a1a88028083439f000048812e0802b130702d4813e08ebed100002080e40802bfd0008988028019fc8005008001bb08003cb00f84900122b5bd400361ca2e8026a082cd3b00067c818a32ba700006080075700fa14802a17cf70001a0ada94002a080118d0e06788004048840003002aba000209baee0005e121b0c00606104dc006805330c03180983b400cc08008532a447483429e961800220800047159c0c802a36a8f0004e080043f133674808a08006bb3a764080860806817003d0c801e0761c80058b46f48001e82c944006208097f700c418801c0804e05023e508014,
  0x8116950001f880180818b930004f8803203fae400340803f6701188c80300801b310def9c80b60a271000400800107901530803808003b908004270046010004080bdeb000198801805d6480014080ff7f0005e0800a080a5f7003ec4806e088c971000070801008103e50009f0801e034104007808117670032c48008080116f002ec4800a08003f1039cc0803c3ea5e8009e1643ec009a095407b0000188146080d9d3000fdc8030558ab4044808029ab0057fc80aa1c2e08007808092ad008438809a0800409097b54801a0e2b10003603a63c00460805671016c68801e080078d05f1fc800cd8b9f4004e083bbdf000048809c08007cd03267080080800ffd02ea00801608019fd008784802cc8356c0108402c74013e087ea93000050802208000471ef77480380e76bc0004080235900e61c80120802735001230803c08049ab01b5b8850c080eaf500298080960804d05007b7c80820437700008b08ac0001c,
  0x8005dba75008800e0805cf900308c801c0843c8b00018c8008194c2c0016080052fb446f8801e49d844009c080017b08001bb0764ad004808036b900102c802a081545d00021080260800d850010f480489dcb440058ba857400b408032cb0005dc8036296370019a08003ad08007b5005b25002e0801f51000780800208001610f3754805816fe5400360e38e000260857d6700004c8538080021d00833480d210c800014001df8000060d024c001c08022390973d4801a0802a4f0044a880be0801247004b548032bc246800460800097090a8c80de7a92200026080694f00be6c80480800bb7261b3c801e0830911000488801601ef0c000c08037a302c52c800823d34400347b9b640030080961f00408c80300f39e400140815151002134804608010b107951880cc081227b00240080e663454c00420800557024c70805a027394004008007db0041f4845e083ee670002c0830008003ad00a3c08004,
  0x82033b0000a8803e02fb3405980800313025ee480200dfbbc0072374068001008005cf005e9880502b8758000a064164001276b30000420800053129a8c801e3b9c40002c3e862800340800be905fe8080325f4fac004208009f5098198805415fb90003c0800cb900a4988022080b1d300042c803204483002e00806917001050800808048e5012b0080120847c4000a08004630cc588801808022030058f88032020a1400049a5c6c003c065de4001a08457f30000808120080007f01dfc084800812c0028808003df0040d080100808dd3003e7080180800ae7014a60806c0ae2b800141368200040d7fca00006080030100936c802a080021d08002e301230100240803b5f00d51880665769e4005c0f505c002e08000e5080035903f1f9002a4f2dec00120800737230b20800202851400160b2410001208008a508008ef002185004808066070004d48012,
  0x802e6f003d3480580800257033e94807a082d8450000b883167267ec0014063d7c004208006a3162bf08040081402f000150805608031f700161c800c080007104790c8096083652300022080300800503118780801208007ed01213480ea0868fe90001288028080a213000b288006080285d02b02c8020080051181149c804606c660000204049c0052d972f80024788d9001b00805a5b0017108174080642b00af98828808008712ec6988002081df45001304803c080206900106480184fb0d4016008263470000b48098cf1e640052099708006c08020650f6f00804e252dbc002c13eacc00300801d63097664800c08006fb9bb40c804c08001df080052f00cc25002c08003d100554c8042026020000a0c966c00aa0accd800fa080028d18b94c802c08004a90312ac80600800161012e4480121c55f80006080b3e3009b0c80542bfa3c0112082ffab00015080e6645a9c00ee080364f013a888120,
  0x325dc00022080008b0800097021835005608011ef0032f080ae08001b700aed4803c0807e7d001ae48036080047f2d91108018029da0003a8effbc00122e3de8000c0800af30289b080720803419004a348026469780002e080d52300393c809608013f911a9d881ce080011b08001c910a70d060c080224b03fdec801401f69c000c080059f28b2fc808e08ed42d00001880080801c3302c4e8800c05a940002801f89000080803ba70137e080820800067080006b0528b50014093a6c003c051af4002208009890e9d7880260ece040132137b28001846533800420864ee900002c802a0b7d40002a080023b01798c8028080252700323480060835017000570806e0819171001dfc803408001f701b95480020801aad01b7588024080d7ad00058080348268d8001422db7000400866adb000090801808008ef0432c0800c08024f50530e880a408025b108a3a08022081e69100045c83ba08000651885c881200ea0d8000e,
  0x80f2570000fc801e080157f0010808042213e64002c0811f6300147480100804c07001a7c802005652400240802359096af480667a75b000720800425497dc480f6023d20000a080958f00288c80720b7498000e276224005a08007eb002f388028081bef3000318801a081d8570008a480300273140328080349100ecf4806620c898004e0800c0b01712480c00807b2b011a0c82d00564fc00e437323c006e080f8050003e8810c080038f04bc6080de08001fd00b694805a08001d30609f0801e3c04ec000c080782b00053480200ad7d40028080011908139c802408018d7004b3c801408003b900a604800c5aeb94004808030d7000554803c22c4a4003608002d700dc108054080004f08001f3248919003c0803bff001990808a067d2c03e2080031d0099d881040800167049c7081540801c09047d1883440800d2b0e1aa0805808016af0028b0800608c22cf0000248024188d3c00120836ec9000048805c,
  0x17f514004e1a33a000380807d5900035081080c8ba0023208002e341ecec80142c2abc002e04a718006815fff801ae0831d690000cc854e028c70001c0802dd3012f4880200802fc3000808803417cd300042080092b001a048014080020b008534802a100005320aaf0802a48483400060261b0002a037ef40010080177704d8ec801e08000e3010bc08018080024b09c87081640800af35c2228800a08017d5000f84803e0a2968001e46bd9c007008072cb0002ac803e04a1e001b40802a8b00a0c88098033a48000c1426d000540800257011098804c0cd0b000080802f830083208046080296f07d9648024080485b033d8c809608012af0bfca0802c1bedf800100800107128a7880680801421004f58802a08000fb080013903833d028601a29802a80cc44801c6022c8c00060800013335c708018d5e820006c06793800240801ee30129c08042,
  0x8170ab000dc0803608000e501f85c80460800f0b006d688012070284002a0802e85007770801e15a7dc001e0b4138004e0c18fc00480800b6f00a0748012084dd3d00004880080ba068003a0804c990047348074080cf6d0003f481e6083a2d3000230830666866c002809a210300000c806e18abf80006080006b0ba28480280800c890023dc80980800de702d584801608096cb0028208012081bea700024c80c6489db0001808047e104410080060803fcd006c848002089c2170000d080526e7ce400aa0613d800580803d19001a8881b808006ad0080c880a8080099b001a18828208ad1b300001c83e82eee3400060bf6280006059d54003208031210005488040156d0800781bd0f8002087728800300801349002308801608015053748bc801e0a44c000120803fe90033fc8090652f2c004202adf8001e0e4b6400240802263005a848008080dea70046fc8034,
  0x8003770321808012080026506bb64802808268ab00009c806e19e9d00034858ee80030080033d08006f10045490042083f0530001448014977704002205bb480014d4f2f0002a080628d0002cc80e40801279007dfc828808004fd032a8c80227c9260000829e21000100d5bd000660ee0d403a40ce59c024c2d24f4002233d1400012081f3490016d480261463b0004802084000700803c350010208008145f3000a2080023b05c3e48042b83fa8000a08022db0567fc803008032750075b48036080010d08001c9130a590024111ba0001e804354002a08031ed0116708078081d3650001e0809e080265900d7a481fe1407680190080334704630880e66a771c002a29b1980052080a57700786c8030080008b0c9c84803608d84fd000018803208000c508003f50187b5004608040b1008aa8811c1f697000cc0801ec500b12882fa04588c001c0807a11000da48026,
  0x80003d24c28080300813d2f00172080120811135000134800408190210018b4807a0e8c00006c983d6802aa0802cdb0009b481d6080f6dd0002688042213cac001c0801b250066248018081c3cf000b4c802a04240800141f8dc001da08009f500329c810012306c0210081f23d0002ac81520800d0f12b038800458014000326fb6b4000407f4ac000e0b585800660850a9500004480460271e0004e041dcc001e029cb800060801147003414801408038cf0149a4803c08010f33561ac800a080317f004668801408006cd8b78a08126080179f009914813607c72804f4080013d07ee00803c045da800f408002f53b202080ae080148d0017dc800e0822cff000068804e08001c120f2c4803c08451ed00008c806c08113cf000b148034080993b000294803c0801a7b0068c48030aa918400f008006b99f5f1c80242eb2f40012359c70005088e5900010080033788c5908038,
  0x1da96c004e08002572a8fa0803602c25c017c044ccc04f0080795700723c809808020a100b84c807608040eb026c4080ba080254f0c6f3c8008cf850c004214de18000c27d3a0002821291000180800e71268920805a02000400560800035080085d05fb41002214c6c40050098f3c00185777fc0006080107b00a8a0800a044a3c001809614400860a02cfd000010819001ec90006e02716c01c2502f9000e208063f501a64c82180800f2504e6ac800608279cb0009b08022889d940078853d7c003808001f72a425c80ea0802b9700d34881840800d4f06e3d080261aaf7c0022085eb830000c080564173640046080009703991880ea08001a3018714801a08245c500118080460816315000b7c810e061b4800ea2163fc002c0800d790220b480a608021490046e08012299f94001442b344006a08551f5000240801e15515400c2,
  0x59a188006a8065440012080009d06dd40800210367c00960808df70002b0800403079800060803a6d007d94801e08002c5080059f0078c10014080416b000448803008038d500858880a2356ee4001c09be8c00f6080156b10839081aa01a22c00ba080007f080008904e5e9001407f4e000ac080049d004bd8803021c9d804ee0800da30174dc81060243c000aa06b87c0006080021d015d60803411f658004401f4500030265db0002a080076103d34c806409a2cc000e02dcc800240802335007850801808014d50045a0801c08001d30ca9c88020080037108005e7006cb900302a9a280024086ef110001c08060066c80003a08001eb09681c801e50fe50006e0800cf75912d480120800b15001e5080340808f590001f8803c08068d1000570808a08031030012fc80c8080026500f53c81260290000088080042d117ab0805004529000162387940012080069d212a0080a2,
  0x20a4e000180809a9d0007b0800808084650010a0801060228000380560b000460800493d61c6480420ac800000c03f2b8002a027324000608031ff0012488080a0daf80006080064103b9e480760800b03002910800c080146b00574886c60801f990364148002081138900129880180d5f280024080d829000370801608073ab00669c805c19a41c00823e03b800c8080109300b40880420283fc007008021970217ec804201b4b0003e04108c0004033114002c0800d3f007acc80ca08000c5043260804808021b50049b0808c08718800100acf680014116870005a0801613000e3c804c0e3c9400080801ad70145f4804807985c00100800115582ce480e0c66b0c019e4aa69800a0080510700172880020892e930000dc813e2cd8a800c00e3af8021c080ed3d000b9082e20825fbb000524800a080bc03005b98804a2042cc0006,
  0x8004eb0fb91c800c0802a97058f5c806e0800d2101c048801c6c06f0002c06ab9800060becdb9000004801608001cf08001d3091c8100360f94a4005008087a9000b9c805802b284009c18b364003e0721f001740805117001be8804608035b70124d4800c0753cc001208010c10017a0801a08515e3000074805a82b5d801ae08004193972e4809208ffc8004e0802afb04823c81aa07af48005a0803d43021cc4809008021c1004a5c8042020e10033a2d3dbc0012373128005c0800dc90034608006d67234000478aefc00240800d4f006414800c72ee2c000608000a311c160800c05f4d80044080031db0bac080100800e276fea60801204073401020800047121b78819a081190b001e8c80a80800e954c6dd48318085d5400667f9a98005a0800067080007102e8650046080dc8500109880fc08021c700144081c85028f00152708134000c22400c000a,
  0x24934004607e6c0003804e950008801fd4000e410aa7801c80808ac1000408804a23654c004e11b4a801060801d7d001f8c80fc08000c708001e7035bd5001801b45c000208000bf01450080225a16a400a40dfc34002e4bae18008008000c7015548802a046624015008248d100044c825013c3bc00086cb09c00220800a93010c50808c3450b8001208012b30c99ec80ac0ac01401b8153d3c00281b5fc400620800511012478811a7a44f400100874ec004e09ff480048080ad8100034880626880cc000408071ad0033e4805a080ab190004c8806c0b4b400014080036dd11398800413bf90001a08897d100008c805208021fb06ead8809e081c23100026c82b20200a80180028fa8003a080009d5a033c803c08064c10144e48030080228705dffc80d29d4ce8005002d578007001a32800f6,
  0x4cc788007404754000de2d9a54001e5430b800a6796644001808127a90036cc80301f74e4005a080b387005028800ece56dc002e0800035080026510cd410054080d2e9005418801e8c8a640050080b46700047c8058080234500c30c800c6ee71c00ba08005db032a00812008013191bbf40806607310401ac080e915000eb482bc0a470c0068080031d028c4c808439d4a4000401a6f4000c080b791009a748002080428302e5c880c408072a30031e0800e0802e33008f2c806608031f7002068803a0808d9b0090fc80122608e0004acf556400760800dd50037e080f208000350722b4804c0803c5b0289ec8020087f68500009482800836d5b0000cc80da0237d000b208000d301251c8060160734000609600000200907c00060b2270000f602c6a40100080043f0404348224080045d01b0f4804014cc64003e704170002edc63ec00d4,
  0x80031d8592dcc00408004810b23748006916b78000608003df08005770070d50006080003d08001fd151da100123342b4000208024170008488064085fa3b0000f080808ab8700070080064d041eb080080421000046080150508f9dc810e5ab59800540bba1000080800c1100e0608028080019100e010804e0877fe100002480c082e5c4044636371800ccb232b00090696dd001f008062410003908038baeb60003008004c70109c0801008100a30017a0808c04b4a800180809355000cc880700848e8700037880240800683525f30802608001c12406d481720800c8900a68080420a258ab00000c8008080263b0bf2dc803cb4bd04005a0800083376c40800a02666400207c0c1c00c40800251034e54805c080226700b29c801e08046b101627084bc08002f918a4788004080550d001b90800c0802eeb00052880d408024410bd770802e0831edd000264802c06325c007e0484000156080169f00709480d6,
  0x1407f4004e42d0480042028ea4005e0800bcf023358802a08008dd0049bc805008f53ad00004480b80805d4f001d648006080092f34855880ea080091d0220d485f4080088305976c804e141720014404eb58008a080e18900114c804e07c4e8006e0813751000104802a080ef27000878800c11eee0003698ef1c002208000e50120308044080020900bab8800a08022390025bc803e080083306d23880160426cc001a058778008e080c0d700063c806e01f34000302986a0002a14b184006c08005cb00ce2c805201c8f0002a07adfc00683290cc0016043bc000020ceb9c049e68f500019e0808cf300840481b078977c0066080417b0035f8800a60303c00060800959172f38806008053ab002e388024080009701d970809e08135310017bc802e08019c701723880082a7b58017208006f100cf8480260801ebb03d0b8808a0800943220054803c,
  0x80741b00099480b4080095500364484080802a550033f482940802635005ec4800402d684003009ece1b00000c80320802527002618800a07d1fc006010000358721e4802a08005c91be4008068436330000a08013ff007f2c801808000df04d3ac802a02f6e8006206eb6c0016080015b29371880d208062ad0003fc8014bc5b74008e7c02c0000608003139f0834805c080c0f1007f6c802a1d2e8800100945d8002c0814afb0009d0800a08030d1004f14800c087c0c100014480144ddc7c004c0cf594002608003290071688046088630900009c81dc21c46c06280a45ec0014092be400a20807e010003b8804c086976f000060800e08006470132ac802e4987c8005c0801f850063b080360805bfd000634801c6e802c001a2e2608001e080009d740d44802e0803f65001ec0802606e1640052080164f060b7080800800dff001b508034030888002408018d1011ee0800e,
  0x16e70400122ac448001808002d7015e0880040800517003a80800608003470050348012080157d010cb0800608218b1000abc811c0801db3175ab48048027f9401da09db26100000880720801d71003a24817208000a7141f0080ba08002a1d824b4801e08004eb114cf080360801f0f117c9c8038047f9c001016422c00080819f430000a480100802cb30014f480060800d3f00652880262ef0b40048343e94005e080da77002b808072080019944f4cc858a0280280036099f8c001c0826f0b0005ac80660800a7f0051d8803209a96a500001c80280827d61000534817a08a59190000908056578d7400284a759400682f4904004804ae0400ee08019b51e69d88074051f700018080031d385c60801611e83c008c33cd6400f408022e50191dc802408001f3007bb480186af95c00140803ebf00dae4801827d8f4003a08000a7020670800e08003b3007ec480c40800f2902360480bc,
  0xd95098003004a6c8001e0d37fc00160800fb302f7f080380d7b0000040801c551e9e888098080268300083880948560e000d408021b3000a88804c08045ef0005a080720791c4001204aa1802e2080067f1803e481260b6d180074080064960bda080580805dfd007a10802c78162800e2080143b00185485484bd3cc000c0801b6500227c802e059fd00002080085dc7e854806c05ad240022080094d009ff080140812c6b0006088006040f5400460869781000030801a028684002e08005957d29e080303dfbc0004a080b85500086c80480800ae5001574823836c594012c0ce0c400fc097b3b100000c8026b5a230001e08d1dd900001c8058081740100012c800809036c900004c80047aa96c0008155cd400124867580036080501b00920c801008017ff0015fc803608044bd011be0806e08024fb000f2c80e409c07c0004080099b2c9eec856c,
  0x801ea100e4ac80160841a290000c08098080031d026bd0807c07057800de08024c501002c80d20801ba701ace8808aa1e7dc003e01f658007808000ef0752d8802a01c244006c08003cb010b4481a805082c042e05c32000104077c0000208040f7002284803c08127390011cc801e2ec65800120822883000adc8166023238002a08b524002c361f6c003608001bb3a55008078082c1530004f0800a08002230145d48014080fe410049548016100f68002a0803c6b01b4bc80141dce2400460804d8d000660802408002f54455a881500803b1b0127f880740ef3300118080011b04ea20802639604c00ca13d94001f413b93805643cf410004876268000280244b0006c080022300a6688018080518901f1e880081add28002414939000100803835014fd08014b5d1080010aa3a480054033840001225512c0032,
  0x1aca84004e081482b000d688054096210003e080305b00685c805e080006518b598805a08010e7024a44805c0257ec000409fb95f00000c80d20801efd072d20805608e2fd5000014803408001f3131fc48012080345501cae8806e08003b90075bc801c5ba3ac000c08699af00021c80981c2afc001009b55f100000c801e0800649009090800c0ee638001208008bd0424ec80180276240002080193305a980800a0800af300660c805603d7c0000407a11800b008003a100b6a88046681564001e08000970b103081b036cd5002780823ab30004c0804208012b9009e5c801203a50800240801223000dd0806a058d7c00141e607c0070080493d03f33c820a08000b5080027701e06101fa113bf4008a0800305008b58805202ec5c002c2290c4009660d550003c9e65e8000a06639c0018420444007a08006cd005c80803a35d4bc00de080007f080010702ad510032,
  0x1bca8001a0dbc2c001609cd5510000188138080095f07c398801a08005bf01007c800a08005a700924080140803cbf0193e8801ea14244003a080082706bb38800e251204005a04a1e800640fedf0003808004cd0048a080480838767000050801803c8600064514278002640537c0034065c64006e50cdf800c6080b1dd000bfc804608000970b5e308026240bbc03ac0983dc04f40800bb703cb7480043c906c009c08abf0d00006c80180807d1b01299c8014080081506c1cc801c080004708002413aaa0d001808033790004d4801a08012fd02a85080540800fef2a1928804c080277f01bd5080360806ac100066c80bc06664c001608e530900006080322afdc40006080020b02a7108016080396b0029dc801e080a85f00bda8815c08010c9145230805c080dcd3003c38800c080762d001b4080540821b0f00054882945f2bb0050406b2a8002403a0a000061dd6040010,
  0x8764f50000ec801208023f900257080de0854839000194800a080022d04cf20800e080267b0009bc800a38a4b00084292db8004a50678c0018080961f00049480420800529256be080222d6ec400246e76e4004e08206f9000198813208064db00171c801808016a900636c80f80800067033e14816801dd1c004e15c3580034022ce000e4080a74d000498803e09f03fd00001480ea16c32802b8086fcaf000028808a02d614014208003d101f680800827373000700803f91012cf08002060094000a11c2080024080010f06c6908096080009d01b1448018042dd4004208005bf0b1ff080860a47ec002ea5d8a8003208002ef010d6c8034080064d002f94802a080452b003d088030080b11d000258802008013df009b98800a0800f9502580c805a08004eb057f6080060812ff5000174840a08c7a8100004080be045da4018201a9c0002a08042dd001d2480640802861080c648126,
  0x23520002608014d5001cfc810e1765d8001c16ef00002c63d388004e19e6dc0018029d64000605ba9000360800359004edc8162080047f008fe084b408021490089b880260803e77005294802808000f183502c812e09dcc000decfcb5c00fa12fbd0000e080b22d00046c802821e5ec00b40806fb5005f4c802008010e70035d4801e085dfe900014080280808e01008070803208002cf94e83c800426346c001e0a7028001a08000530413fc800c08a3e1100002c80760800d2b279750803208341400042b6a64001a08000b3061c10804648cf24006c55d514003e0afc30029e920c34005a080016f080017b0b63a1003208001a30a3e44809a080017f3f7038801e0808483008e8c80a808027d1009da484700bd62530000048010035604008c080275f0028ac80060801e2b002e18803603a504000a081f3bb000f48806016c7b8003e0815ba100050c8084,
  0xa3ed400d0080153d014afc80480816ae30007ec818e08e240013608065a101815c85f00801f9d004dfc810c0803e0f000924802680443000540b9048000631d17c000cd4fc24003408293e9000114805608000e501efb08006080b7d100130c800408013d9190a1c801e11bc200036095db4000208013f900a490802210ce9c002a0e3e68000208093110043c480ca08000ef27a2c0800808001bb00c3b080304e04d000220801b310032ac802c089eac000a080320902d4208042080013d2700cc8072080315d0262f887a408027c107cd7080ea080962f001df4802a081e0e900007880080800f471e75c8809a08071d100063c801a0800bb9001670802a080303b0117c48048080017f0c2144804c55bf8400360800d0100b2f8801408038e1006bc08030161a20001e786cd4005e080c1ff0001f88006080127d012e94800c0803f59005f348032114520006008217df000760800608fc703000034803a,
  0x80026551b224805a60b9e00076251f64011c082aa5700061480ee08001eb19b360831408002b3020278809601ff340046080b40b001ec08020034a8001900800d69085b6081f408068d101f298805a02f6fc009409ae9c000e0803ea100718080482e9390005a0588c4001c61e2f400302cdfe4002a080055d08005ad006ed1007e0c2eec0006080338300d2d880080800821002c78804c0804289006420801820a8d00020080080f40bf10805e44507400560816255000188806c080210d00097080760800617008f34834a50f17002e2080010d0c925c80460800017080035f1667a100960812509000294802c0800397095854805a0803dbb000a88807e7cf4fc00640809d9700990c804a3c51d00022031734000c40707c002a0384600056c178dc002e144318004e0c08c4000208637bb0000e880420b61d4001c2235cc00240d6df40014,
  0x839e510001e080300343800140080064152a00080040823d4f0001c8804e08658870001a48624080062b050f94800203a3d0007e4520a4000a080001108001a513ce01022e080103f0258cc80660802e39009b28803e08002ab10a18c802408001f3008aa480067bcb38006ab9687400264f6d78000408001e70091e080020807beb00c694804201c9a800360809929002824800608002770220608066086eae30001648046080001d08cf58802a35acfc0080cd5f4c007e080ec5d0038788024080191500ef908058080015d00f2408026080ed4100251c800c8c7c6400dc3bc6c4008a08003472fffd0818e9dd81c016c02f3c4011a08003f500ac6882100828cbb0006a88050080b50f00bb48801c0d7eb000080802c9f014420803608035ef00049480300477d400340823b7900020480b008001eb1bc9dc802e224a9000680cf0a00016022614000c08174d300023480320831f870006888012,
  0x803a2b00d0f4800c043acc0028081297d0003e48026b2d168000c54d010004e83d72400163d4418001408016b5059000805e08004e102d77480140644bc006a080175d0105d88074031f6000400800137478c2082a802ad1002883abb80008251ea240006080cc59006ab080f6080038f01c7c4805a08355d30000908018081183d000660802a08002a1492ce4806e08155b1000f50800410f99800325c54fc0012020720001208832400e40b383c00160800647005d488026026a4c0070080004916be9483f209e9f8002a217a9c02be081b080010080035b0c3ca8809817c678002408030fd00089080360802ddf00afcc80a2226ca00010080007f75a080801818000117c5f3080a81a6100008a08017c9039864802008014cb000f2c801e08005cf04f2708066309004004008021730007a4805a40be70003808000432b19008010,
  0x437c040066082a0e30000c0804208001eb02492480de080333505be008410080031d004ba081ce0800e7d06b1c482be038f3800042de7c0002a080095506c1ec80026fb498001c08000a36c7d70802c080636d000428813e080154900290c800ab0d5e8000c1fc8f0002409ec28002c05baf0003a0802eb700107480480803e1d000f0c800601e78000188f7810002408017b30016f880120800cbb0e8aac806803b1f400d80228d401c201ffa0004808093c700055080900329300012080074b00af1c802a0800329007348800403261000d80f5d0004c822cfb00140943e1000340802cb30008e880300804a8f01252880327252fc0016109a28001e080062300be8c80507433e400f05df494005e100007f79d8e0801e0801ae303cfe480180803ee100dc5c802a080043f010fe0803c08030d100052882661570c4002e02bd400002,
  0x83cd91000234809e082e62500026881360a4025300000c801a08000710800115b697290096080101f10044481fe024eb0038e11d39c001a062d20001808002c500b690800608011a1003b5480960802309014dc880600a7f08002208b4751000024808a08002390800565007b6100060805111002c94805c080076d61565c8018636b8c003a080010107cc38800c0803bd7000f60801e08005810b321480240856be100021c802a063eb800120f119400b60800107025c5880160800f9500437480560800eb71bf3a08046080193100981c811608127790009588768afc7a80072080051502457480600801ab9054d7c801e0337a8004008004eb056148800c080226300c120806e1294cc00280800c9d0f03fc80180a2165f00000c80740e25f4000cd679e4001e0803a5100042880280846aad0002b880081830f80046179ea4000e07dd4000d05014e0001e62eee400240800c89003eac803c1e5694000c,
  0x5e44400088059f700270080047f0247b0817408000fb061c38810408a0c9d0000a0808408586ed000278802a0811167000164801808014b7007a9c8006daa7e800240808321001180803c080058f056068800c082d563000130805208039bb011b2c80541d4c9c0056035768000a89aa8c002c080044300982480a051b07c003c081ca03000624800e02aa18003c081bc350001c0808201a15400da080010708001752a627902ac0a565003288924a0004208004631abf14804a04be08000a0800ae50b5614804208035ef0004508006c8f7cc00620810e1d0003a0802a08020ab066b1480720806ee90097e8801608015910db2048062383288005eb004e4020a080079d045468801e02f3f40080080259309a9c480be080bd950007b08002082cfb100040c80220800065071568800e0800761011bc4800608065ff0031408010080018d0586e0800608000a7041c1c802a7b8c4000320801e2b0028948034,
  0x802501006510805009cf937000010803c1bd408004c177a80000e09105cf00004484d4080314500448c80580800dc93a424480060cae00001408007db5764d88006080378d008a4c809408003b90a79dc8012080063d385680802c6953f80204080e77f004060806c0802e2d000aa881b0080243d00b4c881202db558001008025b10008288024080253d02c4c0806c07a65800182ce488002a52d724001208684cd0000c0804e082d35900021c805a01e690003008179e30009f080382cd7a00028080010dd760d0808c0404c800f4381bd0044408001f300a1b88026080003b06961c806a77bd2800084e038800705fea58003219accc001c87e28c00080800059039bd4803cac0ea4005802765400901e6bc40246140808022e090f2f50000248026080010f03f250804e1ac474000609be377000008801201d4dc001e080023b0072088024,
  0x263cd4004601bc60012e0abe74005a080b5790029b0807605dda4001e08006f1186ac8805004742800a2040544005208049ab003ba082180800b9b02431080b20e6ed4002a087e9c5000168803c080004703b4c0802008021dd003500800a0805d1300042c801acb891800c008001af03f3b8802a1b99bc010e1e473800061446a4000408002bd08008dd00660d00e6ce1cc8005a184c54007e3fda9803f408259c90000f0800c391b480014080d51f0001f0804eb01544009a080013908001d305ed4100183659100006065f64004e028f6800620800943005014806610e71801d833c91800f609a59c001808d301500005481160270e000120800ffd00229c80580801727012894801808006b9c4149c80ce089751f00004080480807dfb000230803402194800140438e000c0080341b037760803608098c9000404801e0802ec30304888064,
  0xa2126c0014082a5c009406e99400060801bc500bd78800c3c47400044156bf800107d82480014080ad05000d10806a04914c0054080029300611480420800161896070813a08004a32dec8c805a0800199028e2882a410ab80017c08000832ca3f8839c08067310084b080ae0803f7902c42c8010080fdc00301762d4005008002951e85dc803c080990d0008ec805a08000b31a6ab8802e08008ef008f64805a0819ce5001788803208010fd0022ac8042083c62f000110800a0803b5901793480360800d03032c1080600800137025c50804243c95c00b4092c44f00003c81d00ab6040030080d4c5001034800a04abb0001e08027e302bf8c80260800fb50aae8882e6080f17b0014c4821c58d93400fc08194e30000e4823a08016eb1ca8f88026080018553ea2c802e4f38300036030fe4001a0539b000060299bc00180800eb700eb0c8034084462300003c802c01ba9c0024,
  0x830b1d00082c801001a754006008000b364c7c480621424000048533ef0002202d5ac012c08311cb0001d483f8085de6300006480300893abb0000ac8036080aeb90002d88006080040f0a0f84800a0800dbd01ce18801a08021d70135348076080023904f9388050080015b5a5f6881380a3ef430000088132b33cec0304050634003c908ebc003001dc7c00020802581016780800ca141580010080110b008c28807808016e50adc2880200a2b71f000008801608009057021a480180dfd340050080632f000314806a0c10c8007208002dd009bac801401f76c00280800e2700a9d4802008100a3000794803c08000b505fa8c80a28477b00096080be0700016c815079c3fc027a0800083080060701b391007e0801a2f16b29483b00bb6dc00f66600b800161c2ec4001e037c80003c080022d0800823007a59004808116ab0003a88012080008b080055102970d00140868e400660952600016,
  0xc67528000a1aef14001208001af07da30801808005cf40e720800608026530b2b84803e0800a850110088016080283f01191c80aa08032cf00186880be08004450151a4801208b21801160812c2f003ca480604cb58400360802a83004820801e0801e25000f34801808018b3004c0c80120812adf003250800a08c7e8300003c81e00805f630084e480f208000e508001af041889009401d3d000321108b40012472f1800423c7c7c01ae08004a90d654880180806265000768802c0f04c0026808003711345b0803c080006502a948805008056830008f880340803631039b708050080149f1220508094214d58002008009597f7498807c0838500038080002905d700805e080115903da4c80da08222cd0000d0812037c5d0011804c4a0003e23662c00601cd7c400063ea4e800040800049bf0670800c08007b506e4d8819405ebb000b20a914c0186d0e0600120037e60009e,
  0x801a2d0a028c80303d327c003050aa340036080621d027ef0803a04c11c00b40800a6300a104802c0801ab1016414804c08005d10526d4801808000a3019a7c811c445ae4002a080b21f001978805a3b7824005a08124b50001408046080064d00adac8020a87e7c0060080624b00da3c80220810645000630804208025270009cc80ae046ad00008409c00009ab0e7ac02e408002c500859c8286080010f0bbc3880f2082ceeb0000f480ca08006fb1b0d80800e080189b0e7a0c808213c56000a40812efb003cf882620800d03002fac809201bfb0000c0800125057d78802802a468003c080af5d006bd0800c08003a1260b68801a04d98c000408011ab00f9cc80080801f0d032834801c08004c700711c8068080023308004b10069750082080052fd163a080388ec1900150080475d00af9084840ac7880020957278004e0801bc50280b4801e08151bd000af0814202a4ec013808052ab00885c801a,
  0x140814003608047cb000b2880020803e1d0538f4800ca3ca54001e135ee0001208005510207ec805a08000d301bff880a204fbf4010011d36c002a0800083036c908018050880001408013070025788024082cfe3000410801602ae1c008c09e6fc00c4080025700cc6c81aa083367d000450818008182cf000b70800205b16c04ea32ec08006605a1a4001e61c470002608005ab005a74801e08008bd45951880184d88f8007e08000710a213c800c5c948c003c05e4d4000a081723d000618805a27be7400180802e1900b2bc80e604a3680030088198008206a35c0044294f14005408016390044e4807246d27000420369bc00100800f0b032eec803c0803e2301ef3c80200823b7b0005e4801c08004ff0cd53c806e0cd8200076ba12fc011ab2c5000066080004708002390ee38d036608001cd94e6188002067e4c02c4,
  0x3565ac006408001c1008a24823c0800e2100173c802201f0800014080455300b9a8804c08012af02a240807408136f900048881f8080016708001f7047439401c08003f5046530802032cd1001360800fa30371c4807403c06400280800265080063d00954d0030083ce3500006c812208007091b171883c099e7c800a2c281d4002a3b9f50009c09f1a8b000008805208000fb0199ec800e0800e8700479880f4080132d11ef5080060c0f0c0012461700001208a7d5300003c8012100002b8db4d8802a08015f7078e4c810e0811ea3000ca880cc0cb1300054080013903fca8801e08005f3045c9c80023b9318001802c6380030081ed6d0002388034087e313000150804423a77800100800af3004638830815bbd8011416f03003100761d000244d79480090080541102a1f88060091ed800080f60f800780944c8000c04bd70008210c9440032080535d00e9988022,
  0xac3ac00460800c41032e80818c0a390800f0379128017404c920006c080016f080017f1d94a9002a096a4d300000c808c434fbc000c08001cd080033d009b6d0030080dd7d0001c480300806d0d003bec802a0800c9d084370813208033eb008aec8460837c54004208000710b8428804408015c1006b00801008f5e0005a08005c900408c800e08016750016908024080023900900880ca60e9c400021b8cf0002a10eea400220822e79000f488050020228002401d5900058d4f4000044191e780040080a5e9000318807e082392d0000b480180803d2d0012548008bfd6d4003c0865b010001dc801c08000650cf3b48036080a6cd0037e080080800829001c30805a09218c0076080c8cf0069f0802a08004eb038a0c804211d048003c46f0e0000613e4ec0050088237b00002c80180fda6c003406d4ac025a08007270037a8804c08e5ef5000030807e672bdc0008,
  0x803bd10202a481ee0a7b0ed00000880e4080010f0d74b0802a376fdc0010ca599c0054080a53b00c71480140800edb1d6f44800601d660003c08007eb003ec8802e3fd8b400540800119057aec800e08664800640800c5f004800802a17f2bc002426a35400201db69400160705d8007408005935d575082d40800067080011b024829032a03e7b40030c42c9c003808021f100586c8028085950f0000fc80380697fc000a0800655d8c510805685f96c001e081acb70007a88126466174007639fab0013e72d74c000c4a207400c6084391f0004b0802c08013bb0032d88010063498003208a28bd00008c808404f2dc00300800d87048cc4800c08027a70027d4804e01b788000c20c36000420801f4b01ff9c805208012232e4e38800211c57c00460854ca10002b88008081c055000938800c0800dcd005bc0804e0802755016e2c8036085cb80096,
  0x66f14001c0841aef0000548012080017508002dd050d49000c021e4000020884c35000034800a0800d2b0b0a788090030948001a9356a4001e08144770000b880542fa3100070051f9000260a04840010080074595271c80a4102ff4013608002ef080033d0107d100d8080094308009c70018c100ba16830c002a080038f373d288020080005908000bf02e719005403db70003c0fe61800b80800593017f28810e40ca1c0164044f6c035e0334c8001804342800320831ced000214801c080001122a43c80ba080118d01f39880140805147001de0801e2c83f4000408004252ae6dc806206ac48002a033f4c00100f987c000208012bf02fc6080b208002650164c480328ef858002408005a701e6708042080008b01b1ac82e208141d90007d880900870ecd000038802e08008bd3fd23c80f00800ac10d452c805036b61400160800cb505dde0803e08098bf000184815025ea1c0118,
  0x802225000b4080080802b3d00077080643e6748002c42287000282aa1400012080038b5457cc80080800c9d003bd48006135c80004209015f90000148028080043f69da3480980807d8f00057480100814999000e1c8096031d10005a0800acf00da1c802c22311400164fc1b8001a08058c10029a480181f00e400ea08000c1032840802e0801093002ff4805a2fb4700164ab1af8028ec8d2bc01c008002a502f6f4829030415400480837f3d0002bc801e08009770164e0807c0800bb70025688012080aa3900033c802403e57400025069780034230a300012acb53400261c05a0003c08006df0b4e4880340792c0002013e800003a12951c006608017cb02d240809808ab3230000d080360818e590008e480460a4a48016e083e5eb00050481c8470bbc003e08200f5000170800a3cf93c023070b0a404380800599006fd4800c,
  0x94e04012c080399100f854802808003c7005a2480780805c3900471c802c43fe74000c01ea6400ca0badf800b01dbc7800165fe86c003e0365800102080016f178c0c80520803cdf03d7b8807e0800bfb18a58480060ffc90006c08015f7004ab880440800a750111708022b991540134ce40c4005208002ab01602080300653400048080605f0029d0818e0800e1d0050a48210557e7c0456080028307f558803a7838c4001a0657e0004c03bbc8006814105800120803b530206e480580803a7903933c802a0807861000390802016c850009001d930000a080011908001250825e5000c0801229003ad480480805117000d7480060800abd13b828803201cd74008808064f7002a24802602e19800160369cc00c20800aab00308882980800bc31048c885960802ec300316c804c08001e701abec8002080007185c78080124537cc000a0208680084,
  0x8002d70087f4801e087e7ab000080805208005c90040a4802609bc679000010802e15aee4002019102c003a08000532dd38080fc04c8d8002a2fa4ec003e0800923251a88800408012fd001dd08108034020007e0811471000f6c81dc27b09c006c210824007e01d5b800d80800fd1031708815408159ad002640817a08c124013e03ce1000fc08057130032b880740804283009c10803408000e901d4488012080280d02d69c800e08019cf002b7880be035dfc0146487ac0000c099728000a05eefc006e080518900048880840800119080082100d0d100be0794f400d2098c7000324372940034080010f03a044800e08003a100ad08808e5d4d64000e08131b3003fd080181927c000600855800004080013905df78802008301810000c880520800a7f0106a480660800aed002778801a351a9c0030b65c1c013636aba802a80b2ce7b00000881aa,
  0x34e858006208005d1003b9c8018398174003ac09c90005a36774c001e08aba0001404d7f80066038c14007c024084002a08002c501ffe080f02dd9800050080b8070029e08108080175d00853083f093155000162ccc7c004e08002ef121e188078451188000c23022000ce080132700166c8084080af4f002aac80966bf93001c87c7b4000401bdd40000c08005a7004f08801a080134908751480829376500048064ce000ba0f1d04005608006cd05c2c080d60804de100596480b0068f6c0012080028d0130f0801c080039716573880b4080ab010008708002294b6c00e287a27800360e0b44002a020da800300757c800a208000c70330b480ba08002691fd9708152147a0c008208002a10287288068080ca7f006e1880660800cb900172c81da6b25c801120803a310021e481700810c6900017c800c,
  0x80006d08001672cfa01006c080119b004b78805003aef800ca6b123402a00ab76cb00000c801a01b58000580f021000b6080554f000ab4800a0801bc5007cb0802a1466c40044080076d1dcdec80760803df3003018800e04073c006a09672cd000018801e71e8cc004a0802c9f000f6881200800925001c48817a12d10c007005f8d4003206e23001ba080e42b0006e48080080040700c1fc800c08012b9007ec48010080392503e43c804a088510002442ca28000a0801f0f0042b480560800cfb062d88802208006f701511480920801c8b14e360831e0def7402e62e9248006c080076d0305408078acabb000020859291000034801c080277705b41c8002092a83d000010802802f3400044236d98002a082383f000284802208316fd000060800c0225d8005a08650e30000b4801808000e5012dd480bc081e1f10000bc807608011d12cfc4082245ab1b800040801525043f50803c,
  0xafe068011415aee00042080009d0800409024cad0028080011505c2ec800c089b2d300002480080807af900841c801c0801c19011b1480963bb5c0005c5da6d8001206a47400180802fab001454809608230bf00008880301605f80036022d8c01300820e9700009c810809bdc6900000c842e092d6e100001081b6080217301de8480340816a090011dc80146586c4001608030e50036a8806c080029304d7f080200a2af230000108010cd2b7000a802754000200800ae70019008004080100f0175f880920803cdd00044c8072080136d00803080120801b73013ab480940801fb501ad9c800c080403f00051c8012080132d2d142880303713b8006e3932b403c02d784c00ac08000d308002cf0b79e504a40809275010974810838b5fc001e080413300d740800218feb40024080048100616c800a0801a17014460800e080125312ed4c803002eb4c003c08054b300c68c80e2080305b0014b88006083c9e300006c804e,
  0xb2e12c001408003550143148016061e9000121039a4002005fe9c01060811fd1000720801233336c003608000e90800241012031020c08002e3021d8883f41518f000182eb36000180271b000c00764d00012080062f00ae8480384982ec004e0800a67bab5c0801c0b4438000e0acc0400100800cc700e7cc803604e960001a081ad77000154834801f8ec000c2d3b0c0042080083f00bb00807c0805bf1003d98802408007e100f540800c405948003015b988006e0800bb700254c80188c0f2c001c08051df00056480ae07d7480018275b08003c0801b7f17400080329aa93c001e080ae4f008ba08214b813e8068483787000060805fcf005934800e118b0800280807bb3000a08803609e58c001a147f280010080152b0075d88074335810005e08009ef002b44805016561c002e1052e80008,
  0x8000292f859080600800097064cb0803806220000780802da1004b5080ee08049df022e6c809608000831f4ef880240f69c0002c080014b098768802a0802f4b0008fc8126146038007605badc02102940b40410032cbc0052048c7800600801307093c78800e08003df03423480340fe0dc000e080ebfd001fe880182e401800240fb6600018080335f008a108010080d9ff000750803208003b3008384805208001cf110d78801e080015b224a848066bfa3c0000208006c5003134803a080443b0050b882600814dc70012e8803408000ad563b2080aa58d6fc0030a495ac045a080199302ab5880da08050b7000d1c810e038a38000c0800ec3004130803c080e575005f68801c080028d007e608026742ffc002803b13c0012bdc420003c7af8980066080fb8f004524802002ece40082029208015e87c39400a8080dbf7000e24800a5eb528008a,
  0x26d78002008002a53c9f88805408008f9012b8081da2bcc7c006a0e6fb8002408139eb0004b08032080003b0800209410a6500be182a9000de052adc00420df0b0005a028644002408002a515e0c48012020b50003808009254661008178061b90008608df52b00002c808271880000600546c0000e143a1c00220801df9027ea0803203c854002e08009a30067e0803608004250796d480de08005296f856880329fbfcc05041d104c000a080044f1315f8804a080064d00b044802808020ef0082ec80020804e3d001af0803a3a263c0008080285b008b24802a01f7d8005208009e30078fc8024021ad4015e0ea97003c426eb7800440815b77001c0080a8069230003408008c30021a880020cbeac001c020c7c003e08022b70007908046941364000601afb80012080082702c7b4806613a9e800325f14b4003a,
  0x80229d017d44811e138d68035c085ebf1000040801c080063d01a3b8802abe92b4001a0af00000640bc3b8000e02288c00c4090e34f00003c802c0800ffb009fd4801c09b82f900000c801408030c7057b54802e080010d08003df019981003c3e77f8001408018eb010420809ac4b00c00b65407c0002203b67c003210a2a800180800517034108801202374401186807cc00a4d5151c0226168180014608006f1002044802a098320001c081092b0016f88002080204d003484803a080002f0800139153ab100a2b243ac000c08058730025ec803808000c1080010101f415004e08002410f2d68808804a478001804ddd8009c46ab5000fe6d342402da0260a000e008009e30b19a080580e5a1000ae0432cc000e0802527001078800c081ca7b000e6080120801b59031c24809a080b62900295880aa11c384003c0802c690172cc801c0800409029964804e,
  0x81fc15000e048420080083309e55c82dc55497c0098080005308006d905f92d00420800dcd0025d0806609288c100001c809c26ea2c001027e184000e6b96900018096d40001008003fd00bbe0800208024dd111fac812c08e64b90000148058080c0b30030e48006080e34d000af88014151e200028080085d00ef70800e12c4fc0004039da4006c01a70c000e08000c108002770f63b9006a24732c0036087558014007209802ac080fabb0036a083061a2e14001e03ac48010c100002f809d00823c17ead800060e648c00160800515005910801e082139d0005648020080648d0178b480100802d6500d62c8006080004917ffb8801e08008c305700c801808036230024e4803c080d4e700027c800623a88800240807fed002490804e080071f109cd4803e05c96800220804b5902544c801e08007e121aa88800ed8a19c00b80d06d400240ace7bd00000c804830e4cc0260,
  0x3b42800100803d970005e8804204b02400540cdfbc00243c1e54001a0387200004080007111f748808c17f60000043d732800503bc6980022080015105e64480480800b9900728480bc0d2ebc00120800955001f18801c0b8230009c083cedb00031880140813cb5000470801eb1f284000a080031d75ed00806e080100f0c1b5c806c0807bc001c08223e700021c80e4080108736471c8020080026508002ab01a11d008a080465d004bf8802a08032d1020ddc85da252210004a08031ff000b74802a0800a93051c2881da081fce70000f4807007e93c00020826a9b000bb080d02744d0007a0804c01000fa4802a0770a8000a081c6f7001074801201bcf0003e08542e700002c80180898d5b000034800408005090bd57c8042039d680018b2bc48000202d11c0046081d8270005e8806208eca2b00001c8042035b90004008018b90096908030209c7000ea,
  0x800f59040e8480680818f6d0007dc80228593200036080215f00171c80c67511880032080044f04a95c800c0869bcb0000ec800a0802291001ae88062036614003c48b0d4005208149c50004c880c6080016f080086900aadd000808046c70121dc8024086a5b9000164806ab322c00116083b8f100005c813c0801aff0ebd9481200800d4f0589d4823008066730089b480d008003df01c6ec80f2044938000c263920003c02e2f80040095c88004a035704019010bec400200801021310214805807a16c00080505640030086d28f00004480229fe910010a80e304000608010250ef87080042afe580024080ffef0002a0801a01f61c0040174384001a08003a1db779884420800f0700236483a447e96c002e0803277003090802008065e3001450803a59a24c003653ebf0006008000ad020730802a08039eb02f184801208007571d3fe88024a5d7700044,
  0x501c20000a0800935004c2c803208010c107b9588058086bd710001f880fe139984008801bf8400662914e00044269618002a0805e07011cec8028080545500030c808403de2400b40db42c005010e23c002a779b90001204912c004e0800fd30ce7708072080351708bab480040800eb71e6fb4802002ed24002a0937f0006c1b8cf80028080def5003138807a08f577f00002c809403ef94015e080457f01171080460800d3d007cec803001a01c00740800e8700b7dc82ca08054f701b4d882dc0e2a900034080025900b088801e080088300f0fc801e080689f001710806e0820add0005fc802412dd440064080027700753c80140392bc00180800be9015dac81aa0af318002208001e701830c80660de3180038086ef9300002880640802597006db08030023610002a0800b9b39123c80540800c6d0b180482e806c72c003c08651fb0000cc800c,
  0x80510b004fe4804cc4df7c0042080001f0b371880f8081debd0000f8807045d4b8000e08033250086848010023a3c000208016070778888060080036d205b288016057c9c002a05cd4800140817d97000d30801607f7dc0062080d17d0001a08034100004f0c3fd8805608013f30100548036080bfa1000da080b803597000064c122c0008080041946bb2c80340801ec719e08480a8080b311000a2c809612fa5000e408000a31f28b881761d986c02520922880504071ad0000c08009f50dac08803c0d1e40002e028104002a536550005c0d5e68002408037a90018b08078080002b08002330c2f610096080024101e2bc800a1ba620008a031c1400060831b950009c0801808023a702e350801803b460002608021dd001414800404c014008a080b7910001f8800608024a107a4b4802008001bb008e1c812a080e6f300145880360801139004014859c0254fc002a,
  0x1eedc003ca0617c00120800371008340802c08cb87b000098800a0800bcb00176480061123f800020806c9100fa9c8088051bc400200b1b0c000c08a62c0088048f2400ea08317fb000228807a0807bb3000224800408032f306474c800608015970032d0809e19723400882afb7c002408007cf00f05480aa0854931000128803a0800f5b46c80c800c080074b27aa34802408004930102fc80180801f850084b4808a080cde5000e7080d4080303b09fbd885b80800c9d00f96880ae08119e9001904802408058ff0010b480340800fa700d67480180eb9a400c2080812f000268805a080009508001b1029435005a0801f1b0007f08022080015b16f8cc8032080013d01aca88076113064000201cc88001613eabc003635be000006080d0cd003b7c80246c22bc000e0802db30661f080040845f0d0000d8800e08f4dc013633ff0000020f755c03160801f4b02127080120805cd7015b348344,
  0x78637c0238080358f0052ec81aa08024290b008880b00851fc10000b88036229544000609f9597000010801008003c70298b080320801d71020044800c080007f0a111480101a1324005c33f6bc002808000a702a51c801e031a100242242d440016080004f136c80801e0800551033c848090088f44006808008bf001c4c80820800043044550823c0800b479887a8821a080116f4d4174810403742c002e0801b2f0081c080320803b7b0017ec801c0801f490805ec804e08004e1008598800210ffac000c080044502e7cc802208002d71e54a8802a060a2c001e0880bf3000078802a08001eb08006830091d5000609d4ccb00001880681a19c8009c08071210023308048080019900f0a08046b83b0c002001e914004e05bb5807ec221560001008059e3002dc0807e1d22fc008437110c001a060d48002808001a5009e28801a0877f9900002c806a080092b0287d0800808008bd0813a08022,
  0x80089f00791480aa0811d350001a0808208700a500009c8008080035f080051500595d00100800a1300840c807404898c009408002b331eec480120b3448007a080038b02de3c802808043b500329480060801ab102f7a8809c6279f00042501cfc000e0802f75001370801210e8cc003408000c75066dc802403008400fe2ad9c0010808006491ea670827c0ae84d3000008801899476800465887a4002a021e58007208000c16b298c853c0801de10a7e9c8058263cf4003e080207705dc2080467ce20400180812c8f000f9c8024080098f001bb4801208030df03643880260a8944003cace89c001c084decf0000fc8020bfa734000a080094f007968809675e25c0012080260b0007388002106c4c00965f0d980016651da402a80802fcf032ef48006080844100da60805a080664700817c802a08f45800280511f8002c08005577e2e10804038d9900092,
  0x8301370003b880c6083c65500005c80160800139112410801206144c0084dce69c0012080061f142020803c08002e3006ee88006080015106948c801a2173a800e20855ea90000b482828e476000600544e0001a09c418300001c800408135590016d480aa0425f00082b735c400020805107002e1880220759e4000808ecb7900002c808208008ef02ea7080a21182fc0042039468004a97748c0030080d343008b94801e060b9800961a1dc400069721400028080175d06981080480802f2901f4a080089200f000ae081ae9d000184801219825004c61675bc003e319eb802d608031b100b20c80220812641001038803c09036000060800c4100623480b6026c380078089948006c0800097080017b0195a100188d79f0003c05c498002e2d7ecc003e080026570f7208006080568d000814800402327400020225f8000a,
  0x6cf540068081737500010c8118080380502652c802411fa9c00d2080038b03682880f8080565d0167f880300800dff0043a8803a081278b0018b4800208d78e100005081241109e800b6087c04000a080205f0ea91880420a5f3c0014080035565011c806c0801ec702608c800c0a026c1000014801808004070050548030080049d6da444804cd580ac01807b5b5c027c08003e50109ec816a17270800ca2f114400b608095b1003668802e080001d08000b507fbfd003c04950c0002080011b1bc28080661d38e4009a081050500018080ce2c91d4003c07e6c401bc139e5c00ac08003cb31a13c80321294b8002a080004319ce5c80e403230c0036262b1000280278a000b4539ef800081028d8000608016ed000a04808e080013d00b7c080360800e3b004b54800608000e50d72f880ea01fb9c00542b10ac043408175a30001e4800440773c001a,
  0x3a4c8001c9fe370003c08cbdaf000018800c0e4a80006c0804ec10011b88030023208000e083313d0006dc800a0801a1100c408800e0800a990074bc80348ec1dc00320804bbb002f30806c0802861000e788018080230b003e4880a808122110001b885e0323a180050080170901f6e880040266700018080730301014080560800907001e94809a043fe00044418d68007605f25c00ba2928a800120aebf40060080b141000264806808005d10041d480a00800805173ea480d402b7240010080035b037e248026081a533000c50805a07604c000c08000bf01ab1c8018094c6c001e0800d872e863880760800f590176f4806e08091330040f080280800481aaa2a080480431d0009604c0ec00140800a7f0019fc821a127bd8013401b26000ee080ac5b0002dc81f4059ef40096064db0002a0801a2303730c803c08011c30049fc803408004b1a20aa4800c,
  0x1bf940444084a5af000074802e0894d803ae081831f00288c800e25aec000600800713d8680080540e3ed80036080671f005b24808e0804b1f008430800cb36718000c080082705fa60800e6da5e40052080009d60dce08048b1759000300231900018083e4cd0000c0801808002a1019e90803e0802c8703e8dc80a0505d34010402948c005e08334390003f080187289a0000208064f9007ea4800c2cddfc0042393740041408004cf2c36c8808a092166d000014808e080050300b1d88056044c2c000403e754003008043eb004ca480680e4364010c07374c003e0803bb900053081d4547528002808019c7005f88800c751c20005a0720540014080739f00abbc80100801bf700c9cc806c080eb39000c84802a1b1ae800684f19f80130083452500004880f008055f3002bf880c808016e500cb0882fa0376540022080002b0800175057ea1008c,
  0xdf648006a08f8d40090080030506ee448024b51844001823327402880b3d6c01bc370efc004e08002ab7a7d98811408002e3dab680809203018400c6080606b001e10806468563800b4080018d0832e080f608143450023948200080973700733c80180c5ca1f0000048042080006b080061f05a50100360800acf1b9cec8030080146f01b934807020a90c002c025b94002aa0935800481a91f8008808000e30278e88098080007115aec88370080046900b56881ce0808249001e9c808c025d5c0006080006d027f08802a3efc24001c080921500e91c801406649c001610abf8002c24eb00004e080491f00c5a4808808003f10204b480240800493019fec802c0c940ab00000480960205780060080040902b0d8803a9acd7c000c044c34004a0803bd1000e4880240808db500ea208024080020b094958802202d78c0030077814012e050d38007e,
  0x80187d2036d08072be16ac0038461a1400060800d03024710801c20bc9800021b7e64002e08002e701c63880685ee788001c098bb000140898b6d000098804e0800425005bcc80404afd0c0024150fcc004a3512f00028134ee0003c0806053008e98805a080071f01608c802c0ccc24f000004801e080038b00976080042940d800387e2e880016080008b1e486c80c6080650b000e708006c2d1ec0050288f7400103b1dd40044ba6fec01e6094fdf1000010867808008cb00eba081440810f61001a9880220809539001614800208067510135b0800c0800d69011a38804c0af260000e0856c2300005c80520c50a00014140ab800400f53b80060b13be8008a02b6d40030081666d00030c8032022a600058dbe9100068080158f0144e0800a0801a4d0010d4805c0809221000734800410009f7006b4c802a0800013080009d0f29b90020,
  0xf066000480864a2900009080329688fc002e4ddff001d034c730027c34e0b8003406fff0002408af0970000a8801803d69800920b11b40024081553f0002fc80109f287400f208016a9026ab88132636b74002208244030002408024094068003e080138b00c134801684cdb000bc01ecf8000a087a68700003c80965d7cf800484c012800261075fc0082080005326c5c880f81a0df800640809ef500018085ae08007cf02726c800a0bbd7000200969e61000010800408002650a1118804a0823de50000ec8048020c44005408003713f2d9480400817a3700024c800c5b3a04003c0800823047dcc809008043ed00b01c8024080c70700135c80a40801c09000b5c8022080101f002d1880440803145029f908028042360002c047ed800729de42400361dab38050a7f8c4c03f006d18c002808001151d51dc8012,
  0x15a74800e8080013700eb08801a0801d5d05501c800c0312f400460801e4d0268e0802a08035ef011d248012080146b04e31880020804c0d00cbe4802a027a70006002cbf000842830b800308aea080066080700f000b8481860801e8f00fb3080060828ebb00070c803c5ab23c000617ec4000820806dc300590481ac02cfd4011a0a95d0047a08000e90b7b9c80700803635061f5c80244f74e400240805cdd00050480360821cdd000720800208017d503d414804004bdbc001808036ad0035f4804203ade800240c26a00224080416500aa08806408065b900c6908060096437d00003080260802c5901726c8012081d2ff001720800a080083f0050dc80446609740018752e1c005a0803d3f0047608016028d64004e169b78006201eba400d204ac9002da0800e090048e48020080f7f10054dc8042158798002e08010211cc68c801a2180680124,
  0x8092d5002fc8803c030b0000820311ac01703d5fc402a00800b93033d0c80100812037000dd48080080116300349c801e0800b5d01198080420805db9000a6c802e08001f71564e0800c080363700130880120867cc005408091c9000f54800603efd0003c08029bf0016f88018080082900337880120801867008cc4807e08034a50050b8803804a78800460800a8b015f6c808a740628003c08000530316e0823c040b58015a0800af1009f9c804e080038b4fba3880020801d9500af648046dd9e38001408580090000a080040ec11800420800c07003f0c80cc080009d0abbdc80060800fef01e0f08426081018700134480020800e09080fe080240802b130010188094080266500db30807e031d04007e080038f00dbd8802001c198002a2064ac000a08006b900e850802608004696643848042080032908004b1006381008408000e301b14880d2062b4c0016776b98005a080039700bb2c805a09384000bc,
  0x800b112ea3dc8026080b2f90021b0804208529e7000344807268f7580016080015d40e1bc803606dc5000240cd0f8005614394402be080011506cee083b402898802ee08006df284ca4802a1666e8003c080a723000a9080301991f00040080105101af10802622fffc000642cde80040093fbdd000018800619b4d4000c08033a3032e7480200800eef001714801c0805d1700e754802a080010709b148803e08005150101ec80c4080f77900030c802a08001b1449e5080420800dff222774801808015f70d7f0480da081314d0020a88226049a34017c08003c738ded484e45030c40042080215b007c0880023232b4001806be6c001c5350bc00026eb508005e021ce40006080775f00a1a0801808000e5080023904f591001e080cf190004448002201bb00012663374000403dc2c00501c02ec004e080002f95af8880a0057af80036040e540032,
  0x8019a90f868c8130080038b005a54808c080123100115c80969009e0001c08010210998b886d8082bd0f0000a8801a08015b50029d4802e080008908000bf845bc9002408028d5009f6080486bf73000200901429000010802453c8480040080033b24aff8802c08819550000d0800a085025b0003b48018080010103669c80120800293005b68802c335f50001e0801f5102d8148076080064986e99880120310ec004a909f50001256779c001684bdc00024535098012608027c10009cc809c03ac140002ca435000580800067123cc0807808012bf08e53084640298e804a212ab2400020804bad01ed40802a0757540004258e04000e04ea58003c3808f0005a08018df116864800a08000c108002090297d90044325280003a0801bd100e97c802cda7a54001c5da9bc002c0802273026684800a0803a1501abb08012081012d0006b480124896a8002a985974000c,
  0x2c72c003c0801727001504807008016af1215cc8008062174001608003ad004368801e0800167080021d0ad4550030073b54001408001b10167ec80540800f4f136cac80062e3ba0001c0800133012fa880540800907156600800230e6a400760a21b000740802da1027d18813802442802c4322bb00444080017509f358803a0802d1d000e7c803808058d50008e4801c189aec00245f6e2c003e080833f00b068801c080062b02199080180800b7b111060802403a218000e710bfc002a080b91d0074d880040801d75001b608020080142f009920805a08003e501acfc800a3a2e88001807d358003c08028bd067b3081040800397985da880185b2f68002208007c310d964800836a40c00160800bcf19681880420821dbb000084800218000058d6cb080400800d210a2cf080e60802bcd00d16c803608016750026f880ac0800e3b02346080500814b330019008076093ef2b00000c806601fba80062,
  0x2cfbbc000c02a24c0002036850002e086eec00180cf0fc001208085d30005a0805c08036e900042880a60802fa505691c8068a52cbc027c21f5bc012c03d7bc00c00bb6ac001208000e508001c90149690216081c4ab0002fc812c01e9d4011ace27200010080006104344080480886b79000030807a028d3c009a0253f8000608014cb023cdc8014080631d00064c804609becbf000018806808002597771e88088105be80030089d307000018800c080144502061080320808131000d94805a075388000480c430000c080007f0281b880180800683005c888012089b9c3000024800c033e4c00240803e770005648014080024110bc7480400805bc900f14480420c5d78046414707001a808002230266408014087cc5500005880be0802b27023a9c81940813d05001ec481740800d5502a80c802e0801b910d5570806c08001e704f0f8802a087669d00003c8078080016f080028300a5b50014,
  0x800e7d0179ac80140814add00014c80341b093c000e0803bcb001cd88010202518002408000b5ab3e70800808007cdd250c0806a06f60c005a0813157000e2880140f1850026a094bac003408003551a271c80302a4a64009c0646140054357bc401740ff69c008a08020fb0f5448827803917801fe01fd3c008a08019fd00164880240800a2120c410800402eb78002a28bccc0030080250706738c803008021af11718c80200803bff00aacc804e080215f062ae8801c0805a1702be6080241f77a800087e57f80084780740029a07b2140270da8a0c0004080b9390054b4803c08015833523bc80484a946c007208023a7001098803808002ddbc4a588046bab72404320800305d96fc880060800d8b5125d4803e08134350006b0802e0b79cc003608017b9000dc88002061264005e0f7908000208015cd02e2d4806c0800fad001d0c80a0,
  0x8006f100342080500aae4000ca0800c25013344802611782000220811b15000da48032080010f14fd28803499939001340802ccb000778843e0808f45000ed4802a023438000a08000e519be6480120920a0008408288af000078805401af7000080800137080017f0b07e100b208000b523a384802c0804645034cf4804e080134f275f08801c080010d43b750801e0229d4002c01adf4005a631a08036a8f2074000e04f3b8004608008297cf0bc8032c7f3e8005808018671a92f8802a0800e3b0101c4812e031f7803882afc78006608b68c00124cc6c8000c73d070001e06cda4001408051b9006914800c080864d0002fc804c3a215c0002070238003a0800eef002acc808c0800757020d2c807018ab3c011008016f701be84835a080285d002828801608046d5004adc8014c70edc0070ade8240086080770500150880ba06084401c0,
  0x1c5b0000609233c00220824ac9000120801205ba04006c08019ab000b64805c081ebcb001964801c080af130088148092080cf7d000c10803c021cb8000a33f1d4005409ce0c700000c804a4402e8059e8e97ac00080c6d1c001808002e707195c803a08000710254b8803208009430072ec807808097c3005d5c802a0ac5b0007e0800dd305a8ec8054061ec4014a6ff2a8005208b6239000084801e08201d70013088006085c9b700012c80969d6f20003c08019b1011c8880120800e1700d914805c08012b500afb4800a081d0800500803be102efb8803c0c9860001c07d7780054c14e8000f2559d1400a608006836351f080181cffe000b003b240014e08019150cf75c804ea3bfa800e40801ca316d640831a1f8d4c001e08002930ac750800a1f3b24000e08003f10050e0800a0e1c3c0036080055152de20805a1b5e140006,
  0x5ab43c01f4205e04001208065ad0002c0802808007f70073b0803208006a1007cac80460a5d80000e2da16c01de4e25c802a20835f770005bc80e40407fc0076080002508001b7971a310072080314b02e7dc809e447cb0004837d9000004080ff49000c4880720800371080043f00b4fd001e124128002026e438004e34106c00281f6a7c0096036a80002008007370087408006360cf400e83fbe140020130e04009a0803551003db0800e08019a30092e480a602770800b40807e350094e080c892b450004c08031ed000b8880bc3ca180012468650800e409c990048e08020470027ac802208011470239d080ce08257b90005e48070080011542192c801208005bf0c2d908032b525bc001602a120002a031cec002408000e3023b14803808006491a394480b402475400b2082cc800260801d21073f6480180800dc714513c804e,
  0x802fab0424a480b02cffec002a171da0000c0ae4f630000088028036528005a30b54400180806d7b0004148056368638009c08012cd010e5080ac08004c76e53f8806e0802e0d00e3b4806a10000299cefb88194080082902690081d803c8d00078080179521b46080361cdc7c001a080032b0081408096083365f000074804610b07800ae1172940038080199702074480240802527044f848028085494005410e9e400f60812f8f003ed0800201be5c00482bfde400a608003df0f0c308090085b799000030813a080094900e1ec8016be1c700078080031d185880805a080004f08000a70af8fd000e6bc6b000a80f6320001e0370fc017a634570005404ef88023e080dc3900081c80140c97b40070080013d01e294800209530001060229bc001808009777e051c805c0534bc00220c5898000608087590026ac802a226a58004e,
  0xb03c4005c940a5400340800bc30045fc802c08284e10005a4808208070390027c085ea4369cc006a056328005620965c000a08ee013000018800e08458c000408b2fc00d411197400580806427007104809e08348c70000a0803a08029bf0131ac8006080023b00ace080fe08035e70062e4802e080224f1398d880e4023700003c15e778002a0802f75011cac80142eb82400120803a1f003ad880660aa7c400360806b05006610800a081219f0020c4801a7248c8006c03cd9000a804664000ae07f4d4003a12765004fe080e29d000294823a080006712de0080aa13072c004836a1d400340800a7b001fd4801208d8535000030805c02f03800300b758f9000008804808036af0005988018083f2e30005388046080118100351c800e0801ec500199080c6086158b00010480480c82221000004800c0d9cac0042080015b14fd98801c08017e90061208006,
  0x8385ab000580801808032f9004130807e0800d13599b1c81080870d4039a0800f310078f08156080059572d3d482b24c17000008052b70005a0801eef0015f4801608005270052b080143ff7e80060716c78002a0a24f400340809bdd000444808a490ea8003208007ed1ffc0c801c08057470003e4803205c1b800a6081cab300027c80540800a6f03a26c803e083338005e080199305adec809c0802a6b003714805402b8e4000e172d50004229855c009422727400140805fd5000ebc801601cb30018e05ba8c03960800a1f06cea8809aa1c484008608c7cdf0000388034080111520db4081d60f1a540030080026b0444748004064ac40002025448004223df340052109b00002a080064100ff84804a07c0b800d602f7cc00240ef514006e631fb800480a34a800160808cab00105c802408045410005948084,
  0x8047a5020394800607d940002008019cf004600801e082368d001144801e1f00b800300800d0f018328804008000ef08001f7026149004208082df000ccc801806720c0066080013337d71881fe08001cd00f60c8012313ea8001e080020b00840c80080dcab400520804243012288808c08079af00110080060d042400ac08001510ae9fc805a0eaa380044080025101f060802830add00096080010108001d303f9fd014608014cb00f2388036080006703457c80360ef7800258080c763000bf083820806791002b5c80320800c830011f880fa081fa6b000384800208000d3017bd0804c08ebb350000188036080669b0018b480480806b870003e48014d925cc0018080758901296480a008099cd00123c80061ad198001e08a924000e0800e4b0023e0800479d508002402ded00092688a5401300e02bc00900ceafc003212692800160800f473fcf84803c5bcbb4001e080062b2c74f88014,
  0x80443b0009f080600801aa7001410801808b26001940800c310c22588100ae2f88033e08010a50028e48034080048b02bc8c8054080008b080035502e68d001408c57d7000044802e080018d062868800e0800f5918de8c801008002230198fc805a08003592aa0f881ec0800683289e60818608010b102f1cc804e08001bb01c9088036217674003208997800300a0a2cf000008801e2e627c00520841b990002b8804a080007f01e7b4800a0c7980002008028ed00fdc080360b3c84001e08026290025d8809008170ff0005d880726b6114036c08111470022e480180808cf30024bc837c035e1400c20800e17300130800c080089f0020a880288384e8001808001af08004cd01f2d900864f2a4c000a082bd3f0000a88056083f07d0002fc800a76f60800300802fdb000b58802a4169c40056081edeb0000c8807808852c100011880728b5a7c00883c30840002123830003c0629980010256a580036,
  0xab1340004080224b0009e48042080b58d00208880328616d4000a081061f002f10806e0c20d4000a0801931006d80808c0800125038f48801e081095b0007048064082fd49000054800608c04d3000078803608bb6c004e1163100014081bff7001e888052080247f01383c80b0096fd51000014817e7b2838007a300b6c00587dd504002608005bf015568800a0800071080042d0896ad009e100003d3ee558805a080e42b00103c848a080122b0014a080441d04f80046080a47500a8548018080bd0d00048c8066080c3e9002b50806208001b1187d44800a08011810ec05880060fe874002c0809401000d548070080004703fdec8038080018500b5f4827403162c000e610b80000a0594b40032080059500a798801c080ab11000a50806e08008e90051a4801e56d9e800c00803e2f00117880c00803cdf0009e880120c8c0c001e0806e890007e8801c080003d0800067094b61004e510dbc0024080f223000c9c8036,
  0x8002cf00c300801e20dd5c009e06ecd80034c0daa00012056c640014083d0c900005c80d208031f7019df0805e081fe4f000144803e719db800a0080230300af08807e0812247000294803208939cb00002882bc023820000c0800151020f88803839d3a80052080018d04e3cc823c01b31c00a608378fd0003908090080007f06b610802a080157d001b3c801208ecfe100001880260950ec00760dc6200078082894b0003f080e603298c0114080026501cd4480041ae5e4002008027e3007864802a6af0a00046230c64012c0c12cc0066080051b4e7cb08044080166f0042e8800a1800007872e448014083649f00004c801c01d2a400083217e4002202a42000621824dc00520d89d80120585048035608005ab0f53bc8010080568301395c802604d9200010080014b00cb40803810000651202f080d2113f8c037827a4740024,
  0x818f950006a882b23ffb04002a081f9070006908020080f91100049080c089fd100126096f70900001c82943a57540010044a5400420800e1d005f288068080a56d0006288006080c59f00508c801608da455000030804206c24c00420801f6703280880621dccb400a603f4680002082f4410000dc808408004934bd88c802a08002d7214618801c28bba00062080228500489482640800c9d01425480ca08033d3000600803001d16000060800509007584801a083bbbd0003e0803a09325f300000c80c031caac0218513f7401240c0a5c03c2083589d0000b0802842e22000380aebf0000a8fffac002a08fe3810000188038040f58000408001bb093450802608011450011bc800409db32700000c804e24ab60004e080010709ae84802c09a3f3b00001c81020a77d3f000008803008008153a10d88148099b580056046c34005a0e90d80022080724002a,
  0x8008db194c98806ac9d5fc000e082aea500035880e403d31000180819991001a60813c08003c700868880e608011690030d480ca1781b8000c0800971002d9080920801a87000d0c804008054190090e4808c5bda44016c630f6c024610b5d0001e08611f300003c805a334aa000540800577077898804a08000df04d084801e08000b510c528801e080043f4beda480b4080df73000e3c80420200c0001008000a308000adcc1e6100360804c1b000e1c80380800dbd29e924800a080003d088ef0801208e0ec0126555fc000d40841f8f00021881da668d2c00b416f5d4004898c7f400289b3f3400e60800371ab0d108084080c23f000c8880060802239003454805208004457799588084080decd000f30805a080bfe3002e8c80e6088b5230000d08010605af0009608000e508000e90507250056080319f002608804e147c4400100836d790000fc801a080170f005ae880640803be100e46080960594cc0126,
  0x80947b00083c81c21aacf800460819edf00060c80060801a69019bf0807208002a11956b48030080050902010c800e18af9000040800af1071358804a039b74005a9e3b0000ac10bb28006c08000132604f0808c56e6d800781f2308000a090d1400024441f0003c08011e70af828810c0691200278b6b09000f4028458000e91c52c001608009f7230d008006c60ffc000e08007271584b88004080bd59003630802008027550e867080ae0801cc900a114809c0800cfb01dc54810611091000141c21a8002808001d32887f8808428413000f67b528c012208004c71eb54082be082f5010002b480100801529010e0c801e08baad500004880981ee2b800542cdf70010208001c119c94c80061bdd80001607388400a20800d3f01371080480801a930b0e80804208007edc73cec800e080280707bce080820800493005fac81bc080e9a1000204800e,
  0x8018d10d409c80d20804e670117d080fc08005d500e9488126140c5400c6040a8000a008001df2cebc0820a0800a31784e6c80181b23ac00360c59700024080107906fb28804273efe4001e080251900aa58806c08008e100c4b0807e4cc92c001e080102503e778805008022e1005c78801808000433398788006080030500a22c801e080006d07ca20808e0808495010a7c809008009591d25b4833802d96401ae2a54a80018021a08003e0213ec006008008f91d95ac80b41d09840004089ed4003208002e31bd3a8801808009352258d8805a0808c2700247480820808911000b70802c494038004c08001d301f5c080fe0e685402323e74e000921b8744005208000bf83d6d880c608010a51cb18c807a0a0777500000880100800ed10cfd0880320809c7f00b59c801008023330b4684802608c7a0f0000988066039a2400dc2e84ec0056080178d00dc2880ac080112739cc6080aa,
  0x80ea2f000100801608007790201e48366080083f031ab88036080013901ee1c84b208002a50fb2e8800a3c9bdc003c3c1e3c00080881c4100004c801e3c9e60010818fdf000ca2b647c000e01b7a00034548058001201b6e400743170fc0018080377f012d4c805a0803bc300240880160800a13004b3c80ae0417c0001a0800b29001cfc8046176100002c08000e91c0028806008002ab016e6880b4327f8000f4080006106e47880ae0803a51000c3c81c80801e13000edc80fe9aa59000063e34f40036081fd870001d8805e96de3c000608021410d5c30805c088e86100002881ae08000ef059a24821208018b31bd7f8821a01d184006e080024b08006fb00b969000610ddac000a080bfd5002bc880260b8c5e5000004800a08b781b000018804e0800755664dc4801801a6dc0018088624900009c80f201d58801d801ddd800060800c895ab37c802c03d18c0060,
  0xbca54c00020803b9f000908808a08001fd041efc80780801997008b7c800631368800e20800ddb6f68ac801e8743380030d5cf18002a080055d008f9480680800a49002c5c80180844c890001348012020080001cbe79e80014030620000608013d5000d1c8012a7f150003c08244bb0000b882280713f80294080082703a60080fa08006ad048984803c081449100141c804a0800d1309f500805e08431dd00036c804e0800eb14b4d58800c089a271000030804e04070400bc277b6400de080d5b9001f4081d8055b300032080585d00112c80de091b71700001080400800199085530800609e8d40006330c4800260832ffb0000c4800a0ef478003242731c001002b2cc0074080039700b284801608006d902f9a0800836e1100004080059567600880b00800d010015b8801c080015d26ea70806808005a703e860801c0802c57001428801e08033350155048096080127d0083408020,
  0x80022d08002930094a5001e080928d00e250801e08c56fb000084803e03b7b800340233d0001a0800581035134801e080343703f2e08004082487b0004c8806c028c80002a086ce59000114804407e2fc000a08002690ccab0808c0813199000118827608003b90310c4818005069c000a2be8880086080ce51003ac480100829ebb000084805a4a8398017c5c0aa00364080520900904880420800301164c94806608000292b2ac8801202033400143a89d400487a96bc0084020eb400be1a1f18002acacfd400060803e29000ca88008080062f026158802836d6c8003212835c000608026ef0b774880281a0448009e08000b38ac6bc806a081e8d50002b880200801271275218802808009710b029880900e245800540807c00032080103f001dfc802ea7f28000d2d14324034424205c032e777498009c08000c5080015b02b5c1000c5a2658001e,
  0x83faff0001d8802e080ace10003548002458eb8004e08035bf07148c80160805e39000690800c415638000c555c60001808046c90147f080c00800059031830800814f7a0002408199450001e8801c0802c2300c1e080840800853013ea8804a0805c1d00595c80fa0801acf01f0b080de0800883039a44808639bfd801360800d0313f554801250ddf804fe08006df002c4c80c0088e9c00483f73140038080089f0a48e4801204ce38010606cd2c00720455b80026083ffbf00004c801e0800b1b10fb20800c08004bd00d4c88004080018d08002b301c38100740fd01800540f4bd000180800167080084100e54100122b43b4001601c710003801cd00005a01bd0401560808663015860803468e4e8006237f654000408946c3000114801426f3ec0036080085d0158f8807004bac800b6080552b0048f4805a04d2a8003c080010d137da084ecd85908002e,
  0x7b9f800300801f51000a58812601c5c4000c0b83323000004809c0801feb01561c80360801bd70094908040080907300f510802402dc48009e030454042a080166d006fd8807a080a53b00385480640806c8301cd7c803c29ff7c002609c328006a180001752020c802c30125c0108080ae1300262481549cbe1401c404fd3c002808006c503ad94809c082301b0000b4807255e720003615984c00140807735001034800a080044300dd58802408000f108001d301fbf10038d00480001c08010a31bbbf880500756f800900803d2d0192b880300800aed002788801c08c719f000030803c08009c7002a48800608ac0c0050080049d0bd25c80043ff504000c08189a10001a480bc082469700014c80526a3650013408018c1063e38832418d460028808024c50059b080b40800337da0c78805a08038d70036ec82460526a80028087bf950001388030083f989000078801ed6d7240002,
  0x2cc00400a46cc7f4004003d61400560803a4b035858812a08017d505b38c8170088afa30000dc8136080024b00ecb880b60802531008894834ed0cde0009c0c99580022080013d03cc0c803e080244300a07881082bfa08002e0801583001464800c06e124006e0800a93142a78807e086eb4b00010c806403984c00141069b4002e08000490c8d008030b6c8e0000c0803d33000a38800608090af00128480020800e1d1d960880280801b65179bc8804e0805fcf01de5c803008004a3097d04802a3ece9800bc415f6000de01c0fc061c080051701ec9c818c07c95c001e080183b00331880360800745016fd4801808002bdd9a64c802a0804c07000bb8803008003f5021bb8804a09472c006a08029e30017a08020ca9ae0002a08104b300023c8024080095f0dc1bc80360a007cb00000880480800dfd0f3ce88064080716901014080aa03db5c004eb545d0003c08007eb9b07988030,
  0x80653f00048c812234353803de0c9bb5100000480488827cc0010080015b06afa481102351bc003a08001370d4418800c08b1055000030801219d19c000c080028d023a9c80060800061028998801a08b56e7000034800a082a653000a8080140801db3001258800408004cf018270800208006c509fd94805a2ade3800541195300028080006d336de0804e097fc0900000c8002081ebe700010080280a2a5000c808094a500142080d8b04410034208044a10007fc8064080a001006894800e835e08005208000b3030e94805a08019ab0078f0803c0800b4701f6f88090080179f089c5880e0080676f002a388006080e017002254802e086bba90000f08018080003d08000434350c1001234d0f4006699819000d20800f0b424704804a0f1148002808005990288a8801e1a4dec000608015d7021900800808001a501cd5080162daddc0024044fac003e0803457000800811e0800989056c7c80360a8648004e,
  0x9eb50002a5233d4004808054550002f481680806cf500620482ae08003ad101600802204af64002408006c500795c801e08055e701af58803cb7f240001e1fb1bc0024081a5330002dc8012042a08004e0800ef90015cc800e48e3e0000608a489f00006480de07a9f8001e045304000c081e1990001dc807e0800061080028704ca190058083fdb500022882cc080105110d200809408036af00829880ba1454ac0078026d84007208002810a98f080020804bdf00374c8054080c2b300316c801008042dd01acf480bc337ed400660801e2f189f8081320800c83001aa480de08351410005608048080263b0006b080be0e274c006008019ed00ea24813e2420880018086222500004880080801639135178801e027fec000408002950820ec800608018a7075738802608021e90006d4806402913c00560805c0b0012f8835a038abc00520800097080011515c2d1001408016150016e880a002c7a8004e,
  0x8000df08002e302a111001011493000140801c13003268800a18224400561c8388011a08009070121cc81320800107080a10803608018e5070ccc802e08a348000e036c5c00a61e9b40006008008bd00dc8080120800bdd0028ec80b608007ed07009080ae0800f5b0010c480160e8d28002a0803055002ebc802607c358005808018ad03da2880600800871030a6884a021c0f800ac0802c0f0bff408026080177701507480640803bb900d0a4803c263b5c000e044528001cdc91a0000c080049d03682880fc080050b1080f08224080575f0036288042080265301fc6c802a41f230003c08057a1009358803c08005bf0391c08004089ad95000018802c12e7200016d10cf400120adc70000202211401ec0b89e4002a08011ab004360800a1043640054066984002a08005f300c030805a083cb210003fc800208000b3022c28833c08006b901f5e080f408000e500fb288054,
  0x3b2ff000340df4e801a0c5f2d802bc33d0b0003e0888c6f00002c805208004550075f080c6103a940164140204001808000c76e2cdc801029295c005608001390ae620802208940270000cc802cd84c7c003a080001108003e5568471000e08005bf10bbe4803a043a40008008006410076c08072080406700f91480221766b8003c109c200020aff82000304800002826a08c010d1d360001a1f26740058081a639000b9480c801c3dc00ae7dd3b001fc23c05801260289bc00502d95cc002e02f670006c0259380024080d1990004508050a20bf0001e080e6210002cc808a0801915017a4080885fe2f002accc4878024e081df750014cc805a34c658009c1cdc300036c6978400480800e1d1a942c802e0800aab0c0648803208001a5009ed4801629d5b8006201da4c004004d484004a,
  0x6f2e0005a04b2d4004e049f70003c08016070377a880540800a394184f08006296314002aab66b0007002dc90002608007570122fc80160800089080018513d2c9002c0800301017ce080240802291002c78801817b958000403db600032080cb9f000b5c804c0cfbc4001e080055d012e288032034c3c0022080036d13758080144c4998016e2b6fe402f20821491000768806e6c24dc013c08157c70004a4802a925770015201f2ec00fc08009ef5cc18c812ca3f80400d0080c6a9002c34804a766928003c209cf00070641670001e06b34c003608005650aca888014080157f1b14e0801008002953a0080808c113818005eae3c54006e0a74100052081cac3000a14801239b238000e09746e500001c803439c51c005a82d730002c020ee800a21eb93c002808004492bd9dc83f60800107080055100f4690044,
  0x9d4f400322dd4f800580800dc900199881a608009f740c1bc814a080166d00327880c008002654a47e8800a080739f0003cc803c0802a6b0206948030082090b00021c801e08007f70b54a08072080083300435c830c09d71c02d608000c1080015b07f3c9000e08e27c300002c8024081df890001cc801c0810edd000f9c801a080240b0072c8808a080031312949c800a0800233a1c040801e04cdf4005608008690108e8805408020ab00da5080ba080b54b000574805462c00c00940803631006e6480840825fc0044208d5c0066080254f006f1080120a21fc00302866b400460801855001c8080c20802e3f02d5ec8006081975900011080460802225013eb4801a085eea90000d080ee080696b0005c4801408002bd006434802e0aadf002be127adc0020773bb4002407d4bc0106080006b080010f0459c1010e08001cf0204cc81f80800d4f006564833c08007d328cc148008080636d015464803c0362cc001c08002950eb0a4800e,
  0x8030d10006c480e464f25c001208000e51515f88028080269f0055c8801207244400541cd0dc0006080062b003ba0802a34c59c002c12815c002263b4f000840813b6d000438801e0a38cc00300cc744001a080103d0018e8803a36e8740020a9c394001e08054130134c8804c0800d850971d080680804d2700d940804222d24c0030083e1af0004f480220800119080017b05a9190060266328007429c530015a08004c101629c83c8cff13c009a0807e610004c880060726e40018080011b00d5b48020ce08dc001e64da40006408002b308008e1006ee90074180fb000e8277440029602b2bc001808147410000d4806609258d3000028802a0812dd5000164801c083b13b00012c8036080011508001b11e08a1003c02e87800bc08006d900ead080c6080109d065644802a08013af0049d0804e0800bf5003b248054081a93f0006d480420800c110077d880180862fe1000178802e,
  0x8006d302cfac80060fe0e800685db6d800c001ea48004081acc8003c08014b1001140803208013df01cea4800c021bec005e0803e1101b9d88060031b78004e0800eed08d35480fc68388c00aa01a36000ac080a0610019f880320b8b6e100000480300801bc5000f148130080010704a2bc80740800101279aac808e612a20027e12cab402440862ce90000b48044049edc005a080123100476080e8080004f08002930595b1006c0800851044e9880180807f15000e58801a02aa9c00100afa04000e084da800480802ff90184e880342a3c6000f0081068d002100802a0801d39024114800839a9840024080abf50004648072ce083000de082410f00028c80d006abcc000c08199af0000fc801408510c007c08013f3011d5480480813af30007bc8014bbbaac0054141c1c002401c19c00a804cd14005408041bd000a1c808a08005db00ac58859a,
  0x800c250019708072ab18940006221380002208042070005ac809c07455c00861c8118001608019db00801c80120801f51001bd880f00816e73000768800602e044000c08f7f9100003c804a03401000760f678c004e0deaf8018e6094b402b60800067080020b0ac20101160801e3d0012d4802230fdb0001e5c469c003608021e512b3b8830819b4b8018a150354001a083b6c90000b0801c080bf870016c8807e080011b0826bc802a0802add000d9880901905d8000802c1e800425f786c008e9dc12800680801f0d037738806a582b0400020803dc900e7708052051ef400e0080338300371c804c0810c33001a1c802608019510059088030081e3d7000758801207c364007012f8f4009ea71a8800f4080009d08000b309f3c100b007612000d80800fa1000ef0821c029d2802203c874801d6080121d002e4c805ec225f0001e,
  0x801c33027a80839041f5e00018198690001a080006d0b425c803608074e70011508006081a0230000a48054080b893006d54800a08127210001f880b60a297c013608004cf086b5083180561c0009c031f98006e085b26500019c80460ea120002c080785900060880120824a8700035c80183e372c00d824fa04005a08006850070d080180800119cd8fe0800499427800060ac452d00000c80241b3564005cae03ec002829b85400c00803e410050f48036b76210000e08010870bfb248016185418001a080397901417c800c01c94c002a086838d000038804208653a5000244801808032cb0051c480a60800a3d017688803e4d11e401361905c001c4080153d000ba880d2080b5ab001b2c8186a26c38039c081005d0005b0802a0800829001e14800a080012503bcb880120800e8f0cfb9480140800d8b0c0bb480040822b4f00096c8020088c8b500001c802e2b8f180044,
  0x299c6c0022080013701b5e880320a2e5c0030595e0402e2080038f043fd0827414ef6801be142afc00463e8f80001e0816f9f000b4c808c0802c3500074c801085544400125ba9b800240916200032080074501da0480ba080043f08bd08809a0807a9f0002ac801e08069e5003948802409939000147726a80034080101f01308080020627f4008203d5d8001256091c01280e903c019e0802fab02bc58820a3874c400120806dc1003e9080ac08023631399c880a4080004908003a1153cd1023e080024b01d97c810a06ef60001e088fbdf00009480465bd988003608028ed000d74800608022910ae360800c0832909000078804e08010c903d104800c863f1c00320802ce90ae6508036081646500028c810c18d6a400a223aeb80008080ac2700ab88802ab3cf9c00040804735017d3c8090080022365163c806208001cf080042d00c3c9003008029d7004688807c,
  0x84f49500018c81fa0806c5501ddd080400801d8908ea7080060809b9301020c804e08001c10b6a4880aa724a8c00240800c25041ad4805a087ec800042522d0000e080085100367c80420356900004105eb80006080010f0abe34804a0801c2d000fb881d210d72400ec073cf4020e0800b570022b08084c2df18005008058c102517880580801ee30017e8803008085db0015d8807a6b92ac005e0802eb706b688846a08198e9000fac80064e36f8001c0ef430007217d12c003c0806f4d00234c8002080061f072f7080060b17c4002208001eb20fbe0801e080330700f05480148366b400600800e8f00fc94800483760c00e051c31c0016080011b4a4d6881340526a0032205157c008a13b228000c080352d0096f080020802ba5082304800c0534140022081e60d00009080420971dc00240800f4d01200c80c60801471007a88800e163ad40030,
  0x8000c708b6b880544c2a400528064310005808009d9001a40801808017b91c0fb0805a1abbcc000e142dc0000408003ad672a38804e0232bc002608003b3007190803c0800565002c688010b51d18003602fc340006080015100f540804409d15db000008800a0800dab03ca44801e03cfa8001a0800d6901d7148066299708002808001390d1358800c08017b3011b80805014102001fe04cea40198495d04007c1761cc002402a33c005a08011e733b1c080484a5590001ac82f040010080232f01c3ec80ea0800b930161b880360a166400ec0814513000464804673dad800180bb818002a54bf94002408035bd00120c804408dc22f00003480e2145fe00276080211301896c8074085a8400761105e0000208001cfca6e448052a1e7b8005c08020ed004a0080be0805c29001f148044311bc401c808030290013e480c4,
  0x805e850022208080080016f0904a08058081f325000a50800e080037389c15c807801c4b4002e02f508000e082b20b00007c8072069fb80018101df8008203d4340060aa2374000208002770e37b0803405c4780038080115918a4a88024034cf0002e0800377072f2485400801697032a24818605ae28001405c0200024a071e8001eb7b254001258ee78001e0800f290c24048006033c50004e080186702c914806caea7a4002a16ede8000a080118310e6b4810a08a6ab10000408010080028d20892080260800b9321b5dc801ea69a18005a044d64001008002b301c6a4807a08000830974f080280800007080001f8ca001000204a57c00b2081173b000168802a080112703558c80560800c6d17732880a60800e0911fb8c80300a113c006008336ef0001148056ca02800042080100f007c24805408002a109f56c815a08c0a0001e141d74027e,
  0x80009d02d078812c081aa730002d080900800869002370801403abc800ee080305902ef7480fc09e88c01e6d73c28000c0a59f000620a3d2c0030dd047c002408011810266cc8028080399b055134800e0800a6f006688803c080138b027820801809c65c5000010804e08039a7008354800a08007130774c08044028dd8000c080177b0033e080361d1b0c00544d5574004c16f0a4007408008a5003c8c83fc1612b4010802c734001e02d3b80022080050908844c805a045690001865c4600008054b5000580800a3d3d4ca08084dba8a800a2080116f003054839e059c4800060858cab0000448010202614004e8168d0000226eef400340800b29092e2c805c07e15400be286fb00036080038f21ca44808408000e9080021d04f2cd0050080087100a49c801e08028310680608052194e2c01924b43c8000e4c1b54002e,
  0x800a63003380802408006d91b3d8880300802d3b000cb8803027cbf8003a57798c000c475e3c004a030b98001008001cf0800757008ef9000808013910028b880e2080056505b08c802cb0d79c000c0c6f5c000a080078b09d9e0814486089800b00817c5d0000c88012058f24005e368688004207a0dc01ee08061c7001a4881842b629002a20804193058a7481e6080534b00046081980803e81001bb08078043e80000a0ab1a40042169488002c0fc83000060533d4001202d8e0000c2f6b4800b8082915500049880360801f4b0013bc801208000df03bf88801e10b6fc001805fb5c001a0800d033506d8801c08029e900b550802a085ff6300021c8072080159704b1988038684958000a080079f85c71c805c0801229000d6c801607dfd00044328c1800940805a950023a0809622239c00980802a4f00412c8118086bc1100011482a6,
  0xb63c3400860b69d800549aadb000883772e0001439de980450370048019808e8313000028800408001cf2b4160803c953778000608001a301bb348096080170f00195080a808082000ae025614011aab0c90001a32c0bc004e080166d025640800c0812ec50003e8803408003fb030cc0800808006df261a108030080062b64ca508042088eba100009480580804a3900054c82220eee78000c080ba650003c0800c01edc8001a06136c000c0b980c001e05b9a0007c0321d8006233f1ac002a08002a10056b0802210a64c005c080020b00c4cc801e37b9c8004808015c50c516880640800d2b004c8080fc052a28066e08faac0036324d40008810000e5023550800e0811f59003d34805a2c4820003a0802353008acc80c0080480b01b62480720c7a280090332f28004e2a63cc000eb751d00018,
  0x3d7d980010c440b8000c083f3cb0000f0802605f734004c080725500822c8044021be4001605bc38006002b278003c0800b99009060802a06b31c003c084153100045c8092090ff1f000010811e01e50401a40bcc4c019e0800095080033501d311030610001a308c40c813e593c8800b603c754003008010870015a4803ca2f2ec002a160550004201c154002a24e578000c081572d0014208012080068515bc24803a02d738002a081fdd1000474802a4b38a000321e3d3c00060800883001e10801803e18000120800175133b34809608006790158b080d0080008908000d320f8b1005a031764009801bea401f6080024108002d7011ac1016a092e46700001c801208007791d5d488064080002fb7d200801a7ab964004ccd1904002498f01c00260803cdf00a3a08004b37918005c0801105001be080240800a81002af880184793780082,
  0x8035e700e4cc803c081545100017480260800eb71c42c0802e327eac00d837c734013a08023a7006440805a08089b3006ac480220772f8003c08040610005708308080ba790031c080b808000c50de390805037c9d0007e080356500074c807e09f7a97000008802e080006b3201cc807a080f1fd001708801208007d300445c805e080329f0037f8821613055400aad27888005405ec60001e1a2f640028080010708001190123b5001208003d10a49708002080010d02c7bc8012080011b0f0668804608433450002948048080100f045c0c80442e8d940148080095505fb74805002e92400520800779023370803c08008f96ab468800e10000530e4d1c80366a385000240802c7700eeb8803c08067190063d0818c080012500e6c883ba51eaac00640d20e4005a066df8012008002cf02074881341c35e0006408003a1007c3880320804eb302df8c801808bdd6f00004c800408005510ad79c801a0801a7d0149688030,
  0x8069df00375880420800097055744806c0847a5b0000f483b20810f5b000888848202ab54000a051120001e0ae84c000e0a2c6800480803ff1000568802e71cb2c00320a5b18003608003f106aa748010081ec310006cc803008271a90002dc80566e87600004d5a0080038a77a280096080157f00e74c801e08005d156d2c080360670e400040815d25000a74801e084d08700039080a205e53c0024080010db1042c807a0281b0004e080420700788c801c08012df047d54811c083643d000754811e3ad7d8016a0802a1d0599fc84080804229001b74800c15d03c004e080201d01777081f2080008b01ab1c800a6c53b8004a47e2ac004c04c46400085c72740006080179f0330b0805e082c7710002dc8048080328d00279c80721503c0000608018eb008994801e054498002a08020270ac884806208045130015e080304c940000844d6188027a,
  0x8000fb020440806c0803b810299d88018358718000c030aa0001c080029300a5a880260800b5d4ef1c4800c28f09c00582593ec00720493b0001e1412f40230351bbc00400801d5d00098480c0080042701fc5c821c2c5efc0320080007104a894812a02a6a8003e030994004e080746b000a3080641e86e80006022a9400420803bd70016f880aa06b2c4003a08028db0a9230800e08019c70b35f4802a282520004ec027ac007e08057b50027588078080132d027518803c7333a000460809b630008c480140800337008dd4802e87aa700008195ac000600801b9d008800801608006830033548032080003d08000e90c8051000a080015d0a7cc480203af25c003408016eb0ac6a4800801c6fc00b208001cf0800463025bc100482023500012a1e974002a0809a130004688138080357103e8688068b9cf48001e080a7fb00070c801808029d700fbe4802a,
  0x57970001e1320740040080874700251480d408001f70d921c80041a171400500807e6b008fec80ba0801b41012d1080222261dc001a08c9acd000058800a0802abb017c1c804208004450800551003661008c73bab8040e2a881c0040080337f000e64804ebde610000808001b7c40c40804608002570093fc8006045c78003c080154305577080d844610001760800af30021f480820954f000600800251242bb0809808001cd08001cf0bd261001616d8bc000808096350072bc800a44ff1000660802fdb00174c803c080132700d5e48072052f6800320800dcd03e8ac800c0295cc004e6d92700090082631500017081000c8670050c0bee88005465b9f00028080004708004d5089e21001a08006a1015284800a080904100a488802c0802627027bc080100800d790ff1e0806808021c10010f0800a0a7dc7500000c806008002c5adc8d48098080dde9003164806a0801c2d02b4888032dcde9c002a,
  0x50ae4c008c081c91f00010480cc0b79c4001e577fd0025e034ea4001208037490005b0807c18d308000214c62400220807ded000ed0803c0d462800868b0ce4004e8cdbb00004027828006c0801f01000f9080e6205c84000608006a112744885dc088d607000100804008001e708003d7012781000c09275d1000018801a082ab45000334800408008cb02175c80060802089019e60801e01b60c00ae080046300d0c880060800061080016f0301ed00360800565066690806c080c775002448800c08010a304e5a080320e209400280a1d65500000c809259e4f80052625bfc000604a418002a296bd40030025fd4001408000e901254480a6080aee3000cf080a40803edb00045880909feff8006a08007730ba2dc802c0661e4003a08000ad08000b5015f1900f20800d791cc4b4803408000f10800359020cad001e0deea0006c0809f2300b148820004974801fe01c3b400ae,
  0x8005110266ac80240802d1f01a37c8036084b8e900004880300805ca70091c8802c095e60500001081ea1df4540180083b98d00048c814c01d114000a30ac50003208018b303729480460800e71037aa080200800ed1180d6080d2080001d080011514ddfd011e0800251ac6080813ad57444024c8b23c4002a09667750000208058080b3c5000870804e0806f8300810c8020080028d0c3d0c802808007370983dc804e08077c500f5e881220800b2d0eb31c803c12c9bc00340801bd7056b448018335d3c001a08015b50678e0806608008f90025848136c9d57800c8083b1a30000e88046119e2c0008084aa370003d4802808590cf00003c818e080061f01015080f40801e7100f5888006080166f11f8bc80f21da3f8005a08006f700364c826208000133fc00080540803a67004758801239fcfc00667825c800600800bcb073cf880540fc900003808000df326270802a0dd984005a027118000a8ab94c006c,
  0x8001bb07c1a082be0800f671b8de4801220f580000e04c604001e02fab8002819a958000e11e3b4001e0804549049180802a08002a10424dc816c080083f5ebe348024080bcb900288c800208978e3000038803a4350e4000c03ad640020036104002408004e1471bfc80520344700020082063b000d9080580226e0007a08120950015c480e216843800200a6974d000008800a2b1d9c00120a1a900012080570100a74c80560803e630229a0801242b86c002a08006470037a881da080ff1d0001dc8006db9f3807a8072fa80008083bc330001888042080013709d7fc8006024de8000409572fd000030801a083e45f00013c8006083c1eb000050803c08001eb06e668800408021850b8770800808072c7001160803a080006511d5dc8030320784005008078d3002d7c800a0802b9700de18801a04bfd4002203d9e000480800047046b9080140801ad70029188016,
  0x80f241000438800808006cd5f6438803608013bb001184801614c010000623b6bc003608085090001f880060804973000564803c11b8cc00261730080066335af4003a080040f085e1881320aa78400720809f37000c60804a083a1d5000704856a08127801c208002ef008924800a0292e000ae0d76640032080545f0020608012080121d0060a4800c03b23c0028c756fc000607a3b800063127bc00d80800a9f0142448054080091d080094f001ee500600a22c4002c08046d5000ee4800a0974e800440802fdb009190801c08009070163c8807808005110705a880320b44c400040593f4005408003010d03148002080266f01abd0805a080042d06aedc805a05a57801300ca15800a80801db7001ae8806c41d84000140665a80018026248002408119990006e08046080022d0fffb4807a29ee20002e0840af500051c814008005ad45c04c8412,
  0x449f940012ac5d98001a08009230073f480120803ebf05270080e802ceb000aa0812f77002e24806408005ad00bf4c808008dde3300003481e00dedfc01720806a07001bf0810408021f50067d8818c081b3d9000bf08228080011b882200803a0800241134b2c802c18a454005208020ab037290800608000b50553d4802a080673700435080140800de7001f788016080f763000414802c1acfbc002a080016f5447f0801c0fc13800060a1a21100000c80180801f0f00246c8018080074b05bca4802608060790017c0801269fafc003405dad4013a03d840004c130038000803f398000c10dd80003a100002faf4acc82580803a6d02a93c81104cd2f4010829875c056e088b049000030805408a4d0b000018806e732ed400b4080332f03baf4802a080569b000f50800a024504001e02db400014060428002a11749400428a95c0002e0801ec500c4448006,
  0x78bb14040e1a254800260805f330194b48028523d94001808021af002bbc80066e9760004ad4d284001c080094d5e2d7480020802f09012c10807890626000a2083820900014c8046081a50100135080f67cb4ec000e125c48010e080685700061c801c506ea40056227e58001808223800283280c80060185d78006608000f10800337014c950246240d500026080079f025d148052107f40001408000610800281097679000601ff640048080120d0647bc81089a55b4001e08000d3057e30807c0800685008b6880323a88540018080078b004594825808004070ae244829aafc9c00138198e30000a080685901647c80543295a400060800dc70c63188030218358009c080d0bd000f90806008000addc2f30826c0801df51394a8801c08351170002a0803c08427bd000558802403a6e0006e085552b0001fc801c02daec007e0213f0002a,
  0x81341d002024815a08000d3014d48837408005fb01a4b0804c08000f108007bb010d890002757ad4003a0800cfb001a40806882b910009698318c0042080245f007e4083ea071564000c080737f0031048040504da4000601d5980032080071f4530c4801201c040001c080aac9000168801e0802c8100099c8030098a71b00000c8018a5caec0006080044f07a610802c08002330800427027a29002e75e4cc00240800cb5580c5c80389633f40028080855d0003fc8020081497d00075482be042208001e080023b2188fc8010b289b4000c08007570182ac806008342f700009c802c5137840034080191b02aa2c803c36ba240032828848000408015bb00d560803208005e7094d3c815008004fd04931c802e10000897689008048b50b9000261ea654006408005a70a7094801803a344001e080006108003fb0a2511004e080159107089c8042130350020008028df009d3080e40a9ca8009a,
  0x415500002035a040002808d134500003080480800815002460830808005bf10eeb082fa22f084001c5daf5c0026080121d006f588028b369e8004a0c787402740800ab534397480c6080003b1a34008060080030510ac40801e1bc44400f0100006106e1e480146acb5c005e08025d900dbc0801a1cb4b4005a4f2da80006080247f05ff3c800c0800b9b3e4f5c800a08000e302d6608006080204d00a374802c0800251d2261480e2141fd800e00800509098248830a07812c018e0230080052104fdc002c08064f70012c48004080020924bc3480740802ecd0007fc801e08037df069da0804e02900c000606860800160809929000b04808008020b1001904820e08037d50006308030080f5170032708006376ee4000608007cf4242d8805025bde8005a9026b400b434d0cc0018bc3984002203eb38000865ee8800ca447e7c005c,
  0x4f8078002603be8400160800e5900c1808074080249b001fa880220800355250e8480481e519c002c08002c5012d34804cd3740c0194080008b86d8ec8082082a4790000a88018031b180048263b38001408422330000408024037bb8007818404801d808001c108008a5009af901341faf9003224dd0e40012081f349000528801408020a103106080484e085000420806e3b001a24802e9ebb9000240801a6b005028805a080067979d8bc801808002c500c144805002a1e40042417ee00034080065300cca88056080236300e6d4805208031ed0108d88044064060024a035d0c01020f7248015008002e701c008806e09712c0010080277f0ef004800e658cf000460800029151614800e8e9948000a08002dd011c7c810a0800acf0032c0805208000c50800647019795003201b3c80054472b70002408028210026488036106a9c000605ff500028,
  0x222e1c0074080243d0006c4806a026e98026c080150517029080d20804c01002d74805808016e10253a4802a849ca80060080122b0017e880f0d0ea0800080800f292e3d38805a82b46c000c7fe46400220802d610006d880060800d0f003714803608000890b70308042aa292c01a602410000160801433011c348038127d8400d20800ef900794080820800fef00a3d4853c08003df00940c8066082bed30001a8801e01b8240024147ac4006a0801727191ca0800e081a7710007c4802207e9c00006080f9e900020480060acf38002c08152bf000430803c08006bb044c38804c0802a5f0b85c0800802663000480f4fa0011209cea6100000c805a2eb5b8005a080038f0162e48248081b353000b44804608016f900295880020805a850183ac80460913f801ee080548f00316c846c08050d502178c802c080826100457c80400800449708ef48020080152503bbb48018223da4003a,
  0x800a1f667c8c801403f724000c0800cbb00217c804202fa5801840899695000090804a0807d0900406c806608008e90068f08040d86cf000cc103cc802e21974cc0020080565f012f1c806603c968006a8c1c8400080808843003484816008000890800095311f6500c60800a3907e168803208003ad00af84802a080100f00668080300806a2b0103a080040801ad7000d3880500800d010019a8800c08430270000e0801e08187ab0004ac805e0800e6b58c278800c04dfd0000e14fb34004e29e4f8013ec9c4e404cc039b4c01b8092beff000034801608343d900007880547fdf4000084a44f00028080e7dd0013e080128051c4005027d60c004e0ca180002a09d0c39000014801851f2a4000415bacc0006173bc8009053d228002046ca0800340801bc500a260823c6b8c480028080142f019d58800e043e5c000a9a96980072,
  0x8001df1ecc48800c080044504161080120da70c00500804459003bd4801e04c3f0002e080059f002874805a2710e0003c3fde18064e90842400980322dc0022080f8e70005b88072081258d0017c480022ee4900036083dbe300030480ca703d700194081232300125880720802fcf01be84801808cde7300001c801ea3f928001e0801afb004fdc800608254150004f080040800685168918800c0698100062085eb830000448010177c3c007a0801b9d0e87388022080907300033c8026403178038208015bb1a034c8080370664036c34b4dc000a271ff8002408002f505ded080660800a6700f48c80e60305d8003a027c5400da080125f00daf080a2031a9c000a081eab5000078806608002510064bc800c08aec2f00006c802c0811ddd003934804c0b6ba400120352e0003e0cf854000a08325000320888cb70000ec8028c096840210,
  0x80243d06ed3080120bdaa400440800841042bbc800c080037103b624800c2e876400360ef8e800063fac1c000a40ec1800143d46c0003a080031d0593c48044db2c5c00160800c5f1359a8801a0deaf401c60d9b7800320c0d9c00240c766c001e0b73500084080201d000a7880480801391039068804c088cd010000c081323ba12c01040808c3900019c841a3b4a60003c0a3fd5f00000880460800e270547148044080112d038ccc804c080016102568c804a08002950cc6388078b90b4800340801115009ed08042052a94001e080017b11607080480801de10024c0800c5959080090404e98000c080017508002e306b0d100bc080283f0029388042080c763000e6c80c60800a75c4ff58813e21571400c0392684002e203130000cb71c6800082ec5280028093fd8d00001880ae080012500e0dc803208000c50c11f8800a08000c706b85c801e,
  0x80048b0a6fd0802a05bf34000a021618004e05880c0038084396f00007c81b05c53dc003408018c1085a94803c0492e40002054748004c08006c517aa2080300809881000300807202b29c00503e4e44008a109f7800223e9c0400860800b150043e8808e080be790001a480d20800191097f688002b338ac04cc0834a8900012c803008003770296348038080a0db000e4481020ddc0800580818ba1001068806e080494501499c807874f02c00b41975e401de091815f000018808c0805c750010f0802835ad20001e089ebc00423c25e00024080001f080020b128a19003c9c37e00018b74290003c051558005a0e80a40030080060d0800617003c2500020f18e0002808039010500d0804a01c9c40060080047f278c1480360800fad2c8a5082a4751518022208077ef00099c80d20800065080006d21dc210036080028d04d94c8068167c5c006a,
  0x2708280060128fe8002c0800b6f05c0c080660802209019474805a08003fb0f17c08036207fa40004082a7ed0000fc807e0803ee70003f08026085dd1f000184802e0800cc7001308801a318c5c008201dcd00266080098f008f9c80101c87740074c536cc002a121988049e652fdc013c080085d07c9d480c80800d2d0f0a3c8004499e84008a0801279006498801408000b503f740c0101621200090080535d006a808008c084b0009408007cf0988f88060080008b0701b88012356d3c001a402550001e0801ab901b44c802214d15000243cd968016408019cf010e208028b0d750001e08143fb0022bc801a60536000be080009d88c2b48030080031d08003df018d7500f091f554005c08004e10795f4801c03aeb40006080003d080006104cd59006e0801db318e9cc8006086b491000140805e080187d0021b48194080b0e90001fc80f0b1a28c03f60800d1f0196d080f0,
  0x80023b0646b0802c080178d001a78809c080067f003da0803a08006a1aac6dc800808034c9045ac4807c0800d0f003594803c0842073000054814001de54024c12077c044a0219800072084c3610003ec804c0801e1302f9f4802008bc3c00c616aff800182200b800185e49d8002259427c000c08005b3028d4c801a08020690022d8803a08388450006e4805a08018df009120800c08053db0124f88026234bcc000a0801f01019908801e0800251012774803c0335940002080027709ddf0800a057abc0054080017b01601480060800cb50017e8802a08007450088ec802a06438000300536a0004e01a4b400ae07063800fe080157d0023fc815401ce24043e08355df0006d8804e08001a319e534801a073b580018cd763800306d02b80094080292100f180806008003d70045c0800ed5452c004808000970800611046c95008e0804681000768807e2201c400d2,
  0x80018508002d700b1c1001411012800541dee50009408054490160f880200801bd7134018812aaf754402700800167021c6c814608e9df100002880300801f0f002ee8802a0800bdd002134801605ee18000c08003fda11b10803208000710f63348058081e22900039c803e08b6aaf00004080360800c9d12ee6c801806b93c005a083af97000470805808000d31c1c40802008006f1064d80804208007451f8e9c8016023550008c01a9c8003462619000380800a1f223ea0805a0a0a9c0066080949f0060e0804001e72000360800509382524805424fccc005608008db0c1720806001a7e001360802ce30359ac80b0081192f001d9c868808034550072cc80d8080016f14ac0c800e8fd3f8000608005770046e4800c02734400660807b4f00288880280819cc90002b8800c02bce0004203ab2400202e5ecc003a080010f36c6a880780800af30e1d98802a99272400da080031d019a508040,
  0x80100f0263d880de080014b085cb480780801c81000b5480b423c1d400fa0805cdd027f60804ab2d0e402e031cd4c0224022364028e082852900006880840800ac1001ca0806a378624000c98efd40012059d30001e0800c1106938480c808009c700274c803c032dac002206b598002413d1c000080800ec3083f30801802140000480a17a27000010800407fea80096b06b2c0020210674005e08141c50035408210c1e2a00060081fef700036080b05921000028081edbd0001b0801e083d90900008480060887e8005a0800257010644804408e5fcf00001c832e080cc61000750809e080280d006554805808003970cc77480f25d6100008e01c26c0050158a04000c01b6a4003c08001b11eb4048010080307d00b7fc80860807087002758806c053bd000ca08018430099b4809001fa1c01e008705d70000e480a20800cf1002aa8815c,
  0x80b9a1003bd480040800f4f0029dc80480805615000a148026080b98300a340802a08003f5080076d003cdd00780a02bc0012286808005208159cb00272480aa0800ddb05596082f80ac7100084094248007a080ac1b00019480280800025080051112684d00ae128238005c0809787001db080300806e89000970815602105c0036030d2800182c77d80010059e08008a01f53c000202d47000121b523c000c5e19bc00a608051d30018d8802a0800db712ae84803c08013c33ade2c801e0800425080044f010aa1011a02949c00380802b9903785c81e40d61f404a6cc5ab802fe0804e790008ac80200803775000e8c801e081c0ab001c108010130ef0001402fe280040063738001a08059b10008b480400936a1700000c8006080398b03b118801e08000e50137ac802a080337307a8c880086b0ab8004c183810006c0800dc7049c988002080394d000664800a0801a4d23a840802c,
  0xa6148500000c803e4073d800405de658009205738c0016021bb8007e18ca8c000608020270052e080320803fcd00065c8166080014b080015d0acb9100d80804d0f001d408372111ffc023c0bc3713000004800a070a7000322dfd3c004205f858000a0801c8d0019a4800c0801051018204802a0801d5d00b538801e0712d4007a47a5d801084115f800660800fbb0e261c809608028d50050f08072b4886400b8080051b15dd4c8006b282d0001408000ef64b8f8802e08000250e0c7c8036080314b03342080800801bd90080e080c408009ef05cdd882ea06de4c02ee0807e01003e78803a01fc74001a0800053047d808016080038b02ee3c802a0800251d97d00804e08051a300639c8030082bcf10000e480721b14a000200800eb9008f6080944d0ec80006ce31fc000c081bfb9001a7c8012161af000864d0914017e080040f0053288024080017515522080fe,
  0x388e003a81c9b90001a23d91c004808070570008bc80240800acf010aec807e080010d0174c880e48c9680005a080dd9b0014bc80940800d6901ac34800224be6000280801273001650806c0801bbf009b28808402469000440803bb703054880040975600086212504000c08d5493000014805a14f258006602f66c006a08031030033d8805a0f552c008c0e6614008408003cb0418fc82460b6a6802a631e2b4004008087dd013f5c80060de2100002027e6c000c06dfdc004009d2540042084efd1000030803c171d980006080007108ad2c804e080f035000270800c08e4b800de08001cfb8d7cc801e16f860007e2ed304000c08017410016bc804a0823da1000358801c081333d0006008006,
]

theorem S0 : RSFrame.seg 52999607000000 52999607998036 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114410400114510500154540555104155454554155555145155445055155144155105155445555155145145515145545504155155154145545050511555504544551155155555154155555145554555154545145555145115155515155555545545555555545155545155555555545555555555555515555545555555155555555555555155555555555555555555555555155555555555555555554555555555555555555555555555555155555555555555555555555555555555555555555555555555155555555555555555555555555555555555545555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999606991808 0x0 D0 7539 = true := by decide +kernel

theorem F : RSFrame.finOK 52999607000000 52999608000000 52999607998036 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114410400114510500154540555104155454554155555145155445055155144155105155445555155145145515145545504155155154145545050511555504544551155155555154155555145554555154545145555145115155515155555545545555555545155545155555555545555555555555515555545555555155555555555555155555555555555555555555555155555555555555555554555555555555555555555555555555155555555555555555555555555555555555555555555555555155555555555555555555555555555555555545555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999607 * 1000000 ≤ n → n < 52999608 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999607000000 52999606991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999607 <= b) (hhi : b < 52999608) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999607 52999608 RSData.cov b hb hlo hhi
