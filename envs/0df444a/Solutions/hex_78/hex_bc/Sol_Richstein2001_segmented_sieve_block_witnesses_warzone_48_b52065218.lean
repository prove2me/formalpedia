-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065218
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:02.333514+00:00
-- url     : https://prove2.me/submissions/8090afe1-01c2-4102-b0dc-c99aa6590a88

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065218. Every even n in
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
  0x989e400ca080080508faf080800804045014770802a8d5e0c0046080009597d1308008c71ce000d00838e010003c080500800b5d1ca020806677d1dc000608089810005a880780802da9002588805a0800ffd017e3480245c16dc01860815d2b000250806c0800fbb0035f8804c08000a308003550184e10048d1ee3000bc4b4e280046a9890c016408286a50004e48060b6c9d4007008001af0ecc0480440433b40070545e2c038004265c01ec16312c00520802047000a8080140800139051d58802e080008b25d3c48002080024b039878805812b508002403b400001e094335d0000248012063c6000601691a0000e28781c002e08004a9004cf8802c080746b014bf0800c0b26e4f00000880220800d4f005e8c809034733400200800a9f241c34802808004ff004cd48012080119b00b8e0808c58a9c8000c0197f000940981a29000018800c0270f0163c,
  0x30c734003408038ff00063c800672ef70004e0806d0d00fef4801e08004810033a8808c126b80009c1203f8047458cde001c8122b90004e100003b6e70c480160800509006e28804ec4e78c004a08003b30426288070593fe8003610c3bc000e080074511d170802808000538179e080a808010f30acad0800c027c7800120897fd30000b4800c0800ec303b69480b42ec86c005a031320004425c85801ce08001a5080038b0134250016080275501c1d080240802fe700214880180803139001ae880b40ea570001408010fd003808807c05b350001e0801a8907bf9c806808008150068cc80340800a5700f48c8060080183b0024cc804e08007db008c40845008002dd08196080301656c000862d9e6c003cc05a7c002e304620013e05367c00020613a0001238be14000c0816439000884802201bde00144081e3d7001278813208022670007ec8008,
  0x8068e1000450800e1ea90c004e023438000a0763a4000c530a6c00440810c81001fcc801c0802b13000abc803c080065500a9a480420800427011eb08050026510002e080143b09f02480b608005d51ae65881e608000a702261c82620d35a800f208ac64004e7f4ea80016093abc0032080017b080087100b6a9012c08003471a9050810615c2f400f6057df8012e08026ef00067c80166ae510002403a3c800320804b25012dfc80b41a36a400060aea7000100e457000300832f51000390800e57ec3c001c01f98c000e0c29e000d208ffd7300004c801c0800955006f84800603c648018008000b508001cf1030f90038087f1b900005883e208002e7441fe4809c0818cfb00051c818c60a04400120804b3b005b50803e080039708003b900cb15001208359ff0002b080608756f001060819ecb0007bc817c0f6fa4001e080785300023080480805a950255e0801e,
  0x814d4002608000b30afc188006081f65b000b8c802e08000df05ad20805c08a748001c0803ebd006f9080aa027c2c00dcad693401020efca0006e0812e4100079c800c081e97f000a64800408104f9003d448018b13a2c002a0804bad0027608018236a3000300812e2f0001b080c608009770031ec802608000830adba88054080148d03743082040c5f380412080067f1908848206080103f4c5cb8800a08891c70000548074080570b00631480f00803ee7045854801202caf8000a08005a7156c3c802685f6d8003608001c99ae3d4806c14feb400120800d1300c2b08004080016f08001b10cef59007208106c70000e4806608016f70570a8802a0800397250a04802002adac00100800fb3037bcc802a01cad00044080069d0c62c880700825417000738805a75ebec01e20800b1101c670801208047e1020bdc801c45dd64009808001cf0d3864807e08118ed001e6880ae03df8400161faca00018,
  0x746904003c092e37500003c80300801f3908fc4c80c8a738c4002808008ef00e214803e085d180084080167527fdc0801e0332e400a608184fd000d6881ee08021a114a92c828c7248e4001e03ae480038080026900e12880be0801237004a4c81100800d1f3e54b4802a0800115028b0880060829759000104805e141ba000127dbfec0042080013700d2a8802a07326c00aa0800b572756f0801608011d707131c8008076b740064132c840008082b3e70000c4809a0805bb101d298815e09c792300001c81c0080b5d500747c803e080092504e830814a51e2b4004c080b5ff0011348192104640009e08259d30000ac8022087afc90000c080f6049dac00980804e370023b4806c37f954000c04199c005a0808fad000280804008094630003008030b7c720006c08001cf2035c88090527aa801fa080a175001dec80cc60623c002808007e154ea3c80540802485000d448048,
  0x642a38000e08003fd41feac804e0802f000220801c2b00237c8012c4bc78004e08023e300fc6c80121627f8016833532800420804e190025a4806008069bb01020c8062080146f0035b080840817ec300020880340800e27051a8080122d828c003c0800773113eec800c08004b100e64c800803c62c0022081228d00187880382ddef80078290888002abc96b4000694bae8000c0800ab5019d20803013cac00010b3ca6001e808007cf0194f085ac0801a6901ffd88024a24db0003c8c9df8001648fdd4002404ff4400aa08003010184f080047d641801a05cecd8002e02805c002c675d240078021bfc0070080092500ede4800c03f95400480800779006024803c08003fb051c248006080038b3033d88018082532b0002b880d21bedcc005a2de610001a01d204003c08030d700c56c800408003290dfeb48060,
  0x80022d06ef2c80460800985012f788024ca2ba000140809c9d0006b8804808051710048e88028080088303082880c60298ec003c08006fb00ca44803c080006505c97c802a082536d0000a8803020000030800071badc69003c0800455051450801808002510978c0801a043abc0040080067f0422f48008080783d007e948124083c34f00008480060800281189408826c0fa0f0027a080041b005214800e080013301dd40800a0800239007284801808006cd24ef7c802a4422180068031298001608006d300bacc801208001c1113e98803608024c500336c800807f4cc000c080cd93000cec803a0800e355aff0080620805d4700373480fccbf17401b0085d6f5000034806c08001a50bbe2c81da92685801200830a99000058821008002930d383880460800c11025cec80de0632d00060294ab0002c258ba800fa0803d91007f5c8012080018508002cf062e81001e3a9c740014080055109d6ac8016059a30000c06dd280018,
  0x8187d9000090802c080047f016df8801e081eac90018048028c9edcc00a8080af130001a480fc080025f050d24806e0804337000d888084062740009a23a9e4065408005e74b9d14800e03746800580e1ac800a40800d5502377080042a36d800360800cc703ddac80200801feb05bcc4803c0df5dc002e0bfbf8001408001b700eba08018081753d0000b0801208001510117348006b1c94001a80614d000260800bf506a694807201b04000120bd5b40060aedeac005403337c0024082001d000ac48004080122332eeb480060992a55000018801808036b9068658801e41a15c00081b6674005236ec58003808007cd0491488022080016f24bd848002084f9ff00008080300750e0003008000490968c0c0900802ab9008ae083de081cb8b00034481a401f754004e084467b000100801208012310673048034025f74005a084321d0000c080b008008710138a080f6,
  0x80229f04e7588070080f0f10035b88158081e5b1000e788084080010f080048b02bac100400800df3005c4080120725ac000601fb9001440809751002778852e03df440056080078d06da00808a962324000c76a15c0024488104008418bdec00280805f7b00b88c804e08511730001688002060c040066235d38009408002e303b46080fcbf3a1800e008002591f39288052080044f2e8eac800e085a06700008880b2080254f03e94c806e087086b000098803c080006505c110801008170ab000ab0802c05efe8002408027af0096b0802e0271ec005667ac7800780807f5b0041c881b60821d3300013c852808003cb0c77b4802408014590760248028036b7c00124179c00042022d4c001e822480002a058e6c00480806e7701434c800208085b70002c880280800119b36ec88042085d4450000b48080023134000a1c161000b6b1ea2c002218e1000018,
  0x83ea410000dc80769f5ac0000e0681a40052cfac8000263ac6fc0016080096b818ce880120ec214005c1475fc009a08006a30023e880b4081d34b000390800e080010136eb84800aa822e00008a7bed00030080d7b30008b081543deeb8045c425b50003008016f9000f9081fe0cb3dc00780801e010ad67c806208003fb21728080cc06eb580060025288000a569334002c0875863000094800a187218002c082df97000070804c9469f8003c080ac09000240802c033cb8004808000d338a838803c0f4e2000480a3a5b10000108024085671900003880de08ea6c010208009770032688018080dbb90002d880ba080e8400d208000c53e3b00823a4194f40082080033d0099188006097c38d00002480060d5cf00002c78aac001c0802cef001734801816a064004408017ff0f4d5c806a08001bb0e7d68804a08002595f16dc801e,
  0x8010e702df4880440505f000ee08019c71d0a8480b073fff400100800095080029501bfe5003e08000df015868800a08005b30dbe4c806c080049d0060548152297f2800720804561004c9c806608e39cf000058804008080c9001308805408018430279f08026080420500ad0c8612078b80004e080bed900412c804207532000040e95f80006080a597002dfc807e90f030000608037df00db9c8066251238006048871800d23efc7c0042080015b08002b3010a71003c0565c80018084c3e10000a8801e0806bbd007be480323783280096a2c05c00041df2ec0030080033505be3c80a408392cf0000a480060800067946060803002e300011a08002511e751c80a00802cb706b634805c0800883c00b2c8010080422300044481fa0804a4500cc4080a6bf2a3404dc79626400a68ccc10000806e060000a7ad6840036050760005c09467800120800449092eac806c,
  0x805e8b000b10804e080060d01971c80020801147002870802808574f30000c0805c0a24ad300000881120818fb90000e480900804a390034ec815c0809b590004ec83000cbf4c0036080048b0e9e2080620800773005b04806c080003b14f56c80060800a7b05a518801e081ab13000284801c07958400740801b4701141c800c080439302bad480460814543001338805c08000e30b01408238080092f00f0f0804408d1c4d000058800a0839aff0001ec802c082aa1900052480ac08025f7000b94801a35b79000780c02600016080236b040fa4807a080032900754080b808001d3083f1080540800dc74373288026a954fc005212c978005c082527700008080720e939c00960927d001ba080066500e9348228083470300009c817402b91402c699c3b8001c05d60000141bbab8000c2d91c0003c080048b00788880060652fc000a0805689008e08806264a61400a608021c7026ec880140329f0001c,
  0x1c3dc80018420e4800ac084ce170000f0806208008150048ec80be3d5d50014c06abf8048c02ccc00058080079f00f8d0800c2c0c5800361f8954011045c16c00ea0bb978001c08001a5222d20802a3d8654001e0e3d9000800801fff0fe77081ce08001eb01fa3c80220801619003270801808001330800283017c41000cc3bd18001e356d240026903160006008108f50000e080040731e8000c0800ab50ec4c0800e3547cc002e0800419011478800608015d7001a7c803e0806439000d408070080017b08007bb00dda10042081544f0001a4800c080082900221480a242e88000a8c51c90048e0802f0500207481621ba7300030086c90003c0800359008278806c0919a0004c0803325004098801201e8c400420813b2f00012080060dc38c00180800df3170814801a0800be1002770802e0801ac903260480e408002950a2b4c8212097b68007c,
  0x80153700256883bcac41400018080041b08006fb004751000c166e0800160bfb8c004409d628d000014800a080547100069081ee089379f0000bc81f00801df5000dd4802c12fc7c0040080137b0d5894803c02e8e400543ba0840008080229d00602c8034080010741187c802608003d7008b8880460801b910a7904805a081be11000f788020080addb007e88801c080120d1f5180803c0205f80050026318001c379e30000e4a5264003c037364015408052c7005ae480ec080189d00799c8216080014b018a30822602f1e400c008009f71f0b84836e254c18006a10302c00500813b790014e48066080281f05039880180802bcd001f4880361be65c00060736600018b0ad30007c29a468001e08005ab060294801a33c5f800700800cb949d65880aa971a1c000c056954001604b57000120800f5902dd14800634bea0000c080006b70ef188068,
  0x8061b500585c80540801981214bcc801408020b90012148004080048b17a3fc806801a8f4002e0800065080069d028801000c25d9880014038a4000d6c75774007e11398800300856d710001088018c52cf800063fbe44003e080ec0b0014008030080ede300106080241b59d800580800e5d397098801a0800de500237480240800d8d4690548088080035f71729481ee593d400508080008b0800425019e910012080ab5b00038480084cd414000a100001d2a3288800c08d63000620800aa906eaa480ac0bce44001e080089b06925882a02f98f800385a56a8001e01bb2c001803e914003c0f145c0006086b1050000e880240a8d30001c0804e91000ee880240f36300038080546b000620805880be90004217948400560803a51001b4080dc490cf8008c27023000cc08008ad00a298800a0a8b34007208069b5010020806e1740ac00a6,
  0x7a81b80050a4fd58010c4cea8000c06fdb000002044684003a080387d000bb88026080e96900019c800c08035b70029cc801c1e2eec002c5dc47c004e01fb08018003d3a800100800025071d18802a080473900098480300800f076971ac800812ca34001e592d78077a0803b8901429c801e080033700eab8802eaaa5f4003e080e93b002350803a08000ad30446480b00c0ce1d000004802208c189b0000488036269b8c004e0801f91046b90800c32fc880042087abab000084804812e2ec000c077f04000c0804c5700447c804e080b105004d88800c0829d35000360804e081cd93000084807e0801319010ea880420800049036804801a080068300efb0801609fba3d00000c801e08006a100910880264a1064001e0800b293990e0801e080011b08004550466050156080122900579881a208006551208048332080538f02287082a008034a500415080340800191080047f02fc590008080235307f7d8800a,
  0x8003df149ce8809207b43c000a034d1000d20800a67002784809608004a303b760815208848bf00001c80ba0802d0705b258800a07d91c0014080037302a3ec80228214d800380800ec30074d88090026ba8007053c1d8004a080125f01c43c8118080269f02b17c8092039130001c1743180014158ad0008e08000a70511a4807e0804e170161e8806808008e1006508805a08028d50056e480ee58159801b0080007f730038825e08002d70d578c808c08009a300292c80d6080b2fd009558812cadbfe00018523ef000140800edb3767788084080003d080008b09efc10048082629f000b308012080043f02a0bc8018080134f043024805807c6ec0024a874940032080af9f000680818a109d64013464da34016608bbd802ae081b905000efc807c08018eb0055d4807408028d900af84801208001df0800581018699004208018d100133c800c0800fe934c45c8052041e08002a080065ba277648006,
  0x189f78001808001750e1768806208000e9054de4818a0806c910021308182080175d0fe7a48018086a7c0090080ec290033dc804008023b1002e7480020805381001cd8805e12e1e40060080120d13c6a480f808069d300118c8424097bcb700000c800616e1980024080b1790011708032082f4dd00021480f0113ef400b80801e6d00c4ec802c0800db701562c806c7abda4005208008bd0691f88012213a2c00142465bc00225237880054023e5000180802a89000f6080b00801b73028c40834e080138b00de64801c0800a7b00195c80740800fd1006f94801008008bf9df20c807e05b7e8003608036ad015dbc807e08006f7508200803608007eb1fc9d4801a08030df0042e081184560f00186080d811000b04819e0d63c800568edbf40018027e9c0040080422f00ec4c80380807fc3001c9c802404beec00ea08000ef080011b358301001254f3ac0016157ad0005605eb6400ee,
  0x801073001b9c80020829c99000820803a08002f90054fc80900805beb00b334802608001d308002830517c100a85abed00004080e6ad000108800802c2b8003cb1f9e00018080d6bd007e50815ca2efa8001c7b3cc00020081aac5000700803a08002a5026124801e7cba50000e023c9c001801b3a4000408116ad001884801a0e27680024081b70d000e80803c080135d0031a8805851031800aa23390c00420810b2f000880802a11310400400812ea70002ac82d00801591001074801a08047cb000e3886a211639c00400800e572d75cc800c08000a707f074803008002dd0334ec801a0803c85026678806011aab8003a03c84c000c05f6dc00067e36f0002a0800cbb6007a480020859b8003671002c001808001df05726c8028080832d000354803203e5d8005abd46340082c7ec900012499cec00140804de100382c80364996d80040,
  0x800b5702f06481260614a000120297fc0026080115930f6d0800625f11400540805053001b7c803c08007eb003ab48066080b24900129880300a9e0800162399ac00360805c2900378082160800e7d48de3c82be069168000cb3b5c0000218611c003608050e3000770801e080147101e40c800c01a7d4003a0800de700466881622f0d54018850698400d87833a400120257e000180b5010001e0835ff5000214803c2ac7b40060081f25f000464801608025e1102930800808217e700020080480800e5752a5d0802808405bb0001e080840b6958010e6dbb1c00060804d0f0005d0800c0800be9018b28813a27c4cc001808005cb00895c80282d8e2c0342d27ce0000201f77404de0800115044160800e08006a100938c801e01e9e8003608007551e593c8006080046300449080122e1f8c006408002874c81d4802408005b3007254803c,
  0x37d0dc004208097c3004bf0800202ded4042ca3ee540304a35c6c0014084214000a0617d000427588a4004a0827265000068801615f7bc000612ba60006c104418001808002f528729880609c508801821c21b4004608001514e1f08805008076c300a678802808001010800139019d29001e080016700b57480060803b11050550802a080138b09ec7c80b080810c002a07bcc8003409bca0006201d68c00a203c77800d2080c623000454800a0a0f2000662fbb6c0006025b480026dc23bc00be080849500b280802a17037c00c2435e9800d805b298025c22fbc0018e08038cf06299c8010082ea93000054800c08035dd00756c803c085011100003c8012080122314da50803e212dd40274021f6c0092385a48002e573b040008580474006401b7140042081a93f0000908072,
  0xaf9c4005a080011b08001750651090124bd198000320eadc40016a06470001408010030144e8801008028bb0a3f988054080050b3e7c0080440804f6d0002c88010c1e108002046070800160843d830001d4800c0800137080029308ccc500b00800049080015107f90500c6080042500ef98806a0800dcd22922480240802f1100882c806603ba0000d259f634018e08017e1010cc080160804ea10225b4825a080016100f0e08484059f880066021a14001208025130ca4b880080acef800340803f6704cef08002022ce400600800f95001354804c0326ac007808040df000774809208001eb096c80804e05d7e4002e082e20b0001f8801a080a7ed001a2c80700805d470007ec801e1365d8001408011a7000d108016080006d080040f0975e5002c0805a1f00055480ac080a2f70005dc804408024cd00154480068793a000ae0800da302b6ac80a609a188008c08002090eed20800a41fc0400300292ec000c,
  0x6126c0018499eb40036868ea8005a01f08c00260565b80036080454900301c80040a89840020080e3270004c4805e0801525001ae881fe080034700be5c82120804eb3030128804c0bdf600020080009d08000e9052f61001e080042500614c806430c0cc00f641f250000209d774000c08000950ae76c806a038a00006e0800b7b0704bc800c025364003a7c660801f412e57001da081d7eb00022c810208057d3001d3881020803ae5000844801608002e70142f880146f48200058080028d59c1f0805a064374000e0800119080018500cd61003408024a10f0c18803608e62c000e08002b3007e70814808002777f7a6080ae080060700845480622e4680001c080065302c62880620e870c0024078db4013c080007f02987481620800493078900822403c098001c08000bf1b0a8080300d33e0002a0806997000dd4820608ab5b9000040807808004fd00dc30802a,
  0x4e2618012001aaf800104d3e68002c08056390158c0803408018d70070f88048098320f000018805c0802a010201508022080340f01323c808408004a90382d4803e6b1ab80142090103b000024802c0689cc0010080048b004b2480065beb4000320800d4f0220248030b9e39c00820801d870d4fb881740824965000e10803208117a90017d480760711c00038c53990004c08031c70043f8848c062e200126080112d00252c802c08000e30800607011cb5002a080bd9d005908805a0801aab000ea48018080094d0050e480723bc4e0004252e9340048094345b0000148016080e01d001e6080786536d0002a196584005608006170028f08012080254b00757480181399b400300800971015f7c801e08000e5033f408066080074f2e6f0c8024080065b033ee4800c57731c0090080268f021f7c80362b69b8004608001070c7aac803e08054490093808054080110b004e08800a08ddd7f00005480f0,
  0x81da5f00189880f4080474b001c80810a4ed7a4009ca321040046080000d080043f287d7900680800257365668806a08001b1015054800e0ff6e8007c4a30100048818ee0000c080025900dde8801e1dd474000c06621c00682d21a400a201d06000167071e4000808009fd01131480120808041002780809608091bb0001dc814e0e98c8002006a238002e08000d30800373035a85008a0805f3300aba881fa47bb2c028e080028d0064b882bc01f380000c0b37180014080033500d34080660800737254f6c801c2faabc0048080045500339c800605022000180803571049410805608110c300095c8034080044500ad34811a5d3738006e08007f717876c80121a3948013e08074a700249480040806869009fe4804253bfe00024b40588004208017cb02d99c805c08011590031b4804808000e3080044f01687500f628a960022803437003ac080524b0019988080,
  0x8054a900632080483fd2b00040080153d0083108042019ca40018080234500c114800c080032b13be4c801e08005110113288084a4a000006008004a30033c082721bc46c01a2081392d001098805a080c94007a080471700a39080a802e66000a0080015d00f8a0801e08002e33ab2dc805c08006fb00219480ea0800e7d247b088174080018d047590801e08015b500733c804629b5a800360801357005fc4c024080303b000bf4803c080079f0040ec802a08169cf00118880aa022ae4002408073c100cee481120812e69000f4880320707fc001008094c3000da48066080258103fa98803c080002b080006d0ea7e1003e08005c90027048034080015104f2fc801e08002d78591408038080092b12e8f0810c084471100004880740800b1b3261b080224c4c34002a070d28000c080161b04dca0827c0804273000a38816208017c900471c820608001990c4ec881560b68040024080e90b001bf480242dd924001c032784003e,
  0x807dd5005124801208002837d7120803c19b2e8001e082c983000bf4800c04074c00a8080022d06497480aa731db00126098344023a080058f01cdf080040800b23993c18802098c6c80004083ca000240800c9d010248802a08e5181000024808a082cce30004b08012a74fe40042080032b00e8c8809c080050b0348f0829408023b1036a388098080759101923881420828607000da4801408185cb000b5c81961ef1e000320b320400300800cbb540b748018080026b2e360c806c09e42190000148096080064700cff8801c168030001e0803afd0108cc808c0800293013c6c80460811b21001e3080680801525056c00812a09612c008c01d1dc0244080095f0120fc8134080bcf300226c80540803e33008c6c804812f61c000a0e9808003601bc0c00aa021cf8000a080016100fbc48002080022d0800265011a8100160803b3900221480320bba9000ca06768c001808010a30511d48086,
  0xaea58008808000b509ea48811a9e6e8c0312774e40003c096ff9d00001882f0bd04e8008a0808b1300040c80060ba44800a869dda80042694a84001603ee680008085ba47000088801812eae8010c95bd70000e080139101e2a4805410001f300736c80ba60c3f8002e080004f30a49480300801feb0ba624802401cb8400240802e0d0006cc807a080065b003838800cc27320005808025970de9f080f20804d27025b1c83fa445a5803c20b55140004080160f009c0c802c0800a130027a4803a942f0000b602f5f400420a85f000040801529001758802a33f12c0006080143b045a3880309e1b58003e029edc000a080055d0145c880260816ecd0000ac804801c9e40034080075501601480420bfa30000e08028bd0e354c807008d0e4005408033eb005a9c81220800fb30094d881a40877c0021cd530980022,
  0x81f2df00041c801e0801a2f004d3880280800df360ca68800c08035a100f000801408003cb011878803a03df8c00180800dfd008784802603d3d8004008002cf0175c8803004a59800300800cc72871488012080d7830034ec80200b4c1c00640800209080025902e285003c0800b890381e48008085101900002c806a080564d000f60806208447a700014c800a08010790c9828800608002e707f434805a0b9ce80024080595d00114080420fbcac003683bf50005a080154901d214804a01c058000608001a300b3cc80101870a4008c44e1840016084e30b0001088002048cf400b808001010185f4807e02e12800b40800a7f12a44081c2075bf400ce2c0f60009001aa80008a0d2c5c00e451136400760803c17001728816e06f0e40014080357d003904803a080026905c6408012a2e2d400080802fe7011e6c802a0807c3700d6d880700803d1b0003a8801a08017e900d2a4807e,
  0x80011b228bc0800c0736a8006602cb4c0078080045500b45c8010048e04006c0800049220dac8020328124001c080e8690022a4802c0b9594000c68582c0060233624002201a508003006898800323a4b6c03360800b2d42f7d8802e02736c005408006a1031fd48054945cfc0024082398f0000fc803879deac000a08002a1018ba080cc080241903e59880860802f4b067cac8010063474000608021dd0a32f0806c0800dd51228f880c008029030dafe88242179654000c08000c1026ee4804608002e70089d0804808324d10004808066a9a9c401080801c450017648050081d86f000674803408038cf0044ac809e7fe92000060802f110a6e948004083be0300006c800208018d90d53b8808a0801df90018dc80100dff14006e01de2800d80817b8001608117df0032c48030080002f0b20d4803608016d3004d7081160505c405e80843abf0000d481f8,
  0x8101ab00434c802a08260530000c880660865aa30000ac800608004ff117af08034a68ee800200800e9b0e38b8806408003d1baf420800808000d3374dd0803a08013910082ec80de17ade0001203d3d40086c76030007e01e47c00882bbd2c0060123c84007a1671b000b4028658036c30f0100138080cb17000280836a08006830266ac80120800ceb01d058800c467f70000e08068d101eb5c800c02bcb4000a058728003c080183b0073508012080056502bc748092022ac8003008006530a490880280818e8f0000d8801e0831fcf00009c8030080ba7f002e2c80f80840d0b00004c8034080013922e0fc800e0808c990003088028046818001a080a3c7000424806608015f7104b8883ca82304400440271b400340367d400920802aeb062330804008009f70664b0800c080005908000a7058ff9004e2245a401f408057a9001e748238086445d00012c8030080682d0034a48002,
  0x582f1c002a1baa0800a8080013902c64880060805293019364806a080008908000a71943590018063e88004a0756bc0052080040f852d20819a080ebdf000e2481a25d0fd80284208760002e08001bb08004e1008bbd0006081059d000648803c080010d5e11c080141c90e8004e0800679080078b00293d001c0802da101188c806e0a1518001e08001cd022484812407e60c00d4080098f02102c805e0800e2101488080780806b93006330802a35ec7400800800b1501159c80240800841a04cbc805a0813fff0010c0804c093cd8000807f56800360809023006b2c806c082d58900008c816c085501f0000fc800610000474dd87080120eb7ac010a080050300330881260800fe91aca8c848a0800bf53322c8818e08029f300248c8034056b440030080a6c9002e748018100001d166014803c08055a90005f4801a1c8d78000c08000b5d6a600800c066758003c08005ad880750802e0875e39000024807a0800649031ba08012,
  0x9619900006071bfc002e080015b05e60880300800115080017b01a17900f20406f400c608007370187a88028080041b166a28824003bc5800c8a1fe880010c22ae80044133b10002a08c3ec00600a855c00b4560914019808008f941761c800a11c2b00006030c6c00b408007cd002afc8030279d74013e6596400020080102b00c500801c15790800a20800bfb003234802a08004bd00ed90808c080040f0052e8804211e16c03880801f5100177c80da0802905000ef081a258c35c0002203978004808cbca100003880ea0802fd1005404801008011050011f4801208697c900006080080805cd100f410800a98790c006808047a50088ac80be3777900014081dfa50000f8801c080015d166bf08060080033d0327f08096080438b000bac806e01de18019e08012b30076c4813c08af50700009c801401f3dc00d608008f9a65240800809160b30000508012,
  0x8092e7002894802a0d0d68001222705c0010428724004e82b43801026b8c4400900683ac005005bf940042080107b0b6f808066a96e8c008a100016f046820800c080078d030578800a062484006e66a048021c0827e0054c0b06a49000008805e01b5040002038498001e081320b003814800a092be2d0000188030080d7a100019880c601bb3400441a1d7c00160801145023028800c080039702c700801e080010703f5f48006080285d01ed08805408a6b3b00003080026934fc003c080364f03f8e4804c080037100cd8c8078083cac006808007c300dedc801e085925b000100802211ddec000e0c8ea000160a1a0c008a08014992d0c60807a0800c2f26e3fc8006083abdf0006e0801c02a70800602f053800420800b15001af4804e080580f01a088812c0801a8902979082e8080132d19cf20803e4d04740078084a340012,
  0x8002090800241038cb900c8081a7010000e8800c0800b510023b0805a8d974c0010100e3c00120dbfa800480800f9501330880980601780094080035f6711f0804a14653c003608008ad042a7080b808000fb0800655022201038c808ec8014208037a302e4f481c801be1c01745b3074001e37cad000320800d87743efc801217aab8001e08015bb007cfc801608000e57acc40804e08001b72044d4802c0a489c00d008001c103690c80500889dc003c3e998c0096121178000a085f34100012c8002080085f9fd3d0802435f518002a336ea4001601b70800bc085b08d000050801208001df08002e3013355002401f11400460802345003798802c080156b008b40831603327c0066c20718015c0840fa9000150817608004430053cc82bc08002a518050480d8b5701c007a08001070800337020199002202f78400080871fc004e85a5e80016080518f00285c8038,
  0x80153d0055688054081ce19000a20802a01d48400667e120000440d00e800400800e09001de8803208002ab095a9480420800119055870800c08003cb189c38801e3975dc00100800a7f0d34c48078080009d09492c8038080478900e10480540c77b0900000481da0800b1b004d2086a0028020005650672c003a08018d713ab80804408003a11defe880520800dbd00299480060800fa30165d8803202651c002e08012470200b8804a4ebffc00240801fff09634c802208008153056b880e68631bc000608096fb00dc708010080004308000593950d100360803ec5000b64802c0802ff9024ca480240800095743f84800408017cb007194800601cb90000826fec000640800e5714c08880a80d243801fe0804b0b002d3c837a054448015c037b8000060805c0500636480d2152410007290ae1c0162080146f0ace28801c0805219003570806612525c002a6a3d7000540a8e280018,
  0x80036d00719c801201bb9000061acb9400701082f4002004d144018608003b302e9b8809c0493c003760bea04006e08005bf0182488010080024b01e7f8806608016f900a8cc8066080003b080006b0429c1000e03449c00480806cfd008b4c800a0801951011d0080980407f0001e0803e11000464803a01b120004a6a00840006066f8000b2022854005a3c19f8004808051e300d54882760800cf10601448026080edbb0006a0805e07b6b4007a080061f004ed08036024014002a106a300018080033502480080062392cc00580556ec003e1c41e80078080199312f638804006a3080056080041b0a7a44804008004450034148440a83a9c006c026534001808b472d000044806a080080f0186f0801205dd74000208030ef048c8880fc2499d000d0480d50003c100002b4dc9e8828a44159c00540221fc000a,
  0x80028701ee1c807e03fbe80006048bac01620800e21729b58849802b278025223400c00140820def0000ac80600800c770bd95c801e01aae0003405fda800500800aed0051f8804c080bc5d004500806017cf40000e080228504f5bc8054d71f4c00a80801feb02696c800a17f0e800304047a80002080023301688c802a0381e000d808005c962cc9080820800107013b54800c0801da503195c80360811b550007c8807408015370f6a4080120800d1322bae482820801c4f0012e8801202a434002e03a0f8004e0801b3b006ce4803e08045f7024e80821c1ceba8014e5a0f24006e080017b46a090802e1266cc008a080136d06ada081ce8debec00ea15471000480800869c25ce080e40832a7900004880020802e3700620c80b44e668c013008255130010bc801e0800fef000ed0802404918800aa080e683000424800408dffc002c07d0fc0060,
  0x800287770ec48066080082912fc388072080ab0100030480d208001cf1c4180805a30896c0010084fda7000054808a08048970009a8801e2fbefc001408187d9002804802408126f70006ac805a530f180036036e3c00ee080028301239080780800a8101c200802a08006cd00a0a4803802314c00161eb130012e08101ff0009bc801c08002f9013fec801808005930c2f94853608183d90025a0818003bd20000c02e50800762f40b4001e0346e0000608051b9007b9c800e080016f023af880240822b000e818b0a0002ad869e4003c081174000812c76c003a0851317000090801a0809793003db48010081f62700012c808608006d34ee6f08058080202d02820080a20810d930024e480b4080115f07aacc800888654c00a83401fc0016080266f001d288008080269f0129f8807608003290c207c800e5273f00058080016f00f000800c025c680030080386f003a988012,
  0x745648002a08010a522337c80120801df50a65b080128b694c003c083e32100008c801e69b2e8001655518c009c06a1ac005a080181d00d620801406be88001608b52400500800061080017b43376d00720973e80060080013708c9d88018081c0c900027880040868bd9000150815e7ed3dc021418ec6402a208046cf009d18806c08004a9013130800c02c9380076080155f01ae7481d6478ea000a81a1e9000160870540032084b48700004080280818247000c90807a9ceb1c004c0804a7d01cb9c802a08015c517391080200228b000280800305a0b300810e080166d00f8c4802c03af0400a6080393d0248408042024cfc0002889f880052080017f010cbc801e080289f000c48800e0a34fc0034155bbc008a1d5d40014c080070901218882f20af56c007e08278cf0008e8801e028a64000ec95dd0000a080586f00093c8044,
  0x22e08002e06309c001408007270b0c0c801878b2cc002808d4edf000084806e024548005e4b894c000ccb41d40008081ac5d000c2c8064080a0c9007b248006080016f050b20800e0810c1f000acc807c031d64002008002cf21440c8036062c2000f0080003d080010d074601011420b4c80180082112b000148865a0482d4001e044e78009a080031d01eabc803608e3063000018800608019a3016824802c0ef9a4002e039ac8002408000d3037440801e0878c5500009c80620209c0001613fb6c0036080d8670003788024744720001e08003f50b2d94804411e42c0016080026508003fd011af10024080353b0009d88050023168001247f8fc002a0315b0003c02a6980028080013908001751c699900b472cae000e008002b3009e60806c0694b800ee2ffc4c01bc1d540402f41b5b5c032a0800d8b026a48804e0804e530190ec804a,
  0x8006bb00781880b40800b476190b08056080556f000d3c800608033c10319e880ea0ed974006a08000b308001850cc15101ee8104f4006c08ab1750000ac8066568a90001e08003fd00c6748060087e2ef00008c8022080001f080023b720ed1001a0cfe2c000a0800a7501cea8804499a1e0004c080e5cf000b8880ea10959c00de084b67300007880800800a3136f328808e08030a3000c6c84d01567fc002e08021e5012960818808006237444108030169490002e0996b8b00000c803808e8dc000c79da14000c3f6f4400ae174ba800104a131800320a561c00040a4c56500000c801e0800761be4250800c074568002608000b33b488c804c08435d10002ac803208080ad010610802841d36000365a7be40038080279b00412c80be08ec25d000018872c0801e4d006bd081b008001330181b08060084b9110000908024080189b00fa98803c1ee130002608757b700004c801e01b5d80048,
  0x8016db031044801e030c48009608060ad00261c8020193e34007e08004d5311960800a0800f0b05058c80d2328818003c081864300069080300800a3d098af0805cd495b8000461cef000360801e130095dc800e0222c800a8080087103d47880580807a69005e08801808001e7098ad880b60835639000094807c08035e70015fc80aa081d0030001a0837208001d301d95c84007a23d4007811c7240006ced9c0000812dab0001601a4b4000c0837cc00508a2d14000a0803f8b005e9880801023b8003603512c00300cb506b0000048012080611300b79880c008019a300a178801c01cc50003201acd4002a050e18001c08045050005a0806c08052090003a8800608009a30089dc80f00801f9700fa5c8236080020903ef3083340812521000348800c0800fd30090f08006bdfb7c00140802e0d006e8480041000065094164801a0d558000600838c4b0000408004,
  0x1e4b8c0076080e243004e0081d02aa22000a60406d400240802cff005574800612534000480804d3300063080ec377de802620fbd54000e0809b9f001468802e335f94002a0800047138be88014083363b0006e0800a0803cdd0218f480e4080120d02388c801a08000472039508036080183b065df4807202b64000889ff750005608009fd01a71c82340b473c01a403b2ac00040801fd30a46ac8066080101f1d9d00803cc8b81800602d052800541327e0003cb883d8004208000a708001152b18bd00326285400228080170f001510814a08057d300c7dc800a08038c5000a08800c36fed00042080008b2d369c80141142fc005e0800bcf0030a8803801f0b8000a080efe90014dc80ae08084e3003f18805603e9a4003408130c00080836e2d00044c803a0813e91002bb0803c0acfc8002c0801777093500801c06e7a8008c080004f08000530659f10016,
  0x215e0000a3d47fc001abb4518002808000b5080010f2a1f9900180800a7b03cb2880360804549000b6480068eaca0007e4e48b4007a854d1000600800f255ca8908010080049d003bd0801228a1240042640c98002a0800b9b00ad348032a9d8f0004608006530970a48014080101f000eec800417b82400721ab050002a972e1c004a08036070178d8810c08075d900603080bc9e5598001c0803b2d061aa081c808002f52a5f1080ea089f31f00005481e0082457b000264832c130a240028080026b4e878480200806443010eac807069c8c4001408001b100b4f4804628d1c0004a084453700004c80fa7adc18007201c6bc0002080ee21002cf0802408039fb052738802289b26c00420801ca30155408026080116902c9bc805408001c9080041b00e93d013802378c000a080017b0094c881d0080049d042698807e0198dc0028080015d0a755c80300852c930003248008,
  0x815c2300015c80180328a40084080048100f56480020800be1336e80801608493a5000444809c0800737687054806608027730aa490808a08016ed034a1c80781c983c003026b55401a003da74002803bab400121dfb08006e080076d93c02c81ea08000b3126dc8809808022f7005e28803035c67803fa08003a11103dc81620c9e40002c0805aa3002818802a277d74000435ce8c0012170b08000608005ab043554802008006fb1780cc80788e4a04000aab2688003c08008ef066c6080785543d0002c08022ed035f688006d340b4005493a21c006c025f6400121fc318005a2c7b6c001e08009eb032ca880d63e2e9c0008074e1c00105e0e2400aa08002dd0082588132134f6c007e125318001c0800ef9138750801e0825e9b00018c804808002ab08003a901296d0152146c8003fc1b9bd8029a08073e700eb1c805a,
  0x80151f0d141880d2416a6c00202d371c000602b9a8002808011ab004b788390086c88015c0802dc50168f080180802c5700da408008080c221001250800a2f1d8c00200814a4f0004ac80065c5c1000c009d66330000108012019fb4005a0762c8007252f1cc0006061508005e08004190057248006080003d080004370b841000c1d911800060803a5100293480b0081bad30013048006080079f0a109080669bab74004c08002810e7cb4803862e24400068a9cb0006403a45800200825a29000748804267218400d20800e8707aae085b810f7f001ce10000b510109c800a4f4a00001e040f8c001a08001fd20ee5080a80802b69035740800a0801543028b24811408002bd12cc54802609e648003a12a7dc00540265440006087fd530000f0800e05d074005e0801945000c48800271032c0052080be5b0001b08020046610000a,
  0x80003b12d86c80660a79a000d808064ab0004b08110082207b0003b0806608b7b6300005c800a080016f3f9cf0804e080251300168c80142461c4001c0e2a0400980801f7500aa84801e0bbc78002481cb00018a02a174038c0d5b74001e5652e8005a526ad4003a08045f5001410801403eab8005401f820002e081a8a30003e4801a6f9310000608008bd01183c803c0547f40034080b20100093c805c080028722160c8004116de40056cfee18008a01bf6401360801253009c488104c563b0001008005092f5050800c08001756dada8800c26bda000da080281b07141c809602d500000a080028d00b694805a0804be50019c880140800f951cddb0804e088a6a300003480480806887014294808a207050008405831800300d5dd8006a0802335099b04804208000171904108096080006d03f9e4807a0908e1500001081c2274ae40172,
  0x80380505c9f8803c7ea99000607ab3300046080745d0066b4805434b03c01f40804d9b00d744834e0883f7d000088802402d590002e08072c70032dc808a1653600006080bcff0010ec8042453030000e08008dd09edc4803a080076100dbc08078080b82d002910812205d874000c01a05c001004e4bc008adbfe4000ce080079f37abac8004083598900014480960800355080035b0274b100022c43a40078080232f009c2c801c37e7ec01fe1a9b98056608039830098e4802208024f7016e48805a0800acf6a158c800e2ab588001002fce800140408a000280eddb000240800593006a6880260800b110ac7b4801812263c006405a39c006c083abcd0001a4802a0800f0730616880200ea20800180807ead001688800c03ba10004e38a99400ae0801e25001c58803014a2a80036080067fa4b4148024885554008e080a475001698801e,
  0x801a03000d6c802408001250276c4803a177ab0001e082416300057c8008080690d001ff4800cc6651400c60847005000320808acf570402c208a8f6700004880560801837063074801604c53000060800dd309fedc804208002a100a560802c876278000a8a7ecc00980811fa50019dc80340421d400746a0c5400100381fc006e96ffe8003c57de8000100801df5001c208050100001d1e88408046034a9400aeb6b9c80032080010f010924806408cc9cb00005480e604ce20007c08273e300028882a00a89a8006e080279d0016e48034155c94004e0814da3001ba880260755b4004619515000560800eb76943c4806a08001390eae7081620904ec039e0622f00016099f24001a8869f0004008005ad041d30800808001af02a080802808018d9021cf0805c0805a7700c4d8800a08095b900cbc48020080170f0044448036103b880018,
  0x80043f008b04801c080005910d5ec8072082458001e0805125001254800e03830000180204b000280800101072780805a394fd4008a08016552c1bb8803c080d355006540806c1be148002c259f3000a003ea90003c08009ef04339880500c0028000a08011fb023a5480140800295277a6c80482125340012056758002408627a3000080800c142e68004006cee800720800ce50107dc8068027c6400580801b3b1064f480c208005bf011f0082941c5da8027a080793f0037ec83ce08072a3003758803a0807e790023dc8050067354000c0801bef1911dc801e080194500a760803a0800fd1005d84800e44041000100803dc10017708032c0e7340016080159b00e3a080d208003130047ac814c195db4002209ada000240800f4f03a4888096080023b0f5bbc806cd935840026080103f00c1e88046080020b00972c8020027104049008000350c9c848008,
  0x80007f168c00801a376db4006408651910001148024cc054c000c0800b7b1f0a4c803e080387d002078803a057ce40050080160f0040ac802ec9b478000c0800bb90131a0801459a4e8001c2994c0003c026ad8001e0db2c400540800c770f1dac8048081099900048c806c40317c0050080e42b001754801608004452e7e5080240805e310054d8804ec6576c00fc0804b0700d494842c08163f100014481a60806a8700037080b808001d318d5c0802621539c0030080035b0800409004dbd014e0808a230005e880e60800083080062f042f4500303c5d2c0028080094d04ffbc803c080103f006d448012080064700a32080620822573000254809c075cf4007808068710120dc80900800821001cb480360db368000a130284000c08021c7001f5c802408007bb8e13f480c605224800b60804f81024b44841460c2ec01ea080014b080025100f1810114532cf8003c790c200002080285100d7d480b4,
  0x8000950f229c80820838701000618802c083a8eb000130803c669538004608018ad000c9c81620800bcb022d2880843fb4c000620859f5700010c801610fef0002632735c00480222f4003a08010850ce10081760a47c4002401d33c00180632ec0084034d740256b3f74800d208003370052ec8098080046902f76480120838281000290800c0800773005858803c0843c5d0004a08042218464004008002930800821006f0d008c1f6dfc00f00914e400ae0addf4500000880e204e39c013463476c00a053a33c004e080052700e100803c08001d32fe9c8801e01b8dc0002080075108e798803035c9d8012002e32800f4080064d03c6c080060800259037af48056080004908000b58cfa09000a080194507364480740804219005294837808003b31ca02482281430d4002815965400200828fb700016c808408010bb519674804ecf10280010080029300e148803c,
  0x81d197000084801a080a3e500541080480801d1b06a6a0800c08001b705f5e8801203ae3400a00801a030034ec808c0817d89001fac806a080075700b8c8801408003d100b3908022080222b025344802a1fcc68005408067c101cdd080320a4edc004c1adf3c004e0e9298000608055c90009cc80240db75c00120e0ac0007e0802531000edc8056053038052608003d100438c80a803267c0110080017503400c807804c30c0210080207702bbc4806c083634d000164800c08006f715d0c480642f277c00620e1df00078081962b0012a080341056a800360806571005ae4805ad3e0d8004a08061c900db1c805e962448000c080007f02a2d080420800acf1d793c8020050a94019030954c003c02c9dc012008034c9000474802620b808003c08041150054d081ea0686c4021c5a4ee400c2080017bbfca8080480800fa30014b080280800b510083a0801a,
  0x1c4e34012c058024012c9beae400a812ff8c002810e0240012149268001808011fb061d5880080800251019e2880702fd948001808003a90f565880420487bc00540814ec003c08001253baa8c801802145c003c02895c0044081e1ed00080c83d8080b8f900af04801c9d761c001a08073c9000a48800408000f108003ad013d11001a0adf8c00340813b950005dc80360802c7700127884b815e428001c080001708000350ca9e10002039254001c0808d5b00a80c804e0311b800180800ec30b113880120a03d4003205b8b000280353400066087ebb90000e48008087191500008c80280c2cf4004a081bfd900040080d008065b90002a0803808023c501d8108006081154300031480180bc4e230000048042080032b28a65080b4047f0800f6ac2434028e08088370001c080580800265012e10803002607000961e1284029c08004a91ca34481b4,
  0x583554005001c1ec0012052d480066080035919c2c4807037ee640006899a0000d8080061f032df0805608007c901f34c80661fa668006a081883b0001148090030c2401286373b4001e080036d3fb048802408003e5019c90800689245c0022081bf730000c0803c08000e9080013d018f1900545d3960000c9783a8006e266434007c0803cbf05a8648102080029506c810850c08057b500041880240800a810a0190810802eac0007c1de998001e092a20b00000c800602eb00001e08056b100e19c801a914330008408001c108c698804c08001f72bbc30806608008f9028c4481040806c190003d48136080020904e39080180ae48000860802da900061480461b35580020408698001e0809e330004c4801c080d2650016d48086043ce80006082972900010c801e8bb220002806bbb0013a08071c900be0c80c408002690accbc80c21636f00282,
  0x5f2d400c60858387000090801a081f2350009148052080205f0017e8800e08203350006d4808a080015d326368803a1cd16c005410cdc4002408006110d34dc808c08007db19e9ac801608128cf0002a0800c22d35800360973f2f0000248002d930780090080009d08000a70cf7e901f20823f590002a482560800191015b588008294aa8002a0800407018a4c800a0800c9d00a9b080a8080002b0c8d6081e2080cee3000a3c813608001d300ed30801e086b53d00003c802a21ea60009e01cdcc0016080089f167658800c080010f080016100f36100540801bd100100881080276a800d804bdf80032080321701fe74802a080004f080006d0d5d410036037894003c080c8b700023c801002943c017c02aea400a212050000060809f95002f7480040800e2702d084803808003a91a676480dc01e50400fcdc242c00a4076544002e872aa803e60800aed00167c802401a30c0010920e14003c,
  0x58278c004e0807d8d001b4880bc0a46500018080a651001580809008001390e1ee080407e49e0000608125d7000e048020080033d03fd7c8028080cb350003fc802a77595000140a80c8035a2d73dc0322080281f003810802a63317400420802755013e48800c0803af30071a08012080249b0a6c5c83380800709281e3480040242f4004801be7c008604037800100842047000258802608095b10006dc80400804bb5001dac80265b35b0003c0800f070312b8801805df58000a02ada4002c0805da90207dc802e14c40000b408089270001c880080809de7003e388006080222105509c800a08041f3000fd88032080099b0883e480240808c390032a48058080089b12b37c8006080019101410080020801b9114e75480940811a9500134484b2083933500005082200830e65000090819a4c2ac400880353f400020801b47002ba8801e08002870071ec801201cf48005808003290050b8807e,
  0x8006234e0bc080849f3d7804aa080025f3d1354813c01db1402b417b15400060801733023ba8802a08018d90065cc8096459c28004808003c70aa6488046918ce4006c0805fd50178a4803c0800287042c0c800c030e7c000c081523b00051c803c080d5c10015fc800608278b3000168803c08058f10023a080484fcbf0001a080e2c900083c8016080009508000c5055411002a11bb0c00060803dc9001530801408031db0063b8808e0804789000c6c802608151db0003808054080137b001768809c080003b0769a0806409430bf00001880180800251017418800650bc74019a043ca8061205a6d400060801835096f088036080795d00962c804c083dcc0018040b84001e081a11d0000d8807e08066e300a38c80180f5214001a1753d8005209432c00480805d41007af4802438eac40024080102502dabc8054080152505bbb480064be7300030080094901a79080023750040064,
  0x805945000f00804e347cdc002408005518da13480320a588e700000880760817fd1000aec8164a3f7e400600d3c6400780802a7300142c800a0802975026dc0813208008712060ac80e00801307019d74806c01fe04002a080ce47003e90803a08163f9002874801e08007c3050f4080c00800e27000fc08042080380b055884804a08018f500209881320800b1b06877c84300803599003a8c804e05b4280002080db310006d4800a080828500033080080801fa5026660800c080111501e268800a5ff70c003e295c88018c08000df0a9ba080ac68dfd8013e0823371000474806c0812fcd00156c8054a168a4003c080d34b00159c80020804e05021df080300c5450006a0813dcf0026c480480859ced0001a480140801a6b06fe1480282c4354003e0711c8001c2f0760001e26e56c000818f8ec00060b663bf000008803c13cc10004608008c3175fa48042080016103a5c0802008007550116808060,
  0x938ce900002c807c091ce4f00002480020805219004a80804c065a18000c08008290b4cf0803c0800313043b78808408039a70572d0803808000b3080016f016c6100781bcbf0009a080092b0acf14841a081e17b0000a8825866f1c8006207e9c40030091870900001480ca080044f00402080300800d3d003fc080aa4d5bac001813fd8c0018080125f015e9c8070080038f03ee2c80082d31340006040b7000183bf6e0002237c344004e01d1000066097134003807328c00640807897005934804850b46400aa047a68020a069d5401b60800737007f5880460804327000a1484220812ccb00113880105621b80078080011b161988809ca3458000a856e35000504a32300006082066300087480220800443484d40804a08005bf5144fc800a0802e57012828806c0800029074040805a0801021067944802c080038f0ed13c803c08009c7001db480b81576140066,
  0x800f6707c0e08074082a2ad00011881da080393d0047ec80600801a6908bf9c80400800cb500a73482c60894e8003c08c83a500004080a608053e9000654801e083617f000078814406051000ae4b7d0400540807f39000f0c80081f92940076080011902f1308048080001f080017f67d22100980802441004af0806a074c64001a080018d01aca8800a080044f11ddbc800e08420e3000038804803e2d8000c0fd1f0002e567b64002c0800269169b8c80706c381c00a828299c003008001e700918c81f8a1a594000e06d340007e080229109346c8022080002f65898080603d134000806119c000700800ec30eade0835c3b262800ee08039a100566480e408004c701d39480e403a80c00320804609018a288060b54eb800760a4240b00000c801a0b649800420c302f700000480420531b000ae0ffd4c00a60801a1705a4388008533408001808001010108088006,
  0x46691400a23b10a80014080f8590022a080160802a4f0c0384806e080204d0096088060080006708000ef0363f900120802e1f0014e4800a034b60001401e298006a6346a400142a5f24001e08152f3001b40801808007cd00421080d232ff5400ac0814bf10012fc8014025b5c003a19909800566d877c005808f08bf00002480320802f110018c8802a085bc21000044824c0811ea300179c816e02075002f40800c6d00137881c689df2400180800977024ffc8002056d5800282e1c580036516054003c081013b0000e480060800c8901d2c880060809e8700021c80960801db30c855081a60ac0340042bf960000040808cad005b3880020705dc00245b7c140016267180004e46a2bc014424d5fc009678a11000fe0800a570078d48036080064701c0b8804208021b30015ec8054b1866c001201a60800580d05180114,
  0x803aeb01d8bc8032080b6a5001568805e07914c003c0810da7000d448024080319100bc34801409e53400481f2884003a08004bd59844080f8081fdf9000c5080660eb30c008208000c701ba80802608056f300370482d67f6dd8045a08009890647348042080007102e890804215dd1c002c2730dc00e20811861001b30800c0b1108001e7877dc009c0802e6f033aec800c080032b005eec802a0802a97010758806202d794001802ca2c00221078800014069128001e080555100d5148082c0c468006e080090706d1bc8034080025118d38c802008001cf011074803a08047230005a080aa080184d0035848016080013da8a2608150029700013a0803ee7009d3c801617b9e000320801b7303bcd4801802bc4c0004097c8c0030080006d08004cf08ec7500081e884c00062d8938004e08677450000a4801c50dda4024208008e177837083520800ef900860482a0,
  0x8023d511e5608560080adf30007a0815c130b5800760800445452964802a0803fd300127881ce080315d01e9cc80420859a9d0000788054080d06f0024608006022fec00120803067028b30801a080095f003c448036166330000c080079f034558800a528a14001202f280000e0805afb00034c802e081027d003bb8802c466df00028186f6000024e344c001c08000e328f7ac8024080076d6ac29c80500b8d8400901ecca400241747ac00640801a891bc864806e080332f0023b08018290b00007e02c00c032e0296b8007e09588c02e808004693f1a04809215ff08002414c7d0005a1d9aa4023e0803b5900c8408024212e9800081026b8001c0806a67007e9080860a861c000a059310006008017e903d1d0801e0800eb9001734805c08069170014bc80300800cc76558c4801803769c001008000172bbd448044572adc00ac,
  0x8003f5006cd8800c0596a0000e080115f00df04803c080008305cc2c801808021fb00a2a4803c080188f0595648040080010f06b25c80061e6a3800060802c9f082a948008050f5c001e0800a3d013300804e08036cd01c78c808a08002dd062b708390023f50040e0806a3d01ad4481bc0801813168ac480125309f8000c080006708003010606a1004619db4400060800469006558802a0800c890ea72c80300800a39203a6c8014054d34001608099170021c080120800581969e6480c0561c24003c0800cf701755c80020800241012da0800a08001bb00ad9480380d45f40022080504700f0488012514c44001808131c50025d48026120f3800941f5f9000260804c1b0049c4800609ceb99000008802226fe2c000c04787400088bdbdc00907d3b3c001c07605c0012036270000e08000897dde2c8010080033500d86c800606a4e800060fd674008c08010c102af4481a2,
  0x8d090001208002ab02042480d431ba64033c0800c3100cf64837008a4917000024802408001070c5d54801424026c002403e29c00340800709003edc801a74c4280042281f140046080b4670005e8803c08002870800509011971005601aa2c00040824c83000084810208077b3001a8880020800199080025100b63d004208091c10002308066bf0a74001608d3180054970bf0004a17b924003408071510004a4803618d3f8001e3a86b4003823d3ec001201da280028080004f080028303a33900b40800f53028800805a08196b700153c80020810421000328800a02c09400ba0a974000ea0800f433d128c826a046518006009ce335000018801e080035f110cf4802c05974c015409b92d700000c82ae08901130000408006080119b02fec4803c2296cc00128779d8002e080006102bddc8038080017504aa7c800a0830aeb000468801801c99800cc080051b0170d0809c,
  0x1b8c7c002a08074b900c0d880500804b8500042880720800dd56cba1c840c0800359008a548032080017594fda88046024294000e42a870008201ab8c00201a974401c60800617009cc080ce930bd4006c08001511a563c80d60800d8d0ecee0807e0800277055f5c802001f7fc0054080148d02f204801e12500000248301f800169ad9c4007e08000c101a55080060800ae5003414812003840c00260801c4505be2880120802605000de480b80804729008ab4801a080e453000310808e0809343009ccc803c08002e7010f2c805452836c010e08000a708000e52ac9d900740800805003f7083700df4d0005ad5e45400cc10cf7401700788e400122d884000165a89c400200818e2900025c805403ffec000a0553080036a581fc001a080022310afc8807202b88c005881f9fc0096023208000208001517431f4808a08010a30130608028,
  0x9e57400060080017500ea008006080461300111c804e9511c800368cb62c01d40801c090124bc804a135130002e0800da307c1648008054104011a547e50000a080229d014424802c080010d277f0c801808008330050d4801e08032e9000ae8800c08006c5213d608004964068001e039edc005008013d50010348064080064d002c04807e083067100016880800807d1d001238800a11a024007e0800337016db8803208e66c007e080661d0004d8821c0800b29029bd080dca50ca8000ed04efc00640802c8109d98c813236867000f8080c3070031a08072027d3402d6084eb7d0002f081d227a29c003008ae81d000024804208017270979f8803208014d5001de4802208000f110faa0c0c004b720001a080097134db7c801e1a63f000040802d4d01ec488032080cef5004ffc803a569a9002540800185080043f0320f900820801eef0ccb348002080092309f2e0806408004070179588066,
  0x9bd30008a080033559b1ac805a02ef380032901f8400340800e3b00429c800663ebb000ae24a164000808056ad00482c80fa0801c99008e50801a7bd42c000c588824000c1e027400302fea2c000a01a748002a083acf100024c80625361a0000c3169e8006605a5bc009608064c701cc30807e2b765404900f01d400ea05d5a000f808000257dc710806c08052ff00a5b8802203182401700f5744003c082a31d00017c8004080855d000e34803208050d500daf080100d3b300008340ba00022bc7bac003e08009a3046e20801e0800fd923b114802808002d708005d500f80500ae08055f30010088018d02198002a080625f01062c805a0814503000840806c02da98004e08000a3080018d2444c500200801529004cac804608006d901c3808012080a5a90006cc816a4ef5d802e00801231000e28832408002094a4a8080020b009c005e,
  0x8000a708006d3019881002e05463c00660807b4f000f48808008596650002088082081073f000f3c800206dc100046080727100023480320800df3007060804610cd34004208056ff0129908042b00634001a0803d2d042428805808000fba82aa8801e32b31400e00800119080074b0183dd035e0800c73018810802c08000df39437880ac10000490800115034081000e051adc002e0800fd90362b88012080551b0012cc80065a184800ec12bb00020a01ceac011809332401ac7c9e1c0094080448f004b6c801a0716a8001c08002bd59e0b080420802f83000ccc80140e2cc4000a042cf0001abc939c001e080a39700aee0804008000e50acf20803c08004435da6c880720855c1b00018c80fc08032a7005094817c11463400a00801b5904bb3482420861a450000708028080062b520ec080bc39aa0801124ebcc400aa1ea310000a0801bbf035cc480189f22bc007a08006fd01c0e88004,
  0x13e9f80012030fbc0022bb0980007434e93800d80801a3f0027e880b40800e954dcc80800a5362d4000608008bdbcdae080322000005c38adcc028080107901c41c803086226c000c0800b51002b5c803602b8480038084e2d5000118802a0803cdf0635fc80d20847ef90000e0826a0358cc00120762980034080004308001df096001000c051e88000609288c002a08002bd03dc98818e08026c3020aac80c40c8544022208000c708001510bd42100c60b5e2400481173e400085b4dbc000a2b6860004201e4bc00360800287348e70811408005171a2ed880385805e8002a080238f01ab6480306cff5c003a08001371274d0807ab361a400c008396a90004ac809c03575c020802841c00c0083fe7d00003c8050080078b5040ec803008057470070dc8010082b05500078c81b8080220f02b21c81d4083ee4001e080002507d200800a08210f100072c80b6,
  0x80033500cda4808c08017b901c52c809c0389bc000a0806b9f0002e880320800a610021448042218360000402ba580086080b9e700013c8010035cac003808038350175848034096b99100000c801428cbec025e0800095387c10800a08008ad28ca04803608020ab000930803c3e755800800800d0f001bf884ba08001010469748014628d24009a0805149017da8800e0823b7b000074807c3e105400480801069001a34801a080032b00efb080780856fe70003208004080014b02caa8800e080dc850009bc800c51c2b400161f6578002403885000380804a1d003b80802e08004cd01200c806e08000651437c880347dec20001e08005cf00323480980801949006ba48040080008308000df02031d010899bc1c002a30e1f0003208001f30231ac804c08001eb013e8481ac0803b11001724817e080004f08000b34da6c1032009ec00028208755c300002c80240f557c000a0803139000ba0804a05377c0012,
  0x8070270056048032376bd000400806e9f000db0803808000ef07b700802a2647dc02220b08e8002255220401ca084c0030003708028080008908000c14dbd4100481cb1b0011602989c004020705402d8cafab40010197acc001408013eb32cf148034080f0ad001d4c803c16ad3c005008001e747336c802a080021d009638806c060c2000780dc0f001c008035bf00105080c0dbb55000e00800527074170819808002ab062180806a04320c008c02059c002808795010000e480420800ceb0023408006080156b04653c800ebc9108005828a6e800120803ee7000564800802ed54000c08039410312a48046080042d1d34908174191268023006c7e800be080069d0027b4801208302fb000618803e0475dc00481975cc03e408018d7001784802208156a9000b10800619448400723ed8a001640873279000028802a0800337045b44804c,
  0x7723c000ae080151705c3e480b40805209000a9482ca08097a50045b88064080077333792080841a428800800800b5724fd4881320800209021c4c807e080051b02150882403f7a78008a024ecc007c08004a954fd14801e0868500008081c41d000be0801c0806d27000408800c01e870006c24127800060856b3700015c805458efb4000c0f407400140a34440066b31a1800fa51d0a4003008005ad449db48002b8c2a000061c69640016cd7e6800362707d4009c080025104bd5c811a0331b002780800dab2fb1e08040033f6001220848f410000ac828c10c23c011c08042e300ad6c800a08000ef01dfb88072b596440020148e4400300801d35001d2c805a6bfd40002408e01d3000058800611a47c008401a954003a08037a90028508012086a46b00009c80d404de04001808ea5b100001c800a0f4c200006,
  0xc71a0003c0d4238002031a6a8002e05559c00ae0729f0000808001eb008a2081c603e3f400080806db1000694809c191e34002208072c700ec5880380b4818006a080690b0003e480c8045544036008013f3067abc819e085a7a5000278803008003fb02a0588004088429b0000308012080082100402c806608051e3004da08008b20af0002805a9c0004204332c000c0d6efc002c084125700020c8012080fb1b0006e8801020d7c8002a08006f1003444806e13071802b00818293000c18815e21eb6c00f60802dc7092c9080400812e8700141080c00800823934950800c43f9c8003c080021d00abc08044088f2d9000028801808004e10037a8806408000e903234080ba08001cf1d4a5c8036084d1370000608072077a8401500803bf5003a74800e0801003391040801824a390007608001e724138c80fc547b2400623af1d80004080010708002ab00e5210050,
  0x8016af02917c800a0800e59283ad0803243afd4002a08e698f0000288022025d1c00f008068b100048c805a823bc00086080015b0dcd3c805208019b5089df0826609274f300001c80220804bf700180080200800fa1574cc080040800449005b38801429a37000a60800139079a04802608006d91dd308805208064f700bf04801408008a51c50ac801e08000f1045d30800407ce1800860801a7d00099480402864f4027e019820000c359c68002a083823100004c8042080075102f710801c021978002c0805a67013520806a08000fb01607480420800493271458811608ca991000034813c07023c01ec0800d3d050b2c803c0f9894036eab7cb800c4080033701cf50800e029f74000a474600001405d2a800720c0dfff0000048030080006d02be1c808408034e100202480527886e8000608001c1015c0c80360800b930030f080ec08012470010b880280800be900241880845a54c00030,
  0x80548f032168800c080189d00b510801e08043f90038bc80240358ac001e0801c4f080530804603cedc00b40800151055ecc806e11e880011e0800b111f9ee4800e65fa88033a0867fc00860806a7b0002c880d205f36c000a0805293020c7080540800fa700235880260da6ec00040805419009b94804ed39e18004405d43000280802f09074b808030088092300006080200809c5f0026208084278038004808000ad0510f8805e0a1334005a6ac398004a080245f001e04805a079c10001c056478000e0800ac1018bcc804c0863c2f00003c80cc08028df0013d480bc74074402580fc2b40114084b2b300005c81260692f004365c216400120800c8312942080180933900006080179500474c802a08009073e7c9080fc097ed9f000018802608009590148ac80725b8158001014cc88000e08001df037e44804cd4ebe400840801f510096e48074,
  0x43af000186a61e0004c03a93800540803d91000ba083f267507c00d00801e25000bf4822a2346f802da08028bd08070c8012059cd0001a08132e900077c800408016390039cc80120800449326a908030080116f01779080780800223007140804206e7cc0026031ed0000c08033a30006c880e408005299746f0800cc80218003c08001014aae0080420800287047eb48052049608001e02ae3400801e975400780801bbf027394814209ae18012e42c55400cc087e1d3000134802a0800ef9086ce080640777180008080015b08003df01f949008808002e3046f6882a648b01c0410080321d02d13480640363840024080166900e0dc803c0806341005934801a085a559000070805a08078350035bc802408001e792497480460800281189f488030152cb8003e080241900413c80bec0f5d002427d4acc00066fa7600028725370002608020a1002384804e,
  0x801511167450804c0805921000af880240861f0000c03ab78008008002f900ca58801e0350fc000c08229810000c4800a080485b004110800208dbec000408021d70d6b0c809601bfd8003660941401a02a7ba400960810ec10006a0800c18945800540800e7102212080a0084620100012080080506b000280809af3000180802a0843a0b0003cc803605d3c0001eb7674400680b86e43000004804c24d73400667da2d000bc080013d00cce883ae080d6ed00026c80700804f07004b54807e0801e2b0124e0819a0800e1700326c8294a9166c003408108950030fc800e0800a5789c540801008016b5005be0800c774288000c023a90001408008cb065308806a034a1c00480801bf7107a6c8006080067f0d17a880020d4b0c00de02ce8800780681e800a6085b6ab0000cc804208003a1003fd8801aa94f84000c08052c700e234800c08043f10399ec8072,
  0x863491000240814603d8ec005a020a80000a091541100003c800c5750dc00120809ac30031b08008503aa0000401dc280066080100f0ab27c8018080ace100528c800e08003b3039400801602955c005608b21b700002880723b3ac40058036c84028201ecf000440801a69051328802e1265ac000c7b26f400862fee980024080034702404081660820c090001d480b6033ab800b40800043080017f6cd221012c0814add000c5881625a0a7c00220807a2d018cc0802a94b09c002c08008051e01848012080280d05d9b080240800fd90011d88024081f9b500022080400800d3f004c2080360802875048b04803e024a58002208180a300053480cc080f7ff0005f480b001dec4004002487c002008029a100898c8040196614007edbd50000603e4cc0014a0800737058c1480321677b80684d26140000408115450002e88014081a32d0007908060,
  0x80835700f53c80220801b2f00436880120800d2100132c8078080004f0abb4c8024087eac0048087aaf500003c800c0804ce7000a4480b4080377f0008048024083b52d00018c804208036d10196508018080073700534080180800a3d002790802a0b2e0c000806b914009464c6d402340b010c013e08064db0002a082ba0849f5d0000dc81c60bd960015c08019a90021a88012080bb69000f3c8012aa11e0001408000f108001cd01949900cc7dbd20001208000591830448058080052900512480060800035049500800e216224003c14e48c003c08eacc00720b2bd000ee1b6da4001204d8b0000201c304004808005fb023ad4800c04871c0012080006508000c109ea4100600800115016880800c0800a7b00b9c880fc022b1000c4081eea7000798806e0810bbf00069480d6030ba0006608023bf0e28b4813a08005030299208072043d2c0030080015100cb5c828e55a5c00280,
  0xc067b300000480460eb950007aa4351c003c0800a3d00193c80520800223007560807a0803f41000d04802e0273300002080556f00a5d48042080074b0a2598800c144290002808018d7026ca080e432f0e8002c080016702ce00801008031b10026a0802008001bb03f7a080a2082603b000094863608239590002f081b6a9b26c010608007bb8826a8801a08005a7014edc800a080e219002f10800e080930b000344801c08000ad0ce7fc800806c8fc000a080040909ab48802a51336c005a0800577004a108054080e629002dd88012080008b080017501e81d0062080045501f360801c0894d8000c0800125080033700c3f1000e0810b2f000404800accc7e000c6080900d0009fc800c0800259142674802c080bc99007394800a08182330021f0803202c2b400a008002510353948024095184000e038e4800280801ac901fe18801401baf0009a074de4008c0801d95071414800a0df5300042080035f2c2c148020,
  0x80f035000294806e08001010fe7b880400800a1309d15880300804eb5036288806e0685ac0124024e4c04860813865000d68809614534400060807e050009c0804a16d414006a080007f6feec8807a01dca400fc51b4ec00de1e84b0007e08005ad34b7dc805450cc5c000a1b75180014080019908004b102a0b100045506c80006080156b003bf4808a0807e350015a8801a1883fc004c29e9bc001a0dde78000a8be26400022b9e50008208007790cb24480f61b4320012808000610df97081a20800e3b02d39c80207a7e8c01de15d1d003a80ee2c00024080187f011a78803c66de00009c0801997007e1880020801cc9072a84800a031230003008000a7080017f044bb10032080229f000a6480903d051c001e08316a90000b0806c0801a7d004d18806c234560001e0804b4301b3dc80b401fb44001e08001190b9f0080dc080175d203a788026,
  0x8bbb1300008483000800859043ddc81ec0800623002484844a121d580048082646d0004088080080260b0007a8802214bfec00449720f4001608db749000060802c0c01a8003c06dff0000a02d774001a08000e92fc138801e080f56b0009f4800a0800aa9001f0880142dca9000b408010af0030c880062a117400287c6b54000298f318005a0897c670000f480480804f2d00040c803608019fd00162881120800f5300db6c81aa062be00032081a28100074c837018cfe402de08001cd104f208048020a50003c6e70b8002808029ab00184880380800815015ce880a005f208000e08003fb01a894800a1c9908003c080037758cc50809201ed84000c49480c004c087366f000024805c0803d910006f48064082410f0003fc80b40786cc000e08084f7000f3880220811e3d000204801a0802b27072e60809c08000c1a426a8804008005ad1132688026035a8c001c,
  0x803979002c108008080a30100260080b4080011b02c27880f0080079d04040885e60802755001efc80a4080af4f0024ec805a169990002a080142f00144480060304d00046080005308721c80121f09e0006003c06000d2080492b027bc480300279e4001a080223102c708807001a2980036080867d00897c80360856a350000308002ae60dc003a080071301ffc88056080003d076d74801c0802b6d00069c80440981d40108a1a3bc007e24be40061208038e1015d04803c01b53c003a080079f094d70801401b598001c080004f0800529044071005a162984003e0801bbf000ca080100c9d80000c02d43800502edb7800660409f4008e08020110296a080360800649004f2c801e01e1980020ccc248000a08003595f7c24806208a5e0002408528dd00005880461711a4000e0802fe7000530800a0b0a0c0018060eac00741a2e8c00b8,
  0x1e6e40002027b500090846770006408d288002408000b508000df01b8a100208956a0058e4de88c00ae1e9c38000408012731e0ba0803808dc439000010800a080120d04fdf4805c082d8400042efc140006354d50000e080028104be54800a08003e50800649003f6100382db9f000940800f3100ad88800609b43a300000c804e0802a1d0038a0803e0c21a400103c10a4004e3db3a80032d37294003603dd18026e2296d400e408025730011648456080095f00187880de083c67100009c801a08003b3100d3880040801fe1054d50801e0803a4b01161c80361d43d80006146f1c000e080038f014f808084080a4c30001b8803a09cda0b00000c80380800e173968ec8006082a9010005c8800a08004cf0418d48030488b14001402a13c005e0314d0004444fe58003605b69c00060f19f000cc0800f070042f8804c080006d397b008078,
  0x801c8b17bc88804c1542000032338f8c0010080085d0034bc80207e8d7c001c080062300a44c8020098fb7700001c800c04d9e4001c0a908c006208001f70077b080b409621f1000028814808516a7000048842601a25c00f83add1c00660d1dd0003c02a8c8000c0804207016ba0802408024cb06701880167b429c001434f9540030204f1c009c0863a910001848022b665f8004a03db8c00520800493069450801208014b70022a4800c01ec8400a452834c00464687e000ae3ef4e4010a080146b002db08018080b08d000340809c0800043182378803c08001a508003ad00adf100420800c89001474800a080188f007098801e13755c002c01f4d4003408001150229d4802a080018d22a2c8803e0809575002bb4804e0a3a900012080326b0817048030080083f0dec5c803602dee00042287e3c03e806b034001814f9940024,
  0x273d4002407be74007c0e1aec0006080002908006a30cc001001808f0d000bc080045d3bea98831e0800c25001954803c080023b015afc804045eacc000803d414000a02df000002067c940052060ac8002c080160f19ba0080106ddfa00026c49b3400120390d0001c01edf8000e0800cc701be84804608004e101c830809cbd81d8002a08000650c885c801808173ff00023480180adcc400141bc94c002a0820eb70009888028080015b023b68801e0800d2139db54803208037030231b8805808086d10010c880ba0810c81000fe480f80811e910002ec802e0a1ad801da080c8b70004d4817a0398a002fa819594011a030c180092359bac004e0657280064080045d0065108014080aec50001e88084080005306af40807208093dd00197c802248e95800740404f0001208004454806c480060800083080042d047801007e07d24c0036,
  0x80097100e0a0806cba09d8002635311c001e01acc000666f26d40006083b97b0000688078685388007c0800f0b009a80807e041214001a08032cb018e9081020ae79c000c72f974007808be4c0006043af8000a0806caf0025bc805a08020690f1d1080440802ec30158788064062820000e0800455094b44800a0874ff500003080804718f0002a6b621c00300800db7001d248208d40a6c044608286b10000e080224d73b400e609aed00046080068301f58480389787fc003003e72c001c080006b08002dd091f15001808002930c47c48018448adc025a080ba170023c8810c0802a9d009630802016f210001202c8b4001826763400160847fcb000210803208069970005e480460e32e000060800dd30633e4805c04c33c000a080443f0005e88410080325d0011388240080128f3f6c98800a0800599002c1c803608005cb036ac8806e,
  0x45f48001e0800aed100cec8006086ae95000030805608001510bd39480a01fc23c002c101b54052208019b1001028808208001af014cc4803c0800fa10053f48078081c931000d7480180816ef100219c809e01aef0000c0300c800123553f4000a0801d35000b408020080105102d88080120ecf2c001c65cb44007808197330008dc803e2b7578013e30655400b40800a990153d4801e08005955578b8802a0805803005834802ab63ab00082080042d00465c800c080c857000864805a0371a000ba04a574005418f05400124f4760002608001f70850fc80220804945005c70803c4e74b80008080055d004378804c086054b00003083ba0cb9ac01500ace3c0222080284900c8b8801a0bb594001895512c006a0800a7b016260808005a220002e0800511013eb4803203cc20000601c6c4003c080efc30051a48046080040f0073508018,
  0x19b924003c080085d0060b4800e06c9680030081641b000988801c0800ed10f5b80803825ccd002b80800745012f2082ce08d0b402a808247310000d4800a08006fb0850e0803c3a6d28000e0800b51002924806a080dd9b00040880840b31f00008084a2bb00022080f40806227013638801e08001f3046734802a0c3198001a7cc4b400307298b4002e08013c31f16588062080030505cd34803408003e500bed4809e0801d4b00379080120be06400222e85b800bc0800d0f00137080340e6808000802402800880dc69800720808af50002c480e608019970092f8802a49db8402c2082ccc90009608104080025901326882e2414b440004080509f0265a48038080434f00da7480c46faf5c00140808fb30018f4803a080187100f0a880d205e53c016e01e738000e08005f30f0854805a02a668003c06f370007005727000a4040bf80028,
  0x800bb700ed2c80160814c5f0005a0800c080746b0016988066080166d0a41fc802673f1f0002e08017f50f372c805a100020007e08047890003cc8078080013d08003fd02e49500303fc2f4000cd91844005a08001611ab848803c046cb002ac080119b015c188006080432501344c8038022114002818296400268bdfe0009c08083d70023a8803c38b330003608512b700003480ac080032901449c807889db7c0036075f90004403b4380082087fd33000054816e12b6e801380bc868029623b064001201eb180028129dc800140800167013970808a0806443003ddc81d823a30c008406ecac00da0802077001db08030059e3000246d9a380012087b4c90000ec80341e6e7c004e05c820005a0e4c2400ec019a2c00040800aab0037748002080148d0040a8806c080042d012cb08082194e7400026afbc8005e,
  0x12f5d000cc02d888011a05fc1c01fe08002510462a881b2120af4003c09f2d4001208208b70000b880880800a8b002da881080a7388009e283f0c003408bf359000054801e0800c0b076c08807e0848c6700015c804808344a100012c80083b6084000408877c001a08230d100007080ae01cb3400a0080122321a71c80aa5d5060017e98fc640050037724001204ec2001b402db2801920811d65000b0481ac2a90140142054ee8020678aad400060800aa94dbea0804208425ed0001f4803c02ab8400160800449005628803cc16e0000200809e53007cc0805e020cac000c9432fc000c080a3af00951c8110080051b0cac3c8028080034700708c8038080310906f6448022503c10004408004c12f26e8803408000133aeb4080440244a800c4246270000202650c00de028bb002fa08028310036d481f8,
  0x81de13000210800ea4141c0006080037363a468802248b1b401e8655ff401c208006f7034d508136038f040176030a88000a7c947c00264d3f680016080025f0b655c805404965c00140367ac007e0a71e000182dbfb000520800ae704bfb4800c080524500237c803e050d88001e0802f6f01f78c80a01cb93c0012080015106e928801a29c65c04c8083e2eb000074803c01a9bc000a05a8b800600803091006678800c08000290964b0801826f7c0000608137d5003f0c8018080019988d304806e08002410946288288591c2801a20800827004344804411375c0022080095900c1c880080867b80036081b0050000a4809a0906fbb00004880482f5008000208047dd000524803a038a90002a080011b030684802408046d300105c81820a02efb0000108018609e8000460802a97000594801e080ea110020e8801e080a85f00a59c8006,
  0x800fbb4eeda8802a08003970069b4803c0800e7d0042cc80620863b9f000238802e254b2c002603721000580802159003de08048080007108002e706a351001e228bf400121ee01000a80800cc7197520802cd6628800284804f800060800443045ef48066080043f0041a080c80800047044a7080220800371022f2c8078025d34000802f0ec01981ef80c0076080059902eb90803c080008b05c08880422749a4001208008ad0e4d508006a205640020080142f0038cc80161125a8003c261960005c5d3f98006a0f3d2c0012080b58d002310802a08004c703ad7c812616d130015208002bd078f1c81ba036be803bc64438000040800335056418800e1cac44002a08002ab080032b010109005815ebc80018035b080002080153d001d2c801e081b60b0008c8803a5fa81c003c09396c006c0804955006b1c8008080c22f0037ac807c0802a6b00126c8006,
  0xfbe2c00020df180007608000c726e17c805008004fd2119f48096081221100012880881853b800781d8098032c0a02d0003601d93c00222c3dc000385860900018080023b018d60808426f278001e080daf5004f4c801812519400c408003fd1ac37c80e60800dfd16abe883346e91f00120080109d02e5308036080017509480c801a089556d000070800c0803607004bc880280317b8001242df44002c492124008209125df0000188042080285b00d97480480d6bb4002a063e40000291b41c001208040f7004bf88006022dcc00904ad0f4005808014a1015aa4800e080263f00c9a080120800199037c64840808079ab01044480188efe940054080eb850006dc80a20824a33000cb080a80801d390a8e0082a6080036d64501480c0080103d097d0c811a557500000a3442a4001e12ab30001806228000062ace4c0036,
  0x8000ad0bc34080141df498005e08001cf09d8fc863e28f6a00016086a5fd0000248024084ecd100021c802c080037349ffcc808205b470005406ab48002408002c50181208014083639b000628804c082f4170001e0800c080933d00b1d8801e08018430450e480080806221000334800a08017b9021228802a1bbacc004208007c901f65080cc080195b1c32a880128e33d400020864bf70000b0803c0ade273000008807e01bd94007c080166f00e9c480321d0f80001205ad840046080023b07c2908134025fd80024c1d66001e0085ddf10000e080720805ae500e9ec817e0800eb703d680800c0801d5313aef8802a033fe400420802e85006f90803e17e304001c080c3a70071ac800c0801105126cb4804e080008b01abf8840e080040907476c80020800d130112d8800a08005ab1c668c804803912c00300fe484000c039ffc002402c25c002001bbfc0012038140005e,
  0x800f5b0e8dbc800a0800a7f07af7080063bdcfc00740802417004754804604a5b00062080062f1246cc8010080069dc3908480440807075003d64806a08002d70061508068035320003408010bb000fa8801808b5999000048801e08004eb034d3480320801b590195e8800c082a45d000b90803a08012df02085c801e08001e70be7a0800e9507dc00280839f1300006c80300861cd900003c800c0802b3300054c8012080637f025ff8804e080035f0ebdc484d0080279b05e18c81fe080023320a3a0801804ed30002808036530095a0803009f3c0004e080e243003624802a4d769000420909b40048080085101c58480fc04a85c000208004cd4100c0806408e765b00001881d6081f0690001948022043518000e104b64002e0802b27081690804a03a394000a0639780014080d2fd000740802808174a9000ab0805c2cca580024244ff00066085b71d00011c804609edeb900001880480800bcb04f7588024,
  0x800bcf010008808602f1a400420803b230496788006227eb400403106740180080a32100a4ac815608007f7163f508270060cf001324f5d44003e08009e309125080300806607001310803c03aa48002208007cf0b538c809c08007c900a8fc802c0310e4001208003f5172d008028a5a470000802f120018a0802a2f000594801a0803dc10004d88012101c84001872b2fc002a0adf500006a382d400962bf7c800840218b002e00831faf00093080ba08013271817ac800ec1e460000c84bf48002a08055a9000ed4801605e188001479db60006a08056830092f48078080023308002f5009985001e0800be100726080080800a490a4e908084080eac5000b68804e080425b0504d4805e10001c90364508012080006508000f11e75e5003008003e500f804804a2e9da8000a08000d30f422480f80c8e4c031808005ab0036bc80840801835002764846e0800409013640801e,
  0x4115800249f5f9000160804ed7005fdc8050c5617400d0080014b00dadc8054967adc0014140eb40006022dc800f015aad8004208004b101f2bc8004080083f01ed2c800c0992dc002002af64000a08071c90015f0801e0801f85014a6c81560820bcd0001c881146237c001bc0800f25002358805602de74000a08008530025f880201f1348009c08046a902d8b080520800ec30e97b480e6080603700f46083f002714000240815faf000f8880640804bbb000570800e53536400a6a9c6c8006e0d9b2c001c245ab40014080c8dd00031c81d48e597c00725fb580007e08004e100399480549b7f64003a0824797000c7880060a0d4c700000c80b0080033d08540c802e080006bd700a08018080189b12e9d0803604710c0060080b8270023ac806210000830ad680803a080019128e2f4802c081a16500124480c40801669001f2c80decdbb70000c,
  0x802753001b84813408010250a96b4827008003a910117c800a08403a50000488024dbc810020c88ad98002e9d6aac003c080002b061b0c80a2933f6002d638d5dc01920800cb5341f7080080811c1d000700801808003ad19ba108034048b5800a4021920007e09104c007c01f5b4000e0800125423d1080343ca15800265535c4000a0894d930000188032080014b080058100ce3d003a08003fd0200d0800e03a76c00cc080139300115c83cc0801c4502f0e4807c4346dc0042212d48002a53274c00da030f2000de070d4400f645bc7801f00800ed50044b8801e0800083080074b0378e5005405703c000c96bbbc002a3c742800d408115eb001420807208002f5030ae4802e080e58b0004208012dbbc7c0062080002508002e70cfc390004055650005408001cf04b97880a4080017f01460080a80800727010090807834ea4003d686901c006e,
  0x8004ff28620c8068080013915f71c800a080166f002808801845b71800380a08f25000008809637946c004008334fd00063c802a0800067080023b182fb900440801ec105d910800608010a300221c806015d8bc006402bd04003e04c4e000ac0806f3d0015a880540803635006ba08042d5162c000e0830a0d000340816e08032d1002f2c810208044bf001ba080f60803ec9003f1480a208007c900a4b081f2080004f080010d0d963d02584b8834004613fb30000c08001f300aa288078456438008a0804a0f043adc80480807bef000294807808004a33f1bb48030080007f05f3dc800c4b396c000c08459df0000fc800c08021dd04a7e4801402e4d4004c0c150c01040a792c00ee4f8b8800980801fbb0023c8805208008510dddfc80600804c5500852c80f00877393000054801aa82180000633f89c001c09d575d00000c801a0803383005e28808a0802f050020b480120858e970000508078080097161fc608016,
  0x8006fb84ed38801c19d790003204576400060827d2d000bc08058080cdf10052b0802008014e3002db08028080001d080043f0d4101002601c72c005208006f704a0d0803007f59000320819e230000ac802402d0bc0072b8382000700341400348419490018e49d3a4042a0800281009840800e2cfdf4002802b98c00381b3d3c00c42b6a1c00740802b990165948016408c1800260802b4f008ad480126e04f8002411c5d0009601e434002e080010d02a378803e0800c076eab0c8006080146f0a2b0080182e8bb000580c66600020b234600058081351d000870810408011ab060ec8810c08123dd00039080cc08261890000a880480c16f8010e0867f7b0000cc85763c68a0001e150084002a080122b3a53f0802416294800023cc64c007e0801a7b002d9880180277280078107a08003c0800be118d810803a,
  0x80066500461c80189f72f4001e087c3630000d0802e08041f300bcf4808027481400a6080c57500028880360800067186bc48026088270001e0800d4001e0804f8009608ef095000014802208007bb28cb7880740804c8d0312408270080229d003fe08090046e40004031014000380800b990047b080100800e5911be90805a82458c007808005ad00791480563750a0000a0402cc001e0805ae50013b080300800ab505d6308024082a4d90000a8803c0803ba500345080240800257032898806e08078dd00b5f480e40805a5b003cec801008003132013e4805602dd480064082aa6f0002d0803e01e25400100804b0d00429c804a080047f0037c080d008000ad1301a080a41db7d800a0080052f467cb8800613de2c00aaa12f480052097caad00000c81ce08026dd00c76882d8080bb1f0010e8816e0825c670002fc809a02a04800b40801357008850804e026bec0068021014007e,
  0x8181990010b0805601b82c001808004271fed04801608161a50001688030080013900c2b880f208337f100006481f2150700005e080398b0028ec80060801c550041b8803813ff78001c08003f5608190801e3185dc000c080163d000c0c80180801f0d0009e480540801e71194cac807e10e49800b408001991de800805c0800209232af880520fc1440042088fb1900006084d4b6c38800240fb13000080210a0002a0c11740018af4f84003c517294001e0b3c48004eaf843c001e192c50002a92a7dc001e0803d3f000e8080223a3d1c00b65b2430004847dbc0001604aafc00121d24d000200800fa708d8f08058026a0000a80801ef7124e9081080819f6d001aa08062089c46300004480ee20000037a3000c27e07118c001008005031b72b48014bc23c4002467b95c00703b30ac03d208079d5005190804a,
  0x280100010080071f00a8308002081d6c001845e374001c0802185061254801277e20003ec05801800e40805d3100cce0826208001cd00f81c80200807fed001bdc81da068708002e0802d490167dc809c0800fd304e804808414d024000608010bb0b97008056174eec00044d26bc0002080092f00f0c8808e188214001a0788180054081320b0002b080121ab814000a080083f01ace8801203db0c002a0484e000b4080003505c7d8806c072720002a08091c0014634ffc041e6de2880140081cab3000278840e080440900961c802408133f70001348006080055700816880240801763008e3080dc2b65d8001e08082fd000384802080800c000a02b008000c0800071080023b06eb5100320807dbd00bc8c808a02a518001608012d107f05c804e08011f50026d0800608028db001a3480b6080017fd982a880340202500024080002f130b48803c,
  0x440d4001e081680d000d48803c027010007c08022e10038588014082ab5f000110802206f1d40036080bf4d009ae08074042c58002808004690047588074cf8cc00094080899b003918800608002b305078480501b8404000a34c60800c8020e280016080058145897c83cc080e071006b34853c0804297037cb4800cd2b704000408010031fc3ec801476509400ac0800119396174807208001070120d880320805e39001c948018436954008e0873bb5000168801801c0380012080111506726c8002027680003666f284002a020bc0001819f0d0007c080e54b0012d8802a08006cd0da6c4800208664150001c0803ab8383c0008216d8400340802419000d5c80200822a090010b4802e025b1800fc0800083050640800cad065800088bedb8001c0811d6700012080204ac8600018093264700001080280800c5f00552080f008034af0630c08008,
  0x446d0001abced8c0004060534006096aa640020029c3c024a08000ef0df74081100801b6b0051e0806c080592102417884607632a80042080010f861a5c802c0806e9300052480181fc324005808005db06ea3c804a0804459003d28801008016930018d8806c086c77f0000c080240804859020fb88024080102500339080aa02849c00300826d6100079c801e0801e4f0430c0805a0d7c8c005a3c1768001e080006b0700fc808801d5bc00140802e0d000784800a5f061000360801327021744805a080628d000330810ecb1e04015e03de680016080149f072204800e0801ca3003950806c0800481253b58801c06ea00008c11c858001e4bf2bc00be462d50008c080035902ffa880580800455524058802c080049362465080ac0805f5d000ee8859646b7240036080026b31de60800c092e7800280809199000bb88090cf94f800121f81740008,
  0x8a46db00004480100801e0700590481aa080040900da588038424e8800180801ad50011c880240800fb33ad7208012080d2f1004874805a08005ad07b358803c081979b000310800431bdf8003e0800923008414801e0823d4f0000b0809c0825c8002212c5ac004a08003b300478080c038d100001c04ab38029002c5a800400800fa162f5c8800208002a50226b4800a08017cb011df0807215090c003c08001bb013e3c802416fc74050a08252cb0002588012084e32f00009c804a086ae000300800f0b0f2e4080a008004432dff00800808012bf0044908028080045d2647e080381e29f0000a082fb550003b480ce08008cb01ec80808e9d99bc00260800eb70a3b888030080038b004048801808208310004b88010245da80018ccded8007a0804d1b00239c801008006f1009024803208048ef000640800a1000017257a9c8008084c2df0000948138080205102d5b48012b15bb80054537b6000e8,
  0xd2c57c003c03a47c001a0802c59022778800608006a300d69c80286b9a54000e088000002808f1f00036019a7c00500466fc000a08196990018308006093d7a700000c801e143fb8003058678800bca4c3b004d80d23c002c00804a8f000ec08046245d8400ba080042708005290083410036089d93700009c801408071330048ac801809db2c000a0807d03004c9880020d523c0004d7ee9c001a0caf58002201afdc007e08001c91d40488030096e3f7000018801e080d55f0068ac806808010512704cc801608002950170d0801e29925c000e13d7580046086c7150001bc803c080004f13218c804a080c029000160804c080675b000858803608003a930e3048026a564f0003408001b10104e88008b81ac8000a080022d02277c8048080038f00471c8044124c9c003a0c8a1802be049b9c012608024a102c610847a1b81540020,
  0x1cae5c000c087dd4042808024b50006ac83d2080130d00152080c608006d901c44480522cdbd0005a585f240002080135d0fcad88028786138001a087cc250000dc803c04741400040d0884002609c98800460903240032032c38002e08008f9004a1c802c081599700011c802808038c500e1548096085b3fd0001f88084080306709084080362fbd64006008028f702d354802408ebfc001208bbc7b0000a8801808006a30e3d48807e080c7bd00354c8006084e961000030803809cb80004601d5ec00480802c8100062480328c6800027c25e11804da080015b080016f103985017a0800c1100a3a080365778ec005203ff30002408003a1005b6880140312e0005e1006d4003608215c900019880060803dbb001494801e0856b63000030804ea26fe4003c6d017c001e0800071080010748f061002a080a6c90028ec8024031e0c000c0804d9b0016748024,
  0x800337271b24816207c2a8005624c3440060814ea4002e08000c71f9b908002080089b0fda4480643ccdbc003e39a1c8004009ce5ff000018801e02873400740803aa90016fc800a08013930344d0801852cfe00056036f5c0028080075100750c806c8ff1e4003c1d5854000c08002a5131ff4845e080224f0fb48082c208012b9008f0480ce080037701b4a080540509f800100802b3100bcb88012080204d03cfcc805c0c8b2400428bca18001869d83800f4083a6000b60803c0102fb0c80160269e80026080048b3f4864803c72356c00220846117000180801a080020b0800427016f1d0058080051100f3cc8020080052700466480465bf59000180800209183060802604ce4400340819b0b001704806e0811abf003190805e1ec3fc000c110b5c002c02657c006c080bb690003ec805808000b5080038f01dd6d001408035e7045fec80221004100162,
  0xae3ee0000c03f508044817488800420c5a24001a067fc0005201bd740014039dcc0010080045500672c8002081120d000eb080340806475014d7880440924a0000a2fd21c003c0811f89000b7c80027f7ff000160804bdd00626480060800e2f167088800c08000f11b85808012cc7914003e0805fc50012e08046197a54027e080078d00a028812c039d00010e4fe034000408011a10020ac803610cb900036080024ba7b824808c03748400420720b80010031758008a08046cf0041c4807833731400022d554000181ba69000180f90a0011805f6d0004e0e34cc076a01ebc0003608028490b4e5c80280806e950133ec80261ec3c8000caeee60002408b1d8001e0800f6707aa4c80107fd5a4000e047d20001008180e50000c08050080725500c160801e057c1c0004,
  0x1d998000c08001f706d1b08028066540004808085b70016b0801a0805ed9021afc8046211470000208d4afb000034801c08002a10ead4480145b543c00784b878c0012846bf8009a0ee3ec006208001a500cd0081182ebf30044c080051b0b7598817e08009550030e481c408000350a60ac800608079cd006bf880040800083554d608050081520b001700805408003ad139bb880100817b850000d88008080016f0112a8801c081402f0002d0802a08004c72414dc80240c264c00660800dff341778800c099c90001a080159b002194807e080dc3f0001c0801c03c408003808000c50b0ca8803c09c9e0000a05c6dc00067ce000008610e734002e0800a6358ef7880180800f1701a898800608007090303b480380801537000dfc802a09420800a6024c2400020821361000988804e09734b500001c823a1f5f38036660e6bc00040800067a2fbdc801e08024d700d9c88044,
  0x8046810003d8801a0800c7700d33c800a080185500ddd08054082bae90000a8803808029e900948880060802363002134802a08043e700e6a8806a08008db86dcfc80020800d8700ed80801203184c003408005cb00a3d4806e1c1998023e080030502e53c80800805bc90003f481c8082083f0002cc80820800107721518815608361db00030c809e2f22a0001603636c0050080045d2baf0c80b80818abb00090c80420a5960002c08001010460a880120802c77004f04801081d8fc0038c73c94007808049690005cc801c3a202400123754380036094328b00000c806003710400800821385000a54802e0809cf1001980837e08060df00dbfc8554080215900479c808e08003ad0575408038080ee0900019080120827db100014c8078081e1cd00020c80240801e0102c50c804208002f5c825d0800a202614000e019c40002e08ea1c000c34305c00b008864c005ed7ed70002409077e50000488020,
  0x8001cd405720805a08012df0c537c847a08001390a0fc8811a0800823001f74828217eec00056058a8400280c669c002008047bf000b24800681561800180801ff300074880303ac5c8008a02191400060808717011a98800422e5400020080156b02d2808040080017f17b80080a4039308003401a4f001b601c7c4002c4f0834001606d620003c080085101d298800e27823c000608d127900004080220803ff100e00480600815bfb0001bc84a008008e9003b8c80060800a8107a4508010083e8310000f0802c0800133035398822236c20c00843a5f1c004608080a500ebe0800808021b50225108004676a5800080802b330077f88028235c3800ba0800dd30016a48014051fd4000608077b9001100801c080169726a618800c0d0230004e08043ed00516c80800ffa3c0004080009508000ef05879500d8080127907667484f4081604018adb11a00024,
  0x813f49000100801e01f03c002e044d48000e0d180c000a080001f08001df19c3f9000c0800251326a60806e7f6924003a140250002a03ab3c001e080062b6d8840804208023a70014dc80500200e40094081c8530006e484b20d561000649583c8000e085309f000214805808de94300002480260801e6d0a5d7081300800649063090800608000ef3040bc80b624ec1800605e97680070080028314cd788020094a38001008196e10001c880fc080055d00a6e080088bc330005408012c12ee5a880100815c1f000108817c08044a5001cf080100800133080022d084631001405aad8004c0800097080074f024631003e0822d0f00013c801c08001bb08006d900a105003c082a1130001a4809001a034000808001cd008fec806a080330705b500802008078830017c080a004128000120800175017e74801a0308f800280770e8006208002410117f48094081e3d7000a14804a08068ff007f88807e080038b008c8c805e,
  0x122bd401da08005bf0049b080200c99500018080108725244080040961c8000e482fbc0058080337f00e31c800c080973700306c802608000a30f6068801208003ad01a69c8006080037300b9f88006080e43b000334804e08004c103f2b080dc08035c3033fa8801a01dc9c00060ba9c800728564ec00e4272a34002805478c01020823b7b000078806c084960006e01d08400720801241017860820e08028bd023f0482ea02d790004213b58c004e0458f0000c08c158f00002880700c823800780800a9f0056e88096042da400066842d000740d6c28001861ea280006080010f0ca994800a0800b11010f0881460809b6f00035c801e08005ad00f7d082ee08002ab0bf4dc8034097327b00000c8084089508f000024805608001fd0a23c8808e0b6ba402361434b000e84cf860007a01c81c001608001cf2d6c0080260b555c005a,
  0x112200002008002d74a95c080520eca9c00480383dc00120357d80008080040700af28800c14e540007e6d66fc003455a2bc006e0802e0d013600801e08157c10001cc80300a35ec000c08002f95ff71c80468f91c00054020988015c08016930bb860803808000bf091390802a6955dc00540d66c4006402d5ac0038080004904e41c801e080157d00cf8087f8351290001808001190b5d20803a08013490ae6548024922fec000c0808eb100173480080802e1900368c8010c9c9b4002608001df0b1bb0801e08071690007ac801c08007570b23a4801208da587000018802c08ab3e9000020804208063ef00311c8096603b90001008005e701d1308036618bc4002a080033d210570807208107a100159c8036048540002c080065b013e58801e0901f400a054686400bc08000ad09716c80820802fab02805084ce1e902400aeba81a8014a,
  0x80139f00676880a40801079002920800a08000a3028a1c80020b9c4800040682800036081002d00063c807e085d1c70000a881564ee454005cc94c240328080038f02f09480260835e4b000098800608111e9000b24803a389fe800561f663c002e08019a30af590806c08012fd015ee8801a5b9c4c009c0803e81004e4c804e081e4f3001550834808a1aa100002080c60801505089a1c80160801cf9001698805a080063d05b1c4801a0849df3000080807807117000401878300006cf7b84000608002b3774ee8804a0808609000bec800ab485b000480800a9307d640803c49f9f800360e91cc003c3a3b54000803671c00160804be5004c38809e0800c5f099fec80340800e09001d7c804e8af558003008020e30594488036095dfc001a0199880144080024b080040f016661004008009eb04a160832a70440c048e0800eb9009610801c664a58006e0818f5900064c802e,
  0x820ac700043880980a5c831000008802a08050ef002dec800a081468d0028e08026080be8d000e3c80120812db70023f0802a08012b300c1948046085016b00003080140e8fd8007e0279ec002206a6c80042080299b003eac8074084f1bf0000bc804211a878001e09d1c97000014806461bda401bc08000b50548dc816e080044500ee2081e00806e81001fe080ae45546c01be08b9e61000028802a08022bd001a3c803a08101ed002940803001cc20002c04c328002a08030550498948024080002b6b9cd4800435841c00aa080095f16ae70805808e1407000060803208001fd022dfc80941f98fc01380acb9c00560805a4d028318803608011150d5a54803c0823fd10002cc80f608066890003b88018080110b2777f880660f046c000a808d58000ebeab34001e05c900001e14ebc4048a080017501b7b0800e0432d40082084e54b000210801808001bb09a0e08014083bca10000588028,
  0x485940014080d2c7000ab480540810f1b00073c80221fd370002008003f10095b08084080d727000548800693696400160800eef15a1d080987de040001e4cc0f4004c08002d700ee44844c0800c6102e2a480360b8d98002408046d50162e080700802329071ac08032111e6c00d60802e2d00c75080263800b40024080147500121c80240d88e400580265bc012808019cf07d14480a6080023b009ca8802c468790001808005b309f280800a0341f4002408003a101b6248068080416502035480c661e0b8008a080092f00394c806a08138230004e080080800aab0440f080280840c37000180801409d8080094080443f01a1308048080561502982082100800043080025104d58101ee0809d3d00124481c0080534700993c80740475640018080033d01a9248052095753b0000188036296f04000608031a902745080720ca68c000c0800067151b8480800c3a7c024613c4780118,
  0x6b4bc0016316f20000e08008bf06c34c80180812ff50000bc80120800c91020ad0816c08003ad004e1880ec221f000048084d2a300007080b40800c830540f8807008009a3006f78802c080b893000d9080d608010510020c48098083e6230000a4802e080013708001e701ed99003e1cdfbc003c0800ffd21c9f4803a08162df0002d0803608001cd00fe1c806c0800c6d01875c800210000ad093c088018517cd800ba0804d9b00075480360202e800400809bf9002628802409a770000608065a1001494803c0800595006d8c80f6c116a000360ade140056083cb8f0003e8801604bb64041c08002dd01cccc81b40bc12401f8080dfb7006f6c805612d5e0003008000c701c9408064080089f00226880b008086210019588006080067f01096480040802573000c0c80360800cb90dcc98803c0801357000c6080361f27d40020080024b09eb6480600801de1003cdc8078080244100c0948046285258000808020650017788052,
  0x85e76900024c80920802b7b00e55880ea080819b00031c803a08002e30837c0803008000c552b42080b008001df08001fd0abc81003a08001b1039c6c818e08014b105bf9080040800d5530be388012080c22100219c801a08040bd0009d08042418b1c003a049e78004208010c10f2334801e080075764d2f880840801999218a908068087d00024a080040f60bbd480120800115099c48805a06e31c003278f790002e03b46c001a02062000b208029d50117fc801a1dab1801120795b4045c08000c5028224813e0808243008b50804e0803c6b01df4c800e100002b4294288030087cff700006880060ba5e81000004804201d798003008001a3021fb8806a11e47c0006080bbed005148802c047390010e2123ec0106080035f2dceb8809008019b100c9a8800e080050300dd6c802a0800c2f0012e8805a08951c009a080024b19c950803808003fb54bd2081ae0800043080036d1051bd00140281a4003408007eb002afc8014,
  0x8007eb04f0388018082a7490000a8807206cc9c002a0800059080046309867100664727c4002a086d967000090803808002a502be8080120800c1101716480341df7cc003c0813339003da4805a0800b890026e8800c19b390000c5c86c800301690c80032049f24003a08005fb192c60807208076db00507c801e08000a7080014b0753c1004208002d71479cc800c082ab1d0000e480240801885001b8480d808002dd02d6b481b20f1dc8014a08013f9000d64836008001bb080025f009495000c30b2e400820849e4700004880140b785000243830d8008e0801b73002f64806c24c4bc001805147400f0080122b00a9a4806cc5004c00a207f278001e0801fe1002f4c803008018d7003b34803008b61400020806a37013958802e09add6100000c807a0872125000028803c0803df300f2808082080013308001371c104d000c9c4a4c004e1f6968001285826401e20affa000d20801a0301615c82c8,
  0x8000a708003a101eba1002a07ce840018080f1fd002d8480240fe9ac001e08000c1a70058800c0800049080006b0791410002038da4000a67cab80024080092374946080200904c9f000020800a080690b000264803802bfc4000c08000fb560054819e37c07800040801ea1080640816803a7700438080016f3c0c0083c608005e701acdc8062367cd00006080358f00a264808209a6e0004808006650075308002080024b025eec80100bdf3c005408000830406748002080049d0065c0800608000651b619c807029226c0038081591100109c803c08000a38c54fc80960800ae52644c08022256ddc005c028c840058193d1c003ca9f53c00140800347030fc4804e0801a9302348880a808021730201388510080025701473881da03687401aa087a60003a0801615000a448056083fbed0000408006026b1c002802304c003008023d501ca948032080037708b8a0804e08eccb30000148046,
  0x8e83000081bda6004e408018c701b9788024080316d0006908050080c9bf000370801e08352df000064800c73336c010e08012bf00b0c080482dd0d00028044be0003c17a258000e063b5c00600d3de40004080ce99000264803e0807759007a08801e026624000a08023590007f88014080028326327080341c4fe80008080313900296880520801b6500a494801423809c0046080003d7bc9c080020abdb4004e08037d5012620802a0820cd70010348024642b84001e0805d4f00075880900baf580006b20d54001c080004312bb2c802002de9c001257fb800036080403f00098c800607298800420803be1026c2c802231ddc0002008081a700050080ee0fdc5c032c0802a9d0101e484680e8eec00180800859026aec80600807d33000a04814a1794c800840800dbd001e50802208005110e2e9c809c0801acf003b4c806e0800277208e38801c,
  0x2cb5c00060800f430091508086080983b00020c8022054c00002c050d08008804ebe8033608002ab04e354823c08006550065fc81c001d4fc002608be2c700003880040800a9725a5208060123a20003808002090c5b30809c2c4548003022c46800f412c03000ba0e9e2c004a085803d0001788084081619b0003e0803608001a300ba44803608077ef0003888024080009706d7008004063468001e02ac84003c080025100adc480c8080032b006fc483a00cdadc003c08001250aed44802c1dfbc400280a506c010a02e7c001360f998400a408000ef0151fc8064080092544a60c803006bb8c00d808003f501224c803c0800c2500374480783173dc00f0040b24004a21ae88001e457b3400a8085ea5d000154805401b32c006a08001a50800581015811000e088175b0000448036444068007808007b5afb84880a00801ec10008b88114,
  0x80a691000f7c8034080023901e30c84fa099f38002e01aa54003604dd300018080046323d120804a0802ba9001214800c01e01c004208000e301cb10806606ee94035a08010b10084d0817a2ae09c00040800623003bf4801208070570020d0802a0801cb5013df48020c3cde4006005689c0004080035f08004eb00cd5d001201be70016ebbaa3c00c207b850001c080f30b002058803c0da340001205d2f4002c35a3dc00820315c0006208712fd0001548070080074b00476480b025cb2c03a203dd78008e08021d70142bc803c0800e870016448188020524005808005516a1a6c801408005ab00a3ac805808000df08002bd0abbad002a08000e308006d301597900861a3354003a080109102ba5880020802d1d0039a48082bc745000aa02f3a40114ca8a6401b608016e1146228802e1026cc0078082630500015c80320395c8007e18f6140040,
  0x867d1500023080220800be91559f480a408005fb07343c80460899e51000048802a08000b5094a34803c08011690defe480200847e4f000044804e0207b0000a08007730160bc802acfd2d8007a45619c000a08000c108006070154e1000808002cf08004cd004f3100103bf250000c08091f100bb08800c0801e2f028980803c91df880080080007f07e6f8801863d768005a08009e301051c801c08002f539b4cc801a0804325009458809c18958000b2022ddc01200806faf0034bc805c2452e400fa0805f770049b0823c16232802860800a570130ec82002f1a6c00b20514c8005c02fc5000060685f400040801bd1040a7c8066081548b000150800e056a1c00280966fc000c08002570a995c804e080030113c350802413b5b800440801a4d0013c080845ebba8001801c6a8000602dd4c007e0800107080016f0a7a81002a08007eb01de6c80240aef8c006008d21b70000748018,
  0x6947401340800d130122bc811208000650546908006080003d06672c802a021b100020080230b002f508012080020b05e81c810e080feb3002030800a14e614001259b7280006080031d005d5480180756b4001408002b303ceb48046080bdd100019880aa04a06c025e080d6ed0007d8821a25a2d4026c272cec000608053ab01fd8080960823a5b000184804809733e30000148046080008b08001750721c9004e097ac4002a08019a900688880020802bfd00f5fc80960c899800c408014a100207080027e16fc0072080567501e568801c080161b06f51080983a5440002e0800119080022d0a3e6d00120800061046ec0806608001c1056e8c805c32027c00160263100038080fb470035208028080002507b9308806080edd70035a48114080161900512c800c0b33b4000c08012cd027e74808a0891895000068803408008bd0029708018166140007408075e5014888800a0ce394001208005ad14ef208008,
  0x127ccc0030082f665000064807877996c003a080715d00036080240801763002178805408a630000c3f559800305cf6880078080548f00a4e8800604bd2c00060d11f000180805d6d011ac0804e08093010059948012080021d010e00804e080085d00999c80023f0b600064083b79d000168800e2e24840010b5811400300800c61005e8c8074024fd4001201f5b001202995f001a2347784021e647530001c01bf18043409e6a0f000010807c080050906b7a8804826392800360c813c003cdaea340012080782b006600802008002e3050d40800a0800eed0037d48074080038f014794800c3dca3c003a08043eb00c828802a0809043010044806248346000300348400034081e0070019c8800809000800060801cf3098744803a0244080002080026b0ca514802e03301800144c93c0000a0802f410011948078,
  0x8004810254d080508723b0002809e9a000bc07af08001c03fc300020177050000c35a338000c0bbb40002204292400980801381121bdc805802d2ac001e431460020008004b10f172082640a342f5000008833008004bd080076d004b09011e0800c110013a4801808023bf006da48098531e5c005e19f0200006cebddc00729559b000180f1d40000202abfc007c08001c901043480180b44d40032040bb0002a08036f7004754810813276c000a0800977008e98806008008e1002148801208008f90119dc807a05a0a000120801e2f00086c808e1c30e0002a0807c810081e4803c2e847401140800fe918a9ec80e008000e900fe5c81980804d95013aec83d209ced8004001c3f8002a0ab11b300000c805a0801ab900a8f0802c081ac95001138808e42bdb400bc08004193270d4805a3268d000ca09897c005c,
  0x1a103000260800ac100b3b4800c83f11c00580801d8901d28c800e19f12000104af1c0000e10a23c006c232b34005808001cd2a8b5c803808004b100833c803a080f2ff001c688042081c5bf0000e48074080009507d33c80cc08001b101b91c800a08000e308000fb012c61005604a0fc00540800265026ccc802a04391800a808025e10cfe38800413b8a00024080f7cf0002b880e008004451d64688070080e747000e588230109a38025c0e0be0008c0804b590003c8806a0dc0bc006208002c5009e908042080003509a0f4800402fd54006e4f767800340764a000a408472270000888016080238f0065f4802c2d78a4002e0801c2b0171d880840ffed00198100000d958bc0c044080031300488880fc058ac000d00800259080031d007b6100c2080028300b7748232080018d1093f882660849f2b00037480f4088312300006c8002052c0000126284ec003a1280b8000c,
  0x800b930073f0801c08008270906a8801404f750000c886148005e022ecc001825440c001401b55c001010effc0072080013705016080840800829015d388554531a7003d008105f5000690800e02117c002e04e5e8001434c7900022080757700e91c806e765790003608030230033748010198bdc0054083e31b000054800e08008f58bf580803c080538f0005d88016083416f0006b480240801e710d661480320800013c6e210802201b39c000808015cd02618c800c093be400123d8220003a82611c00e60821e8d0000a08030080a4e1003400800408016e50074e8800c02a1e0003008004fd60e58080200ec2400108061070006a08009a31c662c80b00b75fc016c07008c018c39939c02e4080086900b66c80dc4ac4b401a60800779016dc0802e5718e40006a11c18000803f358000c080150b001e708010,
  0x83f03d0000808268024750000c241ff800540807ea70002708054080109d002688802c343250001c0336a800140803fd300055080701874d000140803f37003e788238080118304d6e8807208005b380ed0480560800fbb0c41f880120800257012cf48112863640025e0800de700110480020802c81002080801803ac30001c31e3480026402694002a08017cb00ac78801008121b70009a882e442c790019608006790028a4803c056ba40042217848004802bff8000208000492120d4801e1c0e880036080042700354480846b77f400ea02c6b002c4085893100006880f633d9240040225444008a0800ddb017868801408000f1080012503142100583891f00020580070001c339eb80096081a6bf0019bc805c08020b100071c8004080595d0299f480380803a6301c73c801608004e10050d0801e0802c59010c14800c0cc87c004a08002831b6508800c,
  0x800097040efc8084080002f080003b05b2b5002414646c005408003cb284ba480140382940070036ad4006e1d94e80004084084700006080180b925000660b073c00083fcb6c00ba0803d330004a080d6080b5af00138c814a0800281006ba0801a080029301708c8024080549d00241c804e0800665005eb8802a0335140028080089f00a68c80320801bef0385c0807608053db00060c8024d9932c01380806b7501fd4c845608003a12573d08090067bf00030094a2570000308008c6f8e0002a0800c1197b03480300f74540022080010704bbe880320869d1f0000d4803cad68cc0030080646700037480845ddb04009c12fafc002a9cd838003a2682fc005c08065c5002054802e080010f080040f02c8b1005a08041bd01763480a424e3e4002a080113900404080041705680098084d78005a08012533925c480660800a6f31fa08807e94268c012c0809a7f00b10481da,
  0x6c8ec004601b600001408006791403a880100802be7089c88807220ed940012080045d005c708038080014b02e94080340835d89000258801287adc400240817c6b000954800608000290cf120802c69a1480136080007103fa2c803009e875b00000c806e1a7460006c08004450cd8e8802a24aed400f0076a2c001c665f1c00d2080085d002c88806e03f214007608001391bedf08078080094d00a2c080ec0bb0e8013c08000b508001150566d1003008001df008e50830803b3000108027cb00064ade93800422c3b44005a08006550162f080261fc7e4009c0803af30004f480e8080503f00eb14819a0800f0d00f898800c02e750000c087597300005880280802527016338807408000653877008034048a98002a71f52c00cc0803a3100153c803819c7b40024081a23d0001f48004080035b0f43ec802408149a50003fc824e08102f5000758842c080015d05b3908016,
  0x8010fd04624080d624864c002605caf8016618999c00ce080b79500016080460803e0f002c7c8044080035900dcac801011e134003e0800757179d50806408000df1a56f8804a30d2a4011e0b524800d4080069d270170804c0800e756ba018816a08002e711ddfc800c08107fb000bb4808209236ef000048838c1bb390002826f70000442ff8b800164a7f54003e080062b0069b08010080080501bcf0806008021e500aa10807208012710093fc804a108e3801680801a8702d608825609cedc0032080096b1eabb88072083674002208001f307d67080480389a0002a080048117fae4800c08069f701a604810e080201b04051880320815cb5000cf4804c17567400260821775001150801e08017770e698c809a08001330a48e0c026071ad4001e5d94b8000c5e1c00001024cea0006e0a24940016046ed80014080064d07b890850a08131b30006f48108,
  0x6fa4d0002608029a10310fc801003cf540060080253d00078c8026051c38000a7961dc002a080519701623080d8b93e80000e1dc3e4002208002230438608024a69f680054087500700009080025cf0e400761ecfc001b2028c54001c080109d031e84803e1e96f8001213bba400781b94dc0034081888d0000e4815c026124005c6c601c001008019ab10c77c80d4080024b0a7f44808a4bc7a00042080062f008e6480245bc2dc016608e887700001882220800cf701277481d44d0e7400384c0cf40018612b44000a08fb2270000488026045a4c006608005cb1021f0805a080709100b4d480fa21f2b80156082418d0010ec803608000c14f2870801a0235f400960810079002230806445838800140806d610025008024080214f00b248802a080016f08003fb01b28d009623c5d800c4082fb6300027081a60800565002a948012,
  0x2a67000dc0800ceb1e6d38801216a73c0020080220302245c801608002cf0056588062a7213c0084c4a0bc003003c8d400169884700092308d9400a20808e250089f88016603e7c004808121c10005c480a80861e8500008481b808000e9080015b072b750174057b4400b208003fb004200803c031278001408d9e0001c0829cf30002588012044ba400ec01ed9c03c40876e4002c080058100541c806495e794000201c78000280435f0005604801c0052192de0000c080552b0026b880420804ecd00038480180800623bd02c480ec01dca4008a56fd280078c988b8017e08000ad103efc816acfa2580030b31e38002808000f162d9788002081eedb0001b4804e6a07480064080336706b0d080304c06b00036266afc005032b094000a1340d0005c04eb9802520803b7b00098c83b2,
  0x8092b9001650804808087bb0001e0803c7eb6e80036082c48b00042c81220309380130081d8f90001c8812208017e9003cac8004450d8c002ac278b8003c081742900054080a40a249c5000008800a16bfcc007412f6f4009c04e14c0072077d2003ca08083cb001b0c800613e840000e08007f70e0e3c8004080040730dc74801e315ea0000e7a4d3c01f6081f2950000a880140d29d00024081be53001298801c08001150800751016e3100140800959006ae88016080003b080009d2ee12d0020080047f0065bc827407290c002a082bcc1000ba0800c393d68003cbe2db000260560b400ac080015d08355c802c080036d0fbc7480460806c7d00487881462cabe403ac07ddcc001e080018543c0088018080067f0ac21880146de29000960856c2300029c8004080035500480c801a038188007c0800a610036f0808c08020e7094e88811e0280ec00e643f01000c0,
  0x585b40042080b573000fa88014080070906acd0801605eca400320c1ac0002808005db005730805ccc0bd80012098ecc001208170530001108006118a5c00100800061038b44806c054144003e0dfed00012c4dfa4001608005d1073aa0800e346924003c080008b0e81b4801e143d70012008001b76dd2308382084c51900003c80082199340048080022301b634811805283c01520838bd9000268800608aba0f0000ac80300800161080055102212d027c1d46bc0034080737f000b7c80186a7db400323adcd8001c0be80000a808000f1080019102f0d10002038404000608053230087208064084d98000209732400706bb98c001e466f980048671ec80036082ebd70003e480ea08009250594a88458080097101638880129bbda4008e1a18b8004a1c108c002408235750000a480180804d6b003bbc80a208002e7050de8801c,
  0xa4db1300000c8042080148d003c78811a1deeb4002008003b91b9c8c800a08009a93b1fc0804aab6884000a08018d101eb8880740800955008fb08010080199706ddd081e208042f10035e484ae08003b90258f080140803167079ec8801c080029300ebb080140827d4b000148800a3c64ec00020801bf700edd080360801537081cec806c089369100004c8210080010f09fb148120080305503013c802a0f20f8001e08009fd09255480360800ed1002ed08004080152b0014b8800608012370071948032639c38001ccff780000c6e84b8002c0800e210143908034080031d5d04088036079ee400720cf2b8002a0ac29c0048051b4c008c08083ed0101a48088244aac059a08113ef000138827668dbf4008c075244002a08024d904e4c0802808000ef698df0800e04ef8c000c080042525bfd48036080021d29f39080102717d0006808b69c90000208018db89300072080259f0402148028,
  0x940e4300003c80620801f7500553080ae085c525000074800a030d2000200800b57020ce0808208003d705ae94814482edec001895b1ac003e90fc08003002cff80114c83ae000d288783401ea66c738005c080017f028550803a085617d000084801e080325d05f58080021c555c0034080017501d30480b608053150082888114080c6b9000c80812a0800dd500590480501c034c00b88524a40116081d93f00131080be08008bd01e99c812c0d7eec00480ceb2c000c602ba400060823ac5001158803e08007370035cc805a08017a500f21880120804ad500da84803c0553ac000a08008bf02d258800e082899f0000a48184080061756f7e480c80800dcd514fac827c115d24009c0905ae100001c80460270180012086fad90000248030022e0c00260276b80084080023913de4081863e3a14001608003d7006d68805a08003b36027fc802a04a700005a,
  0x345aa0002e09cf24000e08334c10002d880dcaca8b0004801e4e0018c9546d800a20583bc000808155dd000d3480a20800425003a90809c08001a500aa68824a0807d330005f481ac08120170001948118080115f001f1480f2080058f01e15882380800ce520e4e88008080059f36404880127b4564001008031270021b480080803d4300b3a4801c69f21c004e04c71000200892e1f000050805808000d32f5ce0801e0804f1900060c800c082eb6b0001a4806e35f4d00028080010d02436081b60813b6d00044480500bedec004c0413dc00561259300018080030103e66080066a60e4006c1441ac00100e619c009caed56c045813294401540808b0700188481b04aa264002c02071c00360414f8000a080370300588c80262e6d78000c08000c708e87080240a7f480064313020000c08013f900160880200852a83000218803a,
  0x1a5c80014cc1940003c08b979d00003880f4080056503786081563fbe7403da03e8000040080843b0094808056081468d001324801c081fea9000f6c800c0802ccb00102c8002080152b011480805a08024190255a4800a08004cf11cd788174594c3001140801087002148800803a02800700800c9d0037c8800e2361740006d36fd0003006853000240800d3d001c888018546688004008072d7000948806c9a5060005a080028114ff64803c0807dd500030c807a281fc0002e0800ed500159c80740556640024080b4350027ec806c8b9e5c016208001a308001d301239905da10e65400aa0219d000ee0809bdd003324803c3b70e4002408231c50000fc8012080134500291080500801faf008d50801e080050b0b2fdc8012080075100203080120800e7d005a1c805a080071f003568800408009d9957570801a11defc007c18fbf40012080283f004560800808068d70004d08018,
  0x914cdc00180808d23005c34801207887000aa080a8370006a48052619ae8003e756ae4005808001330a0f74843408042850006948040088b6e700006c800c0866a97000204800e083cf6700013080640800119085158803e08008f9008e6c800c08827630000ec803a0807ced0001e080e614567c00280800043080042d0876cd01340800199a0fa0c806608003a1d3f6d0808208054b300030c8066080cc19000fc0800208009f700211c802408007c303a62481e4080006b05bbfc80920329d8003c08122ab000230801c100000708000c58f0209000608043ed00ed5480120804bb50015d8801408017e900ec0083664a7ca401740341bc00106c465c002c0801d99009f34801e080010d01a558804c6b8500004802271001aa55383c0158060a9c0012080018d06ebb8803608013af022094801c080015d2ffff480b6074cc8000a08063d900195c80142c0924002e08000e328776080cc08001c908002e3020c59003c143c100054,
  0x801b37020030813e0271840066080047f00435881e403b280009008000710209a0806036ee20004208011631e14dc800e041600003c4e9f68004c0800a8b0e3c10803e0800c5f01e934828608014bd0015a880364511c400d4081032b000754803c0802a6b0038748072074ae8000608018f50018ac802e0803eff022830804a360b0c000a030d080018054288001e0806ebf00636c800e0af9a00010080da9f000840802c0800595118858804c080178d010cb080b0082b06d0000d0813202874401e4937194005a0802cb70014d0804e65682c003c9c5274021e0800ab5151cc080b808004934e3f30810a080bb1f0009ac80580802b4b05c9dc8114dbd52400026baee0002808572410000f0806208018c7000dcc800408006f11f35e4801e0807a9f0076388008080568900db8880cada2e3c000808032b701cda4808a080142f039ac080060f796c00a60803ee701e2588012,
  0x800ceb2a917480380812b23000e9c804808016eb0b761c80420800e75108e60816c0765a802ea04328c005208042b5009510804e08318a9000084807e6c8718023402a570000e03647c013e08016e1234a88801e973114001e3b1140004010000c74683c0803208001cd4d50c480ae18c800004008001bb4597808006065604008408005d50203dc802a08013570033788186414714006ea66d900012080df09005a1480cc1266c400540c077c00060d814000280801ecb063ff080ce08001191cbc7c8130080598900042c80ea31cf2000a283070c00080800b1b001e74800c5687a400780d170401900800bb9a28f6482f0080056516131480602e5ae400600800b2d00210480061c793800160802cdb00edb4803c0288b40042080024b9df3b0800608105e90004a4800e0800fd1009e3880360800dab449b1c802a4cb098003a08018070084fc8152,
  0x993f7c000a1081500110080a3510001d080240834a87000068802a4204dc004e080df730002388100670308017c0768a0005808006d301a250818c083a6f30002b8803e0a76fc007808348dd00017c8012080cf9d000158808408670af000140800a080007f0a170c804e2b041005040801f910007c88080a6f658004e0800d8b0022cc800c59ea5c003c080083303ae44800a082938003c080010d01df108048435cc0001ace2f64001808624610002248066084b77300007080960801de10024c48006216e48000a038694007208000f108001cd0244210044084919b000088805a0800ce35c24a4806009d1bc01e0214a5c0016183648003e0966c4005808086ef0007bc8050086553f000154800a181938009651c96c003003cfcc0156080023b0302a080a406a0480096080a1410001fc801c080653f00033c800c08028670015fc8036083573d0008108006,
  0x2d72e000180cfc50008e080150b02961c8896055e08000c0801b7f0018b0802a01b19c0012081c7cf000118801eb95294005e4c9860006e1e3bd4001c0809cf100f1ec80240800fbb16044c8050081396f0000c480220804847000f608032023fa40052026b08006e032044005402be74002e2b2408001215ddac000c0800a6f0129b4801a05ab68005a080013308b7a4802a0877d8b00004080844b5d2800f40809ff5000b70808408004a34eb088835a0d932c018008004c1004b8483ae080076d08f89880a451cfb0002a2f9eb4000a0f5f28000e0c824eb000004801c81f0e4005c1efdb400048574b4000e08001fd9b2c58801c0802c0900906080182018d000243a09f80002037e1c004e0801d3f07dd9880289b827800bc0800805429940804c08174d30000d8805008007f785bb688006080060d002c9c803c,
  0x961630002a0800511003c04803a08004eb007008802a08003a923c2bc801a0860641000040804008013f300d440807e08002dd01fddc80f610942806000800a63001608809e0cc19a70000048154080078d16d664801e069198001e03ab6c000c0801669026bec80021000065065560808e0f0594006008000430800529047785004a0807fcd00269080060dfdcc001208002833c814080460805527002a54801a08147b300130080060f125c004e080110b08a4d880540804b070062f080a00800c9d006d508098086bc0006002f080020a0800011080031d1537c5026238f41801c4794de000780fe5900088c7542000f80317f0004812b1a000300800373008cc080be0805f7701248c801826457c00480807c310066cc80240802e8502b32c8066083083f000150800c082d2c300037880245e37100030b573d0001e080062f0e9cf4800205299000be038d9c003e0802273000d28800c,
  0x8021a10596c48072083496100031880ce03052c00ae0801f4b0561a083cc08063e90059d880280806bbf000618800208094e10048c480580801f4900f30c807a080016108001df02569100a0080047fa7109081280800119080038f0246410022080010f014124803217664800160885af9000054809e02c2f00118080406700198080da081b6a3000d34807c02b11c0026710788001c08001390c43b08044020818002808016d900eaa8804a29e70c006a74cc1001b0080294701c2f0804e0801f390011ac801a080006118ac60825c08024f70644e880b40800d1f013140801403020802f4171d70002244e6a402120801a21001d188004c369c0002408003c701c84880020800a6f0240f4800c08002690ce24c80160809ba7000390801228859400420bf7a80006262bb4000e08002b3048a60800c08014a1026ea8801e08112610013c4801608037f300042080920812653003e8c8046080042702b290809c0c2b380074,
  0x372bf800f60831cf70004c4800409111c0012083256700054080600b0100002c0a2a7800a608cb2d3000084802a0a76e800144317a0003a0a71cc00360805855000600800218ed8c005a1a2e88001e0802221000de480a00e466c001a0808ee700020880302bb0c80022080156b000e3481ce86d528003c05fb2005d0789fc00026080234511da64804608021e502a288800c9b175000969181140002030ce0002e082b0ff0005dc805007b584005208001f7080023b013081003808001eb00c9b0802e0942d2900002480386c2f14005a0805a3b003610803a08004fd036174802a032208002c0fc070001808003d702efc080826ad634002008251d10006f4800c3f5384000c08013bb0f310c80305a71a4000a08043af00301880b4080004903e4308062083144001c0800d2b035184800e0803c01002b88807e28b94c0010,
  0x80b989007fb4817e0801df907e6a88248,
]

theorem S0 : RSFrame.seg 52065218000000 52065218997686 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400405051110004541400450410550504401051140151054414510410004540410144510510411414014100411440011005410544550010410100045455400511100144410414154050441050411501054415504501154514014415510504550415115515444104444510455555151515550555541555554455455555555451555555414454555545555554555554555515554455555515455455515555555554555555551555555555551555555555515555555555555455555555555551555555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065217991808 0x0 D0 7647 = true := by decide +kernel

theorem F : RSFrame.finOK 52065218000000 52065219000000 52065218997686 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400405051110004541400450410550504401051140151054414510410004540410144510510411414014100411440011005410544550010410100045455400511100144410414154050441050411501054415504501154514014415510504550415115515444104444510455555151515550555541555554455455555555451555555414454555545555554555554555515554455555515455455515555555554555555551555555555551555555555515555555555555455555555555551555555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065218 * 1000000 ≤ n → n < 52065219 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065218000000 52065217991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065218 <= b) (hhi : b < 52065219) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065218 52065219 RSData.cov b hb hlo hhi
