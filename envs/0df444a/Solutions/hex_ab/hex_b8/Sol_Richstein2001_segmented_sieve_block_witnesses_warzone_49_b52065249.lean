-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065249
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:48.574078+00:00
-- url     : https://prove2.me/submissions/52342df0-02a2-4575-b47c-f20a0fbb0607

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065249. Every even n in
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
  0x8001391e0ab481982deb04000ca99a0c00e408000b508003e507e1f50022080004f092a00801408000e32945f8802e0366cc001a080107300b188801e080011b08001a302a07d002e080008908001b70dfc51002043fc300028912ea0001e0805f5700039c803c05ae7c0048081f04b00018c8026b3b1f0008e02217c00065bd8f8005c08003fd0073d08064088cc7d00004880060e9c1c00d204129805cc08063ef0052a08288080009d08001cd0262f1005215858c000c7dcd0c00540803209009e4c80020800a97048878805408164e9000380800408fa3ab000018801a0831bfd0002b4803a2358f0001408004ff055ec880340dca400044a74b68002840ace8000c09d950001e02073c004a0803eef0134808034080d1990060188002089277d0000ec801c17594400500803a03006874806601d990000a0807c69009744803e0802e9303c7a0803c0b8168003c0805cd1021550963c,
  0x25e840072080004f08000f10449410020080092f00410084ae081a993000204803e01d218001e0f38540028996204004e22e6000036034b3c0042073fb0001a0925e40088080020b10bef4800c149cc400620802fdb000d70804008009ad080af083020638a400400802a9d0088d48038080017b00fbe480040800b8d00171c8084169c5c00209c2fe4001083a09c004a07fbf800c0026468001e13b724007e080ee2100014080368f3e24009408002bd08003b901ef6d005022639c00600813a3f0000f4803408008e9021f0c80025c27200138080010f08001330bf57100960801ec701a47c80820848c670000c0800e0b8fb40016080006144d10880140800167081b50800a4b3ad4000c08266770002f4803c81864c006040b1ec02ca0802e33001cc8806202acc40184080aee30018b480b608012970051e0804e081567f002534826860ddac00b0,
  0x800bcb9a7a048076069408008c08116f5002950802a26a8a400fc08045af00037480060800de7011408800408000971ac4f080e6099acc003a059d30002a080e4af000594801414ba5c002a1709600028080001118c3f080a80811a1d00018080061ef714009208023c900f010801c08e8907000018801a080079d0039a4808811e86c001e9be7e803c802fcf8014808098290047b8805a01cc8c00e4081439f000cb482f4405d14008c1e140c0012101a380034080134501d67080e4219bb8004408008273de4608072083ddef000274803c13c74400120805149020de080060803b1b0023248004080067f281cdc8002032948000608007db00d0fc801650d330000c080010d01e55880260eddfc02f8021ccc006207cad8001e2e4ec4004e02bba0006a080267b01929c800e283c10006608031a901331c8030080a55300dd748010,
  0x4b06cc000e08478df00003880040800e5d19728080480adbb0005034201000040800281046f6880080750b8002e08006d3012414805626aa9001cc08044db00415880f608006ad600e6480300800ce500420c80b42242d4000e080060703e018805208001c1046914805a080062f5d303080ce0800883201fd4818425824c002a03bf88006853fba800300800503017cf88006426f640090080016708001bb09862d00700800dd3155b2c80e408006f1114dd4803222273000a8080235300884080940804e5f000d68828408022b7006d30804e0805c39014d5c80461aba5800862aa81c002e0645000096080018509603c801e0800101080013903973900440805afb0003108066080628d00024480220801541018000810208000e329e86c827e0f9b00003c059e48001c0805713001110801e08001df06ea0c80560801ce102fc78804e080094302b484803c1f0f8400344dd8dc008c08107950006c48420,
  0x80280d007250801c06a1e800441a6f30002208001a503153c80900804dcf00897c801808001fd2667848014119794001606301800080803a79001948800602197400064559e00082080756b0002048114083616d00021c802c0e005c007808005030051dc814e08007514a6bb0802008000c5080044305aeb1000a5541b4001827477c00e40c9ce40026024f68000c088ba0003a0801c1301172480f20803b81005ee883e8080116900b17881e80816669000578801e080602300503c8016d2aec000060512c4007e73fa58003858e4b80090081c8df00008882521edfb4005a08001a3aadef0800a0801b6503a044800c2dd05c00080800e170b18548018754474000a08003371cb9908048080008b08000953ae0c100a8081fb7d000150801e086b02900018c802a18f1e0003c3893b80092240fa4001208064ab002f2080180801b25000c108120080034700a6908406,
  0x81c48d0000f480760803d3703bfd0806c0803c0d05f98880140b0bd0000c08027c5008eb8801208002f90148ac80540fc524003a0800eed002cb880440800287061c10803608023d5074624807e041438003a080300d07437c802a080013700d200801e945714008c08187ab0022c4801e08425e900055080220881fc10000cc800e08030df02fff0802ed6b33c031e02fdd804e00ae948000e03b93c00188af25c0048080008902dc44805e0cc36000ccb153b80024080011b0158408038080010728f55080a808006f7004e8080ba564efc00120800ec3000f3880464fe474002608024fb0fd07080129b108c00220823bcd0001088186083084d0007d48026080217d043d50801c05d768007a080125f000c44801e080385f003b388028080227f000bb8808c0fa28001601ca940055a7b90dc022c08736df00002480141a864c003608002e30ae6e080584ddc3000e0,
  0xb80b0002a02b92c00020800f4f01ba88803034cc780070080050b49bcd88284080513500065080d208017f30540ac861c01e8dc000c969864006c080060d0ab564800208002f900a58080400800aed1c290080180aeb7000440800b6f35879880700880de30000a880121f055400302579040006082c20d000be880360805975000594802c0b3e3c000c08033a300ddb480c60e70d0000c283d980004d3551000560234f400a00802519039624801408007cd01f2c4803a076b7800421f82640002087dc0003601e8ec006473a64c003808000ef03bdbc801c08008a5002004810a0804e4f0004f0802212891c01aa0800ed10892f8826609cdbb100001c8208561ffc02ae080c499000680800408001cf00a2d880360a54bc00482ea724000859122c003008003b317f85480780800989003a848070672bc4001a0800fb3101a688006,
  0x80043f032960800a089f52100003c800e080010d4f68d0800a0800b7b0040bc807873be0400140854b3500007c802440be24005817274c005a7d4528003c08008ad008b208054057a6800300800083108d0880660801511000dbc806208e2c03000028808e0800b930a2144810a0451e800a608006c50369b4804a06ef98002202b29c00066a2888003c080040f08865080206679700054081686d0003c881a808001f708533880020800101010504861236e27000240a575800289c2958006e09b7eb900001480165c40300038080c349004fc080660873ce700008c80706c94740062080020b0b94108046090e3400024f1ec000a6080019922d6c4802008003fd0150f4800a0800337057c608018319ef0009e0802db300a5ec80c40837f0700078c80060807d030003608008020050001e084a1bf00025c803a08004810800593009421002a571a940008241c4c0046,
  0x8027d1016a00801019c260000e906d7c00041121c4001e08000610c5b80803608005b3002a0c80667418e80050080008b01e718804c080077912e0d080080800f5300650080160800cb979bf6c804e089118001e08030fb0010bc806e08004bd08806080100801cc900bd0080129d688400aa083e4f100005881024c48340262ca92c0008c080266900372882aa0803379003a74820008004ff071bcc80100846db900003c8012799c5000cc1e4668007e080044900caec8002080398b02ee28801c0803d970183c08060037f80001e0800d010154a4801a08007ed0f5050801662eb24000208011d1030e60800a080af570003cc806008000bf5a0fb4802c08001330ebc648036080061f003d788036082fbc70000a481c801d47c002808039290015b4800ca46424004e020448000e0800c2f00895481500828e610003948180066214047a08007cf00c908804608002570462848072bcdb280044,
  0x812175000cfc81701a6e7c00ea14da0001de08004ff01644c80aa29f7b000640844059000198801e0801e4f077db481020805c09000ac880260815fc5000f948082080145900517880240802263051d5080360ac838b00000c800e080103f025bc8802a75481c000a08001cd1cdca0802c0bcfc800b408375670001a0802e022c1402c00e0dec006608128bf0046788030292e680064080015d00e8b082280800e87004380821c0d00980086359c14004008b4d4f000024807808001c10293348074080769f000614801804a29c00eab77ba0001c080097100dcc88002ac8944001008014bd09884480020803341001b808052c8e40400060800edb063630802a025f44006e0802f05000fa08028080013d06b2b080a20800287038b1480740800a1303232481f8af5ed4011a0806ebd005300815c02ad5805dc2c62100012080049d05599c802255ebe800120802513009ef48002,
  0x800a1300516c802408301e10001d480180824b1d000204801a5b8f50000a0800f6b0030e4800c100004308613c8012080033b0084c0801a19fa54004c0807bc70006cc800e080006d51e4b8801c08002410083a08030080009d080015b0bf7c10020103900002a080089b11e78c800a08023e30692e88056217a140072080059501f558801e08019b500ae2c80b40803b2303b51c80c60496a80006127b5c000a08034c90365e880a203672c0050024d4c00480c99c4007e0bd7d800060803cdd00428c827608067e5001550822c219828006c08320750004e0803c027be800aa7eed1c000a3fa8c00072080099b01e7ec8012d395780084d32db0001207e054001208005771673888068080026901a5a8801c0803229005fa0817a0997e03000024805a0823c2d000318823cbb9cc000180962b00012080025f510b3c806c08000711a444c801e8668e8002227fd8c0030,
  0xda8ac01e403fd8c01a40802e030023ac8174080fd7b0001a481029c8f7000ce08039bb0005ec800a0810ab70028208032107d5c004e02ab60003c0a9d6e5000008801e0a37fc0006838d20002286a62400144ea34c001e08038410092988066081929d00014c800a6d159800a808020770469f88032160d74019608005a7003f7880360803e6502bfa480383ea94c007001f98c01800801da716cc74837a08032f900dbb8823e55c25400143ca4a4003408018351c25dc802a5cf7a80008080052f00bf6880640800d01159690802c03606800601ec058006c6de6e0009c085ff77000038800403db6000aa5168d4005e16f5f0000c080007f08000e3023509004a67679c002212a9e000c60416f4005c065e9400a20800bc3012b7880228e5ccc00540a4e2c01100b8724006008680f50001cc8688,
  0x800313026508800cd05db0000e0804fa900225480fc08007d30261748018021014002808010bb0076bc80541640c400361b78d8001e08448c009808001850513ac80dc08014e70010d480bc32bde4001c080284905b0a4806c01f85400140801a031ad4cc80be040ae8002a080163304257c813e10ecd800905fcb68003808000470f95c880ae01e5cc00762020b0019804638003800804813003b80807c0a75380074080c289001060802408000135b3538801c080f60d00012080a40809f7d009fc880160808b13010e0c80ce551f9000221b5ba4004e31ce3000380805c290144408010080102104dd6080623b2fb400700800dfd005934800815224c0012096f7a7000028805e08048010041c480060800a8b003c00803203253c00780720ec01300d8d14005685c0a00124c226c80026081b97900026c801608000ad01b660816a,
  0x928224003c0509ac00120800c835b3d40801e08023a700162c800208000df08000e9080a810028766770008a0838d8f000444806c08f12a100003c805a08003d700591082d808001f30ce1a081740ab0b800820804d6501b60c800c02d714000c344afc005608f048700002880e8032fe80032144a1c001c01f464003608134830000c0802c084a4eb000428800608e32402a60801ead0fea50801e0937fc001008099cb0001ec809024987c0066100000b0800097ae4669002408001eb08700080840374b8013420323000c0028e7000061526fc00646a54ec002a55d68800723179c40054396fb4004201a59800300800e95158598800c736260000e0801b590e981c8234080804100b03c827cb36f2400240803d970018ac80462a8d3000300818a43000210809c080ddc50001f8803c01d700000c080217300f8e88054080202d0213c0806c,
  0xc55b400a60804e8b000dc8839211886401ae08093950026b881f40800d69383780804e01dbdc00a8080011908007370143750084c43ccc00700ee884001e08006ad0072f0807810e480000c083d4b3000198801a082ab2d0000dc8012132f500034081fdd5000168806201ff8400280800be9010f5c801e080003b172f08802a08022a3084bac80e4083c04005a6fbcb8007812cd08003e08006fdd8fe3c800cd4944400a0085404004408219e300008c82522462c8025e149704016803811c00041fb5f401d6028f180198080170f003a58800a032afc001a08026050009a0800423e9f800a84ff9980008077cd8004039e088003c0800397011e80801202c31c001e041be00062080129700115480460804b43001f50801e08000f1037fa48006084c7800180800905009738802408046e502a690801208001a301c2cc8048,
  0x81b4150005fc8018079bc4001608029a1046a58803c080017502b650804a0a735c0018c4ca3c0006080178d025d208006080356f0029d480fa08198eb0004e08012080b165000594801a233cd80072122074004203f820005a0802ec3000c4c8004080654d00933c8030080127909908480300239dc0002080017b6022a081b602e5c400485a89bc010813a4940042087b673000050824c0803bad00ee2881da666704001608331af00013880060804d8d00657c80361a3ee000b00ccb0002022014140054080179f0c2a54803c08005d5007b9c808408000b308002090220750096083e0ff000078800e08016f900188c80d012d794002439bab4000c50c4540020062f8c005a099f38005808017a500976880720809c7f003654801a08077c5001e50809a0800c6d0065c4800808029750126a48012080079d009c6880343837000078941070003e3ea8fc0030,
  0x80a72d0037608028030a50000c11d8e8003608002d7050f94801e1a2a1000120804f2d00050480aa0807f790006f8801e0802abb0159a4801c080017500b5a48014080006708002090e0345412c41047400300800a2156d4c4856a049c7002f42f8f28003408baa00062058fac000a0800f670531d8801210007400600869e7b0001d4803608001011e5e0880021e29a4000c0453c40058080008919323c807a084c637000308803c219e00008808031610025508078522000000e09b65c0012080006b08000ef076ac10028100006107161080300800f0d01a730801835dd20001408001cd00897880340802405044850801e080006b08000831638e50018080d8a100342c807208000e9019b00807804ce3000a201c65c003835690c0190080043f004c2c805408009050039cc8086181e5800224e6954018c60d76404e6afb4e0001e08016970f366c806008000ad1c83b48050,
  0x8009c728ccb080020a04b4006a08002e30849a880920801af30040b4800408008ad063dec80207b8c84001e0801ab1017cf0800cc2b1f800420e2a8400ac05f424002c080307101334c80b2080e80f000180805a08024410037ec80d208012b908adc88272a16d7c03a608001b71c01e88012080004fac66748012b73ff0004857f4e000200801543022ca0803c06720800060800e570edbe48006080011b00ddf08010080007108001390296d100c222316c007208033c10006c8828e06a94c00160800be9101b808036084851d00015c80240800089080042509ae9d001208008db1e8c8880440802bf300352080643ac48800800800cb5004288802808000f101d68880ce0802c3500058480880801ca5001a0485c60801ac9076a50800a1bed6c0018af941c00442da03c001608344c3000048806e0802e57002be480960385d0000c299df801a2080021dd2f9848060080560b00a70480422487300068,
  0x8020270298a48032260a38002a080b28b00049c800c1a8acc004804276400060800071164ef080962be9040168080fe9f0036748022080003537323080440acb08004603fa2c003e08000e50b200080584e39300084c70ed800960805db9002c6480540871bfd0000248048080015b01e744800e0803fdd000ab8800a2bcaf4001e0495a800ba080013708c49c802c122a0400fa1a7eb80266097d08500001c800608b2b35000020806a19035c00445986cc00364e4a78004e06d4fc0016081f86700081080081034c000dc08001e76d4c28800c1d5f50016897fb60019808002a1b24df0800c42280800020b64d4004c16e234001e08000df0e538085ca080617901f29c8080c088fc000c0a739c000c0297c400124cac08000c0800cf100ba80804e09ab9400ca5db4f000ea1ce78c0066,
  0x57fd3c002808282d9000474805c025c3c0006080980b00a4308084082d4bb0000c8800a459e1c006e0813381000c58801c06db60001a03c9ac00b208003f50f3a68801a0f6d54005e080359b00c04881983c34f8043a3b9bcc011e08080e1004ab8805a8804340014081b27d0002b480340802ab90155f48008044e64002a08004c700929080fa080002f08000350d2ce5008020b144000408000e90800101011c05001e02cc58007a01a38c00129abb80002408148d50002d88064085b33f0002108054061e48006c080145900e970806e080038f004a9c803a080924100f2a080ec08010c9002d88800691576c004008020ab0e811c806804696400240800851001cf4800410367400140857efb0000ac800c0803bb9001c0c80720800b1100f7488082080c3bf0001bc805008003cb93fe3c803c080036d1007bc80580862b4300005482c6080092f014060803c180000d72c728803a08005e7002634833c,
  0x967dc002821df5c007203bc70004a080038b11fb0480d20801f9d004228813804086800100806d0f004998803c080399b009e708080c2d230050e0eaf6c00140802f290012dc80103aa3ac0018080202d03f2f480560801f99001390803c08016f9000a5880ea08021b50cdb94801c08028df02853c80442a9974002aa01b3000721f78c40028080004313e57c801e088320001204ac4c008a06bc8800360838dd70000cc80320801b7f06c7e8807e08002e3065cfc80664d0770012a080341b0726b480180437dc004208000df016b488026080f1b70002cc8006080062b022a908022080337f000dec8060080588d00368480c8080139117ec94858008032ed0005948096573510003e0bca7c004009876c0122028450004608017630eb224809202ec000010080042d22ea20805a028bcc000c0800935446e8c80aad99340003c06ae080012,
  0x803367005c7c80c0080011b08001a502484d002c03592c000408010b106d794807e03a620001404545800641d6f70000e228d6c003608003e5021238805808015670430f8800c025b60001a0813e310003f48006582220007e478bdc007012011400a80801e2b019cbc80ea0304e000ae01b7a404280c72d6f000004800a0229e000140800409005858807653e92c003c069bf40032080015b080040703dbd10064080363b0007f8804408003c7018d60804c05c658001a0800059163064803c0a89440036021410027a080022d00a82480cc08095e30010bc80600800d03003fcc80144e9e8400060c83f00004081b9c50001f880b6856b14002808008290039e4803c080028d292aac8008080611300d4ec81ea0806ef3001bf080f6c616ec001455f45c002e080673f000d2080143ed898001c05d000008c02f8d800361fecec000c,
  0x801813043838802208000f10739d480360800977005cb8803c0800013685410803e55c8ac000408002ef053bd48002411bf80004080014b011700804a0828c610001648004218304003e0803d3300060880720b89c4004c0819fd5000dbc802623132000c4cbbf98006608002ab019014808008064db00232482ca080076d5024f88532c0ac8c004408021b3008674801c1f6ac4001407486c0004080a3a90011f48110abdab4003a0849a170001508006080028700705c801408018770010ac80520800f070027d8801e02826c0014080032b121c5480720807d8f00de70805a01fc54000404386c000c080083f00c684800e4c56400022080401b00cad480b608004cf009790803c0800191034828802a08012df0011a482c208001850f8f4080c231190c0028080b3270003b4804408092c500481c803408007556cae3c809207a2480516080139f003f348022645048001e080403f00330c8018,
  0x227eec00d8080060700ca8c808c69208c003c1fe6ec00900824ac900010c800a08004270c4c08800c0800dc905a1e0804a080112d10a1c48024080027719eac4804804385c0010080bfcf0014048090080bb2d001d04800c080166f01928483140b7e24011e0801499322128809c08004450231c080c60ef72402a8083aadb00007c80ac080027701770c8012080103909c9a880080800aa903d798801e384f14005402e8f40022081b1f3000210812e662a4c005808013910016d480240beee4000807ff7c00340b06f4004e0800f0d046788803808008a5040a688022080011b01113c8026107c780004080f2b1003e40809c0805e8b003f4880260430dc017e0810dd10003c0800ec98ef40216080102b100208839ad2fec4001812ff24004208038d700de30804a81044c00121d31580028019998017a0800dd30db90c81bc080058f005dcc80300804223022c448002,
  0xfecd8003a0804adb000ce4801208023c902e23082c604886c005204d1c0006e0a13583000014804608019311312f8801e1f99ec000202f4c8001c08001b70286e08072a3ad84048c08ccac01aa080402b001fb080120865ee7000084801a1502680036080047f0095a48012285208001256cdbc000c080035502867c807c838d34000e2867080018957cf800f602ae4400820802063026088802c080020b02bc608058080a29100a5f0833c08003c74c1dd880020a7d8c0016046d580080081ade30000c880660805cf90010dc802a06c8d800420455ec0016089a4800262c3c7400900800dcd0190c4805a080394d0009e8804221299c01c20807361002990831e080007f08000e90489ad002208001750dc8f08012551c34004a037c4800220260dc001a5eb520002211793c002a425ce8004a0800f25004c3c8004,
  0x188cf4002a39dda000e608866ed00004480eac73f00027c6a6a48001c080102b317d30801208003e505d4bc80b403a23c003004260c000601d0e8002c080064900ab808070080f70f000d208180080cd09000360801a0804aed0064dc822e08036050022d0803404300800a808007c302b2488066080025702d83480660aecc0001a0805b6700d274804047e0a4000246c9e800220800989110dfc802a01d3d00020080135700487080340822bef0008b88030d3cf38003c0800df30093f0801e08064c900348c8008080bd0d000bcc801e08015490014c880820804451050d0c80da099ca6b000010822826a020025808030d7004e7080521d475c000c03b7b40006080e4f50007f880180c5bc8000edaab8c007034a90400360293d0000e0804e9b00061480820803c010006308024082a2c5000c188096080346900081c806e0800935423d6080460815a570000cc8026,
  0x8000e50683048008080151f00fb8c80060802abb0030a08064080098f0a60f88090031de8000208061390016ac802409b256d00001480120802aeb0006e8802a08061930009ec802a14e960016e080f8d100011c814a16aa10025e01ab240024b0b3b40096aeb140030608002230729148046089a6a300001880420c17dc003e08089390111c8804c5720700006080931f0001d48072080094d0074a0801476bd28002a0800bfb00b11c80280d776c001208002bd156510802a05b914000c080052f0030cc807806a62c0078058fbc001232154001ac855c68006408006239a1b2080660199740122060a9001ce08001f7031d3c81c2080103d007db080101658100056080222b063104801c903ccc003c1b642c000209e7a81000010800408028bb000af880600800d81008928801208013f3027564803e080007f08003730ef639016834a408018086afb80022,
  0x80a6f10007b4802413bf2c0024080051b00568481480806d390006b482f408020ff03b1e482281eb61c000880a7cc00060800cb9005a40802408007bb0ce338804e0800355d76b34802a05e678003c0800175011990801810e1a00018048430002e15cb1c03da0805c4b0006e080180427d00012084f271000044801c08000b5013a4c8020080006102971c8046080e1770002b8801208000c1431124808c080413b00422c807c08334f90002dc803608047050092e8805a08007c90209ac802c0800a57001dfc809418000059ee47c8062081e15d000d30802a04d29c02440800653004b3c82e808003350201548008049d240042322d90004808005d109be60801204cc1c00725e728802927661dc00ea04cf2000d808004fd006bd080081c7b60000a04673400148fc614004004cc140042cfdf2000680802a1d02c050803080a6b00040ce78d0005a,
  0x3a57d4005a01bb58007a08053ef00049c817a2232a0006008001a502e960804c02c8f8001408135c5000aa080700815d9d0003008048080d55f0009f0801e080232f0bfd6c8006080040f006888800e088da5b00007c803c712aa400040800b8d007ca4805484309c006e08006a1018508806c08001eb15e69080dc08024bb01114880d4080cf3b0003508442080011900f48c80d8103c740002d3cd1800a20801525001e44802a0802b8d008000804008004c106348080dedbf7a400c012d86c000208000d3026440809a030a2c0072088cadf000048802a080bdcd0012e48030080239503270c8038080059f8e586c8024081f3810012a4803a0808e25000468800887d7c8001802130800060803c71000e9c803a133068002c161150004e3eaddc003688f138004c080316d04e750807a02260c0028209a0c002008274490004cc804208001a308001b1013ad90022d797840008,
  0x490a006540800377121cd8813e0803c0d00c134800408005cf116a3c80420379b00008082fe4b00016080840800313019e38800a16103400e608027190c762880160801b3b045f8480062bde800072080009d080013d20058d002003976c00220817983000228801e081f039000264807406effc00b226931000480801181001500804a0801e25000eb480220824643000138802008001cf1e04e8804c2a3c30005408004c7043188802408007c900c4e0808c08000ad7ef06880b83b569801f44ac0f0002201e0e40002080014b30d5b880528944d4002a081f51f0005d0800e0800d8d4e26148016080122b04f998804a080025f93a5ac86720801b6b006dd0805e080af2b0015e480200a67d40022064590003c2c95c800268041c4002a080275f01a0f880040800c414a9010803c08014e300964880480800107027ee880320204f400462992f800122ae9f4002003389c001c,
  0x80004f0e7934807c0800445008d6c81a6080a0fd0026988004080112d00615080600800083028d708110080cf79000110804c079fc800380806bff006e988028100001f3232088006080358d001a7c8014080121f068bdc800c0804807002a148006597b00010e307f34002e0800af303277880304ada98006e9606ec01b02d22f401b6085effd000080802402a568002ec41d6c003c12a974006c0c765c01e2b95b9801e41bf900003c080149f012708827c0801a2100db90805402ac4800660ae9fc0002021718002a0f461c003c02e3fc00060800581150a40801c0974fd9000018800c08000a7038c70801e0800d3d0021fc80083e70a400cc0802665002cbc808a02253800be08001af012a5c806266467800040201f0001e1a3ea400a804df9400bc080144d002e3c800608003970102e0803c08009fd01581880362363bc00ae,
  0x625b0005091ae3000780823ab300092080240446a8001008000a7080010103c7f9004a0805f3300285480280805c09005184802c01e6c400600811cff0023ec807c41412c001e080909b00dba88020080201d024ce8809a03f75c004e03c01800ce083ca570003ec80cc080076d0055848118080041b025df48044080227500968c800a08c7d150000788054080006126eef0802c022778021609291ff00002c83b408065c50006a480480802e0100fbe4800a0801c270186c080200800f4701df8080102954a000b4081328f0009d8804808c487d0000488012081d8bd000a8c8014021c14007008008216a3cd4816e0470a001929a26e4003c08000b5080017f016a950036080689f0003d8801208008a554339c80020e88b0007e0818ba1000974800a08019150b3a608068080c8290031d080280800b2300c600802c08000df14c998802e12c66c00f008000ef0192b4804a897058005208052db00189c80180631ec0014,
  0x13682801e4080023b2b2750806608000f103e3c4801e07879800120805c4d02390480020803cd1039be0804e040cac0046080413b00c88880260f5384001e080027703ef30802a3d971400300806d7b00878c80e809c774001a0b6170900000880b408009f51b6d7080d808003710305e080ae08084c02e62631a80032203c44001c0381b4004a02a368012008006f11dac688108080e639001ef881e408e2300068080092519ca60801608069e5005634809ead5a080154260010000c1b5c58009c17bb0000961c09bc00e6082c1170005c88058080011b011a188038080733d006b188024080023b080026504fba100360800c5b011f5c801e2fb4c800060800071649fc480f044078c00400ef09400542a348c00ec0800493013214805a081f5e9000e088022080332f000bdc802a0210c0008a01baa40180080259d00d1f4840479b8b4003a,
  0x8029ab050dd080061d06bc001e080094da087e880ea08005290f443c800602de0800a6080006d08000d3cd00a5006c08002e708241c8038081d4130000a48360bbe08c00d00800a6300891c802608001c1009bf88010084c58500028880b072f308001608023c90049448048094af4001a25faa80070064278003e46529c003a07759800b693082c003a46ad7801220885019000044820a08015250011f08010080547100915080c6080a7150008f4803809ec9c00280800259be83b4800e0801c13008528802a61aabc001c08355e700009c80b43c46bc000c080dcbd000c6c819a05c968029e5523b401da08cb98d000018803089b6c80008080169f1565a8802a2fee440052019ef00008084ab0d0001608006a1c114001ea7ff1800062e5034006408001cf230c0480c2023cc0015a0800233026934803c088223d00015c80d2080002905e9b0802c,
  0x2030c005a1b7c7801c008633970000788026080096b0021c4802808007c303f4ec805a080786d0088f88018020bc8016e08003590072fc803602e3e000087933d000189e40a000360b5ab4000a08167f90007e08092088b1fb00010c80783dc6340022080085f008178801a080026b050f9c801c04a67c013e08001a308005ab01482100180802fd10490b080aa02e984004e080044508005950034c10210682360029e08000670a3f5c81620804f07015c6080aa0804dd70268dc81960800ed5009f608020064a600048080327b002230804c077808008608027c5008e04800407db8c000c15b4cc0098080077904228c80160802b5503fb708032080983b0009bc800408034d300bf9480020800fa10035c080580802b3300e7f0801e3ca22400020800049a85c50801e0845c1900033480fc0802c23004db48046080881f004d1080260803b2d000dfc80760492a8014a08000ef59688c820a044bb00020,
  0x800047305d30808408013af044c588024525120003002be00002c0b6518000a08b23c00c008009ad00b60481041be4a402380803173009d2c8012080018d0098588054084251700057080b0080a699000410801217f36c0010284514001e084e91d00003080ae7001c4000e0824c1f000ae8802e44a204009c74ccc403b608704a1000068802e080060700a014817402933400c09a6e0c000810d8cc000c4df1ec001e0802f45000f10800605f08c00ea080058100289080240546c8001c081c5dd000150800608074e10012248074030f34034022b2f400420800d870436c880140802849002bd08016081314d0014dc800e080ae71003dd881360800ce3003f54801416a9440004080103903765c803208001cd00fab8800c0311f0002a1035f40136080836500213080bc080136700a43880647f84b00084046f98027e0802db502b28c8048,
  0x7edf20003c0bef68002c08168d1000ad08066080b45b00a264802e08441230003488054080001f08000bf087d81005a080139300450c8030080266f002e5c803c080e045007494805c080189d00563c80100800de701a52c803e04b4a0002a080db250003a4804234ea18001c0e98b000d80b2ce00012080031d016824804802bcbc006808056150050ec802208ff10300001880020528a400640a506c004408001b108005930183ed029214b0e0000c080591700076880300800101016f08800e080017f08001e701693d0004080125301f7dc800608038e300c2b880569ece24007608007bb0035a0807e080044f03129c800808020fb11be0486f00c44a4005a04a5c0000c08a7a4f0000c8801608011c30522848020a98af4002e0800029318c608072080128f2b4dcc803c01dc640026080146b0ddf98807622a22c00320d086800580801c451471c880380a1e58005a0809b4006429befc004e,
  0x80051b0065b480720803a1500062080de080134f001bf4802e0561a800360805c2f000a2c8014060244000a5b0f2000540807721010f98803c75d80000240816f2d0001f880184f129800423bc5d400320213200028439a70008c08013d9033cb8802e0809a57000564805c0335e4001c08002770a1acc852a026b1800163117540032085f197000158802808005d179ccf8825408090e90048d0817a570e6c005e0800ce50ad0a080060801b73002574802c080d19500223c80886d08fc001402e9c4002803ba8400483c4d9400180805ad3002fac801208004bd46a61080427936d4001a080038f14af5880100269580014080024b24bcb08046080136d3be944802a08032cf0007b0801e2e932c005c08012b90164e48072080078b002518800c08289990008c080c0080040f0473c0806416f488006e080078d10c33c815a080ebdf003c1882a802fba802bc,
  0x80d11700035480266ea380001607932c00fe216ff8016e0f3454000a047cb8004208005c900549c80aea30ed8001a08049b50028dc8004082e77100039c80146e426c00280803e1100069c800608025f9011b988008bcc96800400862ffb0001c880247482f0000c46381800c60800443042e94801a8ac81801bc08000250834e084b6081c463000254800a0805cc300432080380a3750003a229e5400180806f8f001a34801e080a5c10005108078152be0003c08000e5011b38802a080be0900291c80d208266170001b08042080179b000c6c80860806d0f014ba08054080009508002e7031e390018080743f002548801c44241000080800a852089c080be0802af10014c4800e038b4800160a26240090071a54004204801800ba0851c8f00003c822408001c90800251013425004c3d6d4c000628ea3800fe080090701c49c8024080394d0006f48174081df750001348204,
  0x800c9d0034908070630e7004c21bb5a400320802c87000fe880180819283001ac880160a058400060aa280003c081239d0027d8800e02f5540024c14684001208000c7025b808070080007f080023316062100440198b8002e08006c500f93c80121feb580032374e64002808005f3004ddc81a408018eb1b8b5c809e1c8fe002c808dc30005008001c1047d50806c080819b000208803c080607901b9e0808a1a1464008e2d591001160800fb55f9be48072b290a0008207424402a608016bd132810800e080122900ed3480424b36b0001c080002f131568804240221c0008080361100471480105247b40020080486b004dbc801e08009710098f88078080008b01a1f8800402811000240800a99009df8800208016d900815c803a831f300110083532d0003d08328973ce001680800bb70d1b5082a20853640072217b38002a08028f700134c8004,
  0x2fb380006039a140042093ce6b00001880740800c5b016d008016027c3c007a08013f9001760802408029030138f88034080020907f3b0804873ea2000080804855013cd0801e39094c0012058ed0001c0b34d8005c080087113934081f8080130d11b4908012019cac00c40ecb8c00981adefc064e5ec2f80010080003b05b9c8803008001b70800511015949003e0f7454005e06d7a000240801bbf0023288012158b2c001e04a928009208029650042c480066e5168001c0801639003270803808003b91112e0801034e1800072080047f084174809208045e3003b38800a10000a3044d548090085b8cb00027c81040377240042096515500002880ac080006d098be0800608007b50c7884801a080048b0e7760801c0800a7b47ee78808008015c5000a288036082deef00073c811206865801dcd82e6000ee0805b6700149480483e62d4001a0800d2b06f40080a8,
  0x2983800e0080a98700488880cc043900051a080009d021b1c801208006411f0848800617a7bc002a0805a95012c788080112c2800fc080010d024310801c0801d710e1558802c08685750001c080dc664998005008136db0011d8813c0864dd700015081dc0800cb502a038800480ea10004208002a115468c800e060010001808cdae9000020803490dba8001a0332d4001e08077b900ee4880540956935000020807e0817239000104801c082ee250004d4800608011ef034e60808c110b7801f00800d550b47088206083442f00007c804c080007f02a8c48006080201b0495488078080078d008598806c0800059b2aa90814008000c102e7b084120800aab164acc802608198af00044080180803551003d308016080137b00a47c802401d40c00022b1798006614ef6c001e0f82300004080013708003df03481900a219fc44000e0803275000568802e05fdfc001e08038470095108002080a597000544800a,
  0x80047f9d9180805e08000ad06aefc802c08043ed0010c48036080f827001300803417f6b80024080009d01b7b08020080046305a490802a5899b40022cee188003e0829d350001f480343a90d400ec080095f015cf4811e03dc80004408001330e28e882861cbc24019e05e3b00002054bfc0012036a18023220e71c01aa13f470006625905c006609b4747000018802c0885097000020800c03edc80030263df800182e48a800120800a57005f14800a08001510b8b00803e080013d10870c808208001c108004a3008b810002089477500002c804208000c1175b88801e0982d6b000014801e0269800016083145f0004bc809805cb4c00180bf888b00000480160800d01715818801408032c90948e0800408497450002e880540f5430008cd1c4f8006608008f93b37ec8244cbf6c4000e081219300017880125d2f2c002a08006d3573590803c08510790000388010,
  0x49d9e800180801613024408802635681c008a0800dd300554880340801e6d07c47080120e378400021fdb28004e083b5400e20808b93007ae8810a08095b900076c80ee0804c01004b18807e08047fb00053480323458980030065708014a0800c6100386c80fc08077c500839c8064080d9b5000d2c801e6d810801280c3c58000408001754ddb7080b00800ae71a30b080360bd71eb0000048036951098006a08251ff0006b4801821471c0018d3fa34005c04d8cc019e019fd0008e1c3464000e01df48000a080008b0588fc8072080445900792080380808a85000710804c080011902d9d8802a7c782c039e04c4f800d64bfa74009c4b0024000e08186250014a880c635686c001c080094903ad6480380801aab0e7dac805e0407e8011008017cb00edf8803a036c24009208000fbc34d2080a80254300136081669f0009fc8152,
  0x80112700d92c80487f3ee4005a080071f00c0d8803c080065b08007270023710072903564002a05d7c8000216ac4401ec0803307001754844a0802ba3005e1882500800bfb00673880181a761800060a4284b00000c803006fdd4004e080013d080033b037f5100146f68c8001806561800cc843880002a0803b450055dc800a945318004a080020b01627c801208100970001608016100025701a22c805608003550142a880641be7c000900a01a000300858e470000c080ba8f67b40048080085101e1a4807a0808405002e2880d205f92c001c080c3b50004ec802606106000180806e9f00059080522095bc01a0080078d0306ec80460800007080077931d5810068080682d0002b080580805123000300839e082989d0001c481325ab32001c808000e31402d0800a785fdc0072080083fb266f8802c080135700e1808040189000001a03706c002e04cdd0000e07d98c0046,
  0x8009c700bb20803008389a10000c0800c08026830025688006080232903ab24805c69cca4001208007ed04de40841808bdccb0000308018080013d080017b1a4ae100080800f47130970803012ddf000ac0801d230c6138800c0800557012600801413817800280800fb300307880620d1164008e057a98008a0803aa5000c6c800c147414003802c6e4002e299d3000c8080033b0acae0801008005c90a8c0080a8080023ba2f2d08086090214014801cb2400e00800bb71bf1f48006080115f112fd8807c080004f080019909f2d1001ac983440046080d0ab003b10802c18c7b801140e5970014201eb9402001a641c012608044650371c0803c08346870000f88046080067f081e7c805c08009eb03d1bc801808002338cf66c8010080020b19b5f480c608527cb000318800e0c2ab8b00000481ba08008e13312a880300803e87002718807a0b4b8c003a080052f00add0808c0801093054938800a0807a27001fbc803c,
  0x125bb800280ead980060161b38004ed2ef94003c080beb100414c800c08b1d3d0000b4804a0808b2100adc88004bdc8a0006650d5ac002a0801d99046a4080ba0802dc500b4cc8020080f8590014b4801c080047f051b64805a16032000ce042eec00761f2ac8008008078dd00f3e883cc08001bb024c808280080c9050001808044080046902b688801c0d59c0001ea900bc001a03bdb00006049b74001208002c500a760805e0806b270002dc800c080ffc7000174800608018e5166d4080780801b6b0fef1082ba0800bcf00833c809008002b301943c804208005b336e1f8805202952c004a08000bf08000c1dacc0100248de1680004085567b000030804e086776f000024803c0800c5f02d2dc80120801e25032d48803201b4540040080279506954c8038080d54900710c8004080135d345dec807208000df08000e908ddc90072080062f04ad54801a08002f90b936080a601f9bc0410080e4cd003f1c800a,
  0x80020b15e62080880800cc70152d0802604a85400a07e873c00300891d0f00003c81e80e413c038a08097f70004c0817a0807ded008a4c8010304c1400480233ac001e08115010014a0805a25416c004e028350000e080387d001e5c806aa7e7a000020800b8909c3c48082080d96d000258801e080015d02e20c800801fb2c002a0801051006158807c08000a3086280805a20b10400540800f6b23aa74800e1152e80150080015d02e118801006a0c800060c4f2c000205bf88003a087e4c00f80810bd7001c3c80640800bb70994148048c32454027e409a80034c3a7b0800060a50b4900000c80a40a6dfc00a8083914007c080a2830002f48074098fe400d004d04c0038080022308006ad006c450058092f5f3000024800c03d8e40038081799b000104803a080cc61005da88014080201d109480800c0807bd30020088012080018503eaa48006,
  0xec68c001e472d08024a0800a7501d5a4809608019310156d881142842e003724292dc00028a398800105f728800203276280048081bd790004a8809c08062d702599080122678a40018080a18d0006748046080963b000bd08218080031301cf408040080045d04ecc0802003a40000361c3a1400460800665015c78807e0a16040012080242904eb2880143ca840007e10333400c008015250bfa04826234b480003e9d52840012080022d00faa08046156e7c003c02432400500801183001964850e080560f000ae080322f0b24000a08d11d10000488060080006d196338803608005db0a761c801e080005303c5408026033d6400ba0817d19000e80805e0801fa500a50c80960800a57003e288002103ef4003c453c04013630a71000300800e95012330801e08571810001448038025c3400fc09b88d50000148064080009d718e3c8062,
  0xc5558c014408198190001dc808e08004692ebc6080f20806b05018a34811e4edec000f212163c008a025b8800488e9e28007c08016331d8d40806ca87308006208eabc00b20820fbd000e40838a11a1ec002408029d70c123c805a08012531ae7d0802c0806a91007cb880780ec5a800781184f800240d223000121e1ce4001808b3e6300001c800ad81e48003e080031d12ea4c808a751478001c080002f0f2d0080500807dad0051e08046036eac00120860e4700015080ba0460a4004e08000a702d660800c0800fef0212b882ea0571fc005e1057c8002c08009efa9ece0805208038050037148078020ae400440801639000df4807e08001391d0ba8819609101400624d8328000a0800c07011784802c08236f3000214800c0801b2508f56c801c08007734e9894801a080e00300701880423ad4ec00180a2994004226bc300036,
  0x74a51c00a408142630011ec808808f8d4008c08011fb3ae55c81904ddb34024c080078b02be9c80a8080122b03375c8008084396f000284807e08002bd008ab0800602218c0052080316700b9408080080014b00adc081080cd7f0016e0800977054c7c8052080015b102b70808a0800883011094814401a85c0006d2ff7800300c1fc80032080281f00bee4801808004cd7d81b4800c04f88c00760830acd0007508014080d84d007528809c0222b000164b8cdc006208023e30084408072080089f0a7bf4829408000f136a0b4806c08008ef031c7c819c0c1644002630d0180070581aa8012c081b97f000de080240d06680014080206300b4d080240b51c8006407b42000180a365001fa08003a10244e48184080770500053480a2080029500615080601221900032cf5fbc001808016d900a52c8042ba65a8003a0800ddb38706c808c18a9240024,
  0x8373870000c0800819ea10048c01eda800be0da34c001a08001df080023300be79000a08085b70004ec800c1f8d2c00d20813aad00013880320802e7907c88c804c082ef3f000aa480e60800a7b5ad0f0800a23c25c007e04f1400042080556300765c800e4f05a0023a0816a1b0006dc8102060cc800160a575c002602b79000b4c3bb880010083d1390001088060a0c608013e0e13540336088b000018084145900039080aa0e4694005e5cf64000140376a8002407b3d0002e08190f3001e2480140806295000374801c031e3c001208026cb038310802a0800151080023b0495b5006e1bcdc0001c08021f10d6d5881e0080247f0174a8806e0800acf017d2c808a0800425004688802a0803b53007b5c812a080ab0100a530801e08000ad08008bf016a7d00ec080043f00d16c801e082b98b0002608042080010f080018d01de85001808041f90003ec80424cd5d8007808008210075088022,
  0x802c0903123c8020080337f0134fc801e02d7d000520802a65005b8c8258078954017c6c0d0c003c0e746c00160816f69000120807208000bf0800425034a4d001e080067f1d2500800e5ae89c0048024dcc004e0805a5b003e4880100a24c8002c0c5540003aa55244002c0853c2f00029c80940800a49199c44800c08020c3002934805a080013d3d1e8080360800dcd72770480b0081453900176c80f0080813b00a6c48120080ba290093d4807808002b338cb54809c04a6a4055c1a18dc00180881a4900006c80300dd49c006e0800dc9004918802e08027350009548024080153700e7fc8060479a3c002a08158c5002d908008678680005808026590029d08006227a24004408006a10c6b6c80340805f99005b1480263126980006080383304bd948010080061f0036cc800601db5000780800277012de0826008180170001a080a208012310858a4801c0802a4f01341c802a08004455df3908048,
  0x134e8c008a08029bf015630800206b69c000608bea9900008080ba08004190144048006421d0000040805bf100e6e8809608323c300009c801a0800101080021d0363590046080015d05391c8002080253d004f7880a6081352f00303c80480800a7500dc14802c080085f5090a480400803b45000e7c81281efb8c002e08002e70082c88036084f80b000144803c08003fd1654148014080b04b000964831208013190700a88462080183500275c806026b8c400a008362b100051c802011ee8c001e08005651b18b880480e2fe8001008012b900b17880aa0bc6e0900000480227ad75000241b6af80036082156f000684804202fef800361996740012537ac8001270431c00180365dc0030080025751668480200801c13023d7c80240801d710ad12c8052080058f15c5e880780800107147378805408691000d80802bcd001e0081ca0800a8b0edbec804603972000c2080035500f0ac81fc192abc006c,
  0x3c94400181036c40034080207d000e94801a080001da6fb0880ee0804ded0010bc802a080023b00d54880146bdb9000ac08002f90c7a2880560801bd90a9564804c04884c00e60801867072ce881b409c180001e154f140084030dbc014a080118d0055f880f05f9568002001c8e8002455c1c0008e080084144add4804ed48fc8002a02d8dc01e217add000a80e2a60001608000e50190bc801e080062b0196f8803c0801e4d00084080b0078be000a20839edd0006bc8006080d4b100385080cc19bd1801f6a5246c0024062994000212e9c0001228c454003cd1e62404302d73a4001aa58210001e6c529c000a0801af302c7c08068081bf3d0000d080640800287769908805a0bae7c005a01c74000380ba730008e12c6cc0116082998f0000b880e8080017f05ed5880c62f340c0144,
  0x825e410001dc8082029fe800da1a99fc03fc30f26c01141e78c4003c02d394001001f77c0012080332b0139c880d212462c001e302e9800068d522c00661581f000500802a6d005ff0803a0802d1d0015248084baf6e4001e103c68004e0806cf500024c8018289fa400080801aab01a84c803a069a380024025920001eccddc4001ed99e48001e0807cd500f39c81027c8b58001208014b134e9b480125053e0006e0b9f707000004800c0652ac001e532190004603d824010205d36000740d59880010080015d0236b880fe0237dc02380803a8705ebe4815e080708701ea1082da817b84017c080c707000124802401f68400180371fc0016067320003608005c92121e480140889555000094803608000b31ec5208042080020b00b63c802e0800a7b7f54808036020d540050,
  0x800af105d90080320dd5fc00640800fd1001b24805c08366f7000794809406d5e4007208175d50007b08002338d2c004c9ec2bc002c08045e300064c80220808fab0008588078080f17b0030188020080015baeec7881a205bdac0020080160f001c848192081643f000e00800c08221110002188010080026548d0c880fc08006d90057f080b46b5bd8032608001c103a7a481ae083727f0000c0807851d2f0002008000b507387080480897e31000100808a08021970210d4800a0d3e78004a080030503553c80721296a000520800dff058e6c80c27e2ab80010080008b01dbc88036105624006e084005d000110805a03f1ac00787e793c00ae0889fff0000d08016080669b002d3c80780520bc000e080d06f0088e88010080253106ae78803e08032990115ac80ca076968001aadc4ec01240801c45000ccc803c9c12fc0044080010f080017b037f6500c00802a89017954803c08bfcc000c,
  0x304c4c001c01f70400201520d4001808000b3013fb4803a1edf50002a08019b100147c8072080121f02869880680be318003c0537b000fa06f594017a080fa9d002e6881860809e95004a4c82880509dc0006ca38000150080cf9d000960804a076b8c001e0607d0003a080011b2f3c64801e0899355000060804ebeb5f400868a5828001e082eec10005ec80062886b0003c54cc980004092c2b10000308008080023b08002a100a3a1003c08284db000158812c044f5000a0080dc99001dd0804e02180400620f4f3000660290cc003c4973fc002aadb2380502080b9b7006e4c820c08dde3d00002c80160805c75008610801e080242910593c806c081be7b00093c802cb396b4003a08006b9148890804847ece0000c0803103006708801e092da0300000c800e100015d05977080640800be9028248806e069fbc00340812b570004748012,
  0x2b3fc80062b1ff9400be0800a3d1ea0c882280800241080045d01ebe903f215703c017808000fb15afbc80561fe5d8000408059f30025b080020e1e9c0036c7eb20001e01b61c00728a70c000280828bcd0002108032080c289000734802208250f70008b8801a2b24dc00420800287005a10802412a8b8000a093ef4009e8330c8001808014d50273b8806a08511c000e08074e7005af8801208001df28af3c800a085f20005c01da2800460800c832d2034804e0802e2500ce40802a058f2c001e08003c702e2f081160881b57000064800410000a7d23b04806e08636130000e080040814cff000df881941d7dd003546a7a3802940800a850044e0833a32204400120800c410022f8805c0800a7561d4b0801e6f19cc000a3ab600000c086a0bb0001c880020227ec000602d6b8004607bb4c000208083d70035a8801c13c5900032,
  0x175fa003c60804d330035d480d6080390103ae4880380d892800481ef928002a8e549c0004080365901ec0c80a216519800540334e000180ae450026608000bf12d2dc80dc08001cd0173c4802601aae0000408001f30190f880122e89b4007ad12fc0002e08002c501809c80180801e3d0015fc80420964b0000e080085d001ffc803024bce400120801b7f014230805a08016390011bc80e8d24aac033e081bd1b0000d0808809af8000ce0fd6b4014e080320900199880560c4b4c00b4082795f0001dc81b6081028f004b988088091a5800c8081c2770005488034ce9dc0000c126ca800a808002b3039af8801408018350039d0800a08302890001a48090022dac002c15a28c00ca08001e736a830804a4f9dbc00907c44dc004c08015c5000a7480781cccd4003218de100058080007108003d1052ec10062092c0c00ca,
  0xb34a40030039a0c001c080321d058ee480263adf3000040812d55001a5880b60849d5d0000748114080183b00fc4481900804c7902621480c80eba8c00ca0507f0003c0881b93000048801208003359f31d48008080058f00c78480c406ad1c00ae01f260002c6b7668001c08000c1080010f0df11100146d4098002a08018ad001a0c800c01c6540054080568902c494801e0a0bc801c6aed8fc014c0c24f4014e0805d17004db8840806f5b8000201d6d400168b6f38001e66a59c007208053f5002fe8801a155f14001e02858800227cd0c400500b0f2400425282e000280800283024b10800e09e4c4002ad534a000160231840026a224e8000c0803623011c50806a212094006e0800bcf0032208072c6bb940058080152b00119480d484f854001601f2a800540801525008df08038,
  0x49f29400580800f6b0049d4803c08001af3c13ec800202a2f8004c093ae00024c51468004a7e7abc001034f944003c08005fb1dee848024087d2970000b480660800e2f045708800c0801ec7030780803244eb94000408022090024e4804204ec90006c5caf1800240cbcd0005a0424bc00cc412f1401a00800fb30ed074845a08000e502ddb0801459b4c8000608003d708007db004c95001602a5d0005a0800293009e34800c06047400300801aad0014dc806e1076380108080142f0823a8806a03f264002a334e90016a54eac4007e0806593017fc0804604e78c00265a7dd800520331bc003e09bd60300000880be01c4ac003c03a37400a203e01000d8038d6000b606982400428d2450006aa3473c0054080e767002f4c804a08026350042a0838e03c0fc014a2ffcd0003e,
  0x83be480006080a2910001bc807a0800dbd097b0880480802077000e1880120801951002abc80d00808ca700072c800e0803a5b03f1288028080033508006bb0076f9005608000e3019cf4807016400400a4a9532c013e07160800dc0811abf0045c080120800eef001b6c803008044d70284ac850608064c700085080b80803bad002dc081d6a8818c001e0b3468001046be880042080296f01ebf4801e025698001403e3f0005408045f7000cb88072085d145000194800a080280707ef30800e08002394ff82c8034119214004e7db0b000320804ec10149fc80280801253002d248062081e22f0000c880d6080064700389481a00809829003d7c83ea8781f802e20fdb4c00c6080e3510020788052101274000c080021d08003a9021d15003c02fab4001e5ef098001208003df00d854800805de5c005207a940000c0800107066fd8803e2735b4009002e6b400420800ddb1859788012,
  0x809aff001914807ab549480010a64a48001804ef7800c6080037305c904800c080b70500077480120808621003b10803e080098f003ab4815a0803d37019da08432080015101d3f480080801d7b00b5f48076080008b2b8000802a080c7fd0047f4801e08011e717b6508096c951e400960804eb300070880080872563000038808208002810276e4800e080481d047648807808004c1026a28813c08008db15e5808228080392505e470802c088d1a5000038801008001eb016b488008085d38004253adfc001c034554005a0803cdd023d188012081ed0f00030c802c080276d01c0f480180800b6f03e0248022080087116990880740803f3d033ce080960e8c0c00400889a400021e1870003c08002c5005d08801c2b3200003e1cdd04009008003f500406481e004f2dc036a0806fa3001830802466430800240801a17000fc0808c0d93b8001c080049d005fd080140b6c44500000880240800277029c80807c,
  0x596fe4007205d7a8006a2c9814046e6b07a8026a081f759000b7c809e0809cbf00024880245ea950002e080068300542480029248f0001e1a688400ac53c37c00921f15a80036080045d17202480c4080138704bfb48096081c35b000e8880085aeab800480f2ff800160801e2b0cc51c800608000df0e490080b6045434000c08043930022b4800c0846967000164800497710c003204d578000408060bf00345080980800223080049d0068c1008260011400420800d81004998803c0c06c00332080064701ced48318173c0c0276080059f021d40804686525400c0025aac004408108f500143c802a080133700c748803008008530708c8802a08005d5202e2c803c0de68c000a170808000c08000e5016200802608070f90028248012c8eb50001602d78c002441cfac000e083e5b50001008016083f82900024c80440495a40058,
  0x2f8aac000c07eb94002c08016970139c480362893280018223358002e0364ec003c080052f806e74801e0804bbf001bd8800e235954003c0343ac004c0801b6b00ad7c800208001752aeab8803c0808b930069a0801e0800d4f051284801808008270b95248028080033704aff48026080322900ce78806a083111b000894801e190f38001a080a24d00055480cc080743f000ff480d2a81058006a0800ce3121cd481344b791c03ca081d8910008b882ae5a2c84007008173ff000ce4802602b000002295eadc0012108858000230b46400466acba800260830a910002bc806408004a30219e4801e536808005c0800b6553330080d00800d0f00a6e0801204a18400060800251028b3080300801127483db0806208adc89000064800c0800de700d0f4802e080d4330015a8800e08ab1090000c4800a6a468800380311a80100085667d0000a880ce6160840030,
  0x80ce47003f38819c08018770aafa0803e084a0d10000bc8012080003d080011b177641000abdc2ac000c09c26f500000c802a01b84000180801e3d0cfbd0805c081370b00011880a008006d30039a8809e34d054001008017f507f1c4800608005cf0b5950802a01b3e4009c08b8b7f000024815e0637280022247e840170055ce4012050480c02a0080094900ace480f40804879006c54808008821b70000bc8034081124f00039c80c802a1b400460802d1d00a45880aa0800053080033d05db4500300a0cdc001608001af1546f880120b4e340008136b0400280800e21015cfc8048418d94007a080029500b210803c140338004c0806a910005a0815e08046b10190b4801c05becc00320819cb5001e38800602d3440058080116906f2c4801e270b70009808000978de0608634279f7800781e76380014080158301966080300800b0333f6808016080c68500273c804474e6040094,
  0x8000b508000e90273e5002c080142105bab4802204bdf8003c08001cda1b7408086080742d0013dc800a08000f1049ce0801a0a555c000c0811b0d000424816c080008b08000a3453a8d0012097a58000c087da970000c0809608004b1048c84802608008273001a8803408000fb06f2a0804e04f974006c0800397008a0c80c0080e41700315c80b6082a7df00068083ee23bc5c01b00801ea102e6ec8038083356b0000bc804208329530000d080363cb6fc008208000b5080018d222d210002080191b007a44803c08071f50049fc804078e7b400060801a210076988008344918000c02215000220521c4000e21ec3000245934e80004080015b032400801a0429a40072094f2800540298c0004606aca4004407be6c0064081541f0003848140080019969ebb4807209e300001e69ac9c001c912d2c002608005092cbdc0805e22161c01a0070a44016214a0800234,
  0x1a6d0c007e08089fb00f6f080e0081afc50001f0804c1f3818016a09accc024408001a50608c48180082090300036c81da083dce1000138800622c254008cc73e94001e25e938002219acc4002404974c008c099ae4003602427800a608046df0158dc801812df8c00020803001038ba880280800773003f4880da7d58dc0006046f4800062fd17c000a08a903900007880440812e390004c0800408038d50026b8801408007ed015e9080601dfa7000643eec68001a04eeb402c20800b2d02f490805007dc3001d406a1680054147ce003900800cc7116240807603a0a400f608004070083e8803c080080501a5b0802a0800bcb02196c8072080139d002838805017f2d8000a028dc4004a080052f08e9f0802a080089b00292c801604c6b00002033e5c0004083484001e080142f002c58800e0807fc900181c801c,
  0x2b8d8008412f8d000b0028690005a08001150c45048102080014b1e52d880f001dcf80022032cac02120367d000d8089077b000040800408009ef00e2388024080aa59004590800c080042d0192a88014341e30003a080141b009714802a08002c5307a288068bdd5e800041598d0004206b43c001e0800259045cf08176080a4ef00029c80e2027120033206b68c0048080726701a96c802e0800a1f2ad2308014080102b00dc28805804c668001a065fb4048c6698bc006a080374f01144880900800185020e08802a080006b080009502f6ad00300801c2b0012548014080db11001ab4800a080d6a500013880928da18400280834f870000e48018080010d01542c803829be14004c080008308000a302097d400c08030b900261c8026080044500f7a8803608000c50a973c800633acc00040035dc00078249db0000e05080400be08000c5080073701d329002401c2900012,
  0x8003556db528806c08011d700c780800e0800eed0151dc800a080163302e29080500af9d00096080023b42abec80880803b3900d80c80b66131680036086d49500007c800408002f500e7fc802ad041c0003e01a03c00581d53bc005008d1fa7000014849c080293f0022ec8078702aec0032020d28002808000b5044fe88020025108000c087b83f00004080040800fb5003a08808c080cdf1000160802a2f047c00160b86e00042080402b008cf480680762ec00160819b9d00072081941692c801801b3d78012a792e9400301ea3740038080d6bd00099480040801cc901260c80182b15bc003208402e3000038804c07a2e0000c038b08001408052a50024e08040080009d083a60800608019b10195b480f05bda24006e080268102a1488034080038b00fe70804236a3d4003815b3740136080003509969080560810d9b0028b482ce0c31080018,
  0xd672800ae080fe6900011481a00802c4102bf94802e0c555001dc08028c1005ca8807c08039a103abc08036082956f00036c80203ce81c000a0800e351cdb8080322341640016080187f033990801408064f9000e18800a04ee3400563346d8000618b434002203ed48002c08007551f436080d208323f900041c800c866c9c002883781c005a0802f8100cd2080303af740003c08001c1012d08806608002bd0129b480da0d154800c0940858013608018371a55b4839232352803a64433f400060800d3d0851a0801e5623ec00060ee0f8000e080136d00598c80060801459000bf0801e0804a03005524804e08190c1000ab8801c08007ed0041a080a8080108709951080b408018f503ddb8803608d90ff00006c8002080159702ce5880040f9b1001046f14480022080cff700042c80240800167019e0c805c2f5fe4000a08004690568b080360815fd90010ec8006,
  0x8000252855e8802c08001151159f0803625cda4001e15b2b800468d98f4000208030a308b928805406e15000181b0c80004c61e618000e080bcff00a82c802408020890d1c3c80160806b0f0008e880bc02942000040807591000fa8806202542c0018080009702b4d4804c080138b011274802603b80000522b3644001e3eb3e0002c0800c770378388010080170f198f4881f4080020908003cb01784104c20800907001b04815606905000280774c0002aaeeba40002080b9cb00024880360890cc0108cb66d400f6087e9790000808018080041b01add0801608012c1001a94807e1a9208002a0801db3026004802a080014b08001c902e9810006080010d080010f024415008410f1f4001e0242d00006080943f002844805c4f3594009018d214000a0d5fa8000608000bf013c2c805008019cf012ebc81ce33e29001382867800030122920031c,
  0x807e6b0004d480240814bff0003fc80183d194c00065e58d0000e08245c5000d54802813ec6c0012080035f07ab80802608004cf113bcc801612e0e800d2cebeb40042080009508002cf05d06100f29429ec007648489001b20bcda7700000484fe0800599008e30800a0801bbf0051cc801807734c0030049ca400120284880008690d78001e08e91c00040802683066a5c8038bf8fcc0052080001d080010d0a0c8100840806845002298803014d9a800a8080036d010d2880540ac3e0004e04da6c000e08002cf080072700564900dc8f8b900018080080f013c80800297e014002213ed3800363745a4008424606c00200800fa75aad6c804242ca00002408008e10cd3b8801804ae18002825eb88006e09bfec00a00592440264080135703f5ac8246080327500ebf8818c01f89001fe054cfc00ba0801e6d003e40812c,
  0x5cfdc400241f36dc002a0808e1f0016a0801608aaa400ba4365c000a2b413bc000608003b9004950802a0801ff30c9aa4803208018d900be78803c100006110fcc0807293def4001e0fd0600042080a7b90002bc8012081df89000c98802207550400783288e4005008078d9007604804c080064700644480ba080412101486882a212d664018a08176710005408014080071f0afa68804c08002f5009900802008008830265c0801e077e0c000c2e77a40070081c93100009c804a0800265010c1880160fc24c001e2e2ed000542beee8006008083cb002418801208001370ca41c803838131c004e3b2988015c0800e3b00104084bc0802e03009ef880f608021e901b884806602963000a207663c00160810e1f002520803608013d91ff3bc800c0808f6500120c80020801a050027b880100801a87004ed8800c08002ef01446080360801a7b000d74801e0353e800d2,
  0x9099c002a0803e29021a2080480800f25005a3080b6249374004008069f700036c806608002d702f5f880180801c5500a78880420800599005ab4803c0800fd90024cc805408003050063b481440800829009144842e08031ed0011e0801033fd80003030bfa0001208011a70023dc803208032ad0012e8806c01bc400006087a94003c0801c4b1856e4804008000970267cc800e0802807000da0803c0800557006e08806408000fb06eca080080800abd003bb080ac080107b002028801e0312b400b408002e70796d48224080009519c68480360ebde000820603b400b008ca8d900006480520803ee70047e88020026fa8001008013eb0025f880181881a8004acc8a5c0016069528005c08795f10000d080c6047b1c01120801f850007e0803c08a1549000018801e08762ef000024805408000c101268483080812c710006448054811e6402a40800133080043f00c66d001a531970000408002bd05dfa880e6,
  0x2319b0004ebd5c74003c085f01d000134801e14c2a000a20f207400a0080f37700018c801e71b3e00050080364f00fa40800442a6c8000608216910000cc800e0814ad900049080069a72cc008ac62510002808040eb034b608030080049d18894081a601f40c00065634f800cc08071db000a30835a081183d0008d4805a080358f008548833c06f710000608003a101970c802e0801e710009d8800c081da070002108030022830002a0819dff000eac8098080071f00c5d4805808044ab00869480de3ff3600026558af4005a3c2de0000a095b44001e030f3000422e9a4c001e0847d530001b0801a0a167400100800a6f44f46c80805728240006080214f1464d0800408150910001f8802a0802359000b7c807214ed7000780803cc7006f00801406d748000402f730005c08003770214a881440a5c50010eae27ec0040,
  0x80986f00371480020800119254c0080d008349970005a080c608005d10308ac830203e270001e080ace1000d6c800a038880001e87714c00061ce138000808005170814b8802a080178d1cc7d48090080597501da6480ae080163d08ffd881200804255033c98803408003d1104490800606155400b60a73c801ea38087400a438e024006c08005e700a394802a0801981061310804008004c702a6f0801408001070b1398801608077b300029480cc080442900251480e6083a2790006e8804c01e1e0039008000f1c10500800608003d70280a48068072f1c001002876400d2c11760003c84f7c8000c0d8bd000e001ab900036798f7c002a037190001c0800059513d3880146cb57000060809b2f00b854804c0807ba900092480440802141002c6c804208001cf03ddc082620802acd0039fc82521c69c80020024bf8000a0800d2b003da4800820df4c0042,
  0x8019971b7248800c0800409011dc0803808006b900271080040800c9100910880c605343c00080808245002ef4800402ed1c008043b544003a080010d16521080ae080041b0069e4809c1c43640032080ab0100048880400438d800a8024df800600800b030039d88060082ea47000a68801408002e7006dc0812a01986c00140a0234001c080018dbdac2c80721c1298000e09187c00102413ec0026089d97f000020801c08004eb09fb28803e3b4274022201e6c8019e7a97ec00ac08002bd136d0480da0a4f20013e0805d410056a480042a3e940008281a94006408033cb003a7480140cc7b40028553134004209475800a208001cd013ca4800c0809d9f000dec80781fd85c000805a10400a8289d14006608000df01cb1081c605d24c00aa65d370006008bd24d00005080340657a80066083013f00093c809c,
  0xa83854006052538c00220849d80014080855d0002608058146bb0001208001a3009d44801e08044d702cf108008080359b0091408004085cda90000d8805a08fc34007ead3598005a08005f3003e4c801e080041b06e7d880020808233000ba480e8080098f0c32c482be0fe3e802540800ce30047e0805a0800da301183c801606d8c00048080025f0074708024087528700016880445052e00034080002b070ff880660d5f6c003078a1f400180af4640054080003b08003ad05f9dd0050190a84011243e33000840800f17018e88803c08d3f0011ca8b878003405a2d000260802353007414802455b0dc006c081114700022c805a045590001208e127d00001480340800f4301fe54807401f1a400dc9bcf7c00380806ac100e0848348080de4f00011c80c6080619d00aec8805808008c31bece880a40825d650001c080d609ababd00000c81640801e7105629c803a,
  0x81cfd30000908038042c200004024a9800b4ac89f00006080055d03f4bc802a083932f0000908026089d5010000dc809629105800120803e2300122c8042321230001008012b937ee7080260800337b33e34802e10ef4800620463b400640283bc004e0800dc707b0c0805a080b50d000bf4804a48ca78003a0d6584011a080028d08006df006a51045e08016cf0026bc804808001bb0176d4818025c33400280834105000084802408000ad040c14801a080085f33add880040800f7f009ed0806c080022d009078801e0804d6b002034809e08900230000a08004114078001aaa60a4000a03c4b000800851b59000290800c081dea5001928807c074a00001e0800035057b64801858c554010e08016e10032888014681e5000c4080019901b888805408ce2000d2080562f00c234800c9a383c003208023f3003700808a08114dd0002d480340800c2f0238d48104080061f04513c81f8,
  0x8009d936f1c8803c01f68000cc041328002c09c8ceb00001080240bb9580036af75b401f608190a3000a5081680802abb003a208044080011bd557688160080150b0d9a5880c20d7eb403b408180730002cc809608003350050c0800a0991e15000024800c02b73400380800427080091d0044d500180900091000044800408007450112d48018604a1c004e08000b308002a10475e100a8d6d5b00020d4c510005a08001df3156dc810e08017f3010f4080e408030e50015e8806ac79d6400da08321b500025080d017b4700048080a1110015c0805a0802c590013148012267438000c08085a500f03080660800ae700cfcc80e03f9e3c005451b4ac02ec0807c1b0002948072096360006208007511ccff4801275c26800520873c6f000054802a0800ffb001f8080960800301b4804c8012080008302013080061b9dbc00fc08793f700003c805433003c0008080094d051034803008059030005148202,
  0x14a62400260801cb5003bb0843010000492105d081169076e403220365a0005c0b00959000008800608004c702060c8004029a840042019b9000540811d25000b888024104820000808001b100a15080a0080048b0079b080181075e0003208049e5034ffc80ba611c9800280802da1008748802c01bfe0001004e240000c5f011800020235fc001c1bd9740020080121d0042ec801639f780004e08007130eee9c801e08018e5000f188060081e4f9000318800608021c10015e4804208000ad08001eb033109043a4216c400b40800b51025054820a0800301014a68821a0828015000894800c08002ef022c8c800e0932000040182280002608121db0026d480220800bdd001830800e0800e950241f4806a080040761c80080901868a0001808001851a7090800204474c0018207b0c008e0801a2f0041a0803c29f748000808009e3007748801e08045310017148052,
  0x8034810258f080480c6f00004eb191bc00140bb4cc00520838ad900019886c0148db8018608017bf05607c800e0802db3004910803c01d098001e053fb400f6683d50005808003b37f81208014be6208001808000c7205528801208050fb0011448046145cf8000808030bf02fb5880600a9a18005e0800ddb01d4b480140800abd1fc60c80280800b471e78fc800e082711300033880700363d8007406b5d0001c06a6980024308430013a081a995001424825e0800bcf035900811208003370392f4802c493484008803c42c002c0800fbb009a34825627cf90006e080027701c4bc804e9c67e8014a32cec400ac08545a700003c8032080045d0a6b58806408001190113a0802008023d50014e08028080002b0a06b08020082ef070001d08004089670f00004880063d698c00542957dc001e0879591000138803e080085914bf04803406a71c003c,
  0x1265a80078204c08002a7c5c040094080024100f96c80140a876c006a08d06ff0000308018817f20001e593d24000c60929400b4083b5b100038480d2070f8000023112b40082080094d0149e880440800d8d09fb50804008004fd140e50801208066c5004b248020080186700482c8022080017f0d894880c008013190027d8801808014330dab0883fc08006790157e0836008029050136e0805c080015d02a878801e08005d5060eb4805413de4c006a080038b0c12f080140800d55021818802a2b476400ee01b0a800b40800125b1a17080320802029015f2c8064080c89300189c800e0800761928388801c084f90002a0802b3f01a3ac801a37a398004805f4e8001c080001f080008b0996610002080c29f0018ac802425dccc000a826200000e0800089b8d1448066600728000608004630fd6c4803626e82000185f2070001e55271c0048375f8c000a,
  0x8002c508004a90135a900c60800595002a5480c0080cdc100723c8320026b9401c8155dec009a2b27c800260802d71002cb4801002e8e400380800185b71ba4806008012af007814800c09aa2c000a949110004e08011e7010be48062afdd10000a06438c001e025980004818c81000e60856e01000064820a08930ef0000708418080003b05b4a0800e0801e6d00d57c804604c788006e1c7e940024a28b5400340807a11000c24801e082050f0001b0801a019f4c00880859c7500006c8114800e440066b7b41801a00ed068004608021730be14c800e8abd10003c075028002a080021d00aa9c80060801c550033b88028180001108000670ee1890036452ebc00120800f4f1e3588800c15b2800042080042d00ad3480aa080003d0cb2288094642d800020080179f02314083cc08008f5002758842c02ea90000c08605ed0000f8804c04cb600014,
  0x805e9f00588c80120fefe8009215f034000a080214f00b2e0802a080028105de1c86900804393010fa480085d4b9400040e4e3400020800ceb53a9508010080016f050910807821a98000124fe5c4005c08063c1010694803008017330011548042080011508003c7013b4100720800139126d04800c0292ac002a080480b002950801209e69c005210660801dc081239d000a1080ea14cdac0010088e5e30000e4801a9af1a8001066f28800cc0803b030688b080140804f2d00515881aa14821401560888d9f00006881f006622800ec59da70009c08055630015b8801c0811c3f0026408048080014b19d9d08014080079f00b97880340800c897e05a080120806d4f0138e480620800593003d4880100806421003cd88056080063d00808480220861180024080133710c3e0802a080096b050fc4801a0801a2f0009e880222d91a4000208ed30005a080493d01330c818601f5100064,
  0x7c33000036084fac002812bebc002c09306df00001c804608000e9080065b018c61003e08021c10028dc805803eacc002c03173c00520800199009af8800608091db00fbf4803608003710cc6c0801e080082910cddc8008702c34004c1c4c1c0042080145916f0988090080531d000a08803208aad8f0000a480160800bdd02f50880a82869680084080166d03921080e08c42300406285e04029c0801e250072f4800a04a118001202ea7c00360804d41002b68802461ba2000300d9b000086080065b00e7d4807608000df080035503c8e9003c080305b0004b080c8080010d3bab00801603801c0056150fe8006a0802bfd0225cc8096080123700e3e880061f2d2c0014022574002a080c07d0002208024c799b8005a08bc3dd00004c800a9764d000e6080188500979480d60803be30004f8813e08002a508c85c801408073df0006a48064080015b15d254800e080014b72cdf0800a,
  0x801349001f148008080183505df5c801e072560005e0800907bb4a248006080022d1df08880080802ecd002248801e103ec400220800ffb07e2b88044b92a8000340800f4d002028801a04f48c002e07e1c8004408015f72b1f00801e3a98ec003411762400140802f290004ac813009ba24001808003df07986c801472aa8c006ad5dea800060801549000bdc806e0800e7100134080886ea4b0006c19b618002408a8d0002c12786800180a62f802320802b3102c3c4801201c68000020e91bc000a08001b7023da8802408010f114082081ee03f08c0420bb82bc001208006d301876080700800115121b00801408215210003e880340d44f0012c08021b5089ce880d889a76800060800a8500192c80180800c910908ac802a080049d08007cd00412900480b4eb800740a64600028080102b2c38b08002c7c23400720823bcf0012688114,
  0x81737100082c80061b7228010c2fc55000380800359057c20800a0800685130a64800c19d8a4004a4ee5600028080fa0d00123080781369e000140804de1004dc8804ed9de3c0076081131d0000f0800808357df0006a0805e0801345118cd4800c080015b080046300a67502e40b42740118080694f00264c8042a9c590005c0de338006c08000ad036ec0808a080badd00086c829808004691d127c80ba38cc58013a0802e97000b3c803c2f7fac0030080102b002ecc801c57a68c003e0ec3d800845daf000010080ea350004e08036080cea70001bc802a080080f0d7ca080320801a8706ea9480609bac94000c01dcfc008a220790000408014e30cfe2880a808001cf01b048800808004070177c8800a4a2eb400083e40ec004c0328440026314560005808b830012c08002cf18724880b408008f901c6b082f001c0100030d989100502,
  0x80090702ce0882dc080f4a90003c080320800e6b2461348016031c50000c021168001e08029ab0d2edc803808976cf000064805a04986800ae01aa1c0024080009708008bf01912d0034101cdc000208004c70a81b880b40800d5501b04080580801b250411f0812e08011c502d7648324475d0c002809847c900000c802401b8c4000e08009890b4058802a080591b00c404809434d3f401b204ba1800243064d000100e1d5000069f2694006c216ce4000224d0880078a10d38002a032a7400ac2054ac0038d94a2c0096cbc4100058080004908003a10e74210024080202d00526880121769dc009208009f70024b0804608002410ccfcc804a08009f522acb0804c0801645077e08817408002ab08002c5024bd100cc0805a3b002478801802f89803bc0800d21061250801803800000960805123026a048004080a4ff00cf0c80020819fc100102880e40e57000006,
  0x1c65fc00f20821ce5000e3880ea1e3254023e080391d05aa68824e758bfc00f4080195b002dcc8050080030101fdcc8012080427d00ef60801c08000d301f008806ec640cc002a59aad800c0044e78001c3d7ac0002a08a4d40060b32cbc00200b5aa4008e08f2aeb0000308002162404006a080913d0019c880980816c450000b88010abf6d8005a0802dc701652480240801d710008648092080f2090031d8802a9293e40052032b50004403e70801e62bdbf4009a08038e3005538802a080075700ab3c802c0802bf3000af4801e08251ff0000e0809a02577c000c081c4bd00027c8006c627a80026074654000c0800b2d01eadc80721f5d0001d4be7ac8036c14af800066a22e84005e08023a70008888006080014b5bc854805a080327b02dca8802a08003cb159f54800c05334c0024209d9c00783b4f0c004e,
  0x814a95002050842a0889ff500002480380811e1b000e44802e0800833003cf080440e8228002a01eba40052022a7000022b826c007e080610f000f50802208011a1008c9480061089c0002a0cdbe40048082fbc00602b9ddc0054120b64008a40cce00026080640101160c814e0800f4717da0880180801b2f060048802c135bb0000c0800dc92051c880100a3188001e0809b27001284804e0202e0006e08004cd07797480f00800f0b00791c82a00c533c005209654003da0801c4f035eac800a080378d004db88068025138000c2394b0000aa485b40006ae1d70007a08002e70d6b9480c44365cc000c0a87140008027f5c000608d2b9b000040812a0203c400960800b11052a408020047c8000124dafd4003410ddb4001e08018d7160248801e08003ad0b76cc80120802f050010c88030adffe8004e,
  0x842a580016080327702ced480320800f5b01baa8808408008cb5ef6c080120208dc000a59cbf8001e08041f901f464803c050ba40008083b0d50003dc80540801f5100fc4c8024080069d0071ec802a0800059033e00800c240de8003408008dd6115808018080002f17fe5080482d474000e00802753040300804c0801b3104d14880840800067080013d36dce100800803ab7000fa0812655b4fc00f6080026b036ad8821a6dc32c0014080044309f6348018085a04d0000c48010bafec400e01cc9e400de08002a1050800805e084e9dd000204828408153b900265480ee1865a0000802a5500010107fd000120808f4b00c39c804808006f109b5d4801a0807f39000d4880700438180012041ba40084080006708002510cfccd00ce081444f000ce080ac1ef70800e6025954002a02afb8006629d55400a8080187717f564800a588078004e40a6dc00bc0805fcf01216c81da,
  0x8011c50064f0800c0f4e88000a080634f005b5c80060801b5501cc38800e030884001c08005d106156c80140811640090080cb99001c54803a0800ae508ce6880b41ebdc0020608002cf08005e700bdc5020a0801e4f013d20821a03035400500877f9f0000dc8018080127d0016c4840e01ee0000340b07d8001a03131c001c019f2c001e035e50000c0800755011148803c080003b04db20804402f2e8000c1a2ac0002a05389c002852f35c01f2080010f14f6b880180805beb0005e8801a14968c008a120f40000a0802267047f1c80a208005110116e8802a080008b0800257077c950002507c7001cc0802eeb051a9880120ea7d400081f0cac00c6073ad8017208000650a707c831a0800223036f2080460805a2902bc5c802664bdd800282fe7e800a80800239068b38800689cab4022a25c198003c394c100022094104001a,
  0x8044830171fc800808002571fa62484980807dbf01356483cc0389b400d2080c037000140803a513c24003c08254f3000dec80360738a800560800815009424800a06a0f80036080398b00042c80560801a87087950801002c0d0001a08001a508002a500f6f500ca080021d00f5e88080080009d08000bf1fbf590018146e48000a08046cf021d74803c0803199002d2480120231a800121615d400a802c4cc005a0802351001020800c06baa80068080079d60b7f8803c080103f00a1c080180803c4300823080181727e0006a0806c2b0008648084080016f063894801e08c365f00007880c0105cd8001e02070c004ecdf410000e08022250ea274806c080aa83008aa480e8087169b0000fc832a09016e700004882b21ff35c038c08087cb0104a4803c9fa6ac00460809995003eb8800612507c0056090b25d0000208036202ae40004053b1400560804bf700698080340382980014,
  0x1ed5c0134053bdc00a20889a6d000118802a2e591c007608003d7064de88066080110b0025ec80420526c800062e0fec0044c1bbbc005801e744006c3c83ac002a0801b73005988803008233ff000318809803cc5800d608003358ffcac8008080010d01f13c8082080043f153228802a0800e5d003c24803806b92c003a08010af0105f0807e08005ad03ecdc80060800bcf36148880146f9fa0007208007f705717c8042080094d26fc7883d8d6ff18003a1c95fc010408023530f4a6c815408025730010d4834a6e6930004035c6d0002008042d3001270803a081a245000bdc800608054fd017850804408041b70004188006403c0c0016080030101c890804a02ac9400287986cc00061982a0003e0cbe24004e080006d0aba18800c0800ed55a02f0800a080082319a9dc804e0800281019c80800e0be9cc0022080010d021d208006080227f011304812c,
  0x800aa900328482bc9401040036080f1750001b08074041f9801a80800685054be880c04749d800cc080035b020fa08012080097147235c8006d81d100014080dd170011d8803608006f10035ec8046080135d0129f0803801bf2000220b5d0400320275c80012081ad71000b2c80180804859018cec80066fe488002a02fc1400460807aa5000798802a3754440146201e0802be1d701c0024b54fe40022020310003e19c66c005e0800281012d38803808004bd59fbe8808a06df640028081139500018c81ca083e67d00019082340443d801d404cf6000100bcd00001e0c5e44000c166b9c00503b9da4000409c796300000c8072780ba000180800aa90182d08078080001708000530ea0010012b2212c009e3390e000100802a2503c4808012080448f011cdc801208004d505ad98803c08000250efc4080187c6fb00006,
  0x8010a5032ab4804e0e0ac00020092900001e080458f00175c8040080366d002c6480140810f73002f2c800a78c2b800080801777004bb880060835eeb00028c809a08000d30ce4a88024080043f010e30807e080c14500702c81400d1d64002408009a300da5c8004264bdc0008081ddc0078080ad5d00052c80ca0803167090db0819a27425c00e401aa340262083b3f9000090806208be82300001482981ead640014080c22f001dcc8018080112d000dcc805e080944500d60880600802add000f188066d7b11c0084080015b056b14800608009f706b718806e0451ac00720b7248002e0806a2b00093c8104ca994c004278e800002e986afc002a19a130002a080002554a314801208000ad113d18805033d05802560802831025cec814a080dc3f000ca8802c02df200018194d70004219397c003a08001f7008538801408041cb000c108042022294009c,
  0x55e70016008003d10068d080121151dc002a0807c810002b88036080243d0023c481b25ed668004637cee40020be633c007c01c17c00020801d7b14f8c0806c40f918000a35961c002c04ec44002e0800e172dcba08038abe5d000100cf3f00048082b01f00090080e60873c2700004483a2080199701735081060800a7500656480ec080016169c47c80a0080035501fc5c80440d10e400520234600156080b3cb0004bc80a8080184d038004800c4cc20c001a0a1170b0000088036791fb4006c61cf24003001cb34000c0de454001c6cd95c000c4fa22c0030080208900d1f4800208006f144ff98806c080095f08b610801e0805c6f007bf480100800185080068500a375006008284b70000b48050080023b05f1f4829892ee6c05000321ac00f40802fcf027a5c807e0800db7024240802408004bd0117d8803e4ee644001e0801a2f08114080b2,
  0x35b3f8004e055b24005a081b9a70002e8803808004a900cbd8802e019bcc00140805e69003ebc81a208000f13c89a081a40d09980290081443b0006388042048bfc01600803b0300098481fa01b340003608b414001002564400720812f710015f08002080615b0144a4807e18000115b8a1080220814c6f00072c80060803edb002580805a08007d302baac801e080049304083080aad5028c0004080027700ebbc8042080006d0800107053431008c32c738006608225e5000b5c81ce064ab0005a080048b01f87c825e0800445030ac081b61d9e0c003408017a5006aa480020801b370c821880280ba7f800f00806ef900d57880f601dba40174080051b00e22c81049943dc001608000f104d610804e04a8bc001e080005907852880120801247069cfc800e080077302b628804c080026b0c9f008038359ff00108080794b00dd8081680803209011d7080360800fb50194d48046201c480014,
  0x800283017158801808011470e5a08802e033eac00500800b290c87d480ba080397d0004a880120800a5702800c80340800469015f9c8024088023f00003c8054080ac1b00036c829c0801a8700b744856405b0c400422be2f8002e7678ec006e07696000280ae750002408082d50029b8806c08002591cb9f080540801efd001308803008003d10b3bc8806e1d932c00403b175c005a7c21c8001e0abd44004a255d880016080071f038e148084080fc2900330c8008accc0400dc080067f02a8dc801e1815f0000809f040008408019490112d88040031d2800860218240208098fe8300002480600962f40158026fcc02282d1f04031007749c00260801b7300bf30802a08215350001dc802210ada80006084722d00009c801aab858800540a0259d000010804006e6d000060a5078900000c8012080004fa3824080380800f5b008ab08034,
  0x800053097818803c08001cd04c500802a0807a230003fc800c08007730081fc807e25c39800180494b800c6080033b00684c80a404850c00ba080009d0280a081060800b5d4549ec80120803c85000c308018581340008042854000062c86cc002e0894480050a622f800400800dcd013518802a08009fd2992bc80e4080023300d704801a0800cb5002e88802808010a51b61688036080926b00087c80660804603003a20807a0805689004dcc802408020b90040548034296a6c003c080139301ef3c82667b5378000a080012508001cd0208bd0068080619d0013e4805e05a55802d608329cb0000548272373858006a0800053080006506410500140818a910003348016378c60005608059e3000b8c805e08d318003c085ba2d0000c0802008005db004a008022080060d616c2c800e08064210008e0808e08000e5051bf4806008016a9015c84805c946d2c00c60801bd9002a80801604a9f40038080064d0769ac8096,
  0x338ec00a00800ffd001b6c80a2080079d003e70806c034ff80036080370700791480140804423000a0c8030080366100163c801208007b5038fe0801c08002ef055ea8801eaf14240078080dea7000114802c57c96404860800a9f019a7880040804c1500111080060802f290223bc80263f6758001e08a00f100002c81d8080007f043fbc80a8080010f1b438c81a6083401f000190800c01f058002a0807a1b002eb4803c077c6c000a080041b0fbb68802c0801a3f007160801002ef800060080004728c440800e0e2654006ad649d0003229c174001608350510006c0800608889c9000084800e0a79c1f00000881205d3f68004008030fd0009188008080080f0191d880ac5584b000082484e000d808000c5013610827c08077410001e8804e08056f3000394801e0801ff30890e0834e0d0054016e11b6e800460800a611a439c800606f450002a025dc4003009c0cc0012,
  0x80867d006e848060080c775006d64806a049188006605738400140801e1703649c828c080357d0004448092080010d00e128800a081160300030c803208005930032f0801c0800047080017b0382390006087aa1d00006c806008302290001a480620f6ae802bc087ecd700015084500800841ad6250804408008530e5858804008132050002e880320835da300004c80120800607c4a140807e02c83c003608005abca4c68801c0801639036f60800c08027e30030d880020801b4f1326f480dc0835b430003b4803808017950565cc80542e40bc002212da70003c08092d50002e880360801d75000b348032547c8800fc03b39000820381b4004a35e4f8000c080045554e2008190080022d07eae082ba085ea3900003480ac0a0e24009e026e28018a0802d07000504805c850364000608016b502f3008130080008312ff60804a2669a4006608000650346c08004080061f003d0880540801c45000e70803c0800ffb004b188002,
  0x80690b00ded480042acd5c003212750800520800455298704807a5f50d000589cf900003c082150f000078806e08002b3006464820895dfe4015808085a300052481f00268a40036082a4ed0001208014087ae490000688114080009d07f99080f40cd6f8013a7e7f5400960804f7b0045c8807c0853161000030803032e830002a0800b2908c8148008076bec0046080017b10c98080ae0a98fc00540803fdd009a2c806e353ba0001e1bec14002a0801669001450801e080243d0eefac8070996144003cbf9e8c004e080020900b9a0806e080141b0f3afc81420800a99376c8080440c62c800367d2ba4021aa47bb8025a10ddac002802456400f808002a10d76d4801c080042d006d74801e0800aab80ead0800c2045280080080013d080059f00fed9000c081a94d000d40801251ea8c00540814bf10005e4802e5963e800c208016d908c9cc8054,
  0x2da68004808004eb04fc9880b4335760003c08001f301ad18827e080032901d284801608000e308001c9043a410006080044f007044800c09e3ac0002080759701a6388040080884300298880c0080a91300250880980881e3b000038806c0cffd00004080103d07da1880120801e4900467480425a3ea000ec081db0900149880100d51380018080014b080016f116aa9002602483c0082080563f00c2b8822408004430109a0800c93dc2800c40801b3100450080ba053334008a081ec4f0002b880120648fc000810ce2c00165669b8001e080a6bb000294801235fec8005608000d3080018d01e2a50006025d00000a02745c00500800c6d01c7b4804e35515003d616ad3c005008258c003c081561f0002e480289a3044001e097fe0000e2b14dc0166080019908001a301d2990062080015130d84c814818096c000608004d50318488006080164518db0c800808000c708001bb1366ad0024,
  0xa777cc0022036798003208fa8cb00005c802e080102504d7d880268b888400e808047290088a480122b4268002c0802e79005e9081f002d030003e04036c000a2b07a0004a08422ad000554801c0800ae50d892480080839c8900035c8172080203300816080ae0812fe9001ee4802408004e10239c481680802b990021fc804408007bb1462f480600a36ac005e080063d0218e880840673e00156a1ef2c0192086e2e50000308074a5417800180803cf1007d38803c0800115837680803c080043f0220e880100808be10025f8817c0801567013f1081c2080029350bcfc80360dfd000022080023b01a13c8048020bd4002a0807b3b0019f8807443b6d000641e97c800681fd70803f40610b0006e0800bfb001514806402bddc001208012fd0a9c088002083003500025c8022083c08b0001208032109b74002a1d0308000c03637000960800e5700bb248046,
  0xa01e3400063aeff8005a8f1ed4001c080ada50065dc8018520ee4005a08b94bb00001880f20806079011b24835a0ac9f00010080013d044b50806608032f3000dd4801878b7b400560802c9f021d18801c08006fd006c90800608259e10001ec80140806f3d01a35c8090080009d080023908c41d02a008003fb00885480d227e278012408525d1000210802677d09400360b24dc300000880c4080006d67ed5080860800b8906770c802e081f1ff000078818808000e508001a50d172900120800e7d5c62b4808207e9f0005a08006853cbff4809e0b13e000280804ad5010b90801e0835689000054805a4681e000ae57b2ec001e12dff8000c2250f000b005b9f000dea49bb400880800ac105829c80360805341005928802a02949c02de01fbc801cc08003cb319b3080241b9858000e3a741c001e08005655e5490803608002870d524480c00803b210029bc80dc485d8401a0,
  0x808fb9000bec8076081fd69000090802a0a09d40024d42f74006e22f9e8003c1068a0014401dd38027c080021d0bdce0819c0800557042258800808036e9002a0880040800b57004d70801230f834004e08034e1072c90801e0800139010194806812efcc003c080028308002dd007edd002408216af00148c837e0ec09800f073bf88003a080008b08001bb040ecd00140802c090099a4801608004c717baa0804e080d8550075cc800608140830000d8804208006f10092dc807208075eb008310801a080ae6b000e448010196f2c001e080189d09510080bc084bffd0000b8802e30eebc004a080026b08006ad007cb9021c080011503712082a4081d08f000648802c738440005e0ba2f4002066728c00180801613071e54801608002e3086f88803c08000e322605080203c0ad0046c080259709022880a8080008301b16880240803f8b01f14080240d56a8001a3c20bc00580295bc002008097150062848018,
  0x15267000720810d930000fc801402ff5c004208029c30013c0807807c450012a021c6c002a4a458802ea106db400ee081edfd0000d8805402703000080803173001540801e09d42c002a0804465000850801e08004a9203764807e436bf800469d971c000c0800a67002904808401ed440024080044f02fa3c8042080468100198080f06df62001da03d68c0236080089f0d4180806a19394400020394e800100800053ce25a8802001dc6800304c085803480800a6f02cc3881ce0380a4000a08008f9010248805c0805b79000310800605e79c001601fc98002c0801cb5011960804008011ef0433e0800e082fc5d0004cc803c080340f06f67c801c080245f1183d4801808d206b0000848006431a48002a080b951000144802a08b442500003081d0090cfc1000010822008000c701b45081222727dc000c0802d3b02e6cc8022153a50001a,
  0x9e820007e04b714006c0800c910027fc802a0841d910000488050d838d80010627348002c087855d000020800a080410b0007d4802c081e740034080011b08001e7024e6500301e447c001a080294704a408802223a1bc001ab0b4c00018080008b01ea708064080017b0800191088c6900720980a1300000c805a03855000020805c0b0007f481f20802627000908806c1f0e500360a9903001a20800be92452a4803008002650314348026b81e400006080033b1b7c94806a080b2c300636080080de83000dc08008ad4e54d8806e0802e97039e8480286d6fd4001e071730007e08010e70f1f8c81a00803e410006f480be0224e800182bd7d800060d5ad40008331bc400820853d7f0000488018080e1cb000c788006477edc006008015f70037d481b2080139f001d788016080220900201c802c08003a108a3ac80300800b0303a414802a647ed0004629d9b4005a,
  0x802cb70850b0802c05b9180030080016f00b1f880480245080010c576480036080af2b000954805608002c5005ef080ba0805d1700226480303f5b0c01500269fc00160bcf7000540e98c800800818b4d0006f88190092cb8002035fd08000a08d864009c08002e300a974804a080144d06dbb882520845b7500019c82fa0cb89000f00d3270002a086e5c900005c801601afd00018891720002452fab8008a10b1140024038e5c0006080a3b7003c9081a06e00f000d2080a6ff002314801608000a308002510671a1004213a9dc007208002f90301f880300808b1300430880620800ad9009b5c80040800fb50f3d148006080028d146580801a0267f400100c6714000e04541000401fbb1000186542a0008c04f1d8002eaba8cc002a5d8dd8001e080041b08005110073150078080422902691c834a02ebb8013c,
  0x1a1ff0000832ba8000285a3c90004e0803d210534e48020080405d00182c81180801a931cdfac828a080130d0050b080c40682f8064e0804601000ffc802608005cf020c608016080015dcd91ac8002080036d018190801803734000100802bbd006120802c1ef998000c6d01f00022197ba4001803a13400540800577d11f54800808001990b002c806c080135709e9fc80280797940024040f5c004444ec1c00d209eeb8001008003f1024408800c0c6750000e080166f00692c80222f3490005009233000acac8708008a01f854016a080546b013e70834008042cb00039080a80800a8b69b5e0802c08002f9c0aa68801808007e12688c8802e606e1c03962cb8f00056030a9c000a080553d0138f080325aaffc00062c7ca0001001f2c00068080715d00f3d0802e080377f00d7dc805c0a9814009401e7bc0012,
  0x80064da0ee7c801a0800e3500a2b8809c09ee40000608015cd12d0cc806c97069c00f40800c2f28be9483f80800125056dac800608016b5000a5880220800d2b01203c80500808bd900e24c8064ca44e400369e7ea000480800419006330802c0800e6b075fb880161b9e6400c868b154000a08004070afde88036080005308000c106a3bd0006080052f0e30d0805c058e3800ee080565d00099c800e02600000062c3fbc00124cde9000a22031f400520a7208006e2af98c013809a6b7900001c86300865ec70000948054082a8400100800c0b166a1c80480800047a6665c8030080008b08001c116f4dd003c08008bf021bac801808c38b9000084801404363c00dc295cec011006a20400f41820c4002021d0f400121cfcd000160800095080061f040165001208001cf0171c0800c0ec388000e08013910012f4802808c77990000548012437a48002611c9d4005e,
  0x80198109411c803208021e50081588028080b201000d3880aa159b84020808000a3054ec480261af1580058080020908003d100a609009201a0440046080e2870014b8800634e66c010208016550337c8802c1181b000ee98306400fc080074b002e1481140dc5e4000c08007cd9b6e148068032d140030080a5c5009e548028080035b25ab8c800894cdd400b48085040028080016f7d9a9c811c02064400d80801e89000e9c81200502cc0028080c4990058bc803c0a6960f00000c80421d73c0003608000bf08001f30286bd009604ae3802788a7e380022bd4b0c006e08001bb0209c880100805d41002508829c08122d50001c080ea261f5c0154080203300fa5c80020807f5b0020c080be08004c701c80c804a08029a700077080666392b4002808000c508008cb0168b5010e0800cf1001518803e0a334c00520802e79007938805a081497d000264801a08102fd001810817208005b370dd8481b0,
  0x46045c01080800b112bb7c4815a321e40008a08006a329988c8038080c17b000af4851a34b678013e0800511065a2480e408196ed0004ec8012021ae0001a4b50fc005408017f508365c802a08026c905c530803a02becc002c080049d098714803c080dd3500022c801608007ed00b70080081e35500082080101f003204809e0e7b30009009a8de300001080ae080102521b0cc8016080103903fe58804a0fa79c001c021fb404880800067028f04800614cd2000180809d2d0079308058080021d01eb40807a080010d01181c802a080993b00042880288e4628019e0803e8101dcdc80960821be10000c080020807bef0002e480960800fe91107b080900802ec30260b080cc09d80800521fd394000208115f100017080244a7d48000427cd200050080074f003ec0804201af240010076a04014a03a7580086801944011e4e4ec000fe08009f51e24148004,
  0x21cf78002a1018a4000801ac84002208f580005435c598001e080103d03162c805a08419d5000048803e9329d4004e36c29000843e7b7800720800f430543348132080085d0435808306080035f6caab480223ca950000c08000c50352c8801210000954de08c80500d16d40078080b8af0010e4800a0800059089e508038080131901d960800608012b90038cc80220c08d000aa041e0c0058080109341462480240b3d24000208004070178408028080006102dc3080b6022f9400ee095ad800c6a34b740384080066501cb6c81bea360180130080428300af6880660801ac906336c80984031ec000a080179500097880321fa02400a0080244d00096c8026080b087000c588076c0f084001ada12980040086989f000198802408ed06b000030801209f6a1d00000c80080803fd300af3c804e0800cc7002c80800c23a118003c0800e8f1521108036,
  0x801a23003d808060080632f000240804208f8b1300005480440809103000e0c8012276190005215954c000c080a6ab0038948068025ec4012c0ac3e401c20806b9f0004a880cc08019150e66b0808a17fd2c000a4c8858002a086c3550000fc801208002a100843080189ff0c0007e515f04036e0fbb2801a808017f500478880c81aef48000a9c195c006e260f68001c0813a690010e0800e300094002865e194003802678c00649a73c4000e0801247445e208010080006796f000800c0801fb5014c2880741331000040080007f080008909a68101b808017d514fb10808210c5cc01e213c70800060800e17032b7c80362bf73000040805179008358802a5b2bc400680562dc00060ad45800300b7ce8006608015c501214c807c08070870010ec80e60882dd7000088804c08024a105e290805a8bb9240278089063d0000ac81a2,
  0x8000b308002a504d53900621bac04011808021fb028f748048080036d0800503009e7d00aa080063d03eed081e608003050c524c80be08192b3001ab88068cb0be8012a62dda400020250c0007e0804e3500067c804608b6ba500007880140bee1000166e3f7c004e06fb5800080523e800c46077d000260800301018fdc85b208001f72f64808016036e4c001edb2cb8003c0803c11003ae08042054054006e08006fd17c2c0804c08ceb8d000018810a3cf604016c0823e210000cc802c03e1a400407d21dc009608000df0670f8800608009eb22547480c20801afb000d588052021984000e03bf780036081a8b7000634802e08001370a7d608014052d98001601b2c400aa06501800cc0cbce005281c3cd00006080ee4f0001f4800a0800f43048030800864b6a00024080db55000598807e01e1f4003a0800047063f78803c08019b50012308018,
  0x800047080007f053891005808035bd029640811a3f70140032080027700750880660213440010080685d0003248014080049d14e9b48010414a5c00380658c4001c080289704281c840a0800283021b0880d008000ad080011b07b4f9018e082757d0000ac805e08002870f804080020805cbf0011d4801e08083e7005980801c08001b12238d880240800ac1016200802a0800fa7023334805c0804bbb01b9bc806a08009c70458a0803e055334000c01d98c0034300000383468c8036082fb1f0000d8802001cc78005401a390006c080240b0013a881180d0d88026a080c64100030c80c6214818001a1da5b400060801b25041de88030080b9ef00aa98800404fbc0000c4b5ef8002c0449b001360801b470056648036080058101c428804408010250028f080300805b490003b0828e2674f400e208063d90025508024080018d4d5038800ea7de840010a9044c007403df04004008006cd049a7c801e,
  0x460b0402a003cb0c00300800a7f00f1f4805e080d93300012080060803f67002184801e080254b1087688062083ed9d00004c8022080160f001350802a245304001e0488400062ac567c007e0801855017d80801e35284c01e008005a7022cb4805408063c5002be48114082c5fd0000ec825c0807e91001c14806c08000ad01818c804a08032cb0034908094080045d0054188006024444001e3b7f60004210ed74004e0800061960c0080300299a00186a06dc4026626d818002e080ce4d000a8c80200812c770014bc80b20800b23005c5880320800c9d011864804e1286d80052080e369000294801209c000003e21c5b40076d214b80018029cb800140800a670ea440802e16d46c002c6c98ec001e3922100028080019100f90080123b0cf401a6668e7001749522f8005809d7a2b00001880200801c8b00d3e880063392e4001e,
  0x4fb300014080009747be58801c08119890000f0801404dfa800c608163f7000e3c802a38f9c800180806f11000518803c0242e002bc0804b07002868818e11153c001c080025f08003f5013d950030080183b00504c80aa6f8a200088085942b000090801a2af0bc000a08001010422e8801e10917c006808005db07361c801e08001673b8cc0807e139174004e080001f088e5880100817401000648800e03c0f40088082c5ff00009c803008008c301374c813e2ec200003603030c006e46da6800224b5de40054181b3c02dc0816ef50003b4808c081ac9500012480121d27080010086ac6d000048805403c7b0006008001cf0f2790859c7b18c8007e08002bd34aabc80160800a57177810801215ce1c001e0810f570000f0802c1d79b800067c1f3c00220c98b800140828489000740804c4396f8004408080e1000b60800608021730b7694818c,
  0x48d170010ad9d59c00ee1e4f8000020800503ba25648082080b04b000228800e08016750356a4800608000b3030730809008042070010d080700800035080015d23a0f102d80805ced0020e08192ba8f7401fe080025f0a0780806c080010f00d858802208002874687d4804e0800d030e8c3880300800ef9000ee8806008502e5000138800607bffc002c0833f830000ec801e0987b8005e7ce1d40072080f4a3001b78815228e70400f4320e5c0044129bcc0034080037306b07c8018bf4edc002c338f2c00100c8a0c00a40b9617b000004811e080b39b002ac081ce08b09bf00003c811c081c4a70004fc81660fd260004208031f700b5d4802c08018b31885f480582d765c00020808c8f001c10800c0810349003718804e08a384300005c8006080739f00c31080340801bc5003048805c082b29d0000d0807e081c20b0003f4808208010e700225080ba27350401a00829f2300010480b23f24a80054,
  0x800043b5dd6c806608000ad02b3b080440803259001d38801e08001c908003e501bdb5001e0800e870581b0802a04bfc4001e0802fcf037c60801008006650597c0800e080094d001b6481a2100000dadd720802608018a700219482bc5af2c40014080aced0096f4805e6267480032032d44004c0801da701d61c801a0800e5d00b948805408000b30bf920804808011a70ee25081b608000e308001372b32f5005e08000fb01e04880b408000590510c0800c0810895002c58817a0b0d54000208012c14316f080049fad880068081f9b1000628802a080018d021524805ad0997000787bf5e00022024e9401080803b9b011c7c8030cf30b4004426b78c00fa0800ce30054308086082f40500064480640f741c02be0801039041ca08014080039723be58801895d72800180bee580064080078d009ed0803c080067987a638801408017a5073390801008003df009090801e731c9400380806fbb012cac805a0cc2b00040,
  0x86b6000341da6480054080413b03c270807a08005c9013f2480de4b766001b408bdd91000018803c08010a544d000801a32aaac00180745dc002e0800655008dc0801e0800e090031d481be100002b15a83881420802e7904acac8006039438000e080048b00325c8094080144500f7bc8068646c54009008d975300002c80100801f97000c0c85600844aa300017c801207a5400034080025f00b3888032080148d05ec548072080099b054950801c087b28015c08000890f10e0803c08018770bce08800c08026cb0006f08002080c6a10002148058087ffed000114806e0802f4d004400802402e6d8004c41c820001abf01bc00523d5948018608003b902a0cc81aa0805e0d0223c8817c08016b5005b10800608000650800185066ebd001e120d4800126ae8e4005208002f5080079d006661011402839803e608015cd07920480a00805453000f8480a22b2168008c0802f09000f508004080da5d0001088006,
  0x2c2a9800840805bf10006a0802822a730004408004a900ea68802a08038ff01e45480040a0336900000c800c0800683042c0c80721c12b000a808e0ae30000608044025aa8000c08002f5aecf80800c111d280012778f64004608003e500c438802a5bd9c400440800971143f74801cbf0d24005c13640c011808089d1001adc807a0a121af000008805e0800acf06627c822a033088049008009ef01213880ae080009d080a24805608000b35351b08030082a9f70000d080720816cc1002894800a080007f080013302ad99002445f3f0002a08005290a341c806e08049b5001040800c0800455019328801e0b764401b40800d79002f7c8072080043f2270a08008ac279000640779e8002608377b3000584802e08001e702a060806008000bf5dab6081a408001df022a88837408962e10000d080d6080ebd5000b4c80c008001854f47b4804408a885d00001c8054873e54002a0ea800001269f55c001e,
  0x8001330609f0805c22c438021408000e908000f109aad1001201c3ec00121987c8009e19f48c002e08006cd0084908018080006b095fa0802ac6e7240062127d78002a01dbdc008208bdd001b071b770004442ba58006c7209b00054044308003c142630011e965c4c02ea147d4000dc0802acd0b206881d608045610057f480040800a3902301c80061adeb80026080151f003e5480640800a7b61116c8050025c84006003f4f40016c53e38003e080641500a844801e0801391003bf080760806467001d4c80360804d330367c88032082a4f1000a4c80940a0a4c003261a768000a0801b7f03b6c48006c97938005c0801d53058b1080ea080185504fb7c80460816ab1000390829008016331e1e50852c080024b13b6d8802c08043e7020de080100800557012300807e08001c100a4c480e408003f1012fb480320932d4900003880101ca7480008,
  0x84370002808000ad0742808180080049d0394808138093ed0005408032770009a8802a0800293024504808008002e3050b4c812c01e2b400de153b00000c0ee508009c080051b004870805e080118348e9ac80660e89380042080614b00099c804a0803c71007ed08042080887b000244803011dd94002a0802429001c4880ea08027c500d9fc82341d280401d8080238312528c806e08001f7049bb08022080026b26fdfc8042b25a9800300aada8003801fef8017a034f640210080052f0080fc80c6080746b004828805251a554001e0802335000f78801808004d51e1908806c080004908001910cac510006086753d00017480ba3185100090080035f07227080680800e3b573f808016080d46900018c802c04eb54002e0800dab079da0810a02452c0346080050300a80080a4080067f10cb5880480800b23030bf88004080179502dde0800c0800eb11d5d58802610f0b400040b03940012,
  0x14aa24002e0d05a80006129d74004a0bb048004c0813af50006f081320801de10010a481bc083bf9500005480a8080a79500251485240802275029adc805a0803307068e588024080577d011020801e080355100f86c801214608000520800b15003594801e0626a00092059164008e080998500bfa08006083c69b00006c8038084969300025480041db9d4003e080226305ae60805e08076db00072c8044080013305660c800a9b6028001a080889300041c8070080006d0569dc800898870c00a608008830076088050868da804f210cebc0022083373300039080361b714c0018036954003e080524b012968800602fa44003c083160300008c8292080010f040e3080c2080b76d00149c80460805c2900090080066569ac00680804c570007cc800a06b6d000f8049ca0000a038a54003601b5a000240800fa301c638801808017c9005dd8801e9e940c000e,
  0x8023dd005dfc8062080010f08002f901e44100040c4578003008c89800120800c410e6904802a080025f08002a101da61000208005810047748030093bbdd000014800a04a0880044044fe0002408323d70001588006423844002a05504800a008011a5166f68809c08001750800293028bc1007405451800240800a671c9b7080528d030c007823f544008008008ad2fd49c80a209fca170000088016d75944001e2d30300032032a1c004e080016f009b9080c42aa72807be081165d001edc8022080538000e038354006a2a3b8800120800c89011214802a08008e9002fa0802c0800fad0050d880180810580088773898002a08001070d89b480660801d9f02008880060805e450024b4801a0804bf701ec88803a140934005ac6fa8000120802a8b001c5c8072080385f0496c880140801ead007630803c080139d000ea88108b913e800040228c0000808006530027b08066,
  0x8000170e219481700800bf50aab9c8532080276b00279080360621fc005c10000717ccf1c805a117568002e080493d01917c80180800115041ea480a40d9e5c002e1a03b8001a1870cc003c1649140084084b64d0000a480e80800d010077f4801e095f1390000188014064fc0001e06ada400880858b890000b48066080016f035da880620801343015fa4817e0903b3100001881f408000e9019600842a0890f2f0000cc80480801a17018aec8044029fec00700808fef000fb48012194cd0009804f7e000180813363000a10803c08501050000988030080089b008a8880120800ac124a5a48036766a08003a0800b2900aee480f0080312d09201c804e0822505000168803e0819945000b14800c6f3c8c0018080074f0147a480ca1786800018080019100a29080060809b9500e2a480260800af305ec28804608007790062c4803c0c0f0c02c608e7980574189d80003c0197880042,
  0x1c1df4000a080017f00d0b0801408099e500b6d8808204623c007283034000840804223005e388014a3cff001ba04385400620800d210547b880ca0a3a01700000c800808013932929e480780296bc00540800f4d04c06c8270084fa4b000074819e08006d9003b80823a03ef8c00c61000047108380800c0801bef002bd880340800b9b3dbc00805a082afb30001448008080d9d3001fe48016080387d00165080420801169022e84804e0823b0000608109c90023948012080030102e440805a32dd7400327f46980070080ab01001998801208042d3000894806c080006508000ad02538d00180800af100569480180800e1d003dd480664c62600096026f340096134c2800360802aeb007efc806208009eb031f1880b2080259f014ab4801405981c007078e094004e161d9000180801e4f000ba08006080007f02dfb4800ed4f03800061d108c003007742c006a8c36580042,
  0x3bf9340054032cac005408005e70700a48122080010106575881aa08033d303ae4c805e05ce980020963688005a0280b4004e080013908003f50495b9000c0800a7f005aa080be0801dd70f3264819e08042530020e882a8a4b1a8011e0800aed0b2f5c80660b2770001e67a544001e0801a35143e6880740696b0000c082b5c10002a88052080efe100024c81aa30ada0000630213c004e0803d1f001668801208108a700198c802c0800dab001de4802408013f300620c806c0843e5f000034800408084af008664805008085a5000a248028080032901b41482420803a4b000820802a08030df0501ac8024082d5510004ac800c03b0ec000a08056830192a8803608011810036e48008080801500176c811e08829eb00012080c2080228700925c82b80800815005204c2c808009770865748086a0d230000a08058d30016a4801408001cd00f9d48022b63d3000fc08193450001688048080eec90015a880a80802159001068804a,
  0x20558800420807bd30005e4808408080410001f4803a043818003810cdd800040800bcf022c2080740800e9b03e858825607410c021834fa2c00520b2908003e080094350d3dc812011024c009002acd4001e080844f0011e081e6080012500c56c80e4022454000a1f9d88000c0800a810628e08032080549100062c80400c081c002c08001a500ce5c805e0801f67003948808008000e9aba108803a0803ffd026c94809c2007e40006080051722f830803c08018370203288072a93074000808021b3030d84820a08030c7001d5083160803ed7002934803c6985bc001208000b3014f58800608018eb0503dc802016e43c0022138a3800120800c5f006b64804208072c7007470802022e0700138080123100fb00803c0800d551afa28817220bfa40008081e407000c9480309c3e3c000a08018a706bfa0800e02b22c001013dbec005635106800a6,
  0x375090001407cce80018080014b06659880a8030958003a08003375b18ec80de0802405011418806e080125f0027ec86a2971c0800be0802285002de48002080042d034918803408001df01e810800608b5c2d00006c803c0292a400060800773004500802442f6a8008a17e5fc000e0eff1800a206522400d6758b38000e08017b9011dd4801c083bb5700003c800c080008304cb84802a0888e710000a8803c83316000080800d0f005b10801e04051c00840800a5716469c801208016b500a978802e081e9c700063c80540824703000a2c82f608013bb05fd9881cc0800599016260802a0804879001164834e08006490b9c70808c08039bb000ec8802408044450044b0806401b258002c080020b00c3708010abc450005450761800240e97600056090b7bd000014800a01de2000f02a5940004a089ca40042080002935e7d88004080c8ed0076e0800e080628300da248036,
  0x822bbf0005b8805a99bf7c008a0800db70054f0800806cb60008a080025108fe848024085bb9b00020c82d00803e11000a54831c08000b50628a4800e080ed5500085080300800dc723b33080460a0bc4f00000c807805b47c001212fcf0004e0f5a24000208392a5000230803002e5b000548b93e8008411b7600060080358d00c620801c0807ed300196880241b3f6000300800a1f00af8080140803f3b000418803428bc30000808003776914e0800a0807eb9009d14806008008330252e48006286200006e085e0750000f485760800f4d003d28821c0801b6500160080dc0802c9f0857b880060936f5700002480544a6a2400240a8f2400180792cc004ecfa0800066993e4c001a08007ed02518081080a01a6700001080580800fbb535d40800c08005510065e8800c0ed7500008479680000a46f94400121260d80014080d8bf00032080340b30e80024,
  0x80337306cbfc8064b12b44007e2083800024089d7e9000078801208003d11784ac80020cdff000308fc77000ac08001b154f0d8806608037610019a4806047dfcc002c080003b1009c4803a67a70000180800469021270803208008590052b4809a1415e8010e02861400480af44c00c2048e98016c0c9e10009c080010f88324884dc181fc0001e17dc1c001605f2f800960800029179c4c801408e60c00700af0ec0060080001f183ad480025c2ba0003608005a700386c803c0800557003c4480880804ab1025bfc802c29f71c00b8080cb65002afc800c08004bd003444803605ec20007212615c00de080002506810080021e4ffc00162bff50005a08004fd002f04801a08002cf02ae68800408086c50017a080aabbb4ac009a08007610031c88140045008000610000475f8b04817808055ed011454802cc8ae3c0046,
  0x36f000066080069d00a5b48072080e951000210802c08019b5147038800608004a900524c801208003371d48c8800c0821d67000130801e08000d305d514802e080018d04d5f88050082f59f000118802a08011ab00223c803a111cf003d2b16d5c003808b25fb00001c806437adb400320804a5700251080120800d8d1301fc801e63c9d00012081339100067c8082c67ed8001408007e101b4408034080106929b6c880aa04567c001011e74c0114080065317733c809e0802e2d00e7808048080b6b100959080240803d4300872882e60800595008dfc800872ef0c0046080002b0800161052441003608015490982a4801854c33c00a402ab74001c081f86700021c8002d9c2a000766f20ac005a0801a51027d808014a160f800e4083d7f90000d080ba0978dc00f608276f7000550821608011450014bc824c2a1bdc000a080085f0117a88038080a63d000358804808021490259b88046080189d1aca0c8044,
  0x802795008e2c80f808008db14cf8c81860979a6d000010848408014450e90b8803c0628b0003808031c700128080100802ecd0049208044082c78006a0806e7b01f17c804e08001b71f9518800c0b74b00162083a3870000548038b11ed4000604c9f0004609f18c000e080042d155938802208001fd6ae6b4800c0369fc001e72c9f00080332350018c08010910016e8805a080046901b03480420800683575f80802209d1dc01200873dcb0001148032032c38001c0800139021a2080660938d0300000c8198081b6010000b4808c0801d3901d984800a332958003208005c901d95c8016081150900346880bc08012b9007b7081c60815911000bac823a080277f000d50804a1124b4000a0807d330023888002080094327a574806c5f50f4000a39e7d801e0635958002c080018d080023900bf81002e08000c702052c802009fb3c000c080092f00b134801e08116c30002f081cc0804451003798827c,
  0x8000a39971dc805c0800d1f0163348030081ce730006c480280802fdd01e2f4801208006c51597808086080017504d674809a0800049062c408060616680006008008c3078b408012080a757007bb4802c080015d080017f06cde5000a0807163000330808a174594002c080364f00046480e20800011080014b14eb010110100001735c7e08028080015b12e7f080e608003c71d49ec80c609677f500002883ae0806ae700fbd48232080110b081978801a0d861c001e0808d7900ce68805e0800049080015b0b862d001e08002810068d0807807c7a00050210c800004080325900a5a8805a08002a580cacc802408001070185ac803809f9963000014803a080013d010908802c080012502c84080120818b57000adc80345a6654005a08022f704170080ec0ba4a8007e035024004c0bcd54002601e298000406ffc0009208025430026cc8052261b28003c031b00008066f400018c080017b094858802e08003c78f4abc8012047b38007e,
  0x2f7c0001202fcc400da08009a904c3b88082620604021208000e901b5c0805402bd98003a038e8c02069f6098025e083785b0000d480ea0800dff089b788028080010f4f5b58800c08039a7006ea080662adcd4000ccc69fc0036080020b45fbd0800202e874003608034910029608064080cf6d006288804e5feb9c00060821d330001b0809866e54000160800c611764b48038080015157bfcc805e080002f28dbf880120802ec302aef480b60a06c99000008802a0800419003ba480b801d70c003617ab58003e17017c01a8080010d76e48c802c0303bc00461838b8003c25458000f20811939003eb4806c08025d902393c83960803c6501d0d882e23edcd4000a080018d08005e700a5c10054080050b184cf8800c059d000042080a0bd0001a480903105fc0008080de77005a5c8006024440005e0800c91028f448002080002f16d380803608958910000c48004,
  0x80010d069d208036081181f0027cc804a080682d002a2082640801fe10d4288814a080dbad001aa4841e08003c7004e788054068160000e0c9bc6100000480340800c9d0785f4808c18de440060026df4008a080429100f25080520800af1009f24800c02748c00080800425031f4c8052081ee1b000300801451b798001c08000170e9160806608000dfd73724800c296d0c009e0800e7105be8080b4080855d000d5880463f675c003c3264240006082344300010880240806e030009c0822a08003c700b7ec80f6080045d05c78081840800b5d14abe8820a08057ef02f0dc81a008121b10008848018080102b07ecec802e6e2b48009812f338016e115e940010081cbc5000b948006080043f6ac02080123e9f34007408657b500022c80100802e2d00891c802008001d3012e3c80780900bc004c0a5f9c0006080cb87000ea080080802b7b020890801e0a851400480800fe901046c81300800cf10a113c8072,
  0x142698011c0a54c000180800445011ed0800c0800e2701c3b88004080756b000390801e01f9d400261c1a68005808001cd3c5208805a0827f35000654802c08045f500119c80c4080025105b28480a824b13c00f2080687100e0b080fc0802e9700f608802a080aceb0007cc8010082616b00030c803ea4e8e800303ba12800520800fad001dac802a02d8d0001e0806cfd0083c4813a080028d080037100f801000608058d500065c8094080760f0062dc81a6080002908000830cfb8100e284105c020c081cd6f0004fc81900217d4000e080c22f000ab880540afc400010080c3850004e080480800b9b08ba10802617d1540280081c645000e94819a0806b4101bb3080b8080130d007c20800c0800083047bc880180c0b2800180800133080019911d919004447f4a000280276f0002c0802681002ca8804e080064101847c808a3e2588001e0fde1c0036080bacb000da0804016c86000a40ae7e8001c,
  0x800265010644800c0800ffb1691ac82060874ed3000028804e0d07e40054081952b00031c80060c5c18000c0801f8504d3f08066417d6c001e128eb8000acd4514001e0800083080027717c2990008358f1800a806b438000c0295400244089e83d000078806c2ecfe0002c080082902c1e8800608fb9890000348022755a18004408001fd0214d08040084b6cb00003080da0802273038294801601e330008c08006f18174a8800a0800dcd0065dc8044080008b2f7b9c803c080051b1011bc80c01ca8fc002e1493580054080103d169ce0801e0e8a7c001408044510458fc8078344b3400040802417078f248032149720000a08010c129f334800201d2b800540f4de00060080206512fca080040efef805ea0800745002d34800a0800e4b133410803c21efb80006080132d1b3aa4804e080d321001ad0800608321b500027c801a0802f4b00c7d0801008073030002d0803c,
  0x403cfc000609f847300000880c60f2efc01240801b3b0fcda482a20812d2d0004f0813c08033070016388182db7874001c0217a400ce4ca0c0001c080a5530003a8802608003fb0cb8f48022080064d005f58808c08030d1045da080103dcd40002604a71400ba08006fd081d008078080a0790027d08006081316f00017c80580800a49002b7480905f8ac4004208001990bcdf0824e1f5754000c080050b0227a480e89cb16c02a62fd9600284353618004608026d5000d2c80b00811b400460801741001c20802c084321d00035880402d7548003808092c301121880220800b5d007be480180948ded00000c804e08044fb0043f880080352d8007009f498000e0872ca300002c801009ae840008080059301dcfc8048090a19500001480160800c891f1190803c19dce800800800653007288804e04225400ae080032b08004a300d36100ba082169b0000ac804646d9a00282,
  0x80032b03092480020800af3196a90801e0808105002a4480160800b570067088002080db8f0019c4800a0801b370a545080120800679008e74804208098290025c8801408004811852008168140390001008005e705ac90806e0961f0500001c804604d3b800140285800004027528002408018850fa35080060652d400021a516000f0100003dacab408034080028d047d488054080402b000390803807b940003008032090036e080f608008296f2ef4805e18a0c800b6080532300d6dc8244080159b2e1e5c835a085a95500009081040800c9500389880120968fc000401cd34005a0ded98001270457400120804c0f01fc20800811a770005401b908001c080002fc3cb70c21c080d5b5007878804e9a5144002c50689400a80878bb70000dc801e0813d51000208805a21992c003c120944000c01a434002a0828135000e208024080016102be58800a02be6c0008,
  0xd85a0017409ca68026610d3a4009c032adc000c1285c4002801ab8c0002082fa410009e8801cc879f0004e0805413002364800e50c6080018112738002a08013270247fc802208c883f00003080860809535001ce4800c02c254000c60208c00be05b998016408024dd0015d081da0a92ec00ac080395b00f18c80260b9a68000a06081c00424241a0000e08001f308001f706365d006a59c9d00002ab944c04f60801ca3158100806e13dfe40054080e4af0003048064041844000606e7a800b40864c000260803b5f00271c8010a1a42c008c083a07b00021480040415d40038080016f00a844803a07d070005a1245fc006608001c104a7f0804e02f7e4002a08035ef04e060804a0801df90146b480420802fcf05c248807e0e428c00cc038584012059af1401fc080032908003ad016fbd0594,
  0x800191080023b0a7f8d0576080564b0006088016080044f0074c4801e080022dad2080801a0df78c001608364270000608024963258002a06183c00200802e3f000c7c8010080077910cbcc80321c0540002e0800cf70523d480140809c5f0003ec8024080152501140481d40800b2d018ea480ca08017b9012c7881ce070aac00481ed5240042080132d148548810808020fb006eb8802c08000170d492080fa08016c3088bcc80e09c967400280800f0d00131480805aed44005ace1058017a080314b004994804808028bd011e5480ae6a3118005a03706c00d2039970000a0800347cabdd480620803929000428801c24dce0000c3e4a980002081d2010007fc803c0892cfb00007c806a086936500007881700801ecb07595880464a4984016e03531002c4080a5e9000d68801e0800313203c0480140503b4005a0802195000d308010382fb0001a08015052755848030950fd4011e,
  0x800aab019128801ec9cdd4005a080025f00dde8802008012bf074e48801c057e70003c080c3470006a8804e08004ff028e9c80120800a990469c880840800853023370801211e6ec000601b1e000621a56040058375b7c00540227c400120374a00014133898000c01ade00030585880009c683e88010846c9a8006a0800269234f6c80421c15e000501244c0016e08000b503e0bc82440800d69031e0c828a080a4750075f8811a0818757000b84801008000b30d557c8014080aca9000b8c800a080016f017d788018082cc65000a0880060517bc0048120c3c003c0800469010734804e46a0e8004208002f5088ee4803008029ab00f8c48098080661d00052c801e0e9a08003c13f7f000d80e876000280800923007cb0808a020fdc0060244464002c6b398c0024642e6c002e05b2c000f80802773036410807e,
  0x80004340bf0080080805f950162708078080018d10f00080060827c0700010c800601ec580072b5f7ec08ec080518900291c800e50c150008a0989a4004e0cbaa00010081205f000fc0805608001011790e480b408037f7001e14805208001670cd5a880380800b7b00bb288010080004792b728800e080f8dd000bb480042cd27c0006095c28002a080bf7b0092f480260826047000b48802e729e04001208478d90000a880120801ff3007044800c08003fd8c5d64805608000ad02d7c08006080470f0115f4800a08035c301e4e0803c080089b0d30c8800612816c0090086cac0146081800d000370813e080271900881c806a080010f267120801e100061100a34480080801877001264801608000897e5d488030080201100aba880780800dd50123a883c22b7584011474f84c0012c20de8000408000c71c0080801e0608f400249123e400720803afd065a788080779c78002808003550064c88048,
  0xa650000140806631000568800602a17c005a0802a9700579880be080baa3004b54807e080033b0171608002080890900271c804c19298400240822069000084818e080486d00146080e43f9788009008006b915644883e8a6183800ae0800a390c3b34800608000fb104b80805a08019c700242480860804c67000ac0800408010730161b88030038388000c080013d08001d300bac10026080475102420c80b408ddc400be080074b00447080ea1f0cbc00261d2610007020fa90002c08058f1000818802a2176cc0034082f77f0006b48024082a17b0000cc803e08001a502366880300809c7f0001788090080b915000148807ebe4f540052327918005c781a20020e0801d9f00132c8296539d28003a48809403ba080008903bf70802a080002910b714805608736df000050800408349150000488012080014b01c4ac803208014a10abf20801c08045e300fd98800208006470603dc80820804243002fa08030,
  0x80006b35d1f8800c080036d007680806621936c000e0ecfc8000a1a0574009c0800bf505e11c8224080089f02166482f408004a3007a74801e08022730072e080281f047000600360f000f0080038f6021f08024080015d185f8880661f661400421a44c800c80c7598000419df40007e1273a400060804879033588803802cd080034add7e0002409c25800564aec3400e2035d180036080017f013944801e0800371008280803605a89400a41abdec0006080904f0065c080242523b8007239b98c00fa35d4e0016e0629f4015e13e0c8024a08000a3080033501863d01f2080003d066ff0800684cfe40008242b34005a10b640006406aae8002604987c000460c51c00440802065001124805a08072b3001aa880a8080041b3a4be8803008c5a8009c04618000100634200030,
  0x1e81f0010e02022c0042080040f01e690801e0800c890031748072111690005408007cd2fc1488006082097b000b64801246ea6801ce080d4ab000174808c270424003a08018f5234f9080020800bcb4f4c5480609bea9c0022080510d003a38807e0812d87000bf4800c080ec1b0001148024238efc01d0082fe4900010c805a084a753000058815c080031301e500800a060c8401b607b18002820801e2500c33c800c080027709165c803038304c00680800d8504873c800408001011a11bc80ce084c90d00011080060837957000064807004c17c00c8082c4fb000304806008034370015bc80e218b7f0014601c5ac0262069b400018080002b9a97d080a8080004708002390ce641001e080317302be24802651f068003a08547ff0000548050080560b0294c4803c08efc4700001c80ba101a8801fe08004fd08006a1005625014a08005810078988006083a25b000104805e0828f810004208006021f84001e,
  0x198ec00784025d40106a350180062081c00300011c800c08015111879fc8004448c1400c09d6764016a6bc2f001f2080025f03675481f208006f7003d78800a41ad8c0032327bb0016808033ad00d3c0807c07c248000202bc1c000a,
]

theorem S0 : RSFrame.seg 52065249000000 52065249997382 0x410400000110500114000114100000414410014510504114000114110004414414114410504104000004510004410405155110504545400454510550514455451150555554515514515514554455555515555515514555550515555455115514555554414455555555455454555511555515514555551555554555551551515555415555551455515554555554555555455554554555554415155515555555555555551554555455555150514555455555515555554455555510515551554555515555514415555555555554555515555515515455554555555555414555514555555555515555555454414555555545555554555555554554454455551555554555555554415554515555515515554555555555555555555515554555515555555555555555554555554555555551555555555554515555515555555554555555515555555555555555555554555555555555555555555555555515555555554555555554515555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065248991808 0x0 D0 7562 = true := by decide +kernel

theorem F : RSFrame.finOK 52065249000000 52065250000000 52065249997382 0x410400000110500114000114100000414410014510504114000114110004414414114410504104000004510004410405155110504545400454510550514455451150555554515514515514554455555515555515514555550515555455115514555554414455555555455454555511555515514555551555554555551551515555415555551455515554555554555555455554554555554415155515555555555555551554555455555150514555455555515555554455555510515551554555515555514415555555555554555515555515515455554555555555414555514555555555515555555454414555555545555554555555554554454455551555554555555554415554515555515515554555555555555555555515554555515555555555555555554555554555555551555555555554515555515555555554555555515555555555555555555554555555555555555555555555555515555555554555555554515555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065249 * 1000000 ≤ n → n < 52065250 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065249000000 52065248991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065249 <= b) (hhi : b < 52065250) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065249 52065250 RSData.cov b hb hlo hhi
