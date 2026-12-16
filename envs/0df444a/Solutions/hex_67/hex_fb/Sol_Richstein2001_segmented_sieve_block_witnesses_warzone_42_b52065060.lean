-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065060
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:47.139196+00:00
-- url     : https://prove2.me/submissions/5ba3fa1a-bbb5-491a-b47c-bfb9ec048c90

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065060. Every even n in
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
  0x448004003405b0d4007a080011501bf68835a083990d00004482d00804e2b005bdc808e0805d7901ac8880180c694800020813b9500328c801c08000ef01175480980800c110337ac808e1000053125fa080c608006415d12cc802a0806ee9000540802608090fd000dfc803408020e3004a3480200253ac006a027a38005a08031b109aa4c80260800f59001808809008005bf007028801608001751ede9c811408000a7080037101b2c500c8080038f016d3c829408010b103fc1482aa310f9800de0197340042025698002a0d8fb4005c0804d59019bdc803a080134501003880080800c77006a1880280800277a4b2a88020081e143000328800a0800e1d0048248002a65500000409add93000018805408001a301c3b0802a18e5ec00260807f4300245080960802eb7022f7c80d808012c1089144800a080484700d4408072083f653000444801a080015105b61880069a195c004c0803b710014dc803008002f90f1bb4810a0801003097f10954c,
  0x8016c3184308806c08004bd07c410800208012b9375ee4802e080260f001b3080b608271490006d4806a0efa30000603e514009c080023931dcc481e2951a4802a0081ecb300074880582a53e8006e0800be100794c8256080028706531080ae08002cf00afbc80b0080986b00d0ac800ad340a000501d0ec0002a02f21c0088080006b04fa34803ca1766c000e043d68001601ec24003817b09c0004080035905c82c803008004c70ed84c804408001f3020f448142080790100ac6880b008309ef0004588010080178d009258811c0802ed30035808324c56008021a08005e7c7322480660b5728004405a37001ae543e04003003ab8400241f9c8c002c0800c6d0011ec8024117914001e080017500cd70801ed64f44004c05427c003001b30c001e08015f71334a0806e080440b0112cc802e1425d800260800359034114813c08008c3003ec48020,
  0x84b1e70003188008080004937b568800c0e7b200010080004f0342c080720806839016df480c608000e50649b08032080139d05af6480043b877c001a0807a4b000230801e68b924000c08027d102603c803a08000891c8a68821e0802a010027a480ca08004c7062418801e08258400060800b6f0285f0802022ef50000a08008330a4f64802a39784800ae08005ab002f648056080116f0039a0807e080832d00aa8c800a0a92900020021f10001c08000f104927880180b1bb8001a08006497aa044801e081ef25000668803a056d5400980800655002bfc80d05991b403e0a4a13c0252080745d00e3b0803a0198b40026080099b01cf7081080800cb91cd200804209ab499000014801e08000650e9d40805201b81c000201acc8007c0a84e000ae03f0b40002d91240004c1a79a800181cb9a8003c080aa59005100800e72028c008208029c30095a0809c,
  0x2def2400cc080b1e5001064810c08007793f45cc815e080151100bd5880780800c31064aa880340800ffb005a608038660fd0004606dac401703c86d4006402d90c007a08039eb008cc880ac32c7f000c608030cb0007bc8062080529700346080b80803929010ad0804e0800469458094802c8a6764001803727400ca08010c90071e881340800a7b00e9f080540abb275000008808a41650400d6d1680801bc29a3f00038080353b00484080287b9090003008005655a0510808a0800a9904e0fc817c3ab344000c080127d012fec809c085a86900004c8022050e50002a080084108cff4800e08538b5000100828608006df03263480e608009c74bc758801808021a111774880780e0378002a080080f3cdebc801608001c104993880062344140054022554005c080183727e18c828e100000d9db8008330787360000a0800a4900212480120808f2d005298800808004a902159880e8,
  0x8000a30800708110080089f11a6b08066223a140046049c38009008acefb00001882640d7eb0005c08001df009c2881ba041fac000e080048b00b18880b80ff1c8000808004e126c7f880b208145070004d4814c0800823100c34801608002690fef408074032908006408009eb0198f0801a27dd2c00220801b2f00b8f8802c1ce4c000c655715c00c00effe4001608025d9009fa8801a080152900134c80041f57440062080079d08007f7003009004c07c110003e0800dcd00706c80400cce64029408001190a271480720897a4d000048800e08001d304f6248052060048000e03919c0084080005902f6fc834008002410079d480f60611b8001a0806079001564806c080cce5001394800608000a707b40080220800251080051101095d00da0800f0700bf18801808131a10001d8801c1622a0001e080071305e6d4803208098c30059008006156004009c08793c70000ac80040540b40188,
  0x8004490d2d808026080006d03b34480303bacdc000ca1e924003c0ea31c003c04d56c002a0816f9d000958803c058d0000300800cf104af60803408071db000948808a08032e9001f2c801e0800551081588800c080011501179080300a8b10004e0816af9001c8c8002080092501eb908004041fb8004e08013d90495b4810208018c702f32882461d33ac007e10000a312486085960800c5b00ad9c80cc7ef83c0010080d159000bac802c080148d00ad24804c01af34001a0801b23001a988028db3318000e2050b4003cae254c001608005112c9e0880140a9e200070080032b08005e7004c81001401b298001e0800805003e74806408000df080010d011e4500447aeaa40066b1130000880553b000206e18b000480624a001e60813dc500091c808e0876dd500016880800e6db800a605ae04009208002d708002dd0057f90048c0282800700806b0f00bd188024,
  0x2ac580058081e99b000408801a08613450000a4802403c724004008000e30142ec8090132b0400149cfe8400700800cf10b240480240806d3f00021c805c0800e09467374837008014e70224dc8008068efc003c0803bc3002b34800a08000e30ca2d8806608000a31f2474806c080025f35e6d4803c08313270001a4800c171414001e0813e7700073880200328580042418cdc035422c18402080894f97000054804808003d706cef4801a0803cb500d0e880360e10c400c4081bdf700030c8044046dbc0070080018d08002c50390e5004a08086b30023a8801c080397d0057f08074080ece90023d8800a2548d400183eaf0c0012080015d025bc0800e080187d04250c801e0eb658010e08011630038d482100c473c003a0805bc90038b8800e8143640010080a17d003714806c080110b0104ac8036080af2b001c38805ab353ec03f80808a7900556c808208001d314ecb080e007d1700028,
  0x57a04015a083f80f000150803003dd70001a028954003408001e701cd048026afc298000a0800233009d5c8020070a6c001c0802507011784804a0800373100e888088023478000e08027ef002adc80661549f0005a080df3d00034480460d8150035a1f96140084080e2d3006f6c85d608002cf00adb8803c72d890000e30dec4001e02741800283c87180038081968006a080016703755480627f838000121d9b24002849f94400080800647010a9c804088338c00200803cbf01fe9480247686bc003073a05c0060081ba87000554802e080095f007b488066ca509c0056080217300130081540ec1180098080959b000c0880a008000c51324c880140802a6b012ac0802a0cd96ab000004803c09d4bc006a1346a0049e080130d0210fc824e0802b1308e0a8806408000e508002ef08a481000808000b508001e702ef3100180800e71021f408084,
  0x80465d0049bc8024093688300000c800608000e90641b8800208f47ad00002c800a080009503b25080420800bcf3b7a4480842fd83400626e1b20010e083715d00004484500609a4026e03f438005067d998002e05454c007811da14001eaf77600044080135727c5c8804008132d90004f8804e08009a97349ac800808000d36ff4f480600801a8900e764801e08000350800097096251004208003f5008f5c80040800a3d00858c801e4db4880024041be0002c080ac4500312880040802a130672c080420804e6700195c808a0800ce30062b880b6080067f00495480ea0800de50b765880ba080050b00425c810001ea8c004a081dd610008e0820e080028d02be6c80360800cfb043218801808c0e2f000018807a08042e30036c481380800cbb02134480d883834c018a0f37800062080037700f8d481d8080092b0083c4808408448250002048038135d1c00662de1f800be08005cb68ed4c801a08020ff024c58805a,
  0x80047f08fde880960803be100b74480ac080001f08002810c3f3d403e58197800ac08043eb0015f080560805b49009f4c80ac823524018808022db0010dc800a080080f00a278805608016eb053804800a8ea148003208009c760e6a48016396168032602a6bc000a9cdc38002a055cbc00c2080018d01b74080049f5e3800de080007f0a2d148026080028d080055d00629100be30acbc02d6080062b003258802c15c73000240808c390012288004080063d015c608006083575b0002648026080305b00bd088060112b88004006b1a800060804c67000a5c80b601b2b0005e0801e250029ac80900a2010300000c805603cff8001207c46c043808006cd022ab4810e3fe618008242e31c0062247b1000040431b800781175e800e60800a131f8734802e02f2b0002694e3d400484aefac014e6c6c48004a0816d7b00047c80104a6a540054,
  0x8196490003f4802a0800065067610809a0658d400720800043401ce8803cc7896000180800ae705f7f082ba4a7ff400a008009d900bf7c810208006ad00edd880602c12e8010808003470838c8807e02bb8401700803bd10036a48024757e4400060c7958001e08d6f4000608000537845b0810e0807f3d00094c800a0eb8c000180829123000330808a6d0d4c004408cc6f700001481300800611009504800e080881f0013b880780dbd7801aa023fec031214843000b40802beb00a0788058080345500d428802c726b60001c0801acf009b28800802b6b8002808044fb0420a88020080063d0339c8805208028bd0047ac80302decf4005a1369b0001208199030000fc80c204f6a8013608000e508ecbc80420609d800ba08206990000fc81d45257d4010a080084102e52880ac080097707e45080f2082cedf00036480ac083d95d0000cc80b413a8a400c2,
  0x57c6f00048083c761000300804456fc48001c08000b51e8f40868c0802923009db8805a08041e700935c802208023c90363f0802a0da0ac005a17a7c8004835f65800980813ddd0007d88094080021d2201408084080aa83003f7880380f6ec8001c08002f5007fb08006331c5c001e4a90b800ae0800a613add5480060803b8100eb20802c255548003c035dd000fa080002f08000950803c5003e08000a381c860802a2c197c00460438c0003c08000712ba448805008026ef01917880d208041bd01059480120258a001ae01bd8c00c008029c307b33c807416cea40412082582900007880fe0808b5700032c806c0c47cc0024253c9c001008128e1002bec80060813115000870800e01f10c006001a89c005a485c600016080014b00c12c80d83646a4005c0800d131564048022080727101969881943a32a0000c03bdf800e81a2248001a,
  0x80026b09a4e880020dd174003008001c927c554804e0800b65019cb8801e0801c2b000824800c080015d28fa3c800a0a33e0001408012c11683e8805826e3380050081c4890000b880240814f5d0000e08028084c387000030801e08008e90d725c80ba08021f100366080680800dc9150ad0801e08819050000ac804e1b7c780052080160700822c801e0802e570163f8807858f878001208021d702f58c801e9a4ec8005c0aa9900042080af6d007c4c80ac080002b08001b12d8fdd04c408394b10001c4801e080199300305081d8080001f08000290a2181002c0803e2f004a188052080017b024cfc80360450a8000606372c008004588c004208000bf08003d1021e19000408004630067808006a09ecc00d20801369010a1080ec0804e910002f8818408021411046d0802a08001c108001cf00ba550012081d591001878805610891c0006080031d5ccec080720801e9500257c803c0803d6f00d4a480122ac940001ec83c5c000c4b78c4002e,
  0x293ac00920a1960002408147e30010b8801608005a784e3ac803e26b55001fc1f1c28018c08000a706ace081140818f9b00013881ee0800b6f00df3c803c15b3840034080006d035d54800e0800295048ca0803a08001010c1e0c80c008023f90046ec806205829800a8087730f000028800ccc7fc000306022a000180802185001cf080d03744f00006230a54009807315400ac159f6c00084b0f1400040857d15000174803c0802d4901875c8062091d380376028ecc034e23f520001a081dbf300008c801ccadff400028230700040072f9000500802e3f01d0f0804e0800eed04120480580800125080036d0192e500c60b5ea8001408007e1053e708010733fb0000e019ff4002808007b50468cc8054084795d0001bc8062082ca800f008001bb017098800c0802e3906f8e082621879d402a84c8fac035815bcdc002a,
  0x800d8514be00802008045af025f40805201caf4001260f46800a80800c4100e62881761fb9640036046790002408044d70087f880940276600008463d9000fa080bb4f00021c83720843181000048830c080017b009ae080140a40dc1000008802e08015b500590480ba08030cb093f18800e64967c001808004811cb88c802403f53c00dc080137b03d41c806e9fcec00004386dd8004408009d9001810803605a31c001e01e808004c08014330112b0805a05733c000208214e10003b880826ac644004202db1002840800f5900176880100804223000378807a02428400306b73d400160800655054768808c0825181000410821c67b21800760807edf0006fc808c177d3c01aa08137530003e0807232437c004036669c006c0801bd90b7f0c800e0a63e801960802cb7044dcc80187c90ec00360827373000cc080188e95f00006,
  0x800851002128805a3978ac003008000c10d29748064cbdc0c0008634d3c00c43ea99c027c08008dd20d99c81980fea3c031802c31c00480800dab08295c803c025164003208006a10d4d108048080067f7f4600809c033f68001e080002f080031d1f2a850040082e32d00024c800e0800f2501efb0800a14d3fc002c14a754000cb42ad400042f237400020800ceb0f3f20804e9eddcc00720800d2b001a20801e08aa4ef00001c80702f4444009e0801271003fc883a208d854001c08006fd00e934803208128890000c8802208006b9bfd2948024ac641c01b80e0e8403240b6ee400ea0800641003d70804c0edb28002426bdd0001211acb400420801c090080b8803608038d500b55c801801f53c0038080bef3003b848022728ef80056080050b089ce480042c4f54003208b924500002080820798e4000202c888004c,
  0x800eb101eb348542080529d014470817e0801dd70a10f4804a0800251212420800408001e70713e8800e1f1674003c17506c00d00800047080009710638d00025829e0004c026c58002403ff00000808fcc7300001080100874b9f000150802c0634d8002e0c2ff4005c0806d0d00a03c80342de184002a08009a3001cf88026a122f4004e508fc0000a08010f3036b6480a20ffb5800ce0805d3d02a94c808408003b30e10648030080ed65002c5c815620fff803d208004450188d48448b7dd6400300375fc000c778c1400140853b4001e0808ec700c5d8805a0816e710001ac800601f2e80040080dd69000198804e14e14c0026c8a280001202d61c000c7f7fec0012d546a0001608019cf07b5ac80180805e210023ac8030029124007e08059750024488032158c6c0034080267b0010a4803608025070742b08132080045500369c8002,
  0x800fb3034614800c044b5c008c0832a670005a4800608002e7015338806408001a32e3dd0800808001859a270080282ffaf0001a080059909f1f4804eb2b9a0043e0830d610000ac800c08044f9002ef4801c08015bb0ccdd480183a5e34001e08254cf0001f8801e08072770035f4801e08006bb5a7890804232b8e4000c0800a3d01494c802c080065b00c4c480360a6d31300001080225dbc640024b12acc0132080028708226080da08013eb0869bc81de080050303999080f808052810033808046080899500020482180769b4018408070e500093c80b00fd5ec002e08002830800293023701003629a894002008001a3b5309c800a083bfcf0003c080802f87c0003c0800b5724dfe880b808005930070c8804224dd4c004245edf0003808068630037a08040083138b0001208050081190b000a40802818ba30001a0809bc500051480460801ec708d270800e0c737c00240917d6d000014818008016690cdf1c810c,
  0x80059931929c804808001b102cd3c8006080139f002328802a07176c006c08002e30714e4802676df50000408002ef0800397008929005a08016af09282c80120803c4f0004b0802a02abdc00200801aad00e24c801e064a80000a0800a31001b24800602a4e0003208002390301c48028c35604001e080002f4fd67081e8080009708001cf080fe10100080b9ad0002a0816208c4bd300006c801815510c01220832bcd0005d8802a0224240030081199b0000f4800c08006d37c0ffc801008099bf00065480185fe764006887e4440016081aff50000f0804e08064ab00036c80141ef584000c02411c0016080ae05000be881f40812f310010a082684c7a90001eab94bc00360801253008148800c0700b000140800655007bc8801c080013d482070801e05916c0050080319901fc9c800a0997800170080a3e70060e0816c080032b02e2d882ea1263bc003002fd1c002a19e7400016,
  0x126e4c044a08202fd0008e880b430318000147390880016080010f26847c803ea35130002e08005db00b34c816808360e30000b4807a081a3d1000bf080240a25dbb000008809a31af94000802173c000c0812dd30017cc8024081d9ff00041c803ca7e3ac00540801607004424800c08222a7000c7c80721e6de800660a486c00345d714c001e08802c7000108808c0805179011900802a2a5af4003c08014710ad7f480303b5fac008e05c53800e682daa4000618ea20001e08041ab0020448004470e5c0008080cef500025480baca0628009008006f7d3520883c012e8b8030008006ad06f928800408019c7005490808a34b81c006077b284001e0816fff001ce080426a1cac00140a0e7c00d20cd250001008016690022b0803209291400520806d25000ee8805c0801bef0021d0800a2e560c00180804c0700a2b48054,
  0x81e154001a080263b029c48802a080582b012424803408001070b78c48008080430f026ca4801e021260002e7f19640038080730d0052ac800608003d700ff2880541cd7a0003a08002650800305007b25005a0808dd300b3e8801208200470001a4803c08006d900bacc806c0805315000f6c800208007e175c4c0800a0801697006c84802a08018df0190088024093e90100003080c00a27b001880800241139880804608000b5060dd480a20416d00030080006d053f1080c001e750014408a15a30000a8827c082925500021084520801f670b8c04800c01ace4002a0805ebb0052c08006019834001c020dcc00389ff004002e0fb6d0002c02cc98004003205800140d9bb0001808018a70ab70080120800139080029302a74d000c601d54001248526000482ea03000582815e0003001f5000042081a8ff0005c481aa21af9800ae0805cc901470c802c080403f035404807c,
  0x19aabc0346082dd910002b8802a080025f02424c80240809bcb001a7c802c06f424004c08000a31dd68480720802905092778802c0800359012c8080360800ffd018b2c8012081378d000730803481af0800980ab3f80006d99d740030626674000a047e080066cbdc84003c0801afb01c9bc809008011e7026db48026080091d0b0ca880480830f8007c08016d30046e08320080403104a5a0825808008230306d0824a080510d0008f4813a0a5e16300000880e8251fe8002c080017b08003d1013e810010100002ba64fa08002032fa4005a080271900fab8801e0678dc000c08005952c7ed48010253b54002ad3ede000603e9e20001808007510083d0804e08000ad01f464802607842800341d9160003e080024b6cad44803a08002a10383108036080f8050000e48072080015b015d20813a080025753d41c812004b3ac037c0801af3000ef483a4cb59640024080a91b001aa48004,
  0x9868d800180807577010b98800c080328d00fc708028085558b0001208080080010fa0eda0802e0820a5500036c805cd3ec1c0054080116f01fb7480360800b2916af18804804b988001e0800115080013d2937f5002a080028d169948800c08021410013008022080a4930001d48038080856f00167c8036226ae0000a080150b001c1480027018b80066081470500022c802408003b908f7ec80161f44d800140800e75487ba0805a080fa990001cc82be068e30018408006c502b09880020363640048080061700f9bc8036c0b6f80046080004f04cbfc807e0afc2000140eca98005408017f3111ef080160804e5f000744804e24c708000e01efbc00163ffcc00038082fca700005080dc08000a7080020901fba900e008001b70a67088364033330000c1cca58005408000b5449550800608002331088348038096bd390000148030080a6930049048006073f480108080021dc94238800c080006d08002b308da410036,
  0x10ca5400060801d890052a08018080080f040370801c0804b250038b8804890dae800240800059115b60803e08bf9c003418ed0c00441c49cc002a0800fad60c86080060816a750000ac8048080025900689c805408008831078c4800aa20078001a32f8fc002a080003d0a0040800a0800d1f0027e4804e0800443005cd0802a0b604c004e08000b31800608068082956f000c5080060816103002134807608214910001388020365c68019008020e30699d881c20800be908145c82ca08002570419a0818cd3ccc8037e080bb61009a2c8008812f6c000c08002e702615c800606fd88001808012cd357aa8803005b8c8001e02251400120801e01034328800408003a10142e08018b30070002c0802e370065d8800c080004f08001df0986010004080109d045d98801a02fb2400c60801b2506cec8800c0800fd31d4fe080100800059468c00804408056ad007d48805208000951ed5fc82ca08000b508ff4080a4,
  0x8080410052d880f60803ca7057bd4839c08010932148a4801c080082103aeb480060800e7103018080ce02b79c002e081ff9d0001688012080364f0004a48002080074f00b8608012082e06700022c8018081af5f0001e4802e3cc090004a3874dc001608000838a6c3080360355ec00fe080454100c66880068179ac00e806bc4c000c07a91c005c409004008a04c528003a062a0c006c08094b50012cc80a27155480566cabbe4011822926c0236081391300331080060925e400067d91c8000408000b308001911dcaf1001208007570136ec8042401838000e080c3ef00553480647006ec007abc40b000240801b47089a588040080005908000bf0812890018024fa8003c080067f002f40801a080052f158ee4801021e88c0012081318006e02e8ac0004037d9400980808cad0029fc8046089478300004883a2080cde5000234800e02bfa8064e,
  0x8001bb080028101ae090032399704001808031c30051448012059fb0000c0805cbd00f958801608004251c611c801403daec00100800f292cd3b4800208003e508007bb0059c1000c0211b8005417fc80003408000c7080015b2dbec9001409d8500058af3440000e4a693c003015be0401c06b40fc01320518a000ec08064490006688072080080f26036c802e02cad800bc0a099001a405546803ea08002b310cffc800a01e5a0005a08c880f00003c805a0816da10019c8800e12ae040012277af80010080050b06445880180800e2106b80880380806f0d00305880180479a8001604d9ac00540234e4005a0800c77228600811aa60c5c00d41910b40030966cac01cc08249d1000f3c8026030820003408d2605000078801e17910c004e0800f4f00606080500800f07212c00800458f8d800061512e400540803c970004bc812e,
  0x8480d3000038803a0801565000e34802054b9cc001816504c00361a5228006072a6180004080181d2612108002080676f000344805a1d7ad80046059ab401040bfc3c036008005950133ac8036048268003a0800d0f001554802a0800373a5ccf0802608036cd006824848095a9f4003c043d2c002a0b2c48005e08005c900660c801e08086a7000600801e08023bf0a2654800e080bc1d000248800c080014b02ed90808808054df025f808066056cdc003c0800c910aac7c803208015410017d8809c09afa0000404f00800080674a8000a0800617010554800e089f22d000068802e08004a9005d848018084ffc0012080254f0026b880202314d8000a080005336b40c80a8170f4c00420818307001380810e75a59c00840815d7300102c8096080f5030000f0804a7ab86400f40a593c01c80a359c045c087ce401ec0e16fc0006,
  0x829e79000234806e0800dab004b70804208081b300eca4814e1db59000b04008d0003c32381800120802c090252148040030d44003c547a9400021a26a80012053abc0010080189d02e41c800c0800f6b13fc2c8050129b0c000a2e53d8003c0791d000f2080021d00d58c802e5ac33000c8265720016e02292402bc080425b00095480301a1b7c0014034dd40096b9df2801b4042ed0024608011270396fc80480807a11015e4c802a08b6800024080044f00d908801808008f9047d48801a080003b682b44804819d194004e0800bb90089f8803008712800600e22c800425e6654002208006df0126c08044081635b00026880060a70ec0016080151f00d200803008003f10091208020080035b0597e081680801b7f0337708220c81a50016e1c5804001808004a3038d5480180801c3d00e004801e03a5d80038,
  0x4abbcc005002f60c00160970c17000018843a080553d00dba4809c01acd40054082536700027480540801b4104b16480220800d130d0f088014080020b0800313007811004e0ef0740030080adf5000fc4803425cefc0104080021d0b719c822e08000f1015f0880101816c800420802fc3002ea48030058b54002a04f0b0007206d28400241c63bc00da08411970003b080520802197005e74801e080013902c790803c7ee208004804ca28009c08004eb63099082e4080179b001d4880402120e800740800b51022ee0801e0800617036dfc80520809a4b0029408018100002b2781f0803834c7e00046080a8e50016bc80202f464c008e08028970746e8803c0b49c000ba08064390134ac803e082fc99000130802a44fa74001cb2386c00020800017109e40801e11b3fc002e0800d3f0013388036080163d029a0c82122351a803e4080ce4d000730807c08263ad0006488096,
  0x80c2e300019080480781a0002e0800ae517178c800c08056ad02538c80c0080ded100020480f80801b9d0ee87c800a047ce8003c080c02f001d10801408071fb01a108801e082de2f00071c800a081a81b000bb8804aa9e6d4009a683730005008013ed294e50804819f6400066080045d014f4480343e2f1400241c5c3c0050064e740256100007f3a0cf882848ae59002ec080238f015a688084645db0006208e42cb00001480120800b2d0c728880ac08010af122af08018080015108001fd0865e10026a5be24000a082376b0000c080200801763047b0080580f0450000cbd2208001a080d8fb001d2480341f1d84004e080095f0069008048080247f000810800209d8d400f008002b3080035f00b7050022080038b018cd8811a0801b31005a3c81bcaa118c004e024600005c04f5e80072029564005e04726800509fe6180058080023334d4d8804a08b52c0010,
  0x6d911c00500801933000ecc803c10ff0c0036080285b000760801608026650042b4803003225c001e0800dc7002178803c08008dd42fde080422e85f400140588340258833384002208005930051c080300815e3b0010e08612039fcc00c6195d50001408001af3b6c488058080089f082a288002148a14002ec9a0f80006080490300dbb48012080bef3003588801e02a99c00300a2d8c004a08032cb060c8880540800e17004e508018be70c000060efc6c002416904c003c0816669000284801cb6d41401a6080035b0087b08064080010101cfc880b00806f61003458804e39deac0036080be930094408156080139d16e13c80064b831806700806fcd000828800c13b0f0002c96cf38002808079250002e88074080003d04a600803a74f064000c1410cc00120800815b6cd90800c0800dfd1d00888062027a3c001608001a3014208808c,
  0x316afc001e0800329005ba8809c081a9ed000e90802a0b721400640648fc000c3873fc003c18d7dc0030080332f002094802c081ea0d00028480220801609019ea8805a080064701a814801a104240004008002950a68c08072081357d0002ac805c08000ad034d5c809a08669dd000150807e080d7fb006bf482120809e87000f1083dc275508008a080122900f30c814a080161b078690800e03222400120cd1f0002a959af400b208004692f1a0880121e13ec00200802897000c2c803408165c7000624808008016eb01396c803008116fb00017c800a0801e0b00886880140814d3100041080580800f6b0029a0802076dea0002a081e4310010c4805a0470380250403ab800720801525013a648002080037105ee70803008008e100449080161a7bc400de0803c89007de882e408000b308000c70bac81022e02685400220816ef10019208060100fe0003220586400a208099bf0001e8806a,
  0xb7fd80056090990900001c80464cf0b0010a0869b8900008c804608023a700555082be080160f00c2648002080031d014a7080720a67ec003408005b3071d5481220802eb707bac0805808000c76f8670801a080009702df1c8046080a175000bd0801202d2640050094cbb500001c8010043bb40036092580009808001a300cbf081de2f073c0282080023907a190800e0ab484002a0804e53026de0804608006fb04077c8014189f5c002a01d9d8000a069a2c008c08285a7000134804802b81400180800f670ae284812c094c04100002c823e080210d05e6f8807a0804c730152bc805e08038e100448880180801e3d19dfb8806c08001333f2be0808a0800de71843148002080018d012c28800457e88000360800a97001ecc80540199bc002a08430eb000048803830054804b408000c701bb40818e08000c7014cec80060d2c98000c080007f036b008012080a06100ba1c8060081def10017e4806c,
  0x8010870318ac80fa080534b0355c88072080286700462c818804b49c03ba7e53c0007c08002cf00cca880480802719001428800c0803aa50106e080080c39b000340801ad505398882a808001070325a88060036a78000402b4700012081800d000a8c804e05f130000c081d159000168802c1833e0003a080f67f0009cc8024352e84000656e968004213860c00720fe370008a20d1bc00d20805ffb026a188030080003d0ed0a88044130450000408c1a4700004881920242c4009c116214000e0800d8d002e7080284002c0003258f3ac000402d18c000c0830bf900047480020853ccb0002d880e47548b000780800407011a80810c1dc11800200800dff001e288414080016f82fc008028527190000e0803d7b001fc48042080b26900047080249e08b8001e08eab750000148004744e9400143413ec00940801387038b8c8006,
  0x8003cb005be8800a08436c005629e2b8000c0803121001ea0801808029d70011b08010971fd000125f0e5c00a40800c2f5516b480d01cab74002a0800eb1013ad0801208a87c000c08006b9034cd4801239bd90004e722814002008001390800259019ce5004608009e301a0b880260c8c54006608000b5022970811808003a908aa20806208297df0001dc8124326d9c046808032cb000b6482ee111b28000e09b637d00001c80300800e5d10d3e4805a0800115130088801e0800d2d02998c801208017bf001498800a082b88300059480020222400066080062f32f40480b2080005308000c50618f100200a15d00024351028000a0485ac003c962f6400ae08001754f086080320806c55017ac48012080481d0331a88034080079d057db0805008148d50003b0817408012731bebb880360800355018f94801e0293800006080014b0194a4801007560c0072061dd0006c080224b00aff8803e,
  0x8001eb008f08807008006a11344a88008080026908d548800608000610430ac809a080004308000e5070159003c08000954f7520801e095034005408056750005f4806e085e0210000e080480828ae3000130833008089f5001bd081680801733000aa08046aef204006c080966500095480385a89b400240abe14005a163ff000840801393001238803a08f6e8f00003c808a080009d01f3808086c7573c00580800047080010f04194d006602c59800501936b800d201ec8c001c0800851226b5480800803029000e3c804c08049d30004148062c951a000ac0800b5d046ff880120800101012ccc81920808bbb000a808108aa547004924fb75c0074177d7c00180804643005ffc804236c410002ea3ef6c00080804e790009f4803601e2d8001208007cd002d8c801808028c10502f48090080aa3500031c801ea0e058007808013ff00158880ae080013701e9dc806008140590000bc8018082442500011c805a,
  0x802665005d1c813c08028030064d4826a08056ff001470844a2a501c005004d7c402140800a490182348060082930900015c80240386dc00265f70e00024d08b480034019f50003233a05400120b805800ae047074002a080003b080007f1f0f890064080018d0bfd908038080263f05140080e4081f13b0001788004087cf0005032a6b00012959aac0036144700005459e198001008407a5000288800608034c901ec6c801e06ff90002008011d704dab080420d546401000e01540014080332b011f3c806a080085d005910801808000b5ae3c00804a08037a300241480641c6374012e0370780186080074b3f451c816c08000ad0538d4806e01a408006a098ea40332080855d00295080229a263c002008e0b5b000034802e080007f08000970e56510020080134909b570801008001c9023c7080240802d71021708805a080214100480c80620800ae57311708024,
  0x80031300612c80380800d2b23a97480120800c2f001e88800c080073700c940801c0cd0980038080009708001eb040149001c0800d8d0017a080c608036bb02754c80127e0ab0003c3d9428001e0912fc001e080260f0bea4080a41b2e18004e08000c5080010d012c150072053e48001c08008150219c080120826ddf0000b4809e0723e0004605034c0002080a5a700bbd0801c4a6f58016a33e30c010c0810fd90012e4822a0803bb70089d882380ae2b8013a08000b3080017b021fbd005e08006fdcff2e880de08023c50008ac804802939400c808004bd026b7c801c080a4e100198c80020667a0004608016090015e4803808002f9893584804c08009e35d3d14804208002b304ada8800e080412100086c80100800655125afc800e03b770000a098644f00000c80920c2df8000a080015ba85cdc80e00809ca300016c805a08005db00269080301bdbd000120801ba7112eac80160896d5b0000c0803801c630005a,
  0x3963d80020755b180078080123100159880362f5a74006a0804adb006348802603c0ac00fa0800751004c3880d4c87ec002560800295093d2c80aa04a8c0000a081ca470002f48042080036d004ed8803c08000df913dd0800208002330b8484800a08001990362b8801e080341b012f848504080080f0c801c8006af6428000c0763500050220d5000067129940040080028100dbcc8024080a553001dac818208004bd08006bb005859002423497000180800c730ed34080461ca514002611ad88003a0800e173b1ec4804408819a300007c80e808003cb0fb00480de3031e00048080095f012090805414d5b800240800035056ca0803c080020b06c3a88014082e52f000ac080120811327000364800606511000420395b40108725e7c02860802327038670801a080020b026b9c805a0837387000398803408001f70517e0808c08001c90c1bc881c0080011b0141188230910ca8005e,
  0x22d59c00400938aa500000c8122081f3eb00107881ec048d0000780800a9f001a9080400800709960390804208017c900e844801202eff8000c0ae1500078026520008c08005650084f8802a0800af3002984801208000bf0184708028080082301a400801201ab2c00603803040042080de5b0019c8802a08124bd0018cc801e386b6800662019fc022449731400e80803995015ccc823008010a500119c801e0806073000f68802e2884bc006207f138007c08001c95c9070808a08010f14529dc80a852184400c211ce18003408003c7873f60818c080012500c82880ae0d9c2c0014335e940030a223140048080026b0800281024f8d000a01a5800056080366d00cb0c805a082784d0000a0801c080152b003018803208009a37332348042080025100e000809009a82001268599fc0268071cf400ec08345f500004c807808005cb09781c809c04e91c0016,
  0x16c794011a080075540cd5880ea59d7bc03c0233094046e04ae68009608007c9008f648030080d16900021c80320d5c28000c022870003a4f8d140014351efc005a08003e5037a00800408043c70253688032860bcc005a14c92000540806641001ee8800a129534002c080fbb100016c800c05f8640010080033d01e74480440803d3702f4ac810806a2c4025008006231bbba48276081c77100015080427fec0c004e080e16d0006f0801a238b34022c080ceed00128480d4081b973001f6480a808016cf08ee7c80126129c8002a0809b9500571c80760379f8000620c61c00241b35dc004e080d2fd00760880783d22b800140802a6508ea608048173f9000580800f43001320800256b90400220800b89039d9881dc08022310073a081da080048b172bac804e0913d00016166074008a0801237001cb0801e0805e3900036c805c,
  0x800abd45b24480e402b65c004208007bba03938801208012970475bc80080d942c001201f1e000060800eed06633480122b03d0000a1f1064006e080067901d8c0802403db9800105864280026080165503cf7c8006080078b0b9c00801e1dab5c009c0802da9004324821008005ab01243c81b60843d5700050081080c685002d6080096b66308c81b04b209c003c083d523000274800c039ff4002408000c50c466c802211a8b8005408007614190a0801e0806f3d019d94802a47e050005408002f50287288018021ac80036080019908001b70f5635001e08018d70081f08048080049d004c80803608003f1018cb48036044bf80024083b03f000360800e0236ec000a2336d0000808003f5015fe0800a08000f103cfb4804a1fee680072080454100d10c800c47dac40046254310006608140110000fc8006078af80084825870001e0c600c000c,
  0x8e0bd8016a0803d1b0234ac80420813a3f00046080041e33a8001e3bc2a400120970080038115588005e080e8ed000cfc837208043070010c88018047628004a0800b03054d84811e15e8680084080042712f2a0803e0801b3b0388e4807669f4380008080194901afa8802a080863901223c802a12d780001e081341d0005a480245254dc003408003597f6ee4808c353324010c08001c9080024101cb3d032a10da900002082a5b30003348054081a93f00009480460807f4b014c8880140801a7b02ed508024080074f0cb40880188b0d68001c080015d022200804408d1e3d0000288054080028100d45080060ab43c00549b15bc0018080319906d03480482aa904005208182b70000a883a8094668005613a3a4001008096a1000ce4800208007f70232788076084ed670000b48008136dec000a0673c800200802947003188802224f45c00ba080024b274c508186,
  0x801ee30a5cec802802def403320800f590015b880b40800061198ca0805808002811a30708024080560f006a98800e080a1c500272c80240f5f0c005e20e188004202949c0074080af13000c1c80de080009711a22080100802d4302c1c080740800c9d00a768802e2d4bb4003e0800ab5013a8080940b95c800a808008dd01b768824608211b1000e4c80d46e3e54013c08001df080026b07143d00ce356840005808000a30178b080e4081285d0012488080080746b00422880361a517401900800a9900186c80ec4bea8c002208002cf4ab9e0801208006835970548018080ae49000324803208013f30062d8801e08024b501d5f480060800779016c60812008007c31d846080e8080026592c7f08018080fc9b0043e0805609c64400704ab23c0026065608001c080319101809080747cce88001e08142b10000d48058839a2400201c10bc016808071590125cc802e0802c390006908044028e580388,
  0x815aeb000124804c424974003e052268000608005c9418abc804631d9d0003808015c100a12080b4080033b00899880824a631c015228b37000ac0c241800140becf0001c08011a1005aa8802a9ca3a4004a0a1326f000010800a01e75c001ac63e380030080023b1d0bd88088080123100655880ea080022327462c83a20800d031192e0802602fbfc00b8081bcf5000f8482ca0800871005850801808020ff02d4e0801a2ad0540066080030106a5e0805a097d2400160804faf0093008056094744002460ab64001015534c00024555280012080358d00800c8034898f5c00260800b9300a0f08126087384700012480b8080006108005bf038545003217771000ae080643900076480ac08009711d8ca4806e19d6200046080115f15de24803c0868f7100011481220800529112378816c080021d0414c0800c0435a800201ef6f8005208003730953c48044,
  0x800a5700f9548018688c5c000cad541c000815550c00be069300001a11ec04004e022070022c080864d00073880740801a2108c750800a0801cf901b564801e08000e5026a60803ccb2a58003803ea58001277f0a4029808044bd047fac805648c118000c491420000c08001b1771308808408002a16266808150080325d000e6080b25113bc000205a0c800ee0e8a7c0086100017b054b90805849caa0002c108398001008006470318a880cc675810001a9b87140046a5b6d0011a0ac14c026408018fd011604800606fd38002608320150004f4801e080213515e380803c08013490e1bd88024080055d0764c080c40224e800ae080155f141dd4802c080033708005d500554d000a08006c501c5f0807e08091c100c4bc800812aa9c0078080082709d07c80a8091556100001481ae02a0a8017c080074ba9d5d08078080013d5f01e08072,
  0x6bb1f002506b66d00024080006d08000d3031f39002a057b4c000208003df003e90801889dd000016080471700bd9c80180800463078a5c802c0ca2d400161f266000660800059bbb9848014081eab500043c803c0809e6f0003c48042306c10002a0a069d70000148472080042500658882ea76f6b4000a0803daf0065d080320486dc000608006fb187720803a05d77400d208008696cdd58803202282c002208000f13c68a080600eeda000062b68b4007e080009d05c238800c080010f51b4008030159d2000c25097dc00cc0b824c00100b92a4002c080315d00677c800408064c9006474801207d460012208021e901fc8480403187bc0050080c9b500013c80782aa93c00b2083392f0001f8839e395edc00160800b111ffa40803e080169f000a4c80340802683001bfc807e0800139019aa081c208000e50821f480f2c69c28004e223c4c0004,
  0x800511010c64801c04734c002003bc74000a08000c508001e71d6aa9006e025b64004208001bb01ba188090051ad8001008f0503000018803237a5fc00280801475000c0c805c69114400120808f2d0017c880ba1762dc008a54f23005460801d1b04f3b481060806db70011b8801eceb374002c0803d2d03cde4800c08bb1b30000148094080fa21001adc8150080096b02411480a425174c000c080063d005b04801608001913317e880020a24e4000a08299350003008014086f6800400804bcb000948803e9754b400180800c2500181480400800fa33b29d48066080001d468de08030080049324e40080721658c40060080029500f62480020800443004b288052080065b010884807e0800fb5003e28801808a57690000188008080fc41001568804e21f92c000445af5c00fc080048b03a17c842edae78001021ff15c001c0818f0500029480180776f40074080022d00727480de,
  0x80fb0f00216c807e0800883001db880600802965003768805008020770105e8800408046390034b08018080026b065880802406aed8002c0802a8b0053e08028408330000201bf7c003c0806c2b009a64804608006d9183ca8803832c788001c101e20005c080136d002cd88192916da4009c05f6bc00060803e2900044080060808c7b00274c80460801a51132c48802a57ca5c001415a654000a076578006e0dab1c001032d05400f0252b4c0036d0ea50003c08051a10003188078080003b08006c505dee900266c32fc009408003fb08004fd006565004808073e5004f748036080085f0025688012929ea4000c49902c009c080e0f300012c84f492e02401783bf96400920800665006dd880ead2d0b400060800c890112d8801e08df2c5000014805201bb28004208fc7c000c0801d09001c5c80209598fc000a965298002006fef80012,
  0x4d54400080249a4001802a04c002a080b8550001d880129d4bb400240800ceb004654806002f89c0136705f600038236b3000340844ad1000048814c0ed55007380800b6f03d580802e0849f030002dc800e68ecb8006a080062319a454800c080904f00021c80182acaa4005a041ad8001a05cb34000a08007379ebfb0800e1620440012080d0a30008b08034080040f0bfef8800608006fb189ad4800e09e86000540804a5d001a9880402718180014081ad490000b080160a7de400ba080406700735080122362ec0054080003b05421c80240803e4100063c802a2e7d18007208025d9002334803203c68000400802239004200808408017f3000f7880e4081fc27000150801e095c12b00000c800c0800049080006105abf5003e080824f001120802802ff1000b60836887000044807e08031db011a5880b802b398051e0801979000b448234080348100203c8040,
  0x5b8fc013e23b69803c008002510189a8827c08031ed00d080800e08004d50050a4804848964c0064ac51ec010a0816d270002a8805e080013308b7dc8042021e58002c4e6260001e081292f00068c803a0c5550000204549c001208002658bef38801c080110b004fb080620800d79001444800a080ffc700058880321e9644005203a2f0002c04d4980036080f679002564801e08001330323b080ba0801f670ab64c80640823a430004a4800808004c10c826480121000011cf7600c0ae0336ec0006023ed8001e0803bf50162c4803608002513526d080280298200042080001d080023b084ef506900800f59002e2c808cc4831c001c1f4724005a0801a2117e518801e080055d02c24480484718dc00081931bc00720ae958004e080283d00152c803a68e1b8002c080065b194c5080e41111d80076214f2c000629c2b00008080361100da00803a,
  0x9f3264009c0f8e4400300897de300008482d60800ad90d06088018686f58000e021cd400300911641000014804e9a11a000640802a1d000738803e080239500079480220636d8007e0802089000fb480320247e800580801421058d88800608173d500009c804467ec440006dbd9d8004202b9fc0036927ba800484de568004608000b50229d4804a1d99980004080719500a9808056bdab9400540213ec002837bef4019e08011c50661e081a6080018501117481e09b329c0210057ba40174081d75f00021480100dd34c00800807dbf015ed480b8087504003e0e1680001c0804bb30028f8802a080c88f000144805405f10c007862af9c00060805aa9007290801a0803217004a24804e333680000c08003550464d8802a080161b00d6e4806a0800a9900abc080180dc83000d208016d907266c806e08034ff00df30808e,
  0xc57d80002082d00100034c801c0800c5f0016bc80020800b9b0015c880e83487980062087e5230000d4813208093950038c0841e08036610219cc815c080063d00297c804e08cd579000030814a0803653000444805608074dd009d9080120921c4004e080003b080091d03e351000c08601cd00012880060803143005ccc8010080051504c3d480142ef21c00301ce82c003405cacc003c080153700a6d4803608b191f000018801a080019937a164804656adc8003c08148d3002a6080d80802a25016710813a0800fef027e2c82c4091c6c500004c812a0800293005be0802c0801795008f18801c080bd35000210800808002d70abf40802208005b303468c809e4d93c0000c08024fb0008a881e601b1ac01d4080788b00023c80700425f400302a04bc0002080023301577080762e454400183237e400660800b5100229880aeb5290c000c0aa9c40018080417b003a44800605b7e80008632d58002e,
  0x801ec500615c805c08172b70002e4801c39458400200831a5900008c8066080690d0090708030080008908001e708f4d1000a080c97d006fcc80e00800209080020b02927d010ebd12a00078088c90005434dcc80216090d9c001662a5d0000e080b8b700605c8070080253d001be48084080985100057c82ae1f201001da0805b490021bc80d01e846c004a0809023000bd8800a08000e504e98480320813e0d0013d080040800bdd009258800e120be4003a042d380108251898009008065530004f884589948c80016080028303a3bc8098080094d0195ec800a080d9910001c880440807877000e80800a0809bbd00123c80060801d231840e0805408044db03a75880020800aa90100b4801e0809a4f006ea881a20819afb00044480ba27624000142f5d680006483b3c001e0800fd900305080300800463005350804e4f0dbc007c3c45cc0036622d10004a0810a8300013c8076081224d000a50803c,
  0x4491404ae08012b5005370802c08023b108cdb880220848b4500008480020800de50023f080ac0804f6d0005b880200801f75006938801218d58c0010080047f0044c4802a86f880005a16128c004a0801fbb112f1880040800fbb08edd0814a080bac1003e04800e0812e4700038080c4180000b1fb678800e1a876c00600801c190039ec802ebfa84000440800f7f0189f880101acb68017c08005991a93e08006081776100034c80b83dbd2c00360805dc7000be8805602b1fc002808024c5000bdc80204e046c00900800f53002a7480ee08001a3008a0082f42cc4d8001a084a0bd00005c8024061ea4004602c1f0000e1b0b6c006a0e3ee0005401d4780096080d89100078c815c044d3c01ec0800337080033b01a10d022e2be96000240800c3100dab8800e02149c0016070a10000e0fb954003c141c44000c0838c770000dc801203a400000a,
  0x8c1d53000034807e0800815061750808893ac2000389cfd10001e08006650624bc80840800e1d002da4835e0884b09000030812808001af080055d00fbe101b6085b340016080005995a85880320800d3d2e5e8c804804c0940154c650c4001e0345900008b1ec20003a050f7c00020800e8712c398804e088f0c000608009a30ede00803a080c6cb003894810e02703000124a487c000c58dc1c003e3f9ad8005a0c2133f000004801c084a0ed0003b4803cb2f1340044080189d0cbd7c800404e3e402f635be3800c4080328d00ee508056081b389000964811834823401bc87ee44006008057d300207c80060817d23000c3080140ff118001208178a30002ec80040801bd71cc1648026080063d24be90801808000533ab8e08006080035502bd54803a373fe000327feac4000c1dc98c00520759c0002608006fb02b37c80e80800f29015444817c,
  0x1e31d8021679ee6c025203389801800817d2b0016e88016080505300e5d4813e0802185020610801a0802c6900556c80040800c91042c6c800c9d9044001e0802d89053e208006042b94002c0800305049f6c804c0810ba9003a5c80e6080235101f658803008936a90000688072238e6400280800bcb0016ec80120800d21279de0803e297ac4003a080612d000690806e080006707b1248072a3fe10007e9b1004005e08167890011e88078029e380050080004f08004b103c9b900b2bcf9dc050a31983002be11ffdc001a081fdd1000140803a08008bd02ebcc80060800f67001440806e7f67e400360805afb0004a88004a3d85000240312d8002c083040900079080e2cda7240014082b021000644805ab00890000c2316f8003a0800935001b9c80540800fb3001b24800806c7dc001e60ef50001e071a5c000a28eba000089ee8700072,
  0x86946d0000e480421d8c080024082b90004e15762c000610af580032035dec000a0812eb3000930819452bb7800400800e6b00f648802007fb68007e20d1cc00340802c9f003fb4813408292330002e4804608001cf08002e7016ad104dc0803bd70011388024083c4090000508072080000b7c1fbc805805e01400500802fa50013cc804c08e4203000024800c080119b0c6624803008118fd003f9c804a0801741014158806c4c39c00004757b48002c080096b66a2a08004089d7b9000018800608056f30149dc80480800107044cdc80aa22c478003408002770558008080d3c700004808144c1000c7083f0080017f02e310801608006ad039654801e08002d7b83ba8817c084ca7d00007080b2675174000e021b300040080026503fff08042034b9c00c819c90c00a0080095501473c80e4047f6400200800dff02d9048054746a7c0046080035504c26080240313c80038,
  0x804729015bf4800608000bf080013d09e071005036c950002a0815c8b002cb4800c0220dc0010080224b05d80480ae0800779aed2788062080335b00b1ac80780c7e2c03d00800a13d566e4801e2e83d8002a025fbc0072080157f028e0080d80944d0004a0800c910a6ef4803c0800773020bb4800408000df06ad1c802408027c1000684802c083b861000164800414b83c002626f9a8001c0830f0d000210835408002f9006978817608a45f70000c4800408003cb00f1bc80060800e8f0039d8805a08107f9003e7c80120801da70009f080260800c2f09b0b4800c089e8fd00001c801ea74dd0000c7d85b800420801d990035848066177b7800105853d80072025b240056082771b000538801808000b507c7a8821c035090017209bb17d00000c8078081890d000204807a0cafb801e6020b84018a0841e430000d8809c2b9710006808009eb05e040805405433800040814b000ba,
  0xfe0e400a805abec005808017b31ce8dc809608021e90011d080540816aff000d68802c0875a390000b0804008001b708001bb00b9710134405b7801740800137054700800c0803c11002e78801c08003730e6e50801e080149f1af1848062081e527000f50802208a0bf1000084807808080e70002f481aa08009431031288120080061f0126a8803c0859c2f000090806e0a835c00dc31b9e4025e057d20006e0374bc00060800125015158800a08000494fb834805c0800305062edc802408017e1007dcc802407caa4009c0d271c0012430b8000180808bf700031080dc0804045000c488014080002f080016f075131003a080078b6ae03c8108095488f00000c83960603c0003808005d10f6170806608000ad0155cc8046080041b9b3b38803c08002a108004c100ac8100cc45a338009e0451fc00127578f8001616a84401dc080134f01348c807e2eae8801140818a7500028080ae0800c9d0e1f9480400ffda40024,
  0x802a890089b8800208006cd825ba480227e147000120821d51000c24801e080642b00dfb0827208027770087748306080f9fd005420801207bfd4003408b3cd5000024802078575c001cce172c00780813f870012b48002080bef9001d0880100839280032158d1c0082af51e001521b511400701198ec011a08adde90000188020d6ad6800100805c330034f880300815f7f00055880920b03e4001e0902a8004c11a7b000440819ec5000928804606dcbc010808002d70a4e7483300806053006ec4824e299210002e08035510070ec802608003b30589d8805a0be743700000480a28e0f1000180c2140005208000c105b5cc8050081124f000adc80340800d033a8cb48006c84fa8001a0802e9d00575c803cbcfe24011e08001df06306082d20800b3f00388c8010080e2cd00020480020803fdd001478800c06a1c00028037b300030356d30004a,
  0x80a3d500a2e4802a0cdf68000808046a9000578805808018ad001a5880140800f7f0030a08048b51cb001200803a4b013690812c1d307800f408006a3005f70800612579c00840801525003e1c800c08003b3041274803e18f39800060802f4d033dc4803c08017d500d6248058cd30ec003208002ef09c7d080840953f80054087ce3500002080ba08014a12861448012020b7800fa86978400fc27584400360b4ab0001e082ebd7000204808605795800dc0f8b5002ea0385e40012187738001613f50c003208022f7007628801008001a301e8e880180800329021738803c08089fb0070e0809c08000430aac588032080227301834480900809e5f00daa480ea082595d000130828c2dd9f8001408e66e300005080040800137015348802605a89c003c0a8e8c014808073c1000d5c80545d10bc002408000e50d80cc800c06692400b608004d500dc408004,
  0x1b2288001e68cccc0048080d015002d64800c34a8ac00760800455007c3881da0812373001bfc80c206326000100801a030123c0801a0802ddf033b6c800c081aaad000844801c08005a704581c801208008338a35e883380842467000038802e08019ab000a74801a19445800600804a030014c880c60bab2030000048126080254300db80806408004250800649003589029c0800283a8ea80801208032cf0026cc805e0801ca502b26080022d8464001808faba300004480100800151010ac4801808006fd7dda8c802c08000c5109504804e7293b8000a080b087000e4c80b40801bd10a2ef480180801675000dec80060801aff1756b080080813625002960807008000a301ab80828e0800f0700b1b4800608001af08007550091c9005c07a5a000060801d9f00988480240803ebf00606480d80807d3f01025c801c0209c4005c05fb5400e45974fc06400e2044000c041dfc000c3b673c003c92e61400021016f8002e,
  0xd7070000e13891c009a988680001e080061fc68bd480300a620c001e280000563b718804a0be9047000004803a0800dc701dee080140802c230087f8803c021b0000062e531c06e20800ce30a50f080140807e6b00ee488058080022300da88803e08011a715ae64803c0fc6d40066080040f0df5b8800a0802c6900126c801e01c0f80044036c4000343646680014081104d00017080ba0800dff17d9c4802e06a020002408166bd0016f8800e145e0400220800043041ef880607b8bc8013a338a7c0018080023b03dc9c808803c02400200628cc01920801b470021e081ae0802a2f000714812e7891580448059f88001808f3e0500001880180803fbf0026888098049138000c08002e3011bd0802e080067f003e348038b11384002408003fb01a39c805e08001d30176a0804e08034f10322ec801e0803a15003be8801a08001b70359d4800a08005ab6a9800808c,
  0x808658004e0801d7500371c80189ed9040024080031d005d94803408000b508002dd0d2565004a5d4498001208000e5066f14800608165bf001f28805a0f4f9400540801885000b5c8058bf3d6c000ec515b00058080060d7eef4080140800a5717fb1887800800445041b88801c114720003c0801f750503e88048238fc80026080955d000974801210f26800ac0800e6b0a70d080120b82e4008c08802ab00001c80221a6bb000420c537c003608000ef08000f10181e1001a0801aff00091c802825235400b608056ad0225b0801208006d301498c80360800d69003c20804c0821e0b000798805c08152d7000370807890cfe0005208098c300dc44800208002e301b8488004085134f000030800620ee0c003c03cd2c044a2accd800b06cc188005478641001ce01d8ac00d6080210d04f608802c473750006a03bd54007a08ca2a3000028806c389b100100,
  0x8003294309e0800e0800293008ecc80360c19e800520572c400c003684c001a0a84000010080015d013f20800608006fd92ba9480b608009fd0047988024080035b0657a080280805e1b000510803e1b874400d00b15f4003e0ccf380046b953d4005a081f303000528809802f5d8001c080094d0028508048363c00000662dfb40002080a28900127080780800139b79d0080c0080580d00058084da125d1c00460828e610006c0841408002d7817bd8800c0800049228300800c081c861000a08802608019db0108ec807008003350072fc80420800ed1014d18800e092c44000c080039700fd6c80420807a1b0048808022080517900a044801808085f9015534800608001cd1fec0080443834c8001c080008b01d4c0803208052db0120ac800a080159b0021488026063af4002e0a752000d86f0090000814416000461ef8f400320d6670000a0800551858f6c8002,
  0x3c22d400aa07315000b42493c800e80aab680062060a34001008009f70097bc801408004fd08005cb0071b5002407e5a40112082d05900006080125235e400f2080017501485884c0027858000c0802c09003cc08050886ae000820800b29013b0c8024629cac00fe080017f07e2f8800c019c4000060806ff501589c801807cbbc003c53f4d4002e08000653ad4f0803616e87c005a0800e7101305080420243240014080149f0092548028080023b00e1b4802a04eb4000480804409004a70800e1c3604005404b86c000a08a0a3f0000188026080161509f77c801e2343d0001cc7eee8000c43d2800012080029336c564800e080a63d0004c08012d48f3c000a08419cb000078803608010c11e0c3c80e60806f1101e3d0809008087cb001430808208164a700135c806e0803bb9000470802251b8d4042608004cf004bc0821234679c011e,
  0x80049d02922080020805f9501d974800608014e700a99080160803d730003fc804a08001df37d6508078080394100086080d808003fb004790800402ad380054625800001a42b3e400c608003970e224080283e6c100038027580002204f7ac001208006a1861528802608004452140ac809c22545400ae07ff78018a0800d81025e6c81820800c9102dfe0844208003cb094e24800c08003a104b30c80181a5c140018082261f00009c81ee0fa468004e200000567c4e4804608005950320a0801e0802ea501a9648002334a60001c080010f01bcd88014058480001808092990048b0809a08072f500cdec800608000ef018270801a083c840072080010712fb9880d04bcf7801a00802e970007d880c00802db308e5f880ac0801dd7000cc080b405da0802c6098fb400581a250c000e7bfc80003a6b8b6c001a6a27e8002a05f014000a0bd15000c6,
  0x8045410066d880183d3008003c08000b51f9b00802a0800c9d00132c806c080024b0062c4803c0824a330009cc8026233b10002a11fa64003008037df05f0b4804e0812fc10001c08036080b107009ae4808e8c6f5800600f7a5801da08005fb20f76c81bc01e8dc0078080009d2014a480d212688803bc085d26500004080542c910800420bbfb4007e0f66f8000c082364d0008008028057270000808041590012208040080ccd1002520801a08003f1371dc480180800e9501063c800408112a900014480200303a400900807901003eec80640657b40146080057701360080840807c810053388184080317f00dc50801e2ae4b4000c08042cb0112bc804e08000fb1f1d00836008026b30158408234080250103c828803ea1e564007265c6a8007208034d3001d0c80480816e4100224c806c0aa43400b401b004001e080307d0013e88004103680001a0837f3d00004c8016,
  0x85e5850001f8801a1764c4001e08007e1666ce8801008002691b1f38806e080075101c984800471438400cc0800e71001c148030087f3c002a9ee128001e1c671c01344191dc00be08009d9087f7880980800b8900e55882320802c410adf7c80a821d9740012080004f08000bf101581017c080025f06f33880360a12b400103069fc000e0a102000181b2630005408014330f4508802e02cf7c01860733e00048080016f053d90805c64b688006c0810d2d000280800a0877d7d00003c80320801d9f0007a88012081435d0001b4802a0f839000cc0800e87006b18802e9d263c0072030648000e501d5400180802527005614800681aea0003625334c0030591f8c00d6ad656802e40884bdb00002080f00800047120a40821a080387d001d04806e080035b01d0f08030080402b000910803c13aee80018080073789b528801808298750000f88028,
  0x8005a70073d4801e6edaf802460d4b5c0294080601100a3d480140616340052080483d013ae880800acfa8001e7b5b9c00361e97d00042083689500071c802a080364d00050880ca0a252c300000c812008f94a3000054815e080074508de6880840801bd705c1e0800408001b700f04880a2bf7ad4000e080045d0089d88046080227f00a9d481dc08028db0475cc80d008053fb014f34801a0802065017e6080541c4e88019c10c2000110056020004e08016b5000cbc80c015301401684b994c00600805a5b000a1c8010080026b080038f01758d007e08008cb001c98801e0800e57006aa48012080358100b898800622122c0012637c6800060818c9b00096c803e080011909ec00801c080094d001cf8805c080052f008390801606795c000c080096b0024fc803c098514004208028d5006db0804808000ad082ec0807e080002f080003b40a64d007e080018d06c288808c409c90012c4921d80238,
  0x265c000b808d33000ba080833f0022ec802008001f325d854802e08006f76306c080ea35135400020806803005ae8802459f920001e080543b01816480220800c2503d9e080600800a6f45c360803213e944003a02590800f203389c000a0802ab900e97082600b5af000608e17b004ced6552c000608005bf242f488040080271900b1d8808a08003fb47aaec802a97458000240443b800320f689c00120800dbd0031f080601c82b000582e3a4000300eb3200068080103f160e70805e0541a4000c08024170209f480140244b400cc1138c40060080084102254c801c01bda4005a02d7500020029590003640c5bc003a01cb9000081270a0005e0801a17001b84810a0800ddb0471d080ea03ff44007608008e1072db0808a117aec001e0823dcd0003c0800e04e064005a4ac030005e,
  0x8004636bfb0c800a080d09f001d8880c008024290051a8807408005ad0594e087c60802a8b0011ac802a08113e3000b4080080801d8700083080040802a25057d08804827bb0800320505ac00100801faf0048e4804808000f108002650409ed0062055dc00004080ba0d000318809c080062f1ce30080500817cad0000a080183ff8b000122aa12c0016318de000120801b83004e6c803e080c091003c4080180801c8d0628f0802413b53800120802b4b0116cc802a0670f0000a0803b9b041b44805003872c013c08000a308000df22ff7501a40800593049b9c86080803833000964800a09be680018445518000e05053400240847b3100004c80181d5604003a08001c9492780804abf4aac00a0083b5af000174804ea19130003c0804ecd027b888014249d10001e08007c9012bfc801c1134240050078d3400180435a4007e091ff00054d73d58001e1952ec0006,
  0x1fb58001608000890f89648006b3fe500002080624b0011bc800c375784009c07d59400ae080675100dd80800608761e300010c813608003054a6418808405cd00015202b8d400ae08003b9b0c9008012060af4001e120b60001c0800b5100faf8804a0800e0900594480882244b40024080b2ff000e6480180d54ec00323d5ef800ca01a1e4011a0805957000f60804e08006f1d2d584802c08001e712c3dc80d0080824900020483c00a34f400060800b9b72720082be0256d400488b050c00268a5c78001e036ed4001e0860d55000050800a3da3c40008025c0c0016080001331ae20800202dbe400600604540048201e6c00180822a27000074802208000d305965880720800ffd298cbc80424f8cf00038264040001008003d700a6e0802c12f3c800e40801a4d003b00804814b03000e408024df0009e880c6,
  0x8042830009b080580804a45001b008096083740900015c820c1c1584002a080c4330004b88006761704001608000bf05bfb080e603ac34003c08002e7091ae4808a0900f390000288022181be400446e852c017a08009431eaf788300080015b0256b880060512b4001c05e2e4004e080015d0e5e488026a7eb3400220804bbf001c0880d208009ef06b2bc80de0800445007d5880c6081694900051c8044080025183d0ec80ac0edb7c002a080570b000858802408000610477c0800e6099dc00b808015d70036cc80600802849094d9480120259b000080800871006f40803a080222b01a514801e2ec5f0001e36318c004808004c70047f4800e080025f098998803a080d15700048c804e08000f11ae0c8806c0474c0011a08005951a55cc800e0800c9d00c1f0803c08003a91120588012080b4dd0003c4806a07ab80001edb5ff4007801a7b40054080169309c9fc815608cd0002cc,
  0x9d83c023008006b902b5ac83ca08005cb026f708140080041b6ced5080220846033000264801a0800f07024ec880162c2d94002a0584b800140811461000610809608103c3005524816e080af4f00b8d880c00b4b799000008802a15688400120800593003790800c072dd800104788a8005408010c9009990803c0802275000b58807e01b0e4000801ad1c002e08b075f000030807e083952f000474802a0800c95003120801224228c008a112fc8005a08b4409000084800e08259370000f8803416743002120ef56c00ea196508007e044fb4006408001b700aecc80a48c227c016c08078530005ac810a08000830b008080220801327048b1c80a808000970ea27c80546b463c0164080015d00a58c80640800dab02772c80c60801b31062f8880c203fe3c00460809841000c18803027c798000e0807e71000374801c08000a308000c50268ed00443ed6a4007001b8940026,
  0x800e3b017f0880103752e80060080002b080028313297900443d95400072080004f27c8e48064080127d0087fc800864e2cc005e08003290496f8804a166f24004608007ed1cf51880660d28340050080038f03954480704560cc00260c05300052579744001e080074500a2f0802408346a30000a880180301f800426a6b9c004aafd5a000420806e3300041c846e06e740026e083a7450000e4800816685c00120800af136d85080041790e800180fbda8007408006d90090d0808898a300004ece316c007a080048b0360108058356f40002a0b3c7c002a08069170023e8816e055efc008c08107db0018bc8004b21ff4000220342800120816d3900014c80820803d6f031890800608382db000084801a1831f00022033534001808055d9003aec8014080eb610000f48006133348004614f9f40018081964900156c80e4,
  0xb96194030608001d30f4eb080aecb5c1c002402344400040dc47c005434670400060800241008550803c080edc5005dd8806608001b701c58481a608009050509e0804e085cab50002bc8012065b60002203e66400062bf710002c080017b63b7388106371b14004208003c7102138810e036dbc00b4080835701278c801408059e901223c803a02038800180801c8b0017b88026080260f008804801c0800e270dc554822a0800bc302884082f8080001d9fa59081100800c770013d080b408000c50892b880d608031db0344dc805c08006fd00d8a4804604acb8004e0800fd90635f48006043b30000e682f24001e0802669023ff8804c10d340000808000610b7c70801208007550136dc804e6cdf10001e03ac4c002e09891f300001880421cb45c0018080d2a3000dbc807e18b02801b8080024b080033702f739028e0664fc001008020a108f0ac81f4080470f00277481b6,
  0x866aa8000209b7f4003050809c000c0653540010b1671400320800a63004fd8806c72d82000100800b6f03c300802408003a94c2408805c04fa00007e0800d5535521c809a028470005608053470002fc800a08002330077d0807e080db1d0002ac804a08001190a1c80816e64e82400ea0806a0700031080fa5c2dac00200803f3700768480b4083940f00071c801e228c880004085c1a90001b0801a08039af002b848084080ba1700061c831e96da48010608193f100162c802a026b08004e0801a1101a1b4800c023184003633d2480050047c0800069953ec0006102340000a0208140198387dec004a080177b005a68819c08003fb00bdf08074134318012473e900026c08001bb0db938806a08037df003fcc802408031a90004bc80da0285880084080033501b770800408132af0003188032143384004608026ad0087a8803e,
  0x813d0b0001a48014080d87300088480820800137024888800e08125b9000cec8042080071f00fcf88058080a05700376880140800da3015bf080248aff38001c9297900030351c9000780800827063240803c08081b3000348817008056d5002e4884f2298f0c000a36513000382d730001fe0801bef006dc4803c08f548f00001480d0080002f15135c80962343c000180800641003bd0808c073f5800120815dff002134805404e83c005870f9ec00140804c0d0018148076080e663002508801e29ba1c000c0800515005124804808000c50aa5bc801e1fccf80042ccbd84000c58a1b4002a080563f000858806801d698000a194fac000c79674c003e083bf1d0001a08058080004705ea10805c080051b0532a880b208c5b2b00003c80840804c010014f4810a0a0878d00000880041a4db001100fd9f0013c0620e805220892140032b5c970001c,
  0x24bc54019e44ef0000520800527160464801a080082913a678804e087488100004c800a08156f50000a8805a0822327000aa4803208003b94cbca080a00ca6e000ae08008db2239748014082b7e700009480f6081d1fd0002b0812633d1bc047e296478001204365c002a1fcbf000063c5de40006082298d000198802408023c9006090801e12f78c000208018c70060b0800c0801073000e088022080103f0135cc80d408133630000dc8040088ea0b00005482c630b0c0000408005cf3ec6e8800c0800c0b0023a0805a0800191d99464800e031d5000280ada0000080800ce319cbb0804e081cb430002e48054080c719005b6480881ad89400c2081b180292080a3510009fc80aaabda20016008014bd004020803208013df003f4c80a808066cd0055e4801c06a2fc003c080133700227480b608066730004d0808821f000003801ef70000408000a30b8b18801824fbe80012,
  0x8001010184448060046e0c00320800b290821808042bcfe94003442ea9c002a0805a010006c0806c08004194b3fa8805a08006df03af2c801a0800397080051b003f81002a08001f7291b0c80460800fef00186080120a55ac00aa08176450001e880c408000a70bbaa08060080002fd9206080201cee60028c08044290005b8800e081170d000124800407a4e400120803f5f003fc0805a0d5c3c0012080689900c31880480800c9504b70885dc08002234f48e0811c08019b5001708804050e0c8000608001bb03b724802c04e22c006608006df0032c88054087430006008019810018108018030aa00006080ce8f0088f480120993945000010808208589c002a05f118005008dad55000028803c3d1800004008010b10d8d808096245fdc006802b0640022081273f000240800808202d5000190801c080164f1c3e188006d5caa400560800335db66408048080047f02fe30806008323f9000070805a,
  0x80abf10009e0802a080032902f98481a804afac0018128c64001208002570df638810806dd880024080013771c37080128b76dc000ca256ac00b648d838004215dce4000408044090179ac804408059f500319c80520800a1f00225082be15b5ec00120b5b9000440aa4880102081c2e50002b4800c080201d024b6c8028080024110962c816a08005bf00b55880a8501ce8003c1bddc002be0800ef932059c8088a645bc005c0802197047c0c801c4730dc000e080c881000cb8801606e1e400500801c4f084b1480d80802e07004f9c800a0800017080032b453289006c08081df0006c0802a27333c002c02339c0018080064701845480344d9c34001809afcdb00000c80780800313011fdc807e0804e9b0032a083fe06df6c0408082d6250000bc8162080064912a1f0803402cda80044080020b009da0801808e58c50000708012080eef10012ac80341cc8b40060,
  0x99503000100d4df0002c83d388001e3900a4004e507f4000588eef90001e080051101809c808a08165890000c080b6080022d011b848090d1c32c002e0800a75050b6880324c336c0034080013701245c802a0c5538002651c5e4003a9574c8001e08009f500506480265c2190000a09ddc4000c08020b9003ad4800c368fac002608000e90800233011121001c0814c9b003648803807448800fa0742ec05240800a8500e4d480be3f5700001e556c5c000e376138004008006df18ff188038080ef45003b48802e044a84005408000df042c548018290d84000e080025f0ae0e881008039b8002a0800c890016448080080199700686c8018405c44005815f4140032028e100064102e58003c100ef000f892c8a000de315fec00480800eb903fd1c80e203b7f0009289410402a6,
  0x801f7505d7d8800c08072670008b0801c0ef4180150080137b012a38812c70c2c0004208000291042a4802408a679b0000b4807a105200001c08034690008e8800e0f12bc002408e7cbf0000148078027ca4004648d48800020c658c04563fcb0801140810e49000e90823a0801073028874800c0b1c4c00122b8ca000340804b1f00bb0880480815f670000d8800c084f90000608186590000b48012080089f2a1aa08006080058f08ee3c802c080211301943c806a13ccc80074080009d29ef00808e0801319004a1c805a0d083000300870f0006c023418005617a60400b4084e75b000184802e04f038003608039910010bc8006080005308001f3034531003e07efc4001c0331440002d5ee78002e5eb2c4002408000bf08002e304bf6d0030080074b0a421480ec0c19540082080871f000ee885b4080089b04e97081b452c968008008008530ce9f8800c,
  0x8023e301ac88800e06c9dc0036055a60001008000250800035aa8b0100060da94c00147d5d3c004e080383300281080b206ee74004808000a3080052f0466bd00140802a13007cf4803a08000890b23e0800c080872b000378802008072a300d5b8800408208d9000cc0802a08006070220ec805c3ba10c004e080d48d007be8801c13b3600024080452b0005e880122e7f7c00b6080010d080014b02c429004c08002f500e1f080628685040048db487c000c11a2540012806560001e031394000a080006504da3080842cc9b8002a0abce4001a08003d71b4b808070d3ae2000740366e8066403f27002ac0819f27002358800208041cb0009c4802a0801ad7000bc0803408003b960610880063a7d0c000849a20400721c07f8000a08267ef000a5c804e0ae0d800180803f8b037e18801e080cb03002f4c80922a4dd80018081e83f00036880060807fcf007bac802a,
  0x5ff8c00160801a8902cca080980806fa3005ab08022080160703f5dc800e08012b90024d0802a7882cc000a0fd998006e08ffb4d000044809c0800a97019dfc801e050438009a08000e905385c809e0809113000598802408059f30009a0802ac50d640096082f0470000a0812608dc5c5000044803a08002bd0068a0866808882e9000070801e080006d06757c800c08093a70035b4802208276ad00022880ae0801fb50070a4801208755f9000168801ecf9504007a091f7cd00003880e20800611088e848002080293f01a900800a8276340044028f84002e08afd8000e034d74000a08087850004f8807201f65c007e08000ad0f175880140833b1d0001108018080021d036f20800a080098f001d7c8030082adc0054081351d000144802c0d915400b40805c0b0093a48010080bfe100332480b00800a8b0b624c80fa0807b710002d0824e11fb0c0426083416f000808808a08062dd000cbc80a0087afa500003c8036,
  0x80002f080014b08ff710012080268f009d14803e4fca90003a12f7d400e00826b6d00009481f60800e27014c70801410aa0800540802d61040540800c08000ad1380f880042bc4a0000e08012fd00281c80880678b40036357ee8005607564c00067e0e5000120a2a7c004608013c3105a20800e0800e21031b4c804e1a23b8005e080df3700708c803c1e36540114080012505984482640653dc020a080035f08009230052b10210034e300120080004308001df57f03100a408000d3080061f01c9d900360f66ac001e381ce001143092f8002208001c1432ef4800c08000df03c99c8030080058f0152948038044a7c00061000095463c00804007ba800074080048b27c9c8802267701c00320b6c30000a080bc6f0002348026086a105000170806608032cf0004dc81b60e33f802321ea194014a08547df0003608024080a7650009d8801e082e20b00012c804e0800a7b005c40807a,
  0x8c45f100009c802002a22400160803373005160802a080122b0199d4801a0870de30000c8802208013ed00141c8068080d68500356c81d808000430800745040fed00260becb800c008005d5023ac880ca080955d00a19480420802ddf0018f0808c0800ed507034880e208285ad00014483960801d9f093b58801408071f50083c0802a0827d25000a7c806c080fc37000314800c0e30840006089752500005080187a4940003a08024d702c7b4803005ba7c002618a460004810000118e265080dc08065f3001d8880e43f6e1000540a0188008a080052700335482ba08017e117efa08006080020b10a764801207c09000061865ec00240526940096034130002ebe50b40026064bc8011208a2943000054801e080723b0014b8816e96042c0338071704017e023b200032080ae6700086c8030394514002a02f2a80004082166d0009c0803c0801b730015a8802a06c62400d2,
  0x80326b0093bc800408021af00270c80d2027360006003dc200258080094900bc708014080002f080013d0d8749010808006f10028e8803c0802e97022940804608031c302dccc80680c1e88900000480880803a13000edc806e0801b9d00a7988006080254300206c80180836de70000448310043e3c01b80800649136e5c80041f149c0044075e2c001e13b6e0000a080158f0224ac808415caa40030080015b08001a505c1fd002a0209d00026080b7f50002e48052426ba0009608083a700024c802008068ed00bf9c8292080359b022d70804808046df000d80801a080409101c30480f008000e90ae664804608007b53f1920806224743c0006080013d017170804c08054530053e8801801ea38004a036eec00184b241c004c0848b69000354800e19e43000a2081a23100151c80365322e0004c08099d7001a88802c0492b000041947780008c3129800f00e5e98001c0800355334e00823a,
  0x8002c505e8fc800c080c577006144805a4391d0003008009f5014070800e0c733400a205b03000fa21f5dc02cc08008294994a482140faf5c023a08055670005e88012bb1c640018080015d1dd90c80421e1770000e08052430040f4805a04688000180fc7d0006606976c0028080c433002c4c81b20805bf10021b0800a0d145400424e71b8006e55201c007208d598002408009e30025308018d32a00000a0808ff901194c80140ccba4004c08046a901458c803208007d3042dd88262080c119000a14805c734abc0096080071f0051a080ba2bbadc000a551208001e16473c030e08008db00e9c0803c08004cf01cc78807659bb3c013208000e904bfd88062080cde500331c801007578c00544f0794007e089d900006080045d08ebb480542598cc00200805eb700170c801e019dc000309e70e0002a,
  0x8001df873e58800c080097701fbc080300806f4d0010e0801e0bd90c00200936819000034810c080042d0986348050319afc00de08023ad10fc1082fa1285c401d40ff5fc000a0853b0700024080060ca52400060aadd800060808a410120fc8012044c88002a080cf6500120c801408007cd0b8b14800a1313e800120806901003b7c802a7053f0004e08001250354cc801e080006518055880243968d000861116dc0016080071f02df78804a12b2c40064080007f08005bf051d4500d8083e8a300003c805009d3e0300001483602ccbf4018c073424001208162d90010108054080cbb3006b98801616d8bc00080804b31038ecc808256e098001a0803229011a14804c0204fc00b40800e5701155c80600b1fe4006c080348100c414800608482a700009080060801c13001a7c8002054fe0001608039410038348012081bb8300027080780c7f20002a080bf89001a648018,
  0x7e0a0001c050f2804380800e090ae4988176080570103013c803a0821889000288806c0800d3d0a8c0080480808861004ad08026080571f0153ec806c0800469004534803c082a04100046c815608000a303ea0880a20809f05000a548168024e2400160802221001c38806c080009508000a3018cf1006208cce9b00001480760806b9501bf60802008000c71a6c6080ac08ee267000048800608001e70110c48002080016100ee48807008176930003d88062082298b00024480180800683004ce480ea25b130004c0804937007a88805008013f9001718831c0804297005820809018000130ff48080ae080351d00134483603e8a0401400801a870063a480460805527003fa88006c373a40036080022d0125a08042030bf4001454567400246d46140090082bced0004e480180800355234cac80660800259012950801806f82000ae5b1bc40120020c7401801fb344012c08044db0094cc8006080035b08009c7004421001e11afbc0046,
  0x800923027a5c8014080044f08434c80ac1a81ac01b80804cfd03a56480760809445005f4080303724e0003208026c90152d4838e08001f3009f60808a36c33c02705035ec0050080279d000854800a083edef000048805c080076102f180803a03099c000608006116bbb00802a0802f29002db4801404db34002a081e8330003d0801008020fb0352b0807409fe5ed000008805e09119d7000024803855a4f400060801fd300a730808a491f14006abffcb800140800db70049a080c6300a4c003003c6f4001e1002e8021c08045bb00208081b6083e7b300004c80dc0801ead009bac806608003fd010770801e73779c002c6859dc003010973c000c08002a105f2ac80285f384400240803367006f54805a080006b08000c70213190012080014b61c284800c08006d30b10e480a81b20f400a208063f501bfa88014080015d00dfc080d0186ba000b00815e0b001640800408002a54401a8802c,
  0x800e3b2b3698812802d638005408049030066b080a808070510056e081f2189c94000c08000df080046902231d039c20e1840004330f84002a0801cf903aa70801e08135d7002ae480080c235c001608005b306a338801808005c91e66788018080ebb7000408803c08004cd033840806e03f2540142080f7510001e08068080026b00b4d0800a080259700f7148030b161bc002664ac3000be0803c290104648020080008b350b04808e08024a1013bd88042156e04015e822a58010c03b8e0001e0800b3f3ed6248032786980006a177d74006208000c1038168809608003cb69f5fc82c8080009d28901481944a78fc014a0814fad001b7080060cd4d400cc7f31e4004c081275b003894807e084579d000078805408003b908003cb007591001208020c5096abc800cd9d6dc000601e528001e11efa4004a0816f1f000f98803c0800101058600803a4a8dac00620801d7d01ea788016,
  0x3127200008080463300d6d080c408000b505e4b88054080ed070007e0810e1c38e4005a48beb000240808cdd00028881d4080277700b0a0801e03ef34001a01e970006a0800d0f0b7a14800e088143f0000408006080260f0d04b4800a08000d304b42080502b3c0000640800607003cd8808c3e8f60011e083b0f300003c807a0800c410087b0800c0802867003748804208001010206fc801e0806593000ed8843608002dd00849c8002c2d69800220802fcf006bdc80780800509020e8c81940f73240096070420011e0a68840182d9e4a0001c0800aab00b238801415308000160801bd7000dd4803003345c00b008033f103d3dc80729bd730000a01e4bc00d8020e14006c08079930003cc800208043c7000d90804c0800a6701ab08802a080125f00c654803e0800af30cb2b880d808022f7013f88801c2181c0001e079b24002a8f9c10000e080047f0038448256,
  0x2eef80046080edf10023c480bcb485840016765d08008002028800583e42b8003c08000a3037800807208086ef00113480146e5e04004c0441fc002c03de5c02e013a55c0074080044537681c80100800acf0016bc806e08972350000a08016dbfec4000c177e940038066364001c03c234002c10c6b400a608007b5083970807206021c002608007e1019fa081c208244b7000064831002d60c001a0801073067048801c08008ad809970803c0822b670001088006080044300b28c803c08003d1cc97a4800e080078b01c268803c08000d304c3008006359b4c009608006c5072d88807e6796fc02ee03aed0010801b86000360808ad100552480040804cf3000d7480300800d010015cc804a0812ea5000a18804c08031270023a0803c0800259c7ff38803c0f2c10001208000a30b100c8098081129100010480520f4ea80048086b380024,
  0x9269cb000028807602235c028e080005308005cb03b07101fa0841d9b00028480c008003a900dffc80acab9714001e0800593003258800c0811bdf0028b080560eedcc0154080084100b25c800e0fd9c0016c035ad8004a08078fb009f44803c08005db225e74804219acd8002a08046450036ec804e08160870025e8803408011ab009d80803608005fb02dd14807e08000a70522d8802ab43204002a0fbfd000080f202000c00480a002620805eaf001e0c809e0800b1510bce080c42ece78034408001670e699080887c164000441615a8019e08023090011fc80c60801591000af0811a0e62ac004608010b100b970802404df28009008000a308001df01b859001a0819cc3000a04800405754c003c04a514009e080158300c6e88022080089b01479c806010bbac001434745c002208049e50006d883560cb4c40024080045d0684a4802408000df0327bc800a080095f0064c88020,
  0x800c07496ff480100863340024080001723b824804e36e640000c0800347040f38808ca51db000040827e4b0005588012024c3c00420e47e0014416c668036e0800065080073702b7150022081228003008011f500db1880240802135005df08068080195b00dcc080280d779000560801c2d0610f480900802197013424803408005810079448008b171ec000a08003df0ef988801a020a7c000c47ea14001c098e5ab00000c80020803307034a3080ee08008f9980fc4801a080002f22550081f208033fd004e4480ac0a197c00900bf124001e080010d23a2e8800e0806193003db4802e08056750256b0801480b4180070c76938002c46ce10002e0800065619194824c081292f0002dc80321486480036080159b000d4c803a02e068002c1d6c0000301b8720002a0808b0d00025c8024080008b024784801c01b8ac001ea913d0003608066b5003a148026,
  0xb0c7a40576835cb80006080864d000c6480040804111047544800c080b9cb0004a48006080002b476850801493492800400a1b3800061fd13c0066045ff00006181a0400a225d4600008080005302b0308046080f0770030e48018ce0b2c001e4f44180066080055714f04c805608001e7008a20802a080b26d0001b480100801c1900e034800c121e840014054e840046105360004e397d7c0036913d58013203041402d60306a800bc08001af023390800c08083d7004978801208050c900322480600800eed00551c801602a918003608145f90002c48024022e0c00620866395000170843208007db2b7c84812c06dcb40012084b10f000050806c0b0d52300000880343a7550000c08000c7080050901d3e900380685b8000a08009e30020dc80381146f4002e080005917a5e880c0080047f12d00881ca0763cc027a04f0e0000e,
  0x98471401100800593047d04806c0e7ba4010008001f7007bcc807e07036804d40803dbb0005a0800c0804bdf0004f8800608029ab002cdc804a6c4d0800c0080401b002d888004080041b0142e080029df1d4000c4c4434006c0807ba1012584800a0800209080059f00c2890020087dad1000148800608002d70d7d7c80160800377198a20809eb32544002a020f30017e65d7740030085e56b00003c81d6080006b0552f88018080071f00fbc881e00800d3f002d5882d0081ebe70004b88180080678500032880100801ce1008c58802c08095bd0002008018cc04f00028025680004408097870043588004080090706be5080720828d2d00015c80360800d2b0cc4e08038080b82d0022f0806408027ef002b0880240bb3e00036080092b19d49c80480847ec017012ba8c000c084e91d00008c800a08b6c8006c08014211da6c0802a0801a2d03c3fc8036080067902cb8080380453d000780800649488aa08126,
  0x8002831d3044801c0828a3900027c801a0276880040021d38002a08047990048e4804e128358009c1b00f0008a080074b03141c802a876f7800bc0801087001b50804e0804f250278e480a808015b50493248066080005304fda8803a1b7f2c0014080049d0737d4800411e83c000c08007db002844800608004a3a72290803e0803d1b0091ac804c080055d02d2c48036080fabb0001508062c9c19c00182a4b14009019af84047e0804a57001aa0800c05a708007a0807e050006bc806405a59400480801949001944808c059f44000a080eedf0005d080380800c113ccb2080487ad25000fa0c1e8400f808095350001f481b6082bd29000a40802e080385f0023c480bc080205105d1f4800c0275bc001007bda400181ddc0c0012c6a92000665edde4005420280c002008c114d00008c801e0800841002e908078d09580008402d95800be,
  0xa5d3e000125bae2c0048080022d5d689480680800265006b2c806c080340100098c801204bfa000d2080017508001c90155550058063b0405f60800ffd0bd62080180809941000fb08040864b7000060801cc9012f248054080114708e71c808008038a70013c480a008160b100021c80aa0800af10035488052080062b00db3c800808ae6f7000064803c80db44007c0e151c0042080035b02c88080ae08ba1c00da080aabf000f10802a7075e40022c6b508004a0812dcf00295c800c75abec0022080083302788880380fe6a8001c2ea1c0007e08009078727e480324b7ae00150080546d01364080460801c8d1758fc81f408006557bc72482520847be7000328800410000d387b2e0803202736402140800eb9008f1c801a081f93d0006e0803a82ac4c00180812fcd00135c80300e89a40026080326b0019908034080249b000f78800e75fa3c007e0802cdb002210825808011a501f220801e,
  0x56f7f00060080866300ecd080480800083031380800cb0c4780006082c5f7000c3c80840803c53003264805c08013690015dc81180801a7b0087fc80b427c3fc00ba4aea10021c080243d00073880f008112ed00058881be4cddc4005ea93d40002a080041b08007c3003bc5000e42995000180807861002a2080041091e800080816c610021988048080cdc1000218805a0800f290b6b6c82d6080157f058cb8808e0802419000d5c81ac080023902251c806a01c770004a0356b40052080014b024888806e08000fb08002c50286f5003a6db6a8002c0298f0001c080284900061880141daa1000b80802335000c608240080002571f8e0800c0800c77010e18801408006f700e7a0804c080e4f50002888068cac508001237832c007801d27c0076080020b0800335018e890014080410b00845081260800c6129728480e40809bbd000b54803a2b7268007a0800af3025e7c800c0811557000b3c80162b701000d8,
  0x803d33002674802e02bcc801eec3e14400100800b93579b948012080042d08b608800e90d84c0028089d26d00006c80240800a1f0f7944806eb038d8002217e50c002a0803aeb0019b080182266200020084d0dd0000a08016654444009c08000e90139ec8014080972500c604800a080026b017a0080020928339000014807810b01c030c08006170159dc844a1d9960010071a960001e0866c230001d48044080109d02521c801208022a30b970880961ac1ec006427b58c002c0802f0b081064804208001e706e1b8801608003a1031044805a080215b00148880660ec13c003017ac6c003277e928002808004e11fdc288002080130d037ff4802208002810290a08038081e209001250801c06046800324d42a400420805047000e508004080035b015048800608016d3023574807408064750057dc80580803c890054b4804e01d538002a02ef140042081db25000db08090,
  0x802c0f00110c800680ac100012299854002e18bbb00014c91f1800880816cdf0000d880ba5a2e2c004ebaa2a800660800029059b8c819a082f531000668804e080041901439c81aa4bcad8010203527c006c8f38c4022e183be000640824c37000a688090d9fd58022408012bf007670803602581c00040808f2d001fd48042100031d00e32880a40809161002c50801608001bb00954c801e08006bb0026e8804809c28800240801669003ff0807e01d994007e08008bf02b09881c40800427a088b0811816770000441289c802be019cc400a20802c590006e88006080008308000c11677f500c608030590096e080104e30000032089066d00001c801c5d23dc00300801b590be53c801856ec2c0036080158f07a598800c0808c7b00a5f0801e08002f900882c802c69f9140010080006502fdb4802c080094f14650c825208000c15034e0801008006fbbf808080e6,
  0x801003022180804608092210007d4805c15d16c000a08000c108003fb01eb29002408017f3000d20801408003ad01af68806603b554006a080c88d008aa881f40800cb38bae3080d8080087100e180822e080946700041c8016080015b010ae88012080052906288c80240c2c1c00a20803d9d0052f8800e080b3090008e4801e62b730002408208a3000118805ab20084016cc2ee24013a080a6b50027e8803c1e9a900040084502f00009080124459440012766ba80056c50d4400c4080300d070ddc80d201f3b000c0080654b00711084520803fdd028ef480160804f670191408002080c9af005b3c8052080619300dc9880a818c7c80008179a08000a083426d000834807a457990004c080016f6499088054020250002639e0a400a808008e10056fc830608016d3003e38801018ec8800240800223080024100b8e1000e0800b9b002b7c809a4368f00006080060723439c800c0803109017f348008,
  0x800745178d58803808045f70477e880c008003cb118fb88030080337f001c4880189876e8006002d2a800164b5ff4007a0a94f800fa080eab90027b4833e074c1800400800a390442f881ee080166f0b59f481ae080009d072a2080080800025a07990802808000170a4880808001d48000460711b4005c08006494805e480ee4da7200066084a93f0000b48050086b3c00463d26d80002086e1c500005c802408017b900e30c801e08003715b786080a00e50200050080012508004a9025a01010005880000080800c0b75da9083e804602000080800aab0057d080ae60ba8c000a034fe0000673125c004a08008ef004a00802208004bd00ef9480020800985005168801825b538003a09fd5c001208001a504f83080960824d07000c6c8002ae584000d0093c60001201bfb4008c01f63402f2080f5b700090080c608006f10068c4805c1e0b5c001e,
  0x80007f62580c8140913e6401d2080813b001b30800c0808357013518802008006fd1c83c8806402f0700090021e70038a080139d164a3c825844b6a4007e1693b0003201d2cc00360800f43003c408012080062f00874c80ca1107a80008080032b008b58805a0809a0f0033ec8012098620004820d4f000120825817000cbc8078080183b04ca2c803409285c003268fcf00006081e3d70008ec801819d7740142080007f08001cd04cd71004e08012af308f4c8096457f080042051294026605c458003008005ad10ac48809a69d53c00120805beb00dfe081140574c80114080227300d710806205ae8c0010080137b00b7cc80380216a4003608006073512508052080008308000bf1e7c7502de191e3000761a8f5c0156080028308d738802c05cec0002a061274000a0b4d98000202741c00be08000d301387880c67856040072,
  0x97fbb40008080491f001c64807609f858000e0eb0fc000ad8cc48001208a75c003c0802287018d5c81a60800869009d4080cc080bd0d000f6881ce085aa330002e4803a08e804b000018801e05adec009c04d93400500802a2507cf1c800609553d7000028801c349140001808022a3004050800c080002f080007f089dd9001e684bdc000621d95000440a64511000008806076ed580094c099c000bc08006f110718880160d185c002a080553900fee880ae08014e309821481a6462260001c077dd8007808461ad0001c880660804a8f00ed6c817a1445b8002a08006d300684c80da39907002a032bc7001ae179e2c006208013370010d0800c081f4d50006b88040082bc9d00019880320800a49209d2c805a08035090008e0801008000490e5b00805408007c315b5c8801e513cb40024080009d03a854803c080002b0cd2e4801408026d500328c80120807ead0018d0802e,
  0x800f4d02114c80543b78b4005402852c00601ba114004204ed18003008007f7891ec88034199b0002dc01fa88004e316adc05d0070554005c080b1d300080c801e08030230142a8800a24f504000e604148003c22151000060200440030080a9130012dc80060800eef04cf788040081a1650010c8805c0802e93000640802208008db6f3bc4803806d9ac0030080024b00fc5c802408018b305fccc8010080ba53000ec4800e24924800041261e0000e08788990000d4801601b0d8002c74e18000285b56f00014195718009c0c71b00168088dfaf000100808887a05002280800595007e60809818c9700046170c7c0060080412100e40c802a24b19000ce36935c001824f584002415a73c00ae23e660012c0c4b8802ee0e07940016080004f4ed50080602b32c00036,
  0x80238307abe08002487784008205db58002c12c1000028d17f3000480800599a4952080300800737176f4081b80299300004080048b058398808c080003d0d1a50801004629000c00800b510017708020080033b019570803c13f418001c08000a7111de0803e04c9ac007632d6d8002608050fb0015c48042080074b006688804c03f1b0004a08019150c27dc80fac62838006c0802da1001b9081c20800185080018d12cf25004408001d30079f48066080021d010b6880240915919000010800608014cb001f1c80c402243401fe1d0c40003097dfa000b408bf0f50000a882ae0805d41004264801c0909c6d00005480060800c8300178880740e01d0012c19559800120374e4002a2a98200006080068314d3f48058080013708001c902dbc5000208005290ff46080640821437000708800e0800a7b046cfc8018080095f056564800c6bbda4003a08048190026408036030c9c00bc,
  0xa9330002a302a4400781e6fdc00162bf260000e0800b5700bbc4800c0ad444005e0802bf3024e7080240826680032080042512bdbc800c08003590083e48010080b8cd00135c8006534b40018608010f1005c048014b867cc000401bbf4003e098322100002880700805e1300c31880e601b6a4010074c34c005c081869700017c8324080277f01f094801e31ece00006080430700409c803c03d7d402e2080bdb30036c881444b2950000c04f8b80004080103901c230806608720cb00003c800214ff60002e08000c736d35c8018082b9a5000084803c093fcc0008200b840040349b9c0006869ac0000201c324004e080010d07c6a08082080283100d854805408008833dda6c8024092b44003602bec0011c08036f7005a5880461575cc024e083cc2f0001a0816e080010d028e8c824a08fd90001e080107b198e1c802a,
  0x55d1400240800c6d0172dc800c0803c29001744802e01cc680024080124702e4408012080cd1f001bb4800608003d70531f0803234f67c00520820239000078801ea668b4005c0801b59006a64801c0807ed300021c80360831d8d0001b0804e16005c002418fe7c00680809e0b00acf4807808abb4000c080cd090005fc801011709c002a030240009e817d24004613c428008a080048100bdfc817608019cf02100880ac0a926000060a959c01b008147bf00309c80480e987400900b9814050408000e5c4761c809e0535c0001808044ab002e30804029001000140802ed300b1c8800c1f63f000288fe80000260819421002444803618d6a8002408001a344210080420805395000bec803c9aa78c0022080076d2211c08002081bff7001144808a163ad8002e0d470c002c0801b7f09252482fe08000b527289880722b635c0002,
  0x19e398003c0803173006460805a080227f00709c8024043fc40064979614000c08008db008a84800804102c000c082a76d0001f4805e08013d904a82080a80822b9d00039082d82a86e0021c86981803d2080035975d7d48006080098f1b2d28803a04cd34006607d26800c801cf58005808afb430000188050bae008004208081af000554804640bf1800240807f6d00eac0801808084f70054f0800c080016f02b368800c0812413002d60804213e5dc001a117428005e08008f5005b1480605ba7b4009c08000711af9dc80300800abd2cd474800e22523800480309380010058548004ebadd4c00240819f8500081c80540802089000894800c08006177984d4800c036bc4001a08047350007e880241509b0001c080144504e498807408134050008b084021e31dc01684839dc01f80568ac02d002a53c0004091b240020,
  0xb13c0000c081d1bb0005b880420803f910011948044080cee30017ec800acb1648006e4286d4000609446a700002080900800ffb00ee0080545553b8000608240bf0000ec800608001991ef2c0803002eca00046082b75100015c81ca08003e50071c082880273500136043fa4004aa226b0002a08b17ed00002c810e94f9c0002e083ca5100012c800e080538f000478800a08002390ef2ec807207ba50003820df20004208004e100512c80580806745001f8c801808178a30002ac8002080cd490053c88058451818000c0801da70033f0807401bb980030031b0800b80800b1100b71880143914b0076e04282c00ee027b58006e36a1cc0010080079f05d5948002097e280004b12bb0000680a96c01080804a5d002124807e083748001e092a54004a4f8548002882e0a80024077f1000144e3c980048,
  0x8004cf3f2370801208042050455f4805c0800c2f0f349480700836be90002c48048081bf13000444802c0804bbf007e9480f6080262903cfe0803a25ce5400240dd6ac001a0938bdb00001080d2080195b000fbc86ae084213d00013080580800061038100801e0fc8ac002a08006ad0053108006080001d080010107e4150096055ed8001e080043f02862c801e08113810003c08048038f1000386f124000ea02c92c00644faa54000835f084005a01d7e0005e0800bcf0a4b2c80122c4780004216dacc003e06d880001826189000400625500024523d88002608075e50007c480302bf714000a37fcf8008a2958fc00c208438250003b080e40825a750005c882da0802bbd0146f48102323850014408446a50001c8803201a0bc007809506e300001c803a08002390140a080440355580010080025f026148809c0c7380003009db600270,
  0x800fd3000df48166c7ca8800b408033d3005d90804e090380100003c80020afdf0004203f79c001007fd4c00620812d8007809d3c930000088012099e6c012aa97ac002001007c0032809e6d000141a0db80016080138703c384803007833c000e24eb60008a01f34c00180d8afc0090072afc01426965b800e008007b5002f7880460605dc003015c63c00b02321cc004608004453761a080202a0b20002a086b2a90000bc8024026a9400ac681dd4007208001a528c758803203a92401cc03789c012808000b508001610965150078dc07e4037208018f51a3c78804ebf363c005808144770001bc80480a4844006610fd4000060800f4f04805480a406a36400707b10bc004e0800a7b0966f08008399c20000a08001a5080025101728d008647bfc0002808001750104d08060,
  0x3527040170080089b0060ac80160800f7f001278800608005d5019b54805a0803637007d2880484b22f80048080006d07b2b880560806a8d0003ac8028080011b42ed0c80720803bad006eb8805408000b3316e0082be080017f02f8148032964a60000c01b668003c0802267003950800c496fe80006080429700044c806c099a6c000a60c78000060803bb7007e0c822a0800cb50412a080663631ac00e4080069d516b2480361c7ce0003c3edbf8022208038050623fc8190080637f02451c80360197e80056bfc2ac00104cc4ac0008080312d00059c800a0807e2b0066d880320800061080017b0c11bd004608000a30250988042081f97b00042c819e60244800300807d7500061884f407e490001001d2b00032080008b08000e30255f5005801b9e400800800e7d56d77c80b25debf8001a1b3acc001e1dfac8001203316400c404eedc007e06c3c0006e,
  0x2e5d40078082116d00029c8226081df1d000dc881460383bc007c0821fc100006c830e166228005208008bf028e5480b65a1648004622eec40068083f163000274800a9fcdf8000202849c0034642f84009220d72800240800209080060700ed71002e08003a10ab41480a2081b8ed000f3080c8080031d0ad7808082988f7400da05a4880016080245f00081c800c08017ff04f8b4802c188fd400180801feb1048e4801206c09800120222bc0010087af3b00006c808a0871800006a58f1c006e08087c700e1f8801e080db55000254802808011c305df2480fc08002cf00989483380809efb0025b4816c080044f003e4c807804cc740042081990d000858808608004630b37ac81c60810d81001440801e0ed71400140827f3500005c804e08418e700014080188b51700028080045511fac0801a1118cc001843fbbc018c080038b07385c80a208030c70009808106,
  0x80061f08fd14801e0c687800225542ec00120800647093030806608003f102634c809e08000df08000f10a19c9001e031aec003c08018a706b47c803c0851cc700008c808408008712fc5ac81b08175940168022dec00280803daf0016d480b0cf6aac015c8b958c001e08027a704ad4080220800dd504407c81ac0807a690022c4801c0800593005acc805008007f704f3cc8082080aced00127880a20804e8b00290480120804b1f0004e080a213509c0014080499700d034803a01f50000180800301574b90806c080079f24bb9880020801a6b0745e4801c01edd4001e080044f043f8080120832f5900068480784dfc1c00500a192c01060800f6b0021c0804408b9ac7000058800a080009d080010104758d001e32b6c8000c08042730020d080142119e8005815c678009c06f0c00038080089f2242f080586b4a20003606e25c009613fdb800622f105c000497671c002c,
  0x2ebd800d852f3c800623958840046109f680092118cdc01f82b9b4c05500807aed013584801402e91c00100801a8700a074809008002e31483ec80b62dc3a00078080568900b950801672ec4c003e08054df003e1880128ca91c00101c713c0068080035f08003cb009d2500700819d6500225c803004c944004e080033b08004a900bec9003009313800180802581000f48800c08013370914d08024080a2290077888054081cdad0000c0802c0b63f800600399580096139a74000a08015d701012880260393d4004c05c9ac0024081aee70002c4800e09a019700002080282dab30003e081827b00044c8142566a9000a2c2960406e403c684004810557c0026081fcff00009880040494a0008409b01bd000018800605eb3c007a048db80048058448002451b30000760a57b5b00000c802a08020b10047408026,
  0x1401400036082c4d300007c80ae08344750004a8813c0800209041580822e01ae5c023a0804357036ed082ea080128f00650c806436ed0c00b403c2ac006e08009f50021b0802808023450022808002080640301fc0c802a080269b0034b8808202705400620802197004f6080480800c6d004bd0802a0768ec000a687f4800540800469ab3b40800c080001f08002d711e1590014054880002208ec6c500006c80082caf7c002e058e9000380743e000580800049ba279080743a39e800060700f400940800a6704ac4c815001f25403ec08005930035ec84b00803023018e6c801c4d38d40002080074b006f80808e08004b1014484801a0872725000050802a66715c00129bec18000408084f100c27080080801f9700cbe0804608009ef036144800c70f074003c8a9d740024080485900918c802c080010d126b248004080092b00867c806e044b00000c05f6180040,
  0x7796d000260f74cc003a08051a7007a10802a0800bfb0e0754801208046c7002868801874d888001250d78c00320805761001b80803a131ff40002988ac8000c0844c3f000310800c0800c6104bf68804e0614e4002e08180490003608068080023300a2b080104fb750002c0802287003878803015af18001c0800107080023b028201002c0802e25000d58802a1426e4012c09a21c01ae038a60004e080044985a754803c080a6e700098480421f4bf800320805957021554803408006a1011bd481c4080413500bee4816808002e7a992d483901d6df400600801d4b000a64802a080013926b4f0801208d5d1b00001480160801147004aa08006080fbe300075c80180812e410014ac80200800f950071ec800a0806c59001110801e40a01c004e076038003c026b80002a080281f001e848060021ffc006e08000b3b66a7080b24d463c001a2508e8007e0e2d24001e,
  0x8029c30050ec802401eba4006643115801023ab9ac003cc8567c00ca080002b080003b16e2890050080646700cbf8807808007b50024e8801208005d101de8480124aa4a0001608000470990fc80366896b800860c66dc002a8224180094080a72d000d808038080033702bdb0800401e738001e082655500018c80320b5498000c073c3004780c6ea0006c453948023c374ed00046080025f0500048060d88f4c0098080064717c20c806a080001f080045d16fa41005a95ac0c00065a3900000e081bbf900023c8060040c1c0060b049ec00300809185001f24804899b254001ca00a7c0036384e70000c088c4a30000d880260220dc00c60800eb1018560803c05223800461605e4005a14e5d8019a223634003408358eb0001448038cf83bc00ca026e0805c608068b101109c80ea08283130000b880dc,
  0x800f2500101480ea2e666801c4080001f08000c72396f1007211ece400fa0a26180092080092502743481420c3630003c0800b6503aba8801e025884001e1f0740008a108aec002c10076c000a080ea2f000240800e14f6fc007e289f48019e20ab4404740801ce100394c807073d3f4004a080405d0005b0800a01f2cc007203100800020800a81417184805e470bc8011c025220004c080127d02aee88060080007f080013903ed79001e08002c5005dfc8036080b2c3000ae0803008006f7028bc08084080013708001c1095989000879415800060805e2701c12c809c0854ea50001c4800619f9d800040e157000420800dcd0085d4803e080010d080042d0386b100480800b230159408040708840000e0284cc00062c105800160828c8b00012c804e08000e9296a9080360800dbd0915cc800c0a278c100000c84e030defc002a2c785801e608001cf06af2c8068,
  0x80012509fdd48090081095d000ad4812c07d8bc0020080163300547c802405062c00763c6de00038080130d0110b080a8075aa000b20800ffd281d9c8068046e7c022e097686d00001081d4080f2b900075882880800af31c502880220800337004d7c80060818b3f000108806019cde800260801a510960f4802e08103ed0028e080204f1960001c2e5438006e53a3dc00640c8724000610c578009c08024af025bc080620802e0709179c81003feeec0044032b6c0046092f1e5000018804408017b3005320800403b118002408024cb034ad080d29c4104000c09dd3400240800e5901763480063ce580005a2265240104093b8cb00002c8088728f9400181e7f8c006208010a3006d4080e41bfb98004008277190007388134080222b02f3908088080007f080015d2baa01000208019510034e4804039b01c001a0800e27009a8880340800c73471720802a,
  0x27ca88000a0702b4000808857ab0000348034c2e70400ae0809cbf000210806e0967a4900002c839408285bf0007a48018080359b07710c803c081b121001764804801e834000e314a38001205a47c001001b894002a3674a0000e0803835004f7c80963d23c8003a91158c01a408004ff0117fc8098080346d00047c813202f1e800a80248f8001008003f108f6e880e6080009d080028d04681d00f6080fe090004608012080082734474c800a08001a3027558801a3ba544004c08032e904070480020856d85000128808227e7cc002a05f10000183af0b0000c0807d4d00afc880263a928c00427ccc78005e078ffc0114143424036e0805803021d588288c3f028001c0406e0000c0800d7906e898802a08001eb141804800608001c100a2d88014593fc00006086caaf00014c801c130e24005008b174002e08061cd000900805a,
  0x254304008008001d37536a4837c1e0e3401280bc83bf000004808e080006703c1e08008080dfc3006d9080164440e4000e3f4568001808008411f80f8800c0801c190a8700803a0e8434002c0cc8c83000004802808011a7026a6c800822c1e400180305e40042aaf5a0016208037610182e4821a08169df00037880f63fb8a4008c080240b053c7480de08004b101a1f8802a019ebc001008019b500402c800608136db000108805adc269c006c08000c5080031d03912d00920aabafb000008800408016db1b0cf0809c08001cd01651882ea01ee540024083b3f9000064801608044bd03939080066b12f4001e0a94880002080009505512c8070082b24006e080147500203881320bbf13500000483c60647c8001c124c8000060804c0d00048c8002065810001c0800059045cd8801861b3a8000c021c90001e0c818400d8085aac00540801d4b00159c8032,
  0x9c5f4c00020ab8b0004608a06eb0000b4803c19c5e4000208037a300e258804801cee802ac37d30001680800ce3006430800c080036d3e316880040805213032f70808a080058f2af27c802a34ba6800420800a39014b2c800e0813d51000ba8809a48e8d4002c0a25a402e608018eb0cd35080123912cc000862ce2400580800269008a24821805983c00ea0822a1b0002d8801008cb167000048806e080103d00223c8028021b340072080838f00e508801ed696d4000208008e1015748801c080268303df208048062f70002a080f679000174827608008f501407080060938cbb00000c800c1666740066080d0ab0007e080260b84d400120813865000d90800c0967207000028825c0807de90070e081320853eaf00003c80f008024df02c31c802a75bf880002080152b00142c801808081890006ec800c7079d400660810dc50004d080600800959a574f080160804db1001a7c80c0,
  0x1023d8003608104ad0003cc81080800755015c3c80980805855000e8c8036636ee0005208004e100c8dc80120803a87000b28800209dea4001e0cf1e8000a960f3c007208006d915c96080780818dcf0000908042084a50700012c82060215e00034765a980446024134011208014b7008658806e79b3ec00400801ab10009b48030080035b51b63480c8080004f08002d7035c3d003a0780180042080029508002f900f415010a0800097080037108a61100220a9114900000c80440802231044014800a8db7f0005c16d36800ba080098f126164800a080008b073b9080267b3f64002e08bcd7d000018801a08001af008a3480280c7bb4004408007b519c5d48036053d10047a08049e1001934823408027a7001474817208002c5007410800808001cf0087a0807c08004eb01d9b8804e08018c70bf93480120807e67000ca88026080531d00460480460800a670026d080ae080594500a37480320ca630000a9bdb640024,
  0x43a2000c0158660002223d774000c01c58400a2080011950e50081f20807bc70035ac800c08416830001748014080f3d7000c14800a08024170bcf2880ec6f463000640803eff014d18803c080085909e97080860803a6d004d9c816e0a70e6300000882c81294680020080021d032df8800a5533bc00060800029057348802016a4b800ac07b24000d4081d7eb000998802e0802b990113dc80aa13fee801ea0800b231a4654805007f97c001208030fb000bf0800c5432d800480add3e70000088042421b4400105e00bc003608001f75923c8801a033c1c0028042ec4004e08123bf000948809698ad4400b60666e0011e0830ddf0008ac805408000670eab1c8012030648007a080082706346c83b2080014b18678080a482883800460f36cc00322e52680024b2070000a20866a970000a4804c08074b90007a4805c9ac2ac009a,
  0x35e18000a0a386c001e08000ef08001cf01ff09001a42aa0c0064080229d04cc14817c4d6c9c00963667b80298062da8002a08002cf0102fc804e08007e17b4c6880027ad9ec004e080017b01bc98804c05c790019a0835e7500009480ea080cfb30038088016080003d0f5ba480202378d4001c5572ec004a0802353000850805801b7e000f8138ad0007c080039700b268804a265de402b24eb080003601a03c0052073290001203cffc0042323ad80072087a8450000e48002100009d1a10e081a208006796ce12480b008282eb0004fc82520800301005a6880f627313c0028052eb4000e0dccc0001ca1fa180030114ac800b408000fb03abc080de574a040002082cb1300038080465b0b0c0042081ed0004806036000aa08003b300a384808a08018df001d788016080003b046f8c81f4080855d006dc480a2,
  0x17a954004414f1ac003a0804c610308b8808c080ccd10007308004080041b080052f004a59003c08032f3009f30801298034c001208000c708000d351079900720800133029e44801208001b7067620801e0198cc000c081de670007d480324b01780042080009703a9e4803a080268f002bb080602b29f0005408005bf7d00b880a4897200016605eac400980803b23000994802e0800e21001b78807808001990348a880de0800137080045d01f20d001e080004708002bd23fdc1002002678000300b8a6001ba080f0a300126c8098080100316d1bc800a8508d8000ea77794007c0805cd10009cc83e60800259080db8801c081cd290018f0806e055d3c001e080b61b00aad8804c08024f50ba4e0801a094d031000014801c218394004808004098fa174803e487e08016e08008c3034d5c8196080dc3f0017a08090080028303ba00801808268ff000150808c01c88800e4080014b03a570800a08000bf0528b4801208024430864a88050,
  0x8001f3b12f04801208093dd000480809846ec70006008064c9004c9080660806f6500025c803a080066512fb1080260800d4f020c5480400823371000084810a256f3000cc08006d31a6018850a0800eb10014cc802e82e5e80072081551b0005c480b00800a31015e9c801608000530800191229189006e220b640022b9c7a800300800815b597b880e4080927d0020d0808c9525b8007c080138b15c420804e08002814214dc803008009c7bff4b4808008066e3000de4802208008e952452080240a8b28009c08021c7003d208026080fff1002d0480066d1918000c2299d000040226f800261e974c00a60cf9f000144bba3800f609260e500001c81a4080035f009afc864e904348001e08269b10002fc8018194d8c001608018e50dfa4080180800b1b026670812608079f3008e74804208427810000c0800c0800a7f118578800202269c001e08021dd0020c88034080004342528080180802a5f02f8b08006,
  0x80390100528c806e1b06e00072023e34001007ccd400240801da50ddd54802c08032a700145c807c03f054022290f30000b608020b9012494801e01cfe80046080115f03fa5c8044080058f0960ac8046082b8e30000a88282080143307b714800802152c0006584638001c04d2e0000209b0c4f00001c803c19cc0400d002b3ec004208001eb00e340802c08073850090288070080136d000c788056cfda8c03700815bef0001a480e008080cb00a18c80060198700022150aec00680810b13004444804c429dbc00320807e47016e20806c08084f700c7b8803c081e1370001f0833a77313c00ae08238c3000c008006080206303d254801a0f74c00046101064006208015c5001ff0803a0800115080031303b1b5006c09ba0c000c0313bc002008078bf000c5c802802202c001a0259a80024b2a00000a8043d30004e02d6f400b8,
  0x80e0530002cc801608000352c943081760804165027bbc80720b5100020408049df00060881c208001af08001eb0e6945002417564c0028080681701451480500802c590047a4832a49f0e8003a17de04000608001cf07ee88801808105f1000198801a2cf56c006408046c9026f4c8024080019108001f701217500960801843014a7880780800515008688803c0803a630005a08050080006d08000c502d6410058083f39b0005d0801a055144003a08e3813000048841a09d5efd00000c803e28b0980082452fdc0012080267b06eb50803e52a3ec000406780c002a9376c800140d9a300036cc3ff4002419864c00160807b170003308008062b60000c7d8828003a084a1a90001a4805408013871719cc8036080207d054c00802c0f19180010080976f0002e880240801931000e4080ae2e661400320803cf702ea80807208007cd003b8c801208000ad08001370a0029016c080f6530004208054019ab8001e,
  0x801a1701b074828008024fb004b0c80aa084602100007081680800aab01eac080041f4c280012080020b0d0d7c801e11a378007802032800502de5d8005e03114c0008080015d08001eb00aabd00ba080064d1ac2e88192080146f120c8c800c080041b0094b4800c0806ffd00029c804610fb1800540801915246d80813a1a65cc003a08003d71b0af8802a274d6400b006fe6c022008000ef017d24801e1e06480030080082326ffe8802a5f52cc008ab57520003c08000670800151168f79009008070190029e8803208b6c402800806673024864806027342c003c6482dc00360800dab00fc00806e137cbc00100801ead0535d48048081e7610008048008080af27000b2c80840800e751feac480480805a1f000a84805403071c006a0869493000030805a0800b892c1054801e0800ae5007f208054bebac80066080068309135c801446669400180bcedc0054165e6c0078,
  0x1205140078d368bc004e08002a105f05083d608001f301928480380199ac002408025cd0007b480a008057470038dc83b40c2c640008c43d6c004608030ef000ac880200802197004228801cb3b230004ea04a840006079638002698f81c002e0800cfb00240080020825cf70001cc8036ca9a50005a08004fd02edcc8096080223100bd508022aaa68400cc55b87c001a08518ad000260804608029030011dc80321eb53001e6080061f006e5c805e08004079cbad881b8080006d11940880880861ad70000488038083578b000488803c7178c001bc080073702b01882f2080092f0069e48002398d200004080c5770089b8806e1bebfc001017d48c003c6294cc00080800f9500a73c80100801ca501704c8150080004708000ad040efd002c080878f000c8c803a0800f070055088008080003d080049d0b0b5900340800649009db08002080df2b0006d48024027d6c00b41249f4015c,
  0x4787f001ae43b7a4001a0802c870088c080a011af0000f0080047f12ada080aa20f824003a022c08000820c768005a080480703c26c8040ad9dcc00060824d7b000078804a080166f0013ac8030b0ea5c00a008010510d266c812e1fa708002202b194000608016e521a39880120800e35015f6c80020811401000100809c08005e708a638803406d6e0005622486c00240800259007f24821c02c3ec00dc08a43bf000054839e11c7400012080157d03b04480a00800a6f00161480981caf5c001c08000d32eda54802c080121d2e594c80ac1463dc001208007cd16ae2080260ccf4c0048074dbc001c0337d4011a08830800060801e25012d74805c080011b08001a513063d00ae080069d002bb8801c08005d1049b00801e08001c100a9a4806c08012fd0033cc802c08031270012748198080288109b164804650a3a8001e08006bb0047ac801e08120830003608032,
  0x800ffb10eed08192080224b039c9c802a36694804b6080509300d53c8054b593bc00025e3960002408001eb1338c8802a0800e0900119c8042832540003c166538000c080003d08000679d5df1000ccebb58000a080041b0172ec804210b780014408093190056e8802a08009490c93cc80501ff2bc00882856540026080346308979881680805111004b3880249ca8d0001c01bd38004e01d1b4012208033410005788168245ba800a003a5480158080460902bcb880ba085deb30002bc81260801d95023738817a236ecc00602368dc00048ad80c0074088f9c00fa0809271008ee080060801df500b33480060804b130230288050080038b4a01c8801201973c01e4080038f00504c801e083109d00018080981210300004080096b749ec8801e080064d00600c800e0d523000240803401011ba880105bfd28000602333400967d88900440,
  0x23d7540022080145926c5f880060800b1b10286480620804c99000388801008fe813000048803e08134bf0001cc826208005f3003b8882d00a5078009002d138000e0806c9b01150c801e08001eb009860800408001df080049300ba79000cd780800030041ee00014336ea80016227afc003c04b7d4003608028490010088024080061700ff6080380351b0009608f1393000014804e08030a30022e8807e4c0dfc00101f1e2c00680801c27001c6c80b4080015b00db948060541474000c0379cc005a080035f024cc880240800407022540804818e890001201cdfc0180080475100889484600800fbb00cc548026080281b005c8080402f16000006175ee4000801aca4000a433e30002c083dde90000e8802a021bcc01360800359005c88808a09d0ec001a0b2970017e8d930c000e78c578008a6fc5540024080b27b00083c8046,
  0x12c920002261ea4400440802f0500071c80d0033e940032189e5000f4289578001203a764008c05864c00c6080026b01fca0848a080253d0874ec8002084ed670001a8803c08007610203b0802a08081bb0007cc800a08039a1000df8804e080080f05e9a4801e2a3d5000f008e4d0001a08035990044e480c40e292c001a080006708000951237c1003408052b1000fd883500385b800300805e13003ce8800a04155c002077581c007828c6ac00226f6e1000960e0f7c0024080008958ad5480360801085181530809e4da6c4006608002b308004450059a9007608015f7003d148350080132d0dd05480840801e89000814804606577800020800971188b7c80a8225af400ac069bac000e080e6ef0001008022086b98d0000e4802a0802881038d1880320f052c006c100005903ea34807608000b501e3c08338080017b04a630803a14bb9c003208fdc1b0000388066,
  0x80472900b6888470081aaf700011880121bac3400d24b38300040080af9f006870803287e684000a0839d750001c880c0129e880074080110535cb90803a0802d4900374480140802bbd0048ac803c08030670129d4800c0803ea100152c8016037308004e08074410132cc8068be4fd4000608000c508001191325e1008e08011470038c48006080009701d058c06604ee9400142e87540052080102b0cbee0805008a140002408075f5002c18812cc1f4e0005ea78554003eda3ca80076083a85f0000e4802436468c00f227d03000ac0551e80024080194905c9d084c80a0c2001e20806bff0024448012092408000a09327c002008125db0002a4802409973750000148082080003d0b1cd88002080183b0f930480340802bf900060c803c030054000e080c541000da8801056f1d8001e080061f00b40c8042086b0a7000078810e080004f08000e30d26cd00202337a4007e,
  0x4211c00fa0b1be802be081afa5000e1c806c0816669000f3c8002148780000608db8c00104e6c2400261537e8008a034774013e09f2dc1000008800608005ad02b63c80540824d6900012480281d8b9c001807de44003230fa600094080076d06d7b8802a33ba840006343218012e0800cf147defc832468f854045c24b1ac00520387780006080299b001884800c088d24500003c800208594650000b0801c0f2d78001ea0a49c004e062ee000ae08c72400848d009c010a0335180004039ba0000e080042508004eb00ab5d0036080008b0800115022079001c0800d03643b6080260966740006053918004058d2f80018080843b000648801408d2b0003a02dd5c0054080133700174c801208003f1005130805a0490ec005002e454001208000a302e568808e01ec9c00e642f9d0028c,
  0x1a5464003c39f8dc01260800853005430808008028bb0006708012080033543709c80540807f6300ff4c802405675c003c0d44a4003a062a30002a08005db01f3ec809e080004f080018d18f80100220801ecb0602c482e408010a306323c84360800ffd01e9d88012080004908000e9d8bd9d002008008c31b97ac800a07c47000300365d0015e0814db30000f48028080189d005ebc80381bcba401da434380004208189850005fc803a080033700c978802a240a8c001a0800eed041000801285cd3c001016b18c001a0c753800040800d8725ea80801408046df000c8880c40bb35000c80804f0900b540803a08023ad002a2480362ab2e0008a081671100189c80d208000591215d88090084a8ff0004088038873ef8005208003131422b482c403519c020a0800ad941f0b8806c08000ad7bfc00808c08080e10069288054080833f001e4080189c5d7000180f746000640266b80026,
  0x81a19b0002b481aa080008916a6f0836c0800f6744a9088022080013702e044804a08001f387a700802e193adc00500800b930dbe448022117840006009cf0000422ea61c003c021b4c00540800dd5002ab480364e1710001a212dbc002e08000c708000ef08d7210080434de0002e0cb6dc007208013ff16ede0803c4befb8000c5f1450003008001a3075570800c08000ad04882880440803feb003f10800c0811261000118803c080134336ec00802810e2d0002a0800cb90057b48056083d3550000b080340800115013128801e3ac6a4001e0816f7f0000f0804408003471e16e8808e0800209014424807808000b308005ad02097d004403f5a404d408064a300028481f00801085007fbc82b4047e0c004c0804453000d4480562d4780002e08857dd00012c803089a96c00022402c0001608051a1001b9c80062ff4480018080d58b002fe880e6d186f4000aa2cca80012,
  0xdae8e00046080024b00dac48078285fcc003605a9480018080c905000408809c08000974bcff080900801d87000ab080b601f4a40018080025701a76480420802b330025f0800a0c5a0c00067898d0001208026050185f4802408021b50008048080881114002403849400cc2c8e64003a0e41b000660800481027cb481e20805b250134608450080096b0053008088082fa790000908006067b24001e02bae800841ecba0001208001df030f0c80500809a55002774801803b80c003ad32978000c0800aed04b060800e338494000c08026650692bc802a0800463031348801c0801feb005be0804a084246f000124801c08001a5009924801e04b318008a08000df01b24c80361ab24800ea15768c000c33bf94005a556428002a0804b8500a0a480fc0800b2300312c80562204c0003a23bddc00a2080016110fba88044080953900040081fe,
  0x800dd30bdbbc804c08005f308e83c801421a73c048012bbcc003c09018850000348016083307d0000608038080e5250004108072af39ac0006080022d009880809401d1a8004a0502fc003a09a290007808000c5013ce0804a0809c9d000cac8150099218d000014801608026dd007b00801e080038f0872c480500815c1300046c805808016c3002634806239e9b00018097580000a08020fb00ac8c800c07404c002c08073c900094480520800ddb0343c88012081b515001944803c08012bf00366c801e081ca47000180801a0837b6700068c81c803238400b40c254c0048080603700098c80820ff540002a14f8ec001208002e30a1aa88008080b131001b58805808002ef175518802a080961f000744805a080adf30007808054080a0b5000648806c8208000020022fc0009408008ef002da8803e36c13c013003188402de08109db00220081980800b6f1dc770800a01e924000e,
  0x807fed0004a4805608098c3000490804e1df91400101b55ec0018080374901e7a4802a080c0b30005d0809e02c2e4006c0828775000104801e08001f700e600800c0804c210013b8801007dd1800060330e4008a0814e610003d8808c0809ca30089b08046080033500606c805c61ec740288080629502339c85eeae6320001c7ceb58002a08008e99b73b4805c31445c003a080009d08000a30190c9005008032b300075880284cd448004e080075101ccd480240800ae70040d4801e141318000e08001b700b88480281203e4000e08e6021000010802e0800239029afc80ba0801105001740802613da2c0016083391f000108805a080199300093c801208b37eb0000308008119ea00030080226303328080340800aa95cc1788008194f6801300800e5701765880ba051b4c034e08f40f7000018802c08011a10137c0800c0800a8b001e28802a080023b08f6bc802e0f5868000c0800b2d285d20800e,
  0x1bf9c007814c0dc004215aaa0009294f87c00d6170c7005120800f6700205480603cc8d40130080020901b56481a00810b8900299c8024031e140030080cbb90002d4804e08148a9000ed8807808a175f000028804608000c19d5f6c802a080bff3000228806008057a90004c8800e080005908000973a53ed000a08001990313988026061774003c55cf94001c0d968c0006080042d3818408068094150004619f86c000e08086ef0033c880a6060c540002cf3988002a75442c002808000b3021c24804208029ab02a870815001de50003808001cd01b1c080e80800419040f5081ca0f184c0532088158002008152950009b88006026654001003932400064ca40000b408045ef0260e880361de92c00180802e3f00150c804807326c002c081a1230020cc804e080011b09da18806699d6540010087059d00003c80261409c00082,
  0x362e0000c2107e80010234348008471bce000660800065038c94806ea4280800de080a247002a648082155208001e44a054007408241390000dc80de01c6b8010c0dc140010408862ab000118803a080025f5150c4804256dfc0004e08002dd0306848038080134f08cbfc80225aced0000c0b5f080026089cc170000d48046080d34b002b80843a8b8cbc00be080edbb00075080300d4790003008024c5000a50800808045d9023240800a0800833005b74805a08025f901ba988032393134005a080715d0174e08010080004f0771c0800e080097700533c803408003e5052fbc813409102b700002c811208008bf5049308008063920001216c69c005e08001bb0d1940809e0806a93000c44803c24a004008460e93c0058095fc4001202c67000380822553000bc0802208003f5018e1c801a282928001c08057d10277b0805a08edcd90000248024,
  0x8019b1000f54845e5aaa78000c02596000065ef75c00160a291800080803145000718802a0802149000a3c800a0812e6b0000f080620802c39000c2c80480807b8b000c44802805ec2c0032080098500eb78801e0804adb00e45c801608017f3022e0080240802d9d01198880020803401007454801e0871b8000a0800e8f0056f4805a45e43001f2081390d0002f48036112020001a08001250dd35c80ae0800a7f001790800a080309100db6c803e0aafc0000608016e500e68c86940888e3d0000fc8038b643ec001804fb44000408087c5000444805608034bb000aa880100580980026767bc4008e080328d006630802a08044a5000dbc804e08028db042cc0804a515954009c0800cb52d01548214a7d68400b608c983b000020800a031c1400440801357025f7c80a00c261c00020800a9f006800803a320ebc0050bf6ccc0016080094903054080ae11af540002,
  0x2cdb8c00f001a63c0112080cf37005160800608004a90e4f24808c2541740024a12eec000426d7bc003608000257da840815c08002a1005f2880300871b9d00004880c208031030053ec80702ea13c0032d181e000040d1dd8001a1e04cc002808d59401ee0806ca90051f8804816956800e808001a51a1f4880060b65ec00ce721fd0033c08002cf329ae881b6043094000a62b5d8000c03fd200006080037300597c805c08005a7003ee480de0808b5d0001a0802a080acbd0007dc80be0800101134fd080320736940058080046900c384803e5c24000006033874002819277400120800745501d8080063a6d4c0030a6de2c0026090b1c100002880a0071b38001e178af4000c080803f00033c80d20800b650083d080080800b8d020f80808e081d3270010bc8030085360300003c806c0800fd900129c8132080008b01c428826a,
  0x3fd680080080bc41000328802408019a300142084c208008bf43dd0480de080052f0059e080040801c2d006e58803611db1c001a080043fb47028806408026ef00d5f08002080009508001670346ad0090051ca40004080002f08000e9074e2d00489378e4001e080013912c7088048080010d0343388042215cf400de08027b30d504880180801fb50c2a48801806bc28000c08014e30013b0803608023b102ea9480900802d07001bb481a6086f2a5000028801e04a6b4002a07ae28003c080012512b27080a0080103f5a4b90804e0806e29012534802a0803b11044ee0807e080055128c80c82ca1af1f001e208086a5010bc48036104ce0005408004a90243e880a018cb2800420803f7d03d4048072080062b0063f0807e81f66c000c407b4400500800c83068e0c804e04144000543b9f18007615bd3c00120800371482c2880480802c9f05d13881b20829f1b0009d4804c08017c900765c81580642640054,
  0x80010f020f34827c11928c013e08001df10857081703ad3b00034080048b003948804e080031d080085100585d000c08043f1006f24805c0806073000bfc805a082744900012880060328ac001208013370a8b98804c08001070798008044082491f00009880240800a97059c308066080266f001d24811a083b537000470824094adb0007821f7c000100801e1700fc60801e0acc04700000c805aafcd700024,
]

theorem S0 : RSFrame.seg 52065060000000 52065060997846 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104510500410114504114400114110004414514514410114104004414110104110104114414514004410414510104414404510114514510014514410514514504114104104514114510514114514510104504114510514114114414544554455400555554104515514515514155551514514554515114415555515555555115555554114555555155555155555555545554555555545555555555555555545555555555555555555555155555555555555555515555555555555555555555555555555555555555555555555555555555555554555545555515555555555555555555555554555555555555555555555155555555555555555555155155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065059991808 0x0 D0 7617 = true := by decide +kernel

theorem F : RSFrame.finOK 52065060000000 52065061000000 52065060997846 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104510500410114504114400114110004414514514410114104004414110104110104114414514004410414510104414404510114514510014514410514514504114104104514114510514114514510104504114510514114114414544554455400555554104515514515514155551514514554515114415555515555555115555554114555555155555155555555545554555555545555555555555555545555555555555555555555155555555555555555515555555555555555555555555555555555555555555555555555555555555554555545555515555555555555555555555554555555555555555555555155555555555555555555155155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065060 * 1000000 ≤ n → n < 52065061 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065060000000 52065059991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065060 <= b) (hhi : b < 52065061) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065060 52065061 RSData.cov b hb hlo hhi
