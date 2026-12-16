-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065206
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:57.346004+00:00
-- url     : https://prove2.me/submissions/78a8b378-48d8-4fee-9122-3518f91ace7a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065206. Every even n in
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
  0x345c7800060817eff00200480388e82440004394c2c006803f8bc0016080001d2f7d08800247f1ac00be0450a8003008dfa05000078806c08000e308002ef066a2100f00897c0000c080095f04c9c8802c045350003a04b864003c08001d300de3c8014080254b00cb14806016061c005402f36c004608000b5080022d02dfd9011408001fd5b3da08672083db5f00015c8038045cc400d2023518005e080018d09585c80020e021800540813400042587e24001250b94800340800c3103fed08002080015d00b45c808408026d501c4a4805808039b300080480084d6df40036840a18006c0809df10003e0800c3686f800100805e39009ee8801408000e30fd0c0800a0801169001f2c804808020ff0015248012080ae71003228800e09638c0022080021d317ad880320829cf5000d1c802a30cfa00046080006708000b50d8e65002a0800025080049307200100500801ec103eae09634,
  0x3bf4980090adbfb800361329bc00282d54cc0014084f5a30002a480040a5a03b00000c80020833b930004a8803a2c41d4001e08035d5001b1880420803d970024b480540801723008904801408f745d00004480520801fd309c0c08018080015d08001df0364b1001a0814ffb0008ec80940800623003bac80300c993c007248ed3000d808000a308000a71098c102c6080e0f900373c803a0800347017c4081500803a1f000720807226c0ac00aea93c2000127d5c440002029048000c081b7bb0000e0804c84460800205e00a8002e08004490151a4800c032d0c000217c6f000120abc5c00960800593108b0080180801bef02533081c801b44001a4080011902a3288028080458f00a938862008002e7005648802405c860001c01b8b800843fc8a0002608b27ed000094801c080cf89000a8c806801a204004609e4000008080059f814f30803a019bcc0012,
  0x8002930369e880a01296480026080abfb00020c803413796400620406400078080878f0001d0821c02e168002a0803d190031c480b2080ca73000de0808608073ab000854801c08005cb01197c812208092bf00057882289efd88012a080766300119481b822135c003c0800de506eb7c80164861e0000c08cd313000018801203ce04003208002ab01f600802e08070630051b4800623ff880054047af00024157ab800060804f7b0006cc8062080138b02db088082080157d07bd44801809c420300000c809e84f0f803965c35c400605b5dac00040804d410022d4803808003df00a24c802e0801de1010ab880200496780058189d68008c17f2a0008e021024003208002c5577820803404d178046a746c84001c0f1f7400063350a0002408280ab0000d88018520c68005c01af900004080006708000c5039df9003608007c90028d48002,
  0x875ccd00006480182b718c002802d84c0006080003508a0c0802a080b27b001c2c800603cae00018082a6d10007b08056080b119000284814246c08001080802c0f0005d08356075a64002a0a7cb0004004f35000ae08038530015b480f608011e70c0228801a01a84c00780800fb5006a7c819008012d101c49480b62d0b080070080002b08296880260802e9d07393c801e104e90000c08002d706765880602017280084028c10000a0800b03003324803c03588c0006080125f00ab788054051510004e08007d3289d94804a0221c000e225e0cc005c0800eb7670d8c80700801d690e244c8342080efe10002a082400804fd900042081fa09595c008a089e29f00006880040800d0f0024f0800c01be88000832a418002808021f5018a08802a08003d720d68480245e322400b4202ca4003208024dd002f30801210117c00060800ad930e8408024,
  0x8006bb25ec48801408002ab020350808e084e63100005480b4720f6c007402d91c000402f2a4053c0802e37005cec800c0ebea4009c082bbd90001cc801608000e30ca818806608000650312848036478ef0000608007b5006894802408d0bf700003c804e01a88000320839c1300016c80460800a610600f08048080d099004b008072590f7c00687505a40306056840002801ecf0002a080e9b900033c802c08012b5013144800c1db8d4001e0801dc507c8d0802808009ef4552e0813a0828af30000bc80dcbc0454002c08415404e6166e50002e0800d850ba8f480200b881c001c080d3930052748048080149f01854c80302d34ec000608001cd080026b00fd81001e1c1d24001208005cb002fa0801e8af57c00482b7c4c0056138d780016163dc400260802e5b075a30805e3f24e401760804be50010488046081827b001974809208149a70006888006,
  0x80026908004b1007c8100da0809b95002594851c032d0403c0124eec00040800139241074805a08121cd000288801a0b161c000c0940ac0028080085f06813c800e2c0de00028929fd0003202afac005808005f301f9d4802a3ff018001e0800bcf176e14804411e97c00162582b800420800133080018d0de9cd000208009d9004810803a03861c00aa0800aab1baeb88018027668004604f73400860803d0d004220806a1ae52400540800827a972ec80380b3abc00060f11f8005808001fd1210988590230a38027608020c308c42c800a11290801024b16bc002c08004c704154c8054080236b0ca0cc800a6a8900001458c10800520dcc4400020928dad000010802a08018d70009ac8012080538f000ef8802a0251b400280821f190001bc807202e6b000420800aed3f770480240800d1f0310ec803c081209b0008348026195b200034,
  0x81b7c10008948048798ccc008a08016a900d8a881b20c3934020e607e7802180420c8004c1fe1e0030208052ab01f2ac804608035c30004b0801808088a5013e60804a085443700025c8004080013308001510216fd000608000ad0f85f880a40803a3100c4308006083cc4d0001ac8022028fe0003c9e9838008c1ca950000608032b307d2ac8028050c64000c18980400028ab4880048080028d014198800608009551e7abc803c2d7814001c08064a300ccfc83c20a4b2806caa5aa7c004a08017270053608010080151f000e408024b3e1b80006080189d0951b48012036dc8000203a624002a0801387000e908012080007f08000df0a5a65001c08050a100be44800e0bab980048037dd8001008012232d679880080260c8005e08304390007ec801e194dc000083234d00018080082782a80080640c7ba8001e062b5c0032080d98b003ad8810c,
  0x8009494f227085dca60e78019a055dfc005e080d21700013880080804f490057c8800a0807277000aa4805a03c450009808001cf01b86080120800283101b1c80286548dc000c08662230001bc803c3822e40014d58434001c04f1f4001a02a9280022272634000808029d700e344804e183658004c0800107028a4080ce783cdc002a08007738c4ad0800a15e07c001e0805b3d0009008008078550008a03dcc4029a0219280012080683b00025c86404c41fc0098ae7f94006008012fd0144c4801208036ad005330802ad691ec000a072ee8000c080023b01611080124db67400020801ebb0a824880c411e140004a08189dd00019c801622b90000242240e800022c34440034322524002c0806c9b005e7c80160812f9b0022388020066e080042080457f00361c808808028310e29ec8036080002b097e18801e,
  0x24f51c001a02ff3001e4081d4a30004f880062b10c400c6026970001407838800ac0800751002c10800c0801c8b01bee88020080007f0d2d18800660ae8c001602cd0000b01a1ce0001603195c00120f70500104a06cd8003650b06c003c02d9640078a34be4015c570f9400283078fc07c40800971001f3c802208c33bf00006080120805c39004fec800e080049d00506080580834915000390801e08012df28a8ec8002080431f0184108006ca5e2c001818238c00041de3d40096080003b346800807e08016090010ec802608348c7000098800c08002ef09c460801e2ff164002e029478002008039cd000878802802c5c8002401f8f00032920d8c00061ddf40004c0805e27000258807208061c700960c80180aead400240557340006080028702bd40802a0804c67003aec80c8261ddc0166,
  0x225fc008a041388001e0f153c00440800ce300a1cc80ee081f3fd00010880022bf0340040080210d001d64811c8acc6400460800035088f50826608005db0f79e48316087fa4b00013881560c8094015e218030001008003010fc3f080d40724a8000c0d20700022068e2c001808029ed01c6bc803c3b74440006080183b0041b880140800ac10020f0800605a61c0024081752b0029a4805a08003050c4ec880a8080421f000e0880b8080df09000138802a080f779001b84800608002c502b818805a08016db00c59480680834be500031c802eb62f38009e0b6c2c003c081b7130000c482a0080675b0024a48048083f67100004480b2060900003c08000b35423888116810d0c002201e858005a08222d70002348014059ce400be08000591260c080d808000e504afd0839e0804ad500ad8c801235da70003a0803cdf05652c8086080074f002870801c0800329015558802a,
  0x8025ab0008f48048080059900461481d60841ccf0005008036083756d000164804201a63000a0080074bca19d0805402bc08000e0801c091a43dc8028080ba29005a248002940598002a01b064006a08075b9005fd081500442b0000e080452b0022e48036154418004c68a990002a18018c00321da998003a0802ddf09f924801ed4c3b8003c08001e709cb70802a0800a812584ec805c08009f5003d94804c01ccd4000c08029bf010c5c80181f41fc001402d92c001c7456a4000611164800f23ce77c02503c2cf403e00bf82b700000482520800b7b003a108078240340000c08024a10013d8804009118230000188056098fe4003c1dbb7c000a0800593272a90800c08202210001088024080179b1245f0806e277654003408000a70abedc8086093ac000b20817819001dac80020801aab09ab38800a08000f10127a4801e0800abd01d478801e,
  0x740b4005408081890032d48024080463302dd3c801e08007790981f880a00802897000588804202f10c003e74a0380046aaee9c003008006f70354e480487826c400c829c744034e0925d2500002080640826f2100010880c257cc34004608000a308003df0628c9027812d91801c802f4b80012082f8bd00007c801008208b70006b4801e049c9800d20800eb1179d0c8054098994000c039e7c001e080011b016c38802008077f3000238805224f54c002459586c0048081645d0001bc800208056ff000d58802811e2180024080314b001d10800e61b33400285009dc001a0800269080035f00a55101900801a3f01527080c848d64004c60dd91c00060800d8d662b98803c08002d7007230803c13c5d80038733988001c028650001401bcc8001008038dd03d30880ae0802f4108c64c801e08023c9029250803e03043c001012a7dc006c,
  0x800017380dd880a402fdb0003c0800fef3f1a48829a1585c400fc08006553165d4800c085af9d00012480e40807163000cec801e09fabd30000108030080100f0014f0803a080007135b1048006086946300009080542477b800546431a0008ac586a4002a1e8aa8009c8757c00032645314002a0200a80136080004f080035b04815d028e080030104350080185f2a70000c0800757004e48802aae792c003210ac00010208000ef013f4c804ed80fa005384f0b30000e0495f40018080f499000284800a057c30001205256c0030216624005a080c34f001c68802008001510e9a98805e122e8c002c08050b7006d7c8046024618002c08008bd004a20800a080570b0101ac805a0800e71092418825a08096ef0018bc80a6080070900bdd8804401c690004c089b25b000048805a0c7bfc0012034ce0005c181c28004608f74230000248014,
  0x9e6824006a377c10000c08042610024488014080b9a70002f0806a080402b000bac80560800af3005a7080d0306270013e080c0b5005d84803c080059f00369c825208008bf024348803c2d4aa0009e02c95400640814f4d00026480143c916c00120d471000120800355080052f006ddd00d802f7f400d0080ee4f00132c81220253e8001608000ad078a5c801208efbdf00004880260804fff0019b480960800ef9010270807258435c001e08261fd00007080f408019ab11cf5882a8080083f002a3880840800407014f50804608001610bef14809e7fffb800100a72c80162080045500372c801e28a2980014308a20004cb240b80032129974002e0800095080017540891900c875c0880048080042d29465880164995fc002c08058c100029c800c0800dcd090c0480300883687000074805e2709f0036c08001c929c14880500549b80016080108511c22c802c0800eed35a2a4802e,
  0x8022bd002b208062080840500257c800c0b68b40184080064901f86c8060080065507221c809e0801fb501b0408142080035501c5cc80500caf0c0004081eff7000a2c80680813a1700013c8042cfeec000820800fd3548cac825a08000ad080028102654902ee080011b00e86c805e061650005008008291765f0802e3c13ec000e04fb08001c0850e87000120804e08107690003fc812e080567500cc68807030d69800080bc84800420dbff40046080009508001cf021529005418618000ce0577f4001008002f5080035f00b37d001431f0cc000a10d7480012b9523c001208000b30f6cc08012080023943c1ac802a0800e2f004b788036080154100471c802c09519400ac044a0c005a4785d8001208096fb0036cc80061cdbc800061a5d4c002c080043f0089ec80b83f83dc005628652800723b5d7403cc080c149005bf4804008001a50092c4800608011ab02ea40800e,
  0x6bb2dc00120800329315bd880360339c40016036bd0001a0800083080013301ed3500dc080007f08000c101e6550342cbac60008c8d7648004608002d7005e2c80120ae61800782277d800144fe10000847aaf680054080018d00ccd081ce0cb17401d8053604016a0a2862900001080a80800557009f20801697c6d4000608006df014028808003aec8005e6f107400420811e4b0002e880020815f67001324803a0801ec70c0ab0807208011d10044c4808c08c5e3300002c8192080008b044630803002395000346b5d5800740800e950046a080340805ba300bc28808a03cce4006c3701dc00c0080017b08001f301dfc501b818fb8c017e043fe001860802fb3001fd4801208000ef01e2d0800209b43400a00f59dc0024165e94002008018fd00d1ec80640806df700021c800e0800a9939fe008030080657d00aee080160805d3d0010ec8008b0fe7c01a2,
  0x804969000c94801c75d434013a03408800700318780600080010d6f84488008080a87d0059c8801e0802afb00115480ac02a06c0032080051b26fc508012080058f003bd4800c080230300ad0c80522027700020080d343002c30803a08499bd000174802a4951c80018026028000c080003b08000f10794a10090080002b08000d30a65c1001a0684ac000c0869fbf000044801682b618005a08006c504eec4801208009c70087308074082c3fb00080880640800337007d40802002080000ea080026b01b68c836a081a597001f0880aa1aca940196083fd370000a8830817b448001608001156af074806c090ccc005c67dffc001608001e728026080540c6a68000c053160000e53a71c0054080502900074c802a6ccde80058080007f042fa8802a080024b1bf2c480200812b2300046c804808175810001c4806a0e6820003c08004c70381a880442980a000240801c810025e88006,
  0xd9c2940010080239503e82c80542ffacc0018086549700011482d202e8b8045a15f86400aa080087113c0c080a208001916a313c802a08003b9004b68805a1eebf4004e0801393018e48803c08000490777e080342b30c800420802cb7005814800c08000c108000f10a718500300822e9100006c807224b478000c08043270055808078080024b9400b0802c38e9e800401387f8005008002510416d880880d0038001a08002590102bc8010d897bc00360801e0701a9888356306694007c030cfc015c1c37ac02ac16a24402a2087d3e9000070800608008bf171d048042080018d01dec080bea3938c0002bbd6c0002a080a457004564801e5b7770000428dec8001e080e2570001ec800e08078070003d080420860a4b0000ac80180801f970a350480100e223c0020285334001c0f3f3c002a080035508004cf010591003e083953b00007c81540a66140134,
  0x4a9ac00a40802e33003c94805e02f0a0008c032d3801c80ab628001c7e6f0000da0c623c00ae130a900028042f60003608002a500780c80180de4d400386636ac00360817e150005f880823b1f6c00062d454800f613571400420dea0800cc08002c50062d080420802e850304bc80f2080ac45008828801634e09c001e0802ea30005408062081477900032c83a20829f9900005880d0524dd8002a081133b001cbc807a080031314a65080420babbc001e080098f005c3080460800e17479d84804e0801fe10082f880980800059044818801e08022db008804800404161c00300a15d4001ec42ac8000819a4380028080e53f00043880b6081401100018480940b4b7c00140801f5104b88481440801cf9000afc80c4080f93b0010a4807810000290ed864806e3ecce000300801169096400800a081fefb00015c80f60800017080001fb2aa01000e,
  0x3fd080008a632380042081f35d0004ac801608002f937147880b44cdc40005408019ed00b80880181569d8000205cddc0012068fc000220ddc64007a034228012008108d900026881c20c57a40010080927500062480060296e80032054b2c00b208072fd004590801e0fd2540056080074f4289c8806a080345500737480120801183002d90801e0800fbb003dd4807ac6e0c0001c08003711e46f8800608031430020dc803c836bec0096080065b00fd68801808000a7051138802448ee2000aa01f37c002a173b58001e0814a4f002d64801c083221b00063c80480815b0b000294801e0802c0904ea9880180459a80012080ae4d00054c802a0800c4106687080061041cc0014080038b0ec3248016081d0b7000570809601a3f4002408022630661bc801808030a9012924801e159bd0004408017091a4398812608000b5258db4821036f85c001c,
  0x80008b019620802a0804ed1007e0c80420809c6700778880140cb020002808035dd000a508012083e5bb00005480540847b310000fc80960609a800d20801a2f0048b48062050b90024432c41800c80a6298005208000e3015804803826cb0c00100801aad0b802c803002d41403a208003d707b180806c080ce21004b78800e08cf0f700001c802201fea8000c0800f25030570803208002bd0097f48040700554005a0814c80038080321701745880660800a610884bc800c7f15b4001c0808cb10075cc8098082be1f0000f4804c080119b01f554803e0800419237de8801e080d4f9003644812a03b178032c44fba00016080008309b61c800e026e48001e080a29100d40c80240805989006cdc802808022870da1b4802c0803ebf00121c802a082a7804b06c01d800040802a5f001fb08036080020b1f1994801eb961d8003603f144001a0800fa7331b2880de08001df080041b0080850022,
  0x800b5111ddf88018703368001a02a07c000c08003e50201ac80ca0800517003438803802cbe8002808089570001f8800e096455700001c80820fb6b800780856080002095af3900001c800a0497400024080036d132b5880e60a0f3b1000014802a08421910000b8801208000950406dc8004080bd1d00225c800e081d6f90009d080280b214000500800089625b20801e02a28400b4080541300154c80d6080038b00471080560808747010d148064080150500663c8042080116f00c618824e04bf4c032404357c038e0322c8001403533000100800fad0b7f3080186d3c2000b6080561501758480360d9a78001c08002e72921d080080800047080006523924100581f6a100024080050b02c238805608018d101408c805808000b502c1e4802a60ea78003c0668a0001e1a12c40012080ce47001440801a36b06c00300803ae10007f4802a08032a70018f88010080013d071e08800c,
  0x81b0a100029c800c132824006c7f44c400f4080524b01e0248020080139300bdac800a08001fd007f6880120800607034e24803205d0a0003c0bda48001e023dc4002e01e63000f6730d7c0134080b4670005cc80480ae314006a080163d05d6d880cc0812ec500084081c816d370003208001cd02b2148028080c9eb007b84805a080019101bfa880260f070400420807d1d000368802426a07000e8080024100a3e082d8816370007608012af005e8c809202cde000180286f00036080e3570001fc80a0326ed4006208001b71eaa00819801ebb000a20bd77c0058036a2c006008662570000fc8006080015b00cf3080266d780400340801d9500a9ec800c9f6a5c002606de98003c0802531009380806608074ab000364803408024bb0ca0d4802c44d164006ab41da0001a12a4e40586080b91b002a60802408009a92141e88030,
  0x822c550009308042080006504b744804e2552d004fa301da4000a08335e100088880028aa8640090085e03700005c8016080098912f4f880621c1b04013805b48c005a08028f7044b108004804ca80090c33708017c080015d00ba108004bd81d800746dea40000c034648004808003d7005eb8802a0e0fa4002208004250e86808006080309100057c80060cd75800483e44080050083e05f00023881e6093994001008007f701785c815e10000175c94b0840008005ab01e3308078080b9ad0006608066080010d0132cc802a08033cb00f18080840800b65003be880062df7bc008008029ab0de0d480420b40f800300802467006118801c08001d33455d080e008002650381b0805808004c7006de0803e082971700005c803a068c1000261e11bc0030606b2400a208002e300d70080940919c8016406d31000d608000f108002dd09435d048208011d10108208006,
  0x21c24006208004cf0314208064080b9510004388014185ab00144296d88004c0803d03000c30801e080411100a3d4804e0261a8034e099e4d300000c8036080098f003f30809c08b3113000048800608c58c008c11d85c002a0b69c000120801b59001b1c806c080d217000f4c802402fd74006a0800e5702dbb881e803bcd8004c0803c850009c0809c038bf80032888de4000437436400720800c890011e880425594dc006e08636d100003880040848b410002108014098ab8003c7c2fd000c007ea9000841db28801ec080892d0001f081200800647004630834e05daf4002a0802f5100b860800a055014000c256a1c003c080d3210030b4803208106c9000338803c02752000300801a9300a3c0810637ac64002408010fd00b5bc807801b39c0024049eb40006100000d20875880680800fd9158528804e08017b901883c8106,
  0x6e9fcc00340814b850003cc80441086a40096081d1c50003e08088080014b0cb790868a6adf34003808029470019048004080a4d100579c800208006119c214080108251e0006c08000475043d8800c0800b2305e47080120a95ffd00000c80560833c470002e080f410000df37f4e88018080b5ab00556880121f49c4010e130f380080394948002a080130d03541c802a0801cf903efe0804808006a30036d0800a0800af10029ac800e08001b700bde0801e0802203000b9c802a04e070001e3b5fc40028088c03900003c80080814183002984806608001070746a8808e080159700642c804e080015d080020b03a4d1008619eecc008a080906d0024d080120814c230000dc80300800949022ce4803c08031ed05ea4480160828745000168807808007271ddcd8809608004b104bfb4824c319824003808427370001dc80c4080061100747c805a0800641276d98801202aaa4004a02a31000a0080122b005c10808c01a6c8000a,
  0xa825400ca0800565002a48810a08007cd00ff1480ee0827d9700046885b80aace80032080143b0090d480240804eb50037fc801008079cf000444801e0abed0000e0ac9ac002a080011b7aeae080a808016691217f08018080179500146080660800e1d02cb7c800a080013971fdc080240262c8004a0800e7d022a8480040801387113e4480c008004c100452480321149c8002a080299b002374801e080d603001ac881b00215c8006a183bac00140804031000f148030080014b0855c4801608058ff007080803652e1ec0060080352d00396c816a0800af102d680824008008cb0a8e0081429ac6bc016809e8a400e4056514000c038acc00020800aab18a64880121590dc005ec2b2d8001408911110000408018024010009a019d4c0026b32c700028081be7b0012c080bc70e5380078080017b01b4a8800a080391d04092c8078267024001e080298f03c768800e,
  0x39eda800023be3c4001c0806b9500060c80420800de501651880781a19d8025a080011b0ffa3c8064082357500012c80360811bfd000e4082a80819ab70000b0829808000610a4f4080900769e000020805f7701272480b4080004f3d77ac801208001b1017db0800a083adf5000444803e039b800006097a079000014803a08000df89280080208c6cc0001640ee64008477b4dc001a0a52a8003408019b5015c9080f2103dd400f61a176000308194400054699058001c080002f05b4a0c8040800cc7003738803c08003b32a906080140800bb900c928800abf9664002a021f30002610e3bc004808001330ae644803c083d67f0005fc80220806371000948805a0ad9c4001a080187d04703080280801369071d008054085fe13000138803c10c260001a08008a500ad248012111a28005a0b056c0024080003d08000a32ae06d001808004d50d435480dc75111c008c,
  0x8018d700147482640b336c010e0bb828004607847400c6052830002401b798002cbe9a30001020b9b000ba080e42b000dd480182d3b34008008006c5017524800a08135890032b8805620f9e4001805188c00060804b0d0003508004080b69f006528802064cb080018aa5e680004080335b0086d081ec0396d800e608010f326638c800608004a302bde085ee03524c0004080004708000bf04bded00440402f4002a5806a00046080075101a04c80245ecb9c001ad3f868009a53bb24003e080041912c20880de080018d01015c80307c65dc0004670044002406732c0050470824000a9a3f08001e0800e4b001b6c806e0801f7500695080186307c0002808022030006f080545d193800680800095367ac880160db834002416704c00200802b3d00a87c80e29fe580002a08008530199ec802a,
  0xbb78d400aa09f1a2f000010807c059598006c0eeb60002a0801a35072354807a0800727019228803033282800e40302f001740800a9726a8788012b9c4f4002a0800b11001bb080280801b9119f2c0800c080175d032bc8801e080871d006e1c807e080247d05f19080265d02740046083823d00004880d824ef580056763004006608000a304741083e405010800280804d33001f3883d86d62d800300806f610018d88008080013708001f300d6290028080027740d56880660801981001eb4800e085a1af0001008018081e38f000170802e08036bb012204801a08001b10b7340800c08036e9036298808e28287c00721c6ff8000208000df01bb0c80220800eb1001620809c02c538000c08018fd001170805c01c3e80022080055101c65c80247229ac005608081bb001360826242e9c4013e08056e70013e0808c038848001e0807b37000394801e99fc10002a080315d008da480a8,
  0xb69fa402ac081eef90003648274083ea43000084803e0801a230020e0803611fee4000c080738500580c8028041d0c0020504034002e12ab90000c0800bdd0304f88108080665b009f48800e08001eb0470e4805ecc7a10001a150f1c000408007db57aeb480062bc8d800d20857b030001448014080771d000614800c02086400640801b3b03c0b482a8080051102b8048190630204015c05eb2400de080077369bfb880c65cebb4006e9204d000340471a800320800f4d00e984802a0800e2f08825080100ac5f0000203b95c000a0844c15000348804849453800020ce53400180801d6301d7bc80481d572c004e0447f800220800fe905a984801e0800be1016a88808008000dfa2f7d88124086f4c900006080980809cbb0001f0803a0800a5710d3348080081359b00026c807808024df0c902c82022ad7b800082afc5800240caa900316,
  0x81c69d00030c8048227eec000846a5dc001201ba90000632804c005e06f588005a0818aff000354800e057e98008a080070900341c804003f86401460800c25008ae880de08034bb009df4819c0965e2d000024802c266b8400240e14e400763c568801200800067037fc880500801051033a1884e6080a56d0003bc80364b35e000401279200038080204d028930800a4fe324000c32a4ec002a1d3190002649e724000a080006b0cbbb0803c0801d4b005f2880d40808771002e308046080079f0615b48044080009504b3ac800408001f3080082300b935002c0d310c004c08016b50018b4803020cf94004e6a759800080c9d48000a16f7340018ba099c002aa1370000300800a8b1421a081d6080d62d0057a481a206171000a8080015110faa0800642d9a400f834423c001ca2d3d4008c096e9c003c,
  0x5e50540012080082925bfc0801808053830327f0803c0807d3b00ca988006209f04004e0808e69001e9080180853b3f0000c0800c0849a8017c0831bfd0002f0800a080aa4d0014f480120800edb017148801a08018711a7cec804833368c00580a0734043a08010f3003610816008001b723ed70801e63ff540012089cf5b0000f080500802d71000af0806c080486b02c0f8802e080042508ad14803c080078b0033e4805a0b5290004a0864040106080002b0dbc9080140801a3f12e0a8805e063f54008608018c709e26081860a8ba4009a0801223004e6080320718dc005a080970f0003f8802819be58002a08003e50b148c801e6806e80032b7722c000608092cb001d38804808732d90000988016080008b020ab480b4045324006e080a5c5000ad885388881c80048023b08002408016f90009f0807208002870467c480020803bad000698801c031350000808023f9000dc08046,
  0x829c7b000470800a0ec22c00083b8d24005a301c28000c52c960001c080004f03f7388060083091f0000d88144481320001208000616fc00c80141a7494005e080066505c5c8800e0803ad5000fec80468199f0000e0801835001624808a3fa0c0005e08001a50b27048272080013d00fbe081cec62f6c03ac3ebc440116080233300a000800a080015d015e6480260802a5f0353208042080d68500023c80ba0803cdf000988801c09087000d23d6d94001e080044500a0b0802c080883700546880060804a89011ce4802a080ae4d000a288016099022300000c80300db9fc00361721a000ba4a41ec002c19978400a608000b5032a78807a0800dff014c3c82d0080163300373483de6ca708001ec3e764015c82afb400360280180058d16718007453768000060bc65c0088430f4400840af344000c080e9630014c48030,
  0x8000e316831080d20807e73002af4805808009350043bc80b608011e7069bf083fa080399b001a048044adc4f4049802ef1c0018080124701ee0c8018080064d00ab5c8016080927d0003188032a60fe4002e01c72800980fce38004608011c528be1c807401c5a4000a0800565002ca080060800bcb002d248012080002f7056f08056081c8df0000ac808e039a080002080c7bb0003dc800a0516f0006208095b7000c4480220ed34800560820ec900076c8004080415900ac2c805408278830004bc802a0801c270057a880080815119000338802a080024b4dad6480340816a7700059480381337cc000a0773280068080139d323d08801608079a3000534805406b2bc003e189ea80096233da4038e01e960065c15fda800040800133082560802008e0d7d000020800a0800305222c6c801404f30400040800c9d01a27480660803e0f001ef080260803a1f0077e4808e0804c07001ab8802c,
  0x80f74f00015c80fc08007ed064efc849a08003cb01ef88803a11e20c005c08000c508930c803403b79c000e18e668002408001a3080022d01a6510094080010708001371003c90020080004903ffb880043793e0001a01d954001e0801697062f9080060800a1300413c8046080760f0007f880aa080005308003fb11083d000a080033d0809d0808c08014b71ec8c8801e08014bd0070948058a0743c0020028b04006c019c840208b7ee5c018002c6f4011a0b1690001a01b88c0012080179f03ae9880520809e8700029484b83432d4005e0801c2b00c85880480807277000b28801a0806b7500cf94806601fd980042025e14003cd222fc002e080024117b0808012080258d00090c808035c294005a08121f700066880341cc5c000062f35ec001a0802b4f018d008060080006dcdfb40803613c97c000a08005b319eb4080320834a8d0000bc8006087d801000050808e0948fc0032,
  0x80082300f7808296080059910df2c805a96ea2000100806b9f004980801e01fcbc003608005570dfe7880845c5e30001808005d50279608038080098f06611080240859f6b0001b8819c08008713c1350814c08026ef0116f88054137a1000364a49f4004e080badd005578801c080045d070410803839aac00006082a0b500026c803a7abbc0000610cbe400780802513000eac80120803071077d60807a0bbaa190000048040080c4730002ac833e08006070041b0829a10f30c006431b7ec00308cc70c006e1b6b48001076f48800560801bbf09ba94801002ea0400540801b4102c994801a08003d7008e308052080030102cf1c809c08019970015fc800e08019ed057c98809c08044d700b00080460800b990030548020039364001c0c1cec0018082a331000084801208d9889000078805a0800c6d24660c80783ec31c000e62b82800400d7dd801880801feb0077388232,
  0x800ddb04f7688028081aec90016f8802028e00800c608cb0fb000014803601a5f000400819ad50005d080660801b9d02513480180825ebf0000cc800e080b4650033c8801e021844001e0809c2f00034080180a699000520825859000f8480061717e0003c0800c610048a880306dc908000ea1942c001e08029d703db7080c40872a6d0000a880c808019990e0078805a0baaf5d000004801008efec004a0722b0002818ae6001aa08000b32039dc80744e6a9c0532080092b1c50c0800213c74400480800377007ec480c6080017f2c102080a60a434c005008007f7036bbc809a11dc000014027c08001e9ad204002a0800f250f9ec8801c17bc50002a6e99dc0018550e0c00560806ffd002ea08036091d3e900001c800c438dac00d20801d63000d48803a0805dfd002eec80060e506800680800527047438806608b7113000014805e0b97600330,
  0x8010790a8884822e08032d10009b080fc0dae48008401ae3001b403d15804d008141f5001c288010056178005408009f50017a0801e080363700368480022000e00010080015102f5808008082c6b70004d0802807a160005c08005ab9cf33880340800a85066000806c080076d012f48806e01fa54000a08001df29aa6880328afe6c000408002330d065c801a52cad8005208054a90145d4801e0800b11009348801224aa7c004a080ecf5003400801203067c001003cd7400900802da9002844805a04ebe800020805a7f016e4c8010210d2c0020080a6030006bc80340801bc5004dac80240804dcf01827c8026071c4800046e478000120801d7b0559ec804a080249b000a58803a080a44d001074802a0800125080017f00f901008a08001f71511f480b408002e7110e448146080142f0413f88016080138b00120c803008004eb17763c80243beb8405dc077874007e0801ead003cf0808c,
  0x12fec002b8041c30004808000df205dc0803427cc78000e0807255002b2480a0080976f00810c801841451c006e0e1fb0007ebf25f4000c08084230073dc803a51f828004ac9712c003a081ba00018d9acd0001e08008e90c030c8018080092b1dc1b4801e44e9f8009c9e211000721a0424012808003d102225c801202e958001c11e2c00030080076100d8608002080b1110004248022080059f0bb6c88042055adc0096088ff470000788198080b8670028f8834230165c033e08016cf07a848802a0c230c0058713db40038091774000c0809b1d00017c800a08193a5000348800e08000e303a54c8012080040900c93880762e59b4004e215010009c080070901afe88018080017f12a3f8804808052970015188068080130d009238806a773c4c001e18a21800260806ef30004848040106bb4000814a0dc0048,
  0x8113cf0004ac81080802e570025ac833a0800133012a80800608014a1006e648012080019907c23080842b86a8003e081cc4f00014c801601b3600006080335b04248c80cc0802b8d015d448182080357b034468803408000e317325080200a3f303000010803c09266800122dcdfc00100801fbb004284808c08280570000d482a402b59c0032088587f000070817208008330432b4800606702000a24f710c009e080015d5370a080040801d39010db8801208004450089ac803208349370002b0820e08020e70022bc820c081386b00091c809408006df058674801408000b50448cc807208005f30f7958809608017f500da8c803a0841e9d000138800808024410e4db8801608586b10000fc8050080050900e1748016080296907a4c08060486c00000c467a48011a72a0bc01d01ccc5400180832b0d00091480280815f2900183c800202fe10005a083ed0100043480940e50d400380800649015dac82aa08001e7086d308158,
  0x80ed79000710800408010030173588018167ef8002402289000560900c85000034803c0a349c00241c2eec00660805c89001528810c17c820008a0809eb300366c806e08020110007f081740875ed700002880be0800b990eccac800208276fb0006f880820808a41000aa48002083c1bb0005c081fc080025f08b3c883e4080044f141f0080420800347481bfc8026080019100cd70804c0800be10951188074101b100028080023903f12080d803b970000807ac20005a08027b300259c80c008080c900832c803405fa6c001e08003fd015cd8800213e80c00900bb0a710000048042083f20000a390a5c035a0818de70001c88062090ea5d000014800c0801dd7073f84803008008530053fc801208009f723a05880d208896c007203abd000468bea44004408007f7c1cbf480e460b5dc0046231b880042196b0c008a080001d08000f11eef71003208003df007034802808008bf046254805c,
  0x801505018620801e08021e5110fa48030080b69f00049c806630e978006608011a501ff84802403d0040094cd865402a8089da830000c480b82431740056080061100ea508052080010701aff481261c5ba002f40d2ac800020800251007f64800607fcb8001e080618b000274811208007d3012b58806008007cf03bdd88054080275304f020800608002cf223bcc807a0bfc20000c0801349002128801c96a410003208005c9005014804e2a6310004203c1e4004e0218b0002a027f1c00d21cf948007843077802440800c8907af4080300800a5703b9a080080800097080013906db51003445928800060801aa7008f04800206281800480805db90020d88064949500001e0831e8f0003b480b605ab78004e39b9fc01f608021f10050d080300805aa90016b084ac686b28006a08b2b40032278f6000220bb554003608290230002708020,
  0x80016708001eb01b6a1004c08000e501ed98800808034010248a880244c5eb000061f7aac00180821c530001ac80040bc1b40092068f98002808001cf1af1d8801e080135726ae0480240731f4004e08bab800ce02c194003a081034f002c5880080345f800820349a4011c0d8de400b4082f43d0008bc80cc0831cb10001fc81d80800097080024b03d8250296480ce000660801609023ccc800a905f400018080008308000e528a611005a020ed40020080055127b53c8094080d60300048c80180804b1f034e6c802608025930006b880340800455041490824e2975a400660800c25082538808808005b319e0d8801e08039ef005ba4801e08011451915e0802608001bb438e0c80180800515096f5c80ca0800209037ef080721693bc001813122c00c056127c001222a7d8000608005990257dc80180804ffd0005c48002bac51800400ec86800aa0223dc0022049f800050,
  0xe7eac00de06682800b64e60dc003001d3bc005ebfe0b00012083027b00015c81c4035f1400b408000c708001610138a5002e3cb040002c08084f700134880100800ec3041e38804a080071f00202c800a082570f000a20803608008a527c7a48122080065b0075b082348d135800780dfca801d4ccc3b000b237856400140442840124046794006e0800f25001cc0808208005db0800665002b5d006681ddd001fa040f1c0040091d031000024804e04dee00026080a12900523c805e0800eb73c48488006080009512c27c800608000c129e440804e0800be100879c803020d3fc001408006fb0079548018080e32700010c804008003b9039b04803e0813f190034308094080004908006230340c902e4080159704ce80801e02e26400722ce820004e08008e1550d0c817401cfc4015c53dd4c01ea0803653072510801e0c4554002c8dbfb400fa0373080014,
  0x802ecd0644b0800408000c549ce788060080093500313880d208004cf020814803e0800e210a33788070080457f0003d8804a22a14400820813cc900015080ba091bb40030080260b00cec4815011abf400249e441400c67d3568008ccebb50017e098c40d00000c8096058f3800960da1e4000836be040076022ce000500809f4300050080480805f57000310805808020770074408014080247900507880ca08025bd00fd2c823008026290008ec8012080013d480f80806c0802329006868805e8ab67c0048086c2a10000fc802608030a30004f0806c0802e1f000a28800a5e949400320616c000d2066ae4013e088760012c083d3990000f8825c5951100074080157d0aabd8804c299130000608001df081aec802a110bb00060080a4d5000930800c01f428001e0be6a4001e0800e4b0f32a080480841615000210801a080374900169c80706ddb5c00e4,
  0x8003fb1a4d9c801c302dfc003e082a05f00058080660802c2f00a454800a17fd60009e08008271761bc80420800e59054320803c08018eb00d2b8811808cb0dd000018806606642c02767ea68004d015ca60001c0800d0f001ab880662833740062080079d1c9058809a06cb7c004a10000591125708046082b7dd00005480180a284c00ba059be0001a091174001201e8c8011a80ca040022080326f0024308020081bf00012030f8c0022080006702f4d8805a064854007a082aaed000100801208000ef080030504a80d002e244080003c080178d217ff8833e08008ad00277c8336083ea000c01338e0002a19dfcc001208067850015c88016080056508e53c80360804b850203708054044d780026594a0c019e05896000245dc028001c01f02000140807ea7010ee880160628a4003c080cb6300012c800e04b9b80024,
  0x85445d0000588028080078d0083888008080406d027e48808e080061100b5448038055964008e3d99b000180800b030ada0082ca0222e40302080076d03b008800408012370017a0803c0c7f08003208034e10277248066080031d08069880885ac19800482704c80146b08184002408005a70436cc800609766990000288030080043f07bc6880240801391003650827c08054eb00a3e88016080014b018e1c80062b1820003e080009d4214cc80581028dc002a080001708000e928ef6100080817aeb0019d080ac06fb58005c0801f4b00cec0801040a160019408f618001c0972c0000208008ddacf2ac80460800b8d00723080420992a1500000c87080a7430100000c801a080052f55eff880420a17d400280279840032080a75700cad0803003a27000040819de1000b2880481d86f801520800e2f00325c800604fb6800160807969004ca4802608002b30051d080540804bbf001618805a,
  0x803b1b00c5d0800ea8656c002208000c704f59080961c9d3400060808d910017b880c6047514001208001c924c7c8802c0a36b79000010804e0800de505e264802408001eb0208f4801006d1ac00600805e8b001554802627e0e0001614a99c005a0800e5d00bf40804a08008c30032a4803602eac0002e047664004208001cd0be6e080d40801e4f1a2828800c08000e90a4ea081aa1d2dec002a171578037001af8801f404f9f000280826b9d000060804266855c00361f62900038314f00003408009052f27b880122bc2fc003e080b647000cf880220a66bf300000c808a099ba00012085006300003c80780d7604006e080cac3003110809408007c900d12880a40802e5b000c40800c0f810800ba08009f78a328480820f6db0005a0a08fc000c080083f00789c80c60801fbb055c0880805c8c28002a0802bbd03212c806408003a1039a448002,
  0x8013df004f10805a08003d71eb0cc804e086a6d3000040804c08007610725e880bc08006a10913f080e40704180016080007102283c801e0801ca3003780806c0d47d8000e0803e3300c794801e08024fb0140b0800401aa4800068a16a400380802f450056a4806410000836918248014081443b00080c850a0801e4d02f55882500800097041b088012090e34000208188ef001000808e0cb8bc00860800ad965c12880460a2f3c00060336c00006cfe70c003234aad00022082ce8700054c8008b5cc6c0006080015ddb5050803408000df01f7e8806ed17e3c00f008072ef0006a480700801dc5020eec803e63a910002e1d5344000c111ec40030080142f006c84804408047e10010ac801e0803821000a58802e080389905100c800822d7d4005a099ed800580800aed2014f880c0083b2150001c8872e0804c2101372c80c002804c0046080020909e22080148125880094,
  0x8006a10981a8804408243b3000dd080100cbc700098577e200046d83aec0054080074b003c848410080058105166481e45f28fc0098080032b097bbc8004080443b00315c807e080b21f0002d0803c9e9c880030108d98001e5b533c00c2088ca800760803605019e24800e08001df0136108024080a2c5009e4880160803dc903cd448008038054000415a9bc0044080de5b0003dc801208001d301f01880220800455313bb4804408051a7000ddc806c080009d080021d09f4ad003c0c66ec001eabfc200058080b165009cf0802a085448b00003c803608024df002610809c08002873bba28803c02b5c0002014cb00006408002d701333880a2080110b0f618c818c30a8cc035a080383300145882289c40c8006e08ca8c0078b07c8c004075c2dc003202c108003c0800f07001b10803645b4bc005e09c3069000018801a08032e90033c4805a09af1410000208048,
  0x831bf100028081020805bc9000f4c817e08003d104b78082580fc99000b6082711300005c806008129dd00050c80240800949004a8c807805801c001c08000e501437c800c080a7fb00015c805017e2dc0004080c9b500018c8032169ff0007038f6d0006c025c68001e082ce6f0001ec809c587a6c003804a18c00360d41b80004080358f003300800c08124b5000e8880300800223016188805008004b1002f6880dc0338d000ce0813e7d0002fc83fc220f6401f2083b7a700017880b4053a1001c2081fab700175480de099d5af000010800a253c140006100006b09141080020800ffb1029d4805245c76800540905a0002ac05ae400020829f5d000068800a080002912459c800c08004cd00453c8018080358100411c80565b6dc000240800139172618800a080022313b7448036d2a8a800ea0800191031014c02008001f708003a10105f5003a080ac9300c810809608007130bbadc8006,
  0x804a8f0005f0805e15ef7c0062080007104c2b080e2080024102c07c80543f4bcc0102087d20007a08007cd01914480820806d2b0143588060830178005c0444d0001c0800f0d00805880aa31e5cc00d208002650119c080220b85fc019204fba800085a8578007e06e9bc00220804d8d0216a880620442dc006c08060df0030a480821f1e08005c080088301d8d084440af72ad000008802e08357d30000fc808407379400500800aa9b0613480405c00ac000608002651e0438802608052ff00c23c801e0a13f000820800da30da67c80920c43a8001e01ff0c007246be18000c0800d691006d0801c0800503007308802405d0f00008080003b60ffa0803a080755f0005648062124d4800d6080094f04bc5480600962ac02541e30140064061a3400267bf7c000420a88b400ac028c44000e62a0680024,
  0x80020910d4348012080a8a90022e88004163ef0001a0800373004f94803c107144004208001a505282080460800137017a6c803c0800c6d006a1481ee080166d10dbc083cc08066c50004888012080075100d24c80280778a4000c02b854000c0ddd0c002463a8cc004223c0b800500d91c800542335900082080157d022104801a03f23801ea0801af300197480801b6c0400586884040068082afbf0002ec806a06879000e00334300028269400004208049730009248044080279b0007ac80a20800cc7027290819008f430003606020400a410337c002e03d38000620800ac1017b0c801c8909f40032080276b000be0807c0977deb00001880861530a4019e08000c504f520803408000ad016ed8805608014750010cc80780813589000adc803c034abc016009bed4024e0a9a7bd000008804e085ddb5000064804608025cf00b9a080c8,
  0x8b653700001880620831ff900010480180835d5f00061c81e0080bd8f003f4480b4080100f095ffc801c1664c40470080323502b564800a024fc0002408052450153788024080020903fcf080260806449000a9c801e03bcf8002a7a245c001624ab7800a80801ac90c7d5880320801aab000ba4805a08001b7150040805a376c3400be337e30001e0801b37000b04803c092ff4002c08005db007edc800a08005573aa5b080420805bfd00279c803e5358d000340892d430000488006080044503096c807208007570700c882ba084131d00028c805a0474700058177b40008c080032b0270888018088362f00006881b6080096b00c064822e0b25700208080015b00f960806c03ca680006080009709acd4801e109980004e0800ffd473e148048080013d080059300bdfd00140801915042ab48076237cc000083f4030002a0807a4b0076c480760cf3f0005a03483c030e08009ad09ee608012,
  0x20303400b4049f14007e08006a30660a8808408005c9005880804ec24cb4004808041350399b480302488bc0014c0f9a4001c0805c0f02016c800c0cf15c00e408fb2c005a0800049043b008032541da400282fc3f400385d071c001e082b1e10000e0801e0800427353abc80100802b97000f3c80480800d85662db4800608004eb2c515880600803b7102c77880ae08004cd23b47c804a080089f0026a880340b43f00026080d17d005cb480ee05c238005a08007cf002d3c840402bbbc049e129c10007861558000160805705013d648042080017b0114f0802a01a25c002c28f3640082088ac2b0000608014080d7b10007e8803c085be8f000080801e8b8b54006a1c15b00008080044f0819a0800a01c0a4005c0800061052ef4801e0800f470064788046054bdc003606a320000608003df00990c803c06113400145afb2c0016,
  0x5a58800020800d8b14c33c800a080201b000d20800c12be680084080015b02acc08072080138b001aac80842e19f400780805d5b00344480688e0e64004e1059e8015c1831c000160800b5102757c802a0839e230000c0800608001b1080044901728d000c04d2a4000c31c17c0006080005308003c705980900140800959001f90810c0803a1503cd3880500801aad02fb78839c230920001c065568002a08083cb00d20c80c0040fa400262d9ab800640939c0009608002a10061748020080e5570045dc815c0e4f74005802ff1c000c02676c001e2bc608002619c33c000a08001a307393880328ad50400040801d5d0d6fd4800608017f30369c0800c080100f1e95b8803008263d70007f8802008152c90001a8804608003e530d62c804e080023b0203a080180471f002a201c2ac038408062e9002cd4809a0848b710000908006260c34006802c2340034,
  0x8026b3001d94800e08015bb0132a08010080025108c70080560801d89007db4805e038d1800780815451000d38817613e19401080910c3b00001c802a0896a8063c080013724b1208034084678000208003710e1f44806486c754001e63bf100024080002b0f63d88048073e1800801db708006409afb00054080166d085e4880380800c61025af8801c3c0a80003c0800ae5003258800e33d3b4005202707800b011f2880078522f880028037758000c082c9410002108032230bc4000a17f38800202ea99800940838b8d00009081b805a5c0049e971c3c001069f30c0284080654b00096480240801ad70f5cbc804e13c8c8000407f7d0001e0995c40060048444005c2a63040028040e0c00180436bc001e022c80009008002ef221a6080840b9028002a0819c8100027c8006,
  0x8005e70061f88068080401b0090e8816609170401a008071f5003f7c83ba019a680034080184d005160801801e3f000148eda08002e072edc0060038c34000e75f7f0001008004690195f0803e080b7f50022b480300804061006e14819c2340b401ac0806fd70084bc8018084e209000284800a0800083080038b0add01002c198668004608fcac00380805b3d000314807e0800c5b017c50802202025c00241b3a8c00121000035903000802008000bf2b5d40802a08f4f5500002c8052080042d24205880cc08f37001f82fd0c0031218e3dc00c804dd5c0024080a4d500bac480126fa5a0001c2a5d78000e4aa1e400120813847000388813e08032090023b4803c080057700e45c80be080295d001d88823a08003a908004cd0086c500660717d8001a0806aa30219148016323c280036080ab0b0001d480080450dc004c081a0a50004bc801408013af0119bc8010,
  0x80a23100041c80109cc39c002a0800a750a48f8803c080021d01c20080500800641015d608046081232300012c803603ca38004e080279b01f53c80a808061cd0131dc804413a83400480803d8500553c800c0800bc38683ac801e086a50002e080005308004cf07b5c5007a08000257f9040810208075a100130480a20804fa901a5b8805a0804a41034d8c81360801981008868811cbb41a0019608e65c000202573003c60815c13000c64806472d7ac006825306c00062f00c000ac2f45b8003608570b500005480060f1770002a0db0cc004e1f2c000048081120d000b10803218e57c006602dd40004c589698002a49c944000808107cb000c9480de080179b0799e8806408004630078c080140800b2d2e8a58802e1f8864001e0800139080036d01e6010056080010108006bb019a450046527d780014101560006c08683590000588016081b05900018c801208032f90011b88030,
  0x81979b00141c802c08002bd006434818a0800061085b0080c024318000c2bb2ae400041e606c004804002c0068994a24001008003f108547c80142b6724003608013eb0eaf20801008506b90000c08078a741b00180080819b007a7080d208151e50003248336080137b0102c081440800a49007ed8801a02411c000a030b10000e08effc00763c26880008081aaf10016588040080690b00a7888062092ad40012080063d02aa308016a741ec001a0a18d0001808a5600060080006702f560802ac1609c001e0800043069910802a203cec00f089926c01e608187070000b08018db26200028032b50006057b190001e33bb8c007a068ba000220800ac104ce548032080358f00f7d88018081a07d0001e880c41c53c00008080027707e370808a080017b080023306c9bd4186080005380bf10837c0802969035b6881689d9038006e,
  0xd2d100030083738d00005080a208003350b5f84845c08ee44700002c83600b915e90000048010026934015e082d8d50003b8802e08e374008609aafaf000010800609637c00221b2a00000608002b31cd2bc803c0e67fc004208000bf080051b018859009603053400840801ec109e9f480566bb2580006188a04004c08034ff0031ec800e212af8000a295b9c000608742ff000078804e21bbec0036080094915f750801e080161302fa3c80807937a400280770c400480344dc006008105d900429c8020080059304a02480348de274006205c37800342cec800080d1998002dc041f180052080690100a31480e609956800b40807ce5000e5082c4080016108002870170a9001e078fd4000ad23a08001e12a2cc0030080061f006edc800e0826767000e20803a07b2c4003c33b8bc00300817b9900012c804401f2dc0010,
  0x866a000e013262003300800e0905708081680800dcd04f5b081f60805c3300114c818238d340004c08076b5000d08800808000e303e488800a269acc000c080103f001524800e89f270007c08041bf0046988014c7dfb0005208081a700024c80540800167080016f1b390d001408003710bda948046328f500006080028d005fac801401c3dc00180800c730907dc809a08040bd000c78809c02112000b008012b300e08085e216907c0018080047f02332c80061dc18000168cb1f4004808003ad01f104804408009ef001b74808e1c7520006207965400240801c9900241480d2080cd1f0057708034080460101a568804e0800a31001b3c800ca17084001e080008b0800175327cd90018081b0b9000408800808008f90c16b8801c08061570014a080480916681000030801a7e4d9c005e02dc60010215a20c0084ce75f4000c6dbedc00080800eb9091c4c801608012d11fb8408008,
  0x80baa30008948014270bfc014210af1000183169e0001a08015cd00d9cc805abc34380094c782700008cc2a4000ac0803cdd0024d8803e02bd9c003623fc00000409586800300801091000d988080082f4430000b881ea04a1240068497c54003a064c80006629b794007a09fd4000400900c000420805903000d44809c0242ac009828732c0136169d5803a403c9e0006a0801931000b7c8026023f80006a791ba40008954f74006605c0f000241aa068004008011a10164e8801808004ff0233b881dc41e520011e01d844000c08015b514d39c800c50f9ac0042082aa2d000a5080140f3ea8004801fb68006a082bdc300039c80de080102b13a088808c08001b74240f080121fe2cc00340801a4d000a1480022e76c0003441bbd8000e080017b1b7c3c808e,
  0xb4c6e0002808015bb05a510805a080095900c30c8050082a6d700098c80a6406b900018080003533660080740800443008ae880820805a130007448018080045d14898c800e0808ab3000658805e08c5d7900002480200294f4006c08019cf000f4c81a430e6e4035a0e6fc8017e08002f90067ec81a00808a1901118c80ac080078d002a6c80540801549000ffc801a080438b0066f8801269be240024402814001c080037700804c80800801e0b0604b480400800dff06206480082f878c004201d2d0004805b7c000040207480182075ae4000a080d96f0001e0808c0800c41155ab88016029f1c00560817383000dd0800a1d7b64000c08006830032dc802a29d750000c0804115000768809c08000ef02ec20805408005cf00ac9880fe0800e590cfbec80ea0844afb0004a884f25f3f740072080658d0011e080840573f8003a01e3540030866b2c004a08063e9006f50803a,
  0x8037df0020e080300800595016e40814e080165508cfc4842801fdb4018a0803a27035940804e08029e3075b348086080157d01be78801e64dcbc00824822c800060801307001fa48020280484001e08001f7080029302e49100160538bc008a4fa7f000aa080268f0ba35c802a08010931a954880d6080337f00668480240800e870e663480180d84d4002a4b20d000780800bcb006900806e0800dc900961480d60802fa5060ee880fe13b8e4000a0803bf50011b880200800745008cc880180208d8000608001a586446c80a0417ef402460800e5900d860805006218000c40803199000af884e6081c11d001d948120080485500099c800e08002f5338f50800a02a4440054125db4000e0800cbb00be88806c08003710078a080166b2f8c00140802c0901294c807e08056b10009508042080730300da548006080166f006a40800c0808eb1000728802418c9e0000608029c306f2a4803cd96414001e,
  0x1410a00046096b10d00000c801a0450e00034080015100c73881089e902800500b44e800060800f4d00170c803a425ef80074080128f3d0a2080181e94300018591340001208001c907b6c480544b03bc0004080062b02bf148068084774700004480e27ef3a800600804c15000318809c0800bb7036ba0806e055e740016080006b09e028803e08002a591bf748046080112700b07080f60e89a4005c080246707c52c867c09d081500000c803008002776f147c80141f8b8c00180800dbd2b05bc805843c9ec0002080629b001b68802e08012bf2c26bc808008001c100e05c80244ad6dc004eb894d8000c08023f9001690802808001511316a080620802441000e6c802e0c5880004208ed52f000024801408004d512652c80644223dc012605e5c000060801a6b000edc8030255d740032080309502e99080109c0ff00014bb8238004208000530813f48102,
  0x80146b00bfd08024080174100a128802614ebc400060d39700024086d75f000038800440a760002c124a78004e0800959c28b5c803022d294001808001cf06388c801608006550e81d0801408004c72824e8800408046cf0006c080320803605001a2480280802881000b1c8068069f5c000ad583b8006e02a1240102086e33b00002881803d8a480150080033b03c578816808004cd889028859e07e684000c080003d080028d07d9c5008acb16300060081480f00021080300800d2d1f56f0800c080006508000ef3fb869002c0809aeb0075e080167a259c002c0ad88400460800943003ab0802c08e722d000038800a080031300e304801804dc6400320800727021d30800671e7cc007008007e10041dc807a08029bf0021d0803c051a8800661b046c0280082c8ed000354800805fe3405ca83a958017218f5dc002604a638000a0837a350002048006a588c8002c,
  0x885a8001e480e94000e0800755004030802a0fc124004ebf6720002e0800a9300333c803e04800800fc0f92b0009c0800115071f6880b40537d0015439b628003c080051b00aef080de080002f08001d308f305002a08002cf02f280807a159e6c04a44ff124004808039fb0431b4800640fe980040080152b000cd8805a8f121c00380800f430053d480460800293017868806835b118001c0dc4d000062af5dc000c08005a73abf9c8002074468001c02cf1000320a057b9000014800408002c500f5c4803cad162400a80806fbb0004a480b608002830324d0811808004cd0438c080cc0800751004c38801a080ca690002248022080052906db30805c04df08000a07c254000808001b702df1c830408001cd03d19484ec0809271001284807a0802831020480801c080040715c138802c818770000a08002b35a63cc801e0be02000f65ef2540012,
  0x8115450013fc80640800089028ca4800c083c41b0001bc808a03b0a000020802113009d248006038db0001808001072b3be0803a08053f5011e5c800c080bd71001e84802c0c7cd85000004800cc25c54007c08106430001448024080247f000924808a023a3000380804d410003a0803008117f70029c0800a058f44003e0857b630001108058080377505d900804808000f119317084f408000d3080015b029de9004618468c00120800065080011b3d051900960812e1b003bc48054082e8af00027c800804618c00ac082ab5f0002c481220800e09001d68815a080f871001fa480a436ef9c00120804c9300d16880162a0edc001ed0209000720800655007dac800e3a82b000580802309008ca0803219364c0030025504008408edef5000014803c080042516d12c80ca03ae1800b40801a4d0016e084e0074220001808002512e1e50806c164418000202ffb4004c781a0400080800e6b0fcbb48082,
  0x80961f006de0804a0800829002b7c8016080065b538c208014081da7d0006688016080045d41e38c80b008025ab00133480543f1874003a0805bd500663080360a5a83f00000c804484ad2400822fab580032080085f00b6fc8006080060d1834588036022c3c0096080a2b30005b080ba0814def0016b4828c033aa40002119500005808014212b9e9080ea07be3404ac08038b702e3c4805808c3d8500002480540800e3501440c801e021210001e080011505eaf4806e0802e01000d2880060802e07000dcc8010080d32b001d04800e0466d0002808005cb005e20800c08057d30055c88048080664702455880500ac6a8008408000a7100ed080e42a44f800dc080024b106590803c06d5a800080800101018808803608717a30000f480c61c58500010027ed000180750c000ce0806fcd00964c811e1ba7e80086081ff9900018486a608040b1042f90800807af00001030bee00026,
  0x80045d1a3628801e105b94003c1f15bc00080813dc50001dc8046786ca8003e082405b00067c810614aed0013e0a521c000e4147e8006401a5500018062d00000603e58c0086152678002e0454bc0176019d60019676e354005008017230015bc82f2081ba51000270800c0802c2f004a8880320867faf0000dc801c08005d54866e4804a0800f07032a08807ec905b4003608114eb0004c0801e080075702af3480285a6f0c0056090630100003880423b673400220802c690bb8c0800e131eac00160f49f80006080020b0800293006e6500020c68a8000c519dd000040805f330012d8805a0801871023b5c803c08107fb00162c809c0d4e14000e080af4300014880600805347000568812a080a6ff00321c867e08020ed0008b8829a08040430034bc80140d47740012080109d028558800c080800b0047e0801c0801229414fa8800208009070646cc8022,
  0x800151034ff8803e02372c001076727400cc0817ce7001704836208002b3011570800a0801db7001b3c8068ccb63c005808015111067c481021000095117e88800c0800f4d058980808c0802629099bd8803401ad0000120291e400020ae97ef0000088060c203d8000c4800002bb4086c1120800bb9002fac804e08010af0270c080200852681000100800a08005ad08007cd00357d00440828b0b0000ac802403562c00040801a9311670c8030084116b00012c8002080205f012a10808407e87800180800427016d6882d6175e7400b8082b01900036c806e2a5d80007018966001e80a02c7f00001081860a8fa40022080b0ed00018080840800c89169908808c08082c70008e0816e0808ad10003d4802208035dd0555c080261895cc00c6080040f0e6de88052093691b00000c804e08000bf01c638805008001910209188016080009d7cb39c80500262e400820805227024df8800602c16c0054080487903072c804e,
  0x90c73400160533a0000c45f138002408018e5007bc0801e023514003608018a7003f78806c080019100f840804e08005cf7f5f6c803c0806dcf00029480262b5620001008005990048c0801e08000b502fff4801406ba2c009c08f08d500001480220801c8d0124208024030a9800121d7444002c63d1b4004e080097108cc8080820802ab905dda4804e087724b00012080f60361bc00860800b6f083bd8819e5fa00400820a252800ba02ec74063208024dd088e1080180802627003e2080600802653006b6080220800be900159c803e1860a0000a2d1af4000e024d90004c0802683003a98803c0816aff0001e080aa0806d5d007954806408006ad01a16c80362548f800180800359024ca8801a16a564001e080090701b2a88018081aa07000218804808008ad0398c8800472d1d00024a27128010408001eb0d67e080a80805f65000590819604e294007e,
  0x80273503ffe0819e0800bdd002744c02a4201900022080794b00192c8042080020b027288809c03e850000208019c7000e3c802809f084003008010b100a35c80aa08017b90884c880b408008f900fe6083ac0fef8800980800821003088801004114800021f610c0054080041b0068e4802e296490001e084512100003c80200eed9c0010643e3c00481748640020080c005004624804c02514c01920855e4300007880ea080026908005e700b91d016e1844580050080028156ec588034080715f000750803c080181d0606d880aa080044906349c802a12e75000242245e8001e08006a3029324802a061748002e08008bf02e0d481940475fc0372070690003604ae1c00641d9b5c001e0801aa703df808050a4d460007c0aa718008c080040f333130807e0800137080042d00eb6d0040080afa30005c480420800cb944733080e053509002be0800c0b0a4cfc8024,
  0x1c238400320801ac90d28c0803a0800527010d948042c17f5800240834f87000780800e04327c003c08001250111a4802e0805705000690807a06332c006c09fcd1b000014831608015cd00151880e004ce98004008035a103cfa88018c79518000c080006704c0b08060080082326f9d08002024244000c77116c00760806a6900952881340804db3002120800c5ffe48003408041770008a080060205bc0084080013903c714803835300c018c08002cf080033500a5ed025208002efc075e0804671c814035c094a86f000034800634a150001c08279e50003d8803008256b50000788084080081500b850806e174c8c00121a9ff0002209f06c005403222c005029888c00880804c8d000b94810a020a80002a080e9ef00010c80280801cb5008e14807e080f7510012608006763bfc00f608004cdcb3ec8808a0d0e0c002a080305b00078081100810ec50002608240,
  0xb5a1cc000e080071f409fd080a611e32c0038080420700ada4801c1d4a2c000c25500c002608131a10001a8802409dbd0001006b01000060800d3d6b9b4480144e32d4004625afd0017a5ad5b4002c6e353c04600800ef9001c2c82b463339400a808006470067c4803c0d682c0052080029505bcb080503009700018080059584f46080340802b550340f880360867beb000054803808009c70378ac800a080031d01a65880080800e71006ff880600800f670d4758802e080165500873c800e08021970ee40080400801e010b7180801e08005a708628c802a08008ef027330803c1506a8003615735c006005de1c002a0800059080023b0a1f29008c0806c670045e08214080319f0024a881040854ae1000350800406a30800687e4a1802040800c0700e03080a20807ea7000884827405676c001e01d7a8000c3b871000485b1640004802bb900006,
  0x9e06400d2085a2110001b0801403549800460800aed8896d4800c03edb400200c6f59500000480300803b4500cea48280080010108006230251ad00140801b6501a9b4848a035f88003204df240028080011b59f97c80500800b232b2034804208037f30064108018a8544000060802ea5000c8c80600802b4b0008e4804c0590c4002008067310004e4800a0801b31009048801a08001851d9e34800c08002ef16f79c803684ecf000820804723003abc80060666c0013a081ddd70000d4809c0801145026cb48022030990001208031090336fc8042080016702b3c8802486cee000260a7c8c00160803b9b00373880320ccf0401c0080156b003c84826c0856f650001e482c408056e7000884803a0804ed1011010805c080a5770020a88034086b99300003080660489b400320809517000620800a10bbf400080800425815564802a1725e800280800209aa014880c808017d500699880f693e2840058,
  0x80006d02600480620744b001de0803ea103249c802c080258100592c80180bab24000408038c500113480020804e530205a080ba0a0e3df0000148034456b6402f006a8bc00e4084c567000034800608045c7012730800c35ff9800542dc4f000820f6a5c0006b8fec00020080011501138080e4037d980004080144500105080300802149012f90802a0806d990194dc801e07e3c0000808010c115d0f080ba0816c450005448010614d6c000693477000360bb26c000802120c01420805a5b0041d0805402f98800960800d8122035c80600b66dc001408229370000ec807e20d6680244080130d0757b081940800dfd25f588804c082ce450000f08030080314300117080560258940064079104004208218b100043880120800b6f12876c805c114cd4006c0859f7b00003480a00363cc0068087300100013c80ca05742001041575280022,
  0x1624e80046082272d00120c804a8f051800420800aed00517c801e3ca118001e1d347c00220804b250012a8801e080122302d05480b01cc24400e40804b4300118c801eafeb48003602a6a400166c8eb00102292a0401741825140032080041b006ce0800408020e7005ef880f008080ab004f08803e0803d1b0013c4803c08046c702c434801e05a66800400800d550626b880800800eb910a278804e081be69001c84801201b6b8004808007550081888066080032b04ccb480e408311c00160851f710001f880120801ae302efa48030080050951ae9c804a295e200088021e7001583a7ce0024a02904c0104123e7400f445f78c002608018b30016d0801c387c4800c208055970054648012080160f00c2b0802a06542c0034080680900a29c803c080139f0372fc80e008006115029b4805405153c00280211140030c8931c0018,
  0x252e0001e029d94005a0801ebb000c70824c0915271000028819e2fb2d400b804f49400362426400006054b9400240efb5c001a080ea190003e8807c0800841015fc0806c7c4028004e0800049080006526ab4d0026235400000606a22c0018095131500002c803408008f501208480900800f17002694801a41fcf8003a08de04007e08097f70003d880602a2178004a0846a400be1700b8001408000f101276080400800af312dda0800c6b320800a80808ba3001758805c080007f055f00803008017f502fce0800a0206940024044e2c0030d1e89c003008018d701622480621cd140007008000e5080015b023be1000c4efbe8002408003c7003a80801808000a3080028d085f510042644bbc003c1445f40066080521f00bdd880a82d58380032080181301fa24823401a3d40106080061f002e20829402c568003608004a90350c48002,
  0x227d000aa0800d2100a964800a97e4c8001a0800469062bc4801602b2d80008153f3800300e7b3800907555480012080019108002e30096650018080035900928c80420801af3138bc080a20d2fa402da08012fd00b7d88048080004708001a303a6c90542089cca900006480340800851206cac800808103c3002bfc800408015cd0fd554800e0800c61010258800608b93d5000034803c17c0a4001c0800665028d6480844df8bc008a08005510063c08042080bfd500017480140f243400047452b400444a41c4000c052c1c002e08188090016b08024860fe8003c088dd0001e254c64000e9565d80016080aa3900468c80500e95fc00ac0b039400201e595c00422dcad0002a080094d00190c805a0808c89000248815a08023270090e48192080035b0294f081c4084656d00006880340aa040003c0ced18001e080025f3bcb7480b4208b9c0062,
  0x80008b080051b03b9f9001208e8640016080189d000fd8801208043f900b70c80020800bf50498d0806c0801c99000c08800a3c8a84000833d06c00221c5510003808079d90109c0810603dcd4000c080146b2b9b3c8042080644300535882ac08039910645c08146a679740016082c531000708803c080004f08002c5082d71006274f434004821848c026ad05698009c08033fd00083081da08007572f363c801005523c00c21c2ef8000a1c48bc0054093b7c00120800577171948805c8b51c0000c3f420800429a7234007805837c00520800293080036d00d47100f20313b4002876eb1c00180804db300264c80a20a1ec8012008018f5002ec8837e1630a401a0050d14006a0800653004a28801a081b80300035c8012217c4000d602e35c002407311c0014af5f4c000a0855d3f00003080600800da30f921080720800679027594807e,
  0x1be24400aa08045e3000580822608003470136ec81ee08005fb002cc88088124e78001a08025f90e1b3c80223bbfb000ae0808f9f0024b4800208127c9000310802e08bb83b00003c80480800fb500890480660800e3b0403c8800e01c904002401c4cc002402c164002a7a892800940800419017f70820c09e9e53000008808a1cfdbc02882b483c00d60e67d802a2083a42f0000bc80040bd65400c699999000f008013ed13335080260886b790000ec804c2b9b5400720801f7506f258803e80a03400160804e370037808050080006d080007f17ff61002a01d6a400220b8d88001a04907c001c0800d2d006ce480080800e212492e480780801f0d01052c801c53388c03b00c5b4b300000480fc6511b4003029cc2c002a061df80006d0a2dc00640800fd31343f48054cc3654036203905800a00800665690e88801e0800de7001914807a,
  0x8004490050fc8012084698001203abbc0018023444002a1972d000360815b23000a0481967915c8001408006f7dacad0804028e930004808005997c1fa0802017c7e00136080023b4f433481380827f59000114803c4234a4000e081cb430004d080d611dc3c001a08008c302d3d0802a06458c001e080ddfb00050080ea0252ac009a0cdf0803b00849033000098804e4e47240022089117b0000d8800e058384000a080277302d198800c08000f130d590801e080183703b3948008080026502216c802ad72a3000dc0802c5900fac880c20873fd30000a480d0402ad401fa2ab0000016080f7f10003fc8008080490d01213480a6080038b508488801e080008b02f43c809e0f0d0000580825b5b00069080540b7378001204733400140856f2d0000ec80100a4db4000ccf61ec004a0800757005b708012080252700754c801608000e319d9408036,
  0x8026b30cca68802c081a81b00049080760800a390326f4809e65b1c8005208001a308001bb00ac45004808007b5bd5ab4801a02c6800064080cb050003a8800226159c000a0809e17000d208066082dbcb000234814c0800b931e6dcc81bc08016250481c4802e0800f25001998805408003a101fd40807a01d18c02aa08af7d7000018800c080fa9900012081d008024cd0688408022068c4c012808006534a8eec80ac08003b908007ed00558d006c0e4b94003c0393540068990a6c001c7f08b4001808012c100228c8086080013310f240800602017c0042024ef000340478f80006138804000e0809d15006fa08064576108015c08000250800035148b610030082706d0009c080020801a870038a4803008052970003c4800c080080504badc80661a711801fc62160001b602523c02d608140170023e8800e08be4c00840800e59003aac801e0801b3b055e8880220805beb004dac8012168ae00032,
  0x8007f7031144805a655cb8004e0c949400e8d14f24054e080003507f8808030290360004606ae3c000803b42c000c6cd9dc004e0800059033bb08022100035b0523a480e61079c000240803119006488800c08005290b2520800a084529900003c8032080158f20efb880a0100001f6259f8803c0801b25023370800821d1e0002a04e5d40040080029308003a100a77d0072339af8002c3447b0001c08026ef00061880262c59dc00160800185227d6080ae08005ad0f5ebc813a9b67500016080001f080020b0be80d007208260b9000a808090023520011a0801fbb0869ac86e00802af100076c802a0822325000068802a140204001201f5a0003c080b4950001d8801c08000a79b3bb080081010e000600b3660001c2ee468000c0804a23000e7080262d2bf4002a0801835001bb0805844f2800066080349d00483c80da05210000060804fd900529c8046,
  0x80063d002e2c82ee08026f50a0500801208358e100060c801eaf52a0002009466000120d09f4002a03009800360ad1bc005e0b22c0024e045544000a04e510001a6b002c00060803037032230801c080fad9000cd8809c063660000e354a24009a0236d000560906ba100002c80280800a3d41be54806e44f2a8007c1842c0001a59e09400a2080103905a57880120855da500004480180bf80c0078d004d4004808019c700124c80a60800cfb8791c881760800e4b00100c8466020a30003608134350015fc805a1af01000180800059c14fa0807204a67c003805bbc4007e01a5d000940801aa7168978810208fd54000208005db0219a080420f622c003c2bc274000c08003d1033ff4806c08005cf00437c805e01ec7800a808033a301eca8801263e5bc003807d75c00a022326c008c,
  0x82ac64000808b6443000014801c080011904b264801a0637a8008808005a705b068804a0804bcb01439c805e080d03d00067880cc08016ed001bf0805a085b6150000cc80080801ce1004dbc803008007c901c66c801608028db00078080361ef8f40122081136b0005b0805408013430e6318801008006bb00451880ba0802a97000f3c803e0800dc90025e88028080017b00e6b8803c080bc3b0018f08002082d2db00068c81ae0945c45000030814001b1d001e001a8d003c60805b010024a4801e022c180070044508000c11c67000ec08013270667d88004072630003808353350000a0800a08011c3005b2c800c11a1ec003808007db001ed4802281bc4000960a0a93d00000c80120801b4f0109508120081427f00021082400800f31001410802c0801fd30aaa388022478b5400140806a37002f8c800c5ae1f4002e3006d8015603a554005c667ef4003a64872001400800c0708db2081a2,
  0x813a170002a8800c30f1c0000a231a74003008001f302b1c48018080032931cb54801e48c2a000123a617c0012048dc8000806dbb8002803ab48002a1426d400200b241400dc08098a7003fb48140080030501379c803c082bff30000bc8292080010d00dc508048d32240005a08043bd01a22c8030176664021208009490165f881a20a4544023c0801bbf016a44804607fbc0004a0d4b6400be88e03000060800199ace5f4802a046110000c080110521124880500805e130019d8801e080014b5215548030087a06b00007c8010086b2c00d2801468001805bde80026080508300e3448012b819a800340801543086970800e080044f04016c818a080040722d280813208009c7001974804408005b374239c85dc01ca6c001c08078950005dc812c08909400088fb2d400064a34d00010080146f26007080085000002bc83c0c05e,
  0x825a29000e10820c01d3180270080943f0005d8819208010c10240f48064080109300326480720800af100dba8803608032e905289c800e080016100f2e0802808025bd013710803c0801da702d498801a0800edb00e71480dc08086cf00833480360806c2b00798080023cda8c016e080020904b320800a08008ad0023dc8224081877500077c80100800be90657e483b00372ec006a08d2d00054339ee8004a53f15c0088080a81d0092ac802ccae3a400160eec20003c0820f8001269333c0048080071f0048b480b4081467b00096c8014081c8830007cc8012080260503544080340556980024080021d177ff0801ebd0eac005a080024b0cd3208036051e94007208005e702ecb0809816f8a000cc0803631001a98830c75cb9000120c13aaf000004803a080017563c108804a0800241009af480121008a0000a0801efd009b1c80060800013080008315c9010072080023b080048101eabd004808003cb01d2d4801a,
  0x493488011c0804369000490800c0800dfd0f0668806c089b599000040800654f80c000a095760004408017f500131880060801d7d00d3ac8036027860003c16c14800240806c31007d208004019ae8001408000a708002ab0c14f1004ec7e14c000a08000ad01d880801408018850a06188058080008b080016f2e01e900a49e4a6000663c4c840094716ea400d20bd108000c05b7d0010e0a09b5700000c803608022a3001e4881fe080109138c63483f8afe6bc008801b2c400120805455009378805608008830497bc8022d8127800380212680006218b1c002a02637800240800bcf00680081086764300048019ee0003a0800257021684805a0238680012080032b01b4a480261f20f8006614855c00540801b650012748006082bd7b00039881660a78cf300000c8066080004947577080206d1bf0013e080673f0061e480280802b6904b474805a,
  0x80254b040410800242c9bc009a46c8a800300316f800140a230d3000010804e1d059c00781000013d8f4dc80fa0801877163b9080020800b2903da14805254f6480026080017f00c80c8046403c5000800800f5337eb508028080004f2904008090559fe000cc01ca2802580800577008cb882a808029210160e88006086f265000044804e08001cd0800337010fa1001c080169f00895881861db01400c216ed48009a06b31c007a06bb70005a7503640028d8e06400720344e8002c08028df01e4f0801e4baafc00540907fc00580b4e4c001208001cf07e0a88014080556f000c50805e08016f9006a8c802a080421901bd80804a0c7975900000480823b863800020823e91000154803c0309440028080ed11005d84802606043002680836fef0003008180080546d006000803208025b10013b48070049fd404560455100020080010f00ef308034,
  0xfed8800540804a03000350800a08003f5477b34805a072dc800660803cbf008f348018742ecc00060804a5d0005a0805a1c0b9c003608001190f7ec080b008007d3026b608022080adf900a2cc802408001c9434d9c8008738964002809999c00ec080080f003e3c80a001d16c031e081a605000ae0803c0800ab528f5488048080036d030378803639294c008c0801e1700421c83d8080044fdbe504803008cb3c30000148030080109300db2c801606664800320800c9500132480220eb6b000180801c8104836080240802b7b0046088006080370303690c80aa080163d00453880340b7ab0001a031d5c00780befc77000004805202302800e604a09c00720801ddb08142882ac2ec7c002020800265be52c4805a08dfcdf000048808a080a79300030c801208002cf00b67080060801fff02acfc804e754818006e14b5440064080003d250a7c8062157fc0002220b7f40036,
  0x801369244ed0801e08004490361e4806c06971c00d6111b700116080341b000aac80585c4cfc004a0800907002b0080060801efd006a04800c0802291025204802808020ed065db481f204cc9801b0043bd8002a291ad400143a70cc000408008ad057c0c800208002570062c080660800b5d01de248078741eb402ec080059f0e7c0c81b6042fc0016208010f1023364803c07e90c000208878000b23070ec001ab611b8001e73299400ba0800277099d78805e21b73c00200815a6900062c80040800047080010117978500143a43740036048920002208005570260dc803846e91c004c6e7f3c005a08018df149be0800884c070000c0810e1f0003f8804008000b3369e88800e08032c903631483d20ee4f803ea0804751005c8c80063612c8002e06bc340036a6c41000c20f5cfc00a2082939f000538805801c9680020,
  0x805afd002610800602f724002608127390037d8800a17b76400d40715fc00820813b790008e880300808ddf00031883a4d7ab9000182daf40001e0801df5000a84803a0800d4f02b23080420801c2b0cae2484da17ba8800721d502c0038080060d24429480ee080d6550003d88020061058000c134770000c0800c310a6448801e08037c9057704803a0800b03b3acd880120803a63000744802a080f40900243080380801849008c60804061086000200875697000020801e080043f01271c80180800071053294802e0bc5f80050030478003608000c1d9cd1480d607e12001280801da70605b084c608006f70030fc8012633a2000980800359005870800c58df7800644610700014023f48004204ad8c005a08f9f001ae05a09c00180800757004d7c80a8050d84000c080f8ab004314809e0800139010f40800c1109f800165e299c0026,
  0x8003970189488012080095f004dac80720b154000e408045bb02140880a80dce7800ec0805c770019d080121c354c005a08da4801e6041f9c019e0800c77003a3080e408005bf05fed880a008000a711bbd8801808011a7005148808ab2d31c001a08082850004f0804008037f70009f080388a1a800022040fbc008a1f84980030080a597000288803c0800029055fb080681ef9800010080009d080010d06fde1005c071ea80334080d1690074408230c0ac60003608011ef158224800a0800493003c608060837de00008080008b0800233036b310018047a200028020e50001e5338bc00ba08000e90a16a080180809f43008af0806609ec34002417730c0026080139f000bf0805a080059f60c38c80f6a4fe10036008035d500139080c008007cf021a70805e0800a81006ce480b0080266500661c800c080a5610005d480dc0802d89062fdc801208004c72300a0800835e1900010,
  0x800107036600803008014450025e080200802e390182e0800a201ffc004a08025ab003938800487ce700096d90734002a080206911c79082484584200376080294700cc24819202fe50002a08d7e07000024805412d83c00380800f4300191c803008134ef0000ec8046080015b8ca0a8801a0804e5300c6dc800408003357562948026029ef000b88627400008081b0b30012b0801019ae5000140804a23004dc8801608002e30dd2d4807a0806ff7000a5880f6cbce3400c0021aac006c06ac6c02ca49303000420290440060020ca4006ac334f8000c74d3c000ba080004fd07d24804a0840e910004e882c20802fed032ea4801806e5ec005a09288df00003080124f5114001806618c009e2aa8400024080341300d2988022b59d1c00480afa94004210752000f801baf00006096738100002c801c080014b0159248012,
  0x83f2330001dc804808004bd003aac801e080052900624880aec5740400120800de50a29288012080047f00a3ac8064080003d18360c80084e173c001808016bd2aab8c804c0803d37000e7c800ca11ef4002c08000c11549cc801e0808f1d0001a8808808137d5000348800e023914001cd68dd402600805d4f006be4801608003fd004638801acca37c007001cc14005a08011ab00267080980984573000020804e433e4c00040804fd90014048054080d82b002a54800c0803dab0003fc804a0800805319bc880100800fbb5af9d8800e0802135003ba480be08009590108f08072080003b080011b0640ed000c9a3224004808003d7493584824e862dc8023a1961cc000c0800c731150b4801e0c3d40001098d5a0003c0812f4f00016880840bcbe00008030f7001080807d6300040080100655e0005008005db0b3ec0801e96f51400286aac340012080091d0470108038080003b0d0ea08010,
  0x80473500b800801e0829a01000db4800608258800340764d000bc06e768002a0800d55003c8c80cc084319f0002fc806ccb608c00460844fcb0000488026081d4ad0015a4800c138484003a02f490011608033a100225480640800ce51a8c4480140800ac101bd6c800629c968000a0801f850009fc803208541f7000070806402cdd801da06092403e00800337114a04801c5ddf5c00064201b0005408017f5004758809c08374f500009080304b41d000060800c8902388c80020807967000640801c0800b65015438801aa59e54001890020c0036054758000638ecac0042103348003a183054006c0801ba70f4164802a0800d3d1e4ff880ec437750004c04def8001a3e4d9c001e080022d111908802a11679400d20545f0008e080020903f3b482e20802921003090807a0822a050007dc8064080452b00518484c2128eb00056,
  0x801a051a4ef4800208025b1064a688030080075100380880a0080032b0f0d0880802328c802bc080393d0004b0803208061570002bc801810ac440012080ab73001e68805a6abafc000c08021591078e4814e080080f003c30801808000df07068080300801bd7005460810808007cd01479082ca082cd19000b34803608019490c5730807e08046f90095f4800c08008150538a4808c0515a40052085468b0000c0809e080044301093c800c0803b21003f4c8012080150b00165880123ae1e400421549a0003a25a82c00a8250ddc006c080010d080016114aef5017c023714025c0800565031f4480b65182a8001c080230b00a350800208003ad012e5c80121bc478000a05543401a408006a102ed048008080f265001324804809bb84009ccfdf1c004849eb0c01180803d1903c2948012056f1001aa0800abd06f53480f62ba430001e0800755018d44812c130e8402fa08d8580014,
  0x2b0eb4003808074b1010cf4816c08108df0045e4816e01a53801c80800b1101984880c00800a93002ad8800c0800313027cc0806e6a99840054ce0c24000c5f4ed4020816eaa400200cd0ac001608046cf016998803c08003ad00a470808621e6bc0070080040700a0148194080227500385c8078080da090001c4800a080c2770001f88006080095f0a6a7c807a342748001c080006d09d62080260800dc700290c80a208003b90041f080220826bc700048c8194080028700808c83e848a9ec00605701740018098972100000c800608022e5007b1880500264e8007208026cb015d3c80b4083a00d0000bc806a0806283005e0880540806c5f02019080420800223080064100ccb50134080002f08788c8088315e4c0072021e1000920c266c0024585d0c003602dbf800640828187000150804a47a394001e4800a000786ecab0001e215b54004e019f780016,
  0xd3fb6000321675cc00060805d310007d080be0802c3900a3d484a6080024b00cd28834c0838f71000510801e0ac616700000c800e05cd3800180801a3511e70880280801b05050bc8806e080586f002d1c800a05daf8008c086890001c0800e170039a8800c0800b8d1fede080de25e03c001a164f90001206257c000c08974c000c0800f4708914c80100e886c0090a824cc0038078d04005e0832d5f000090806c0804459000f78807204be64000635de28008408005030a3c20817a23d2dc03e6080959b0011e0806602d53c000c0809413000d64802a92ba48004608013911d25b4805a281f880248029f9800de080023951449c801c041454000e09bcb8f000008804608f9b3500002480143f1954006a10aa00000c080006b08000ef04b9d900200863df900006880e8080986f000498800e080021d03c14c80540815589002894807008079010026648054,
  0x7e6d8001a080b39b000794801e0800ddb00b158805e08005290038c4811c0a6264005209e0700122080065b0873ac83640966cb500000c800e768308013202e30400180808fb30021dc800a08000b508004ff03d741006208f674000c293a5c00520802ea5031d40808a08037d500d074807801e5940038083b86100005c800a11d82800360f114c00440858d170001048040080ed37000b1c8056094e693000028800c9b4500001c08000170a4cb8838c177fb000400801997001cb08002526594001c348d1400020800a9330a030802208038990031448060080a24300609c804208006f702a0a883f0547d58006e31a83c002243fe78001e0803cf10006fc80a20800fb30163088030080363700d06881aa0841b2100036c802008004eb011bfc803c9a3ea4000c08056150039ec80480830acd0005bc80180800137080029301404500160805bc90082c8801835f6e800140801fd300f02080a0,
  0x93d5780090080b3a50089b880260299bc000a955ff8004403c2800048a236b0001008066b900063080480800287061bc080c00cfcc000027aab9c00a6083bd8b0002d08008080112700f62080b8083fff5000330807e3f4c440048095664001e5321b8000e0800955009d0c8178080076104499485fa0e8ff800301f3ff8002c080578900673080480800283015620805e09ea3c009c080195b000fe480080800b230015448066b278f0001e028c0c005a08e04fb00002080940286980032515aec002a080f2ff004e40803c572e78000408009770174c0800e1dc524000c0804d510008e48012080a41d001d7880880800ae70aa928802a0b5a040072080011908004e10292e10044282a4800280829eb10001388008080082900f668802231407c002c09f4cc00241a6bb40042084c81d000050801808230e90004a0808a084ab5b00004c81ba,
  0x8002e306a5e0800c0b27f800160801f7500431480121b8fb8000208017d5000d7c802401ba9400160651000002a5757400180801d1b00120480245a8c54004208031a9003200802a08001df007e34800c1406bc003001bac4006a080057734d160802a02880c00200800773006b2c808a08a8180058080737f00d5d8803602312400620800da30f0b6880ca0df4c400120547e000020829fab00013c801e0800a971d8960801608135310024e481dc76b7f4002a0801837004b88846601e954003203cce803660831ffd0000c48034081f5b50016448026080101f0074f8800c08001f700e420802830a4d0004a0819c2d0018dc803607f8d0005e0800d8d00246c802a06ee800018563730005a0802e0302550c801a20a638001008002f908c89880260815b89000b248066080056502693080582aee8000b6044444003c03311c000a,
  0x1b7404002608052c7008c78801c090c907000030805a080174103291c801a08038530005d8801c1f8d5000080800f0b027e20800408006cd016d8880a8080033b0061c8803c08001bb07d79080560f0e8c000608116770008388028022968007402f4e0008e08027c10009e4809602f7180020cb4d48021608024a100121c82140273e400c21e5800049608004c70eaf54801a081f75d0001608082095b5c0012051d98003804b8c8002e03d5e400500800191087a9c80180810cff00394c802a08205450001b88070a891f8003c0b223000240c2c88000608000a358f44c801a08001670245688034080503f00054080ba080098500b46c8002080048b05b108800a02475c008048ee24002408184510000bc8078080177b00355480ee0821b39000420864208030d70007ec82d6080138703f750801e080044505d53480140a1af4001c08020110039b48002080142f047db08078,
  0x1bed0002a078984000801ce2c00480f658c003c129a24003a0d7f70002410000290e0ce88002032ce4003c08008e1006004809628ff0004f808005ad021ef0808208033eb0007d480480931b5b00000c804a08000e3080022d01e6090066218a7c026a0801d8907eb1880040dbcc000a80800503015630802a03222c0024080931f0097ec80380198f4000a51483000d8023fa0000c080521b0005e88084b3a00000361cd6dc00060f2f880012435aa4001e093fbe900001880080801e951112c88016cc3dec003e080cd9f000650801808001b70980c0801634c68c00200de6ec00760811b0d0048a8802ab43e7c000214419000100823fd1000690803e10000bf01f27483dc62febc021e080201d10f000806408004b10a41d8806608040a90556ec800844104401a403533c0010092b539000024800208004550036b0808e,
  0x80042501129c808a0d4f18001e1d1c4c000608006ad070ea08054080025f08005ab0082b90240080076103aaa881680801a5100120880b208010c9004bfc802033ec2c007e080d0e70012e881c0080035f0d70e8801809f297d000018800c0d7880000e0800ae7062474800c4507f4030c0bba4400e4019e6400c4058b6c001e08033b9006168804203672c006c0802dc70010748018080ac0900048c80202ed2ac007608118510008108002a5334c00402abbd4001e22ee100060082d33d000330804a0805da30006bc80042678c400b0080bdd1002eb483720803335004c908058c922e00006080052700978c802608011a1000dd8804e080354001e0824e09000410809a08052db005214819812084c0014080263f10378482b00809d5b00bf7c809808000656d96fc81660800dff1d071880080aa2b61000008801e067b1c00460800409020130802a08000f102b5fc803e081cc1b0002608028,
  0x800239015f248014374d14003c080bee70003ecc0060811da10007a080062344ac00840b24a4000a08062d7001cf8803c01a1c0005a08005fb818cac801208018d7075cd88036b0fed400620661b800a662cfc4012e08018d100091080ca081fa3900122480ce081d21900016085e20314e4004e08003b3092c80802e10b054000c1151ac0018025614004408009493e4d9480a208021130511f0807808005fb22fae0801c0ba738003208006c5014a1c801c0537b401e2133c18003c019b50001008004690061b080780800fd300ea00800208021b301de8480280805323008994805a860538013e0800de7009c8480c008882e900003c804e08034570025208246080e80f00012c821608393d90001f880600806f2f0007f8806804da880024029db000d00883fa100003080144b7a38000c0811a79000230801c0800047080044905194900180c72a80008450538001e,
  0x80042d035b6080541976c801f05e765804d6080c02f00034c80341000013080004f3ecfc5401e080556300ab188012ab0984000e399308000a080457d01d2bc801e1bfa38004e0806ebf00972c80020800551010aa8809602d40c00120801b6500b24880040800265602580804e080061f0171fc8002080a80b000b608006030ee4001608002f9763c388210040c68002004acc800120802b3d009de4804006de54009e0800cb3015ed8803c08008ad02ac70808208000c50159fc805a080f137000a088056086173b00002c802808064f90002c4800e0804955001520804e080c365000b2c806c080a7d100020c807e08025130190908238097ec0011008a8215000020805e082f0e70001748282276d20006e080110b05e75480d008100610003cc8092081dd6100044082265a25ec008608055c90030c88004490da0001a0874609000044809c0199cc006002f1d40036053e78000408007610ab6c0805a,
  0x5c5b4400c007da14001208586f900007080340ea588000215d10c003a080481303def08020115af0001e08366c1000374806c08b63bd00001480040801da706d20c80181fef2400180d1b2c0012c50490000c08007cd014e08809608002953eee6c806c080146b000d5c8026080357106ad688004adbfe000080b8b5000360809b8d0002248024080788300035c810608075f500033080da0886a3b00006481987e3784016008003cb03da0481c21344a803c80802267000d2880dc5e24200002c90f7c002acae038001208000612f4cd48004080279d000a748096084f83100003080442de258000c0793f0000a025a3400060801bc5000870804e080012508001df05cd85000ea23d880010080b963003528807e0ce0ac00180ee65c00320800a21001d9880cc080cc59002b108084091ef8019629d9fc0018a60704000e0800e7105b6908228,
  0x61b5c000a0800925127ed880a41628b000040ca938001a083385f00025c8028080624b00b4fc8270081caa500009c802a08000e901707080080808c0b005ba0804808000a716ce70800a04752c00202a4ea4002a0801e7101b3f88072083203900022480fa08105430009308020080c70d000cd0804070f1d000240806209000618807a08006cd1dd8e480e808006bb8361e48422122240007608016d3067d04809e085cc3b000268803608c2045000034801c0562d400442e31fc001e08132e9002b908004080cea7001728801e01e3b4008a074fb8001228b8ac000e0812931000c3880280801da50064f8805c08006116998908082096edc00188c007c003e6f8060001e084454007808003c70ab7ac80d208067df009b5081442e60b80418575478034e6bc8d4002008003290068ec8016081ba13000d50804408003a9008ea8803c428470002a0d3a840024,
  0x4514f8000a15071402064422880064080c7bb001500820613f8bc028e2ab218000a082337d0002dc800e08245390002988034080031d3b31c0804a02717c0022080038f0132488006098f34009603c210001a08035c30069dc802808000b3013c2c805a02c538008a080026902b40482908abf5c003609b1c800100ceef8002c08332170000e0804289167c001c7ca3f400420800a1f13afa0802408002a14d7c7880146240b0007e240cd40004080094d01029c80740800e355f288c803a0806899000330802a324dbc003608000650432f08344398ac8001c079650000608009ad01d9dc800e080150502d6c881ba08000e5024c0c821008f13e1000024810e15f55802c010238800422e4d040016b4bb0800021c7bc4004208002f5018a40801e290c2c0052080025f08002bd048121003612d47c00620ee3f00012,
  0x8008c300bbe0805a0250740042d1b1b8003008063ef0006d8800c79149000080693a000700802b6f017700805408118db0017b88054080001d08000ef20b051010a69c8a400b22fbd58015c03c780005c100ee80024081d591001880800608002dd1036cc82880802e9d0360f480120801511275740802a0804f09005534804608005cb0460e0802003aba000a00806917000420831a01ae2400281661ac002a0802ec108a138801e080074561c9d481c426bbf4000a4e2a30000c0800fef002dd88038080075500fde880dc0809d01000690802004a2d0039402ca18000208069290011448064082019700120c800208c0ff100008880600800c9503cb08807c3afe000012082a211000bf480320825d6500020880040a0b300014080d20d002d588004080075700204083860aa5b4001209f1ddf000010802a408b0c000a05d8b8000c08147d10003f080ba33fda4001a,
  0x26bb000e601d3e4014e0802afb014cb882880869431000048801e1d4cfc00080802903085f348012080037102b01880424e6fd4007e03fa48004608001c121ebd481fe080003b08001919f8581015e0bbabc00460b0b0800680802a6d0009288024080006708001c91ef0a10030080095f01e7408090095de0008217222400080286f4000a0802867000708800808610ed0000e8801808a9211000038800c32ca20002e080037114e07480440800607006794805a227f0800043ec580007e07881c00720805c89019da0816429969802d40814dbf000150801e080207d0dc2cc800c0801ab900bb5c803c08001bb0f0a2c802c08010e7007fb4804c8ffdfc00080ae9ec004208017ff00af60801e04321c000c11572401da080036d57c638801e0806e3300038c8094080315d0007d480a208000b51777b0830c08017d51321988014020f900012027794000a6b1f18000c,
  0x80470f00242c80309470cc005e088398003c0800209034050801e08017cb0014c4802013247c009a080227f009c008050080010702732080280896d91000030812608020b10009cc803220ebe000dc04ff0802bac446cc007c083cc1d00020480c808001b1021a3c802e083a9ed0002d0802a02ac5400b6046f10007c0802221044fb880720800e59002e1480c6154758018808008bd003a588006034654004822144c007002ae1c001a080a7230022e8800c0800175019ff08082d184f4009608021f50050a0801408692db000028812a08002ef009a5c81380812ed1000c6c8026d405480006113c7400ae081be2d0006808318083332b0009108022cffd740080084f9d5000254800c08001990160fc813008000bf01e00c802027e7dc00160dc1580008086e3bf000028800a0f96b40012027d2000144a0cc8001e08063b3001c1c807c080030509813c808a,
  0x804b0d029fbc805408146e900280c8012262e100016456534005c08009050453648036080135d04724080340226c80012199b5402f40801af300bd3c802c08094090004fc805a0860c000100800281069360830808013eb04b7d0826233e8d400de2799f0000278ffd400ba110918001e080058f257bb4802208031190004c8801e081aff50003b4800808006fb135fd4801c02ea7c008c06d114002a85a52800120f7954000c0809085000344804208013190052d880360801079001a7480120806dcf00057880827fa4cc002a0800e95396300807edb6aec0174080aa9500137481a608001c9047b90804c5c5f3804e208057c500077c81bada5200002a084167b0000e4803008000df08001850fa44d000206888800241f8500002a7b5ee4001c08ff0ad00002480180801d410bd66c80020fa34000060800827008df480043a110c00563da180001e,
  0x11a63400160800107080023b10819903a8080063d07edf88048080d7d10024188026d97c84003c0800cf7001394800a19ab8000320800f2901ced48036845390043e036e74002a5668a000640870b4700007880300804b6d000558801e03ce0400366021300026080020bca1e94803c0314fc004e0351d000a6027fe400301e3e4c005001f804000c080774b00137c8006080008b080080f01c8410016080ff8b00311480620801849077470801c0927180020080580d006388802a0816f6f000524800608000ad08003ad0158c9005208021e5001b6c8002082f04b0007f084a21325c40126080006512c6c082007bd640000a0801faf0f7d4c80384f57040018080110b003d4c80cc05573c005a0800cb512e5c08040020dc0006c080def5000ac8803009697e1000018800608a27a30000cc802608001cd0123d080d8057280007c080179f001668803808014d50c8228800a02b6a40014,
  0x9fd78006008005570084c881600800107042c4883d80b2578011c0dbb200160080127301716080c22f5384004608029ed007e30805608b34dd00001480160807217004158803e3c2dec0012159088004610eb34019a0817321000178800c0812889003080806a03f69c0030072144003221bf68000c080279b007b708012080049d011d94807214b8c8004616de44005608259bb0005908268080086900e040817602bc5400c046f0dc001c211a1c00060806dc1000210801a0804cfd00350c800404623c0018080044301062c80ae01e0d800ba09777c02720801c8d01aa10804c1e8a4800301f9cc8002a08004ff3951fc80080807e5500944c803675a83800065af3ec000408009d9c1bfe4801a0803be1048fe080160e93f40062035ff0000633238c007e38d35800de0800d21001bc4806c5f594c0078,
  0x2d00680258080e6f3000bc8809c080010701df60800a08004630231cc8002080102509add8800a0800dcd00ec94800c1aa4a40008029d2c002808040df01365c801e0801073012540805c9f86a8000408000a308003fb015f01005a0800e5d039a148020452054003c0800713031d4480f4c3885c0072080012515c34880c80805d4f0053188160080033d0073c880960805e27000ec4818e08ebd000280800dfd6004e0841a08042b5001a3480986ee894000c01a41c000c080142130c4048040080d375000144800608080470032408062080132d045d54807e0801e2b0aca00807e1c36f40012115ae00016ac3e840042080094379293080081f51a00052080020bc2298c806e922de0009408000431ab9f880600814e090010f880f80800dd500b8e8803c0801ca5015bb0801e0b106400520678f000380800b990ce90080160801697001df48014080026919538c800a08038b7001f08803e080040700911c808a,
  0x28184003fc04a6d80046081692b000144809c0a5a31b00000c801407963c001e080399b00812080100800469196e008026080b1f50015ec80340ed06c00140800e270f0f1480820809f770001e0800e021434003a080e74700033080240f58680072080d9eb0006e4805a0801e2f08b9b080126eed1c013e0800a9f00423080ec0801d8704aea88060025558007c1c6c800060080055105fdc0800e16577c002e0800be9004128806ca3afd000d80b5bc003fc0800377008388804408039bb01f640800c078908002e08429ef00003c803208010b1021ae880541cc1c0001257bd5c000c080010130e9d4807c080de5b000bdc810402ac7c00e208000c5094bc0815c24a8480056036bcc00ae026000004808061ff008b90802e08248e100099c800c080051b00324c801aa0ef98005a08043eb036afc800a01b60000380804dd70071b0807203707c0312,
  0xa1b4c000c080011901930c803008029ed0005d4802e8985a800da08031d5000fec802835364c00f04c4d3c00b0080020901693c8064035424002c23e9e403640825c1300021c808a0227e8002a080023b02673c809e2602b8002247199c00020800b650331f080600803ed7003610806401dda80014326c2000e808211df000810845801b020003629a06400a2088bd000040801db700b8688006a157ac0068080106906496c80a00244bc0014080074f0c7e14803001fbac0028d827540336aa94a8002cb9df50003c1426880040084948006208002510800455019f6500843ccaf4007808038cf01c1bc800a082148700076880600fbc58001adbf124000a0800355023ca0800e3da92c003c038954007caad4d4000c080013d080017f01158d0038066cec0022522018005a082449900123c822a,
  0x1f4f0001e080010108001a50109b500461e589800482758980098262678025c0f48f001a00518300072261f44028c08000a7034134821e0800481025e388006042f640004081d9dd00009c80441800007080006b80776d0054080005908003371759ad001c080312d00063c803008003712858ac8020080166f03d8f48006080005334001080c40800fa1096948807e093b26900003c80120d2798005c08000b5029b30805204977c001e08125ad001650807e0e835c0098082b2710002e4810808001a308932c815402d8c400900800f1700456c8002079fb8000c08118810013f0806c0800095128e28800a5d1704005a0d64700122080166d05ff8c85800802543010adc800c1ead34001809975c001e08001b7013e1880500e0c9800100bb3c8001e080f5fb000384804a081a56100015880601d7298005409d606300001080f609282400906c20cc002e0800283005a788026,
  0x80059f06fd988018080f65b003ca880380801e13003938802e080164f001c8c801208222190008b8810208094b5000ce4800865d884049608b3b9300004881403877a800300801b470e9d6880664231fc003a080010741d4f8801e9d18a4001408008ada915dc80360800e5700ea288028084aff5000138807202db94007808b780b00009c80780800101027234802008096a9001b1c800a080092b027420804a05780c003c209abc004c080b41300021c8108080786100c00c80a41b70640028081f435000264800e088268003a080049d00dd7c806808150a700253c8220080013301fe0c821c0802cb702642482cc87e3b400180807aed003cac801e0b5e0bb00000880160800dff00f564803ea9553000640800397544f68804808002e300d578804a08190fd000ecc80ea1618100042051ac4002406259c00042bd40c00cc08018b307161c80c00800d4f3a0344800e0800097069ce880ea0800c5f01cf3c8012,
  0x80848b0003fc80b6081b919000128809c0c1c3001960820cff00006c8018721a04001a99b5c0002e088464900003c80c80243c403de080224f017318827a0802a89003e648008a1e444001010e57c00500ee7a4000c078f8c005443ea84004276f07000400801625064290807247ebb400f01344540018689fdc002684c0b00070399cf0002a10323c008c244ebc0022c0b94000200804ffd000a008030090b60000608043f901064c80880dc5b4003c09315c008608004a3057b008060081370f0015408046493be400a448635c00a80803a870239b4842c0800b6f001e648090080151f02497c80301235b400780ff65c005808006bb14bf2c802a034fb000600800305044670808c080185500f3f880fc0806c8f00488081ce086d22b00007c805808031a9009aec800c61593c001e08000d303f5a08024,
  0x8019a90060cc801e020760002c9f62d8001c08005b300efd0817a08003fb0a3ee4801e08011810054608104072c68003c0803b5f02b520823a01b3dc00fa0800c5b04f6c881440800b7b33297081fa08c6275000014821639b230003608020270588ec805408007510aa78c800a0e8338000609012c002c0cf6dc00a0080038b00833480b4080741b000b1c802a01e67800ce76424c000c082ec5b00046c801c08264f10007bc800808503ad0000f4802a3b03a80064080014b042090801e082956900021c802a0830035000060806697866c00e00920691000044810808434c02e0080040f00764484ac411c94005a291b0800d809f448000a080013900ce04800869239c000c165a940052d46238004e0800757ac41e4808402facc000c080857b0006e4801228b7f8001e080396b0015248032081875d000188801008028610d8a08801e082bf21000144800c,
  0x638bc002210000651c48b0805a05b8b4002408004c1080051b00a1f50072080bb6d00729080b0080039703c0508028080010f012c008224080189b011bb8847407e6b0002802ad80001e080d2f1000234803675f9d8000201c5440006080048178c418800c08002590800265034511003a9c4e9c00d403617c0012080025700d07080160800905006c3c80620802c6904cb80800409b972700001880120b952c008a3c6cc0001e08007dbc99bf4804a019b10005e019d04006e0488d8002a19c86400a008c6f40078080018501fc5c8002150cd002ee3442dc01e6763268000408030910046e080600807e910086a0800c0802ce9002e6880a2080008b08000972215a50008abeb54007809c3f97000014805203186000c008020c30031e0803c08003b3092da880382c4908009408021d70014d08006080ecdd00243c80080808e910002d4800c080052f16a44c804208001cd15a56880be,
  0x800ed5005af8804272943401ae08016750086b88266081849f000bb4800c080e7dd0033a4801c068424000e080076d003c7080300b18f000285aec40007808008a512f5708590080166f000a308040080008b08002771523710056081d5d500013c8058c452f4000801c8a4003a080296f036d508018080006d0fe9a080320330140028273dd400b404af64002489271c000208e37800162607fc0008082451b00008c808a080305b0005d88010081e8650000a8802c082d4bb0003b0830c080a105002168801656fff4006e08004690169908048d213c00154080ec800480a0f9800bc0801e3d14b7f080106bbef0006823bf60020447b83800d2233dbc00842159bc007808347410000648066080032b00f49080100800e1d3495f080609492f00060698bb000660a4e6ab00000c80120938a00012b3bcd4007203a0f80062,
  0x8129fb00053880480800a210062a8803a08003050a004480660835a53000768809008064f1008ad8816e0801a3f0c252c8132303a68000210e07c001208001bb6874a080340718c80044027dd0003408052bb00346880d2ad1fcc00503476a403dc3c51cc002c6e848c00100800209010b6c801e08008290046c8802c0213800018833f90002a65449c00960824fcb0007d0803a0804a8f01af4c800c0800949018984806208020fb00218080240805ea501b4a880b20800059039474801a1241e0006a08005ab0081fc8032037238003680839405020800cbb0713b8807a08006bb0efd74801003819c000c3b388c0054053e1400b46352bc004a762a180088080591b01d68880a80808e15000f18801e08035bf02b44c80080880dc1000154803a080beb1002a18800208005f30062fc800408e1ebd00002480ae08004c1064ce0802008000c51bc560801c080588d000dc88050,
  0x2ddac002808001cf52ce84808438a6540014080567100065c8010087ef23000054800c075bac00662a0180009c0800049080033b04dcb90132465ef4004e07b79800f20808f8d006d0c80964552e8002e05d3540446080cd1500151081080802c810032c0804808007d3355070802804f920003e08000ad08000b5027905005a0801183008e10806424b388006e080bac1000964802e4b23700018080158f004e008048081041b000150806c08377b900010880a8080013900e53880260807d090029bc82ac08003350e164c8016373d280054c0069000240807a1b00f1088036023b14000e02c000000a0800923004b2480385464840028080178d0017648056080130700b980801008001910104a0805c08011d70054b8807677da44002a080059f0ccbe880e40659a0003e080023b019dec809c0800f0d0a2be4802e02781000e0291470004608041f9004c5c80180800ffd00318c806e,
  0x449d4001831bae4002a08001854ae1c8803a080042704ff8c80a2309180001a04d68403dc0802a1d00fd74831a04582000120801d7b003494801c02823c00a44565e4006c0437ec009608021e502ded8803608013870bf9fc801c08bc14002a02a3c0005a55b1d4000847416c008e08024dd019da0801205e6440012080006b080013702c80940500222b8003a2fce44006e60348800a208027c10066bc801c080c28f000264804810000c702441480260236b0004608015370021548018284d24008c080554f003734801686127000121afe4400380800f0b00227c8024081d50d000b6c861208003d70533b082e80806b2300a580801c1128a8000c54ccf000300801727002490800209a504002a0800923001fe8800443af10000e0804df90027948010325c8c008408119230005dc800e084edb50000b08004080021d0118388002,
  0x8004250139ec800c082132900063c80120d165800140808b13000260803c0800b512ba2e88028083f71b0000d880060243b40006d521c00012080023908002c500b0dd011617aa700052b33d2400388dbc14001812340c00060d5d6000400800089173e20802408318050001f88054d37b5000620800c25046604800c0800edb01933c80460408d8003008006479c8538813e0803749005994805008070cf000ca480727a699800660e2f9c014e0800f67005e808042042f0c02fc23a584003408091030004ec80620800251051e18811869c048034e01faac0036082e421000a20801404e32800180d8e9800340801feb0163e0804e4f81bc00120807bb30090608020080118d000ce0812c08033350097a88006080eed5000a0c8066080152b2c60f0802808000a7080020b0ecd61001408007c30c30288048080057720abc8806008017bf05af88802e01e8940062062b280006,
  0x80254b02685880780806b57007ca880640804e4f0039c0801a095cd40072080359b004be8800608169cf00097c8024039a2400e408018370013b4800c08ddb9700007c8012080462700fc5080120800eed000f1480044e43a4008008012fd0250f480480dd9e40018080166d258ed480ea6bc11002e2083c97300010483600225940054080042d00cf8c81420801e01157f20801e08003b3005244800c1454340020b517bc002408001910226b480045d462c00ae0b5260002c50f2b800bec1af94000c08002cf00ab6c807808098f900a524800608013070e3e6880142b1dd0005a080102b001ff4802808000b308000df01ea8d001208197870005b880140c2fc0006408091ed00136881828a745400a808005fb0151f4807008038e30154bc8036080006b08002a1049cf900020e90d4001c0804b2500105c805077917c03123553d803100984613000018802a14d4bc01a603d708000a,
  0x154044004a0c61a8005808004a31afb08811c0800337c52f00801e03513401e60800b1b543508846808042e3003578805e0807fcf008ed48026080094300212080647f6368000c112140004208010390014348092db6f58004208000c723008c806c08002c50a00e4802e0804d510142e08060080946d000960802c08027e30006c8803a080007f0b445c802a0800047080026909f901002408032150038b8802a691f74000611af48003266f43c001001f2b4001204053000480f26a0002cda66480022a17fe40140080a3af0002a481920801bef0c5c2080d6081e33500014486ea0805dc10232e080361a0c7c00021340f0001c138d6800120800a39002ae480a2080017b00b910803e0d003c002e08019c71602d8803208018fd0d9274800a08000351068008026080249b001444804c08002f5423d748072358fc800020802c9f0134d480842b3ffc003c0811ac001e,
  0x25a9c0000a35298c00020800cb500327880a84f66580060080099b0b8d6885101195b8007005dd9800028077ac00040800971003414809608264a900006080840800269006f18802c080184d000b808006080f6ad00463c8022c8dc9000320803f4100064480f6081eea70000a0808208001074f6884800e100fc0004c0800653003d6880441a7fe0000a08016e50017dc802c22906400640803775006bf480aa09dc1e500000880162083a400ba741cd8003e0800b3f00c89c80580819ad50000b480b608000a30186e0849c2d38e8018e08401c00360806c5f002de080060bc3cc001c99dc440002079748001608009eb0159cc8024298a34000608049b500bfe880a8080169f28765880248e43400006080106903d9ec803605e5780002060b6c005a0801ead0c46d0805408022a3002188801c08001fd591ed0813809a1400032085207f0000ac8130,
  0x802a6b011fdc8104537d9c00420802f050083c083b80800b658589f0823c08010790aaa6880100d34b800420816d59002e5c807e08000a701f9c8816a04528c000a08019510076b08048079ec000380800ddb012c50804e3df5ec002446f084000608016cf0dfa2080040800d3d4c9878800621cc6c00c008000df08000ef0398f501be08000df0111b080a2080017fa52b8480220800a9f64bc78806c048b100044083029f0001b8803608cec5300004c8004401034003e1a8498007c13b48000f017e56000620bf9743000004808e082d1f700054082d00800a6f00966081040800edb01c118804608001af0a5edc803808e5bc0028080003508000c112b8bd01ce861e7000320800425014f9c8042080119b001988801602e4dc000e0800f530115008012080262900e91480484a2924004208357430001b8802808031210027d880020813cb500194c801c0804fbb003e9480ae0435600164080c2e3007828806c,
  0x805cbd0011e082f40805815004d48818c0800655054f20800a172fbc0012081dcab0004088030b69b0800780800e870061088090139a58015c1db38001640801567000e7880223709a4002406c2f4008634682000120800757c949c4801609471000420800fa70105e480a46027bc000c080a111000284807e08003a953de5080720800e8f01b7fc8082082b64f0009188024080006d0800265032dc1000e66b8b400368a5f6800160803b210461048026083de8500004080700848a0008c0981e80120083298700009884f2126e14003c0800be900168480280801a110796148006080008908ccd0804e7e195c00386e423c009c14e6dc019cb2b7ec0030081374d000744805001e974007c080298300060c805421921c000ecfae08000c080050300b380800408000a308001a31869790084b52390000e080032904404480be720a98001e0997d400a8,
  0x80546b000444804403ffd4001e270308009a01a1b400060806e8100aa288050080187f032e88801604cf14009e080001f080007f45001100584330e0047a1efda4045c0a574400023bff50003c0801b2f0062f8801c1d9e800018081949f0009308090102690003808020ab05abc0804e07f1a4002a398b70003a03caec001422855c000608138950013b88072080085d00a2dc800a080011505fd30802008003d700491080180800089075140807808005d5020410805a08007cf01388c802e08cc40008c3abe6800a80801459012328804202f3bc01c8080280d001ffc810851fdfc003c0802fdb006524800a0803821028788801e4dde1c0018080041b02e5e4801e08004c1027000804e0800fd90b8e84801e81fd0800c80800e57047158803a66b0f400181871ac00142c7fd400060800b512284c08036085fa1f00007c80c4083f6d90000848176,
  0x1c1d4c00d2158e9000101265d00078080066500300081640801edd002a08804e18f064000406321c00242892fc05ac02af6c010e080083301abf880e0035c48007c080132d0f13e0800e0c37b09000004802a019ab000941c7d780030080042500502880980800a8b209de8801208147d10000dc802a601480001c08384d3000258800c07cd7000b0081c987000a30801005b8f00038080189b02864080fc0808af100ad188024080010d010c0080403eb68000b40330d8004408000e301e0508096080427302911c83a0080bdb30031a4805c195ab4035e08005bf76a8b0805a06117c01b80712fc009c0800647623744803684f0b8005806e20800020802a89099ab4803408001f7020f34801e0dc6b0004408009eb1a8658803a08050c901d6dc803e08008f5002188800a08024f7014e2c807e140b08001a080098f022d0c800a3ae3c00012,
  0x813643003dc4805e08000ef080010d0226b1001408014b1095d8880188265e8009608009430193f480f008020c5134b1c8052080041b004ed8800608003f130b8bc802a0854b990001988066080028d0767c48044089b22700004480e20800f170e7d5083a8463ec002aca0858800d20801e1700180c809c08001150df82480140800da3002cfc80543cbbb4009a08007273ac3c880082ade38001e08005e704d74c8036c2f53000180296600022080042d0944dc804e08017b30120c0807206e664001a4291b8001807ec8800900800dc9457898802a0801079030c6480700800805012b94801e13f698003213d11c00c60824e95000b6884742e13500418080135700b46080a20aaab4006878b704001c080025f01dba4800808002ef10e62c800a080013701185080080e2760000a0803071003bf4800e08011050c1a308024024c58000674e81c001c07500c00120802beb02df008026,
  0x805c4d001168806408003711642b0804208000e506f36c802a08009eb8a8b0880300393180006092ae4000837789c00525a70c80008081bae5000f98802e0800f6b0f900c803c24a794004a0e55e0005a1bdad4021052970c05760800b990bd7a080040800b1b827d1880306ed6d8008603e8ac0012020ba80070080044f1d9898801a0801f0f026fd48004082e96d00023480620811aef0019a8802e081a19700009c80560801f910018e08004080973700b268802c0a298000280805123001230806008024c5024d50803e0209a400700802ddf00b79c805c080ac4500aa8480100802c17004074801e080033b14be00804801a9d0035408002b302b878809c037b90000e36ed640058080230b00221483e608001eb01079880d208054130102ac800a080bd9b0003c080200801849017300804808044c901591080120825d030002ec800a080310300cf788020080009d0b4328802e1b86040068,
  0x2e6cc0010019b54003e0911e9500004080b40802fe7059e7881d8080021d02d588828a29b3e4003002951c00280d0014003c080052900624c800c29058c00080812f71002fec8046811ba8001a0801d0904c64c80222403c0001a08009354d1f2c80f40800761004194800c0801c4f000dec8006080007f080047f079e0100080a77700018080079f0055c0804808023c512661080b8167340012850cfb004200861d2700005080363ef7bc004208026ad004c408384bce288002a03de74003a08004691e6450805a2acbdc000c08024170e046c809c29bcd40036080046300a20080ce948724000412299400120800d790027d8805c365f80000a21e064003c08025131165a48006d9def8003202570c002e0803bff0006d880727370f4002a0800d2d247c50808a08006850f3504801a08002230083f88082080083f008ea48024080002b08006c50528b50002,
  0x802831003160803a04470c02b809b97a900000c807e080008302b200806e101bfc000404c704001808000c701bd44803808489f100013480420219f800460800029079f2c80963933c000447291e80034080b443003b10801e081e6b900012c800c0850d2300005480620800df3002cd8801c0800dd501500080ce080351700d4248006080074b0ae448801804c1980024080240b005d2080280800493cbb47080c61bc95402a808005290b1cf4839008187ab00134c805405032c007802f5ac018089fedc00d20801549004dc8802808156910000a88066080079f00b25c80328ad1a8000408409d30004508036adeaf4000c080014b01cc8c800208021a1007ce880643433800012088d52d00003c801432b6e4003a08007130db840801801edb00008081ee1d00028080220806b870002dc803008023a7000ef4806c0803f3b0003fc80f00804c61002f94840e080305500559880020bf2340054,
  0x800fad008c608010080019115fcc0803c13c7e8004856e2180030066af8002a08774a900018c80120800277007620801e08000c10e18ac80027f72a0004e0800aab135cf4801c01b7a4002c0800239044ca4804807522c00c432049c026c1257dc01d8134e740026096edfd000028800408000431560008096099445900000c801267fef000c6080090500263480d2100000d711d8080304189e000fe084a9e700014c8006080189d1804a8801802c338003a08051d300030c804808024190b62d482e41a89f4000c0945a2f00001c8018080082302762c80240800b9900a45480180800053190b7480c0049afc01664d7f3000066248c4001208001fd1c64a080b40801231069198801227f5c4005c5abe84025e080020906b060810008179db00036081ac0586e8005a0802db300296c803a05e92000320800265b056e4803c07a1ac00be080017f080045500f9d90014,
  0x8319c9000070801e65bde4002e2082a8001443b610005a0800dff00718480220737e8002417ba1000080e6b6000900802089000980800a0801c13014ebc802a080371b001638804e439cbc0024080088379eaec81fa0803fdd000740803c080017f06a6b8812008004eb5635e88664052a40001a07972c0064483174001e0801c99000c78809e081bfb5000094800c0298640046042078001a200000778f58c801c086421f00005480480503ac003c059b140008125414000c0800161080035b04798d002808019970034448012081c8af000888800636df140006080052709948080780800f0d1a15d08050aea51000163fe57400c0bc379c004a080056569869081c801b0e0024408001fd116388810e0800515003384801a040e98003c01be90005808002b34016a08020080059f00ef60849c0aad4800020ab01c000c0805cdd00040c8096,
  0x1712d00030d46fd0004e08012c10099fc807a83fb0000c00bee80014e081758d00080481e208305fb0000a080b20802467118494800ed4bba0003c35c648000a468924004426a6ec003c08003ad1f46cc801c08111a30016a4806e0283000022080075700327c80142c33fc00060656d80046081876f0000e481ee080041900616080e808009c7018870824c084d98003c085838d0000c08032097c64001607bbd0001404f1d80028080009508000b5089cb9003c08038b70270c081b6820a1c03c20e4e5000100ef3d0000808037f1000a60802e08066cd011a84804232d0c0000e6d99f40012080082912788080120b3efc0076284cd0008c0800e3b03d8f88048619a68008a0805e490021748154085f1d700005480de78cd5000c8085f81f000140801e49a67400520801f67030060806209cf7c00181042fc001e,
  0x8013070027b080400d911000ce080096b31dc9c800a04e2a002d05988000080080051700670080480807e010109f0804008007db08e7d080c82362a0002869f7500026080fb4008a08000a308000df0309d100180b2d80001c043d58008a0804d830004748018080004918a8cc801e08ad6b3000018803201a7dc000a07791000e008001bb012a90838e080817d0005c480069f5bf8001e080144d003e04802c0800493c6de4480820815eb70010b0800e080022300d05480de0800f31004a1880460a5621300000c803808055b701813c804608001af0087f0803608006f720e4f4806c0ccad401b802aeb4003034993c00580b8cbc0056155c00002449bc6801201005f8009a0800e3b017e1480ce072958003c08001c9016c90804820b8e0004e080003d080058106010d008465be7c001c0801db3003fb48006080048b0057d8803008030df094a8883d23203ac0162,
  0x47f6c40002080d2fd00839080b408aac39000028811219476c00183398640020080232f00e6b4801608bf63b00001880021af944004e08003d1021a58801c4643d0005a0379ec0008067a74009c5a13e4001803fd0c0004080025908002f901812d005c0806c35001d2c803c0896b7b0000c4801e58eb50001008000650800067491d3100b6080348b023324804208037ab011fe081720800b8d0464f48024047b7402f4020814052a08016392bd318800a25934400740804b3b00106c802a2fb868007608014a100282c8032040598000a5526240072966120000c790c680032062ef400101b87e4004a080010d2d1d508018080553d011fc080220242f400266b0ad00012199f640078106bbc00720872ceb00003881fc07d64000d20801c4b07dba480a208000e51c7388801a1079fc000a394d70001408005c900cbf8800c,
  0x800b651e7e54802004bbfc002a080416b049448807608000c508cdcc8042080005905776883380801ff30125c8803008028df00d59880343e2a400026080473500e2cc800c0803d7b0012f4808e080036d5726408060101580003c08014e301add88054657ba004a408003c708003cb018e890164080052926b8b080240bfa08001e08024050416d48054080074f218264800661b6c80028080549d0002e8800607b44400306cfedc000e0e5b40006a353c4c004a080004908003a90873390012373fac0064082d8b70000b4804aaee5b80076081cc330001748132080cabb00892880ea64bce40092033490002a1e399400de08011a11cbd0080ba08057d100505c807208174970015c8801c0800c89004a10800c025608005c8e0660006a08008330dfdf4819a080377f0037788066080421900086c84180800049275f4c800808c727100002c800a12c378000c03f2a0009e4da9bc0028,
  0x803bc300063c818c01acac00a8080564b0005f4801e05b6b0003e304db40040080e73d000c0c80d20a86f000bc080138b0038d880303c3d18007608005ab08472c8032130cd80060041e180060be836800ea0800d0f0033d4802208089b9001290805c03ccf80018080b59900315880540800c0b05ae808046020754003c08009850b9664801e0817b99000240806002d180000608003b3004fec80980800d6900158c801008008e12107ec806e8cd938000c0e96b000580800827052c8080566e76a4006a080030501590083501d7be0002a0800443035ee4805454229400f40c17040156925ef0005c18551800240af6f00022085c20900006c80c80b045c00c659be100072082065100007480ae0800cc7006af081e408001df0bc748806014c89800060801639079764801e084956d00006080120a7a3c00d40802777014d64804c,
  0x2f1100024080025148c4e88076080009508001c103c7150072080895700baa880122b4814001817bd4c00360d7fe8001e0800dab005bec8066080001d093d50802603685c041a08002e3c1d2908324080c22f0005388016081780d00015c802408001b762334c801e080036d025e18801808106610002288024080049d05dc008026055214000a080587b0020a08024080032b599cb88030081e2630006a8808a080006108000d357eb45008c0801f1b0021d4800a09274800121a7cfc007e04e52800145e48d0015008002811f0e5080360800b2302f41c801201cf400052080179500339c801a080031301c5e8801808e40800040800043036630801e080425300036c801e08000a708004a901c669000c0802c9f001c208018083ae6100039080240802f4b01c9f880120838443000204809002d624005a08025310119108042138cfc00600800be1062e8c8006b7d4a0000e080036d0062bc80240810229000fdc8046a15ef0046e,
  0x8002d707aec8800c0528000068829130001c0800d8d00a3f88024086933b000090801a08d27400041522740042047cd00006518ed40096080ae4f007a58803008023b1030a6880840801c13030b108014080064d0558988090080e14f0003f880460919d230000248012080023379a448802667285c0004080b015000eac80120278a0000c0800f0d2bdb388054080008301b1e080482d3ed0005a08005f302e20c80129301680048036498005a080abfd00099c80440800c770113cc803c02aaf4000a0800a61db2160807e0e331c014608088fd003d1880ea4f54cc000408751c0036080033d005e50807a5fe0f400100801297007ecc82c00a5cec012c0805dd7012d3c842c080e767003d6c805208006bb012d3880601aba58001e080013904fac480361e78c0001a08160f100044c80a82649d4001608006d3028410804e3af38c001a080152b0af8408078,
  0x80006b08001670b8b61000215dc7c000a08001df14d4f8800203ea7c004c36d08c00ce34ba1001a80a12800048c9e550006808012af001c60800a0800463008e14801e0b5830004208009c70021fc80aa20f1e801260800d2d00293c837e08017b900c29080165bbc2400c00804a41006294807408021b50088fc803612839000105b25d0003c080899501318880066df08c001a080050b02ab98800a08034c900102c80620800c8902bf00804c08003c70958388074080046323fc8080788ef2b0001e05986c000408196bb001b54800601b6c000b41d8968002cc94d8000d8046ff0018a08006fd09ffe481400894e890000ec84ec0817fd100070c803604137800be08110e300051c801e08008210348c080483a449000440808d5b0078b880220800d87005754806002771400981e4f9c000a0479a0004e0519e40002100004f053d408094,
  0x80023302cb9c80ee080146b0043c8824c0801fe105d0c082480801a23222c508046080040701f86c80080891d7100002c8006037d1803cc080020b0298108028080221b023820801808004c70cb790808c0800449603878800408015671cce90800208004bd00c4cc801c0801b5504bc0c80961834f8003c08182ed000db0800e263ecc003a036420006608010f30019a4803208077e90030d0801e3a5a240042717770020420fa38004c080f1e7000ff080080802cdb0334c08010080374500eca08018964710030802a4a002c208019490033cc80cc02a62402ae0802c59000a78801807830800363228ec00040800b6f005934803c08001076c954c80260800e95002f808004080055101ef48802401ec30000e172e5c0096080011504154880108c0f28002c0801723207110808a5b73bc008a080002f08000d30635d90076080139d0062f4801e,
]

theorem S0 : RSFrame.seg 52065206000000 52065206997470 0x410400000110500114000114100000414410014410104104000000110005051004104441504454000454510001451444051150414510000010450510144410410101510014014111450005501410144540110410004045141400411010044400504550050451141055415040551500555050454514401451050451151411411540000554410055054410505510410055055454101005051444454051401400445551540515054054414541450050451054411515545415454541554515415555515514555555555551455515455555515555504455555515555555554155555555554455555451550455555554554155415455555554554555410515115555515555451554555515555515555454555554555550511554455550555515445055554555515555514155515555515554555411555550555551555555515555555515555515555554551555545555155455555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065205991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52065206000000 52065207000000 52065206997470 0x410400000110500114000114100000414410014410104104000000110005051004104441504454000454510001451444051150414510000010450510144410410101510014014111450005501410144540110410004045141400411010044400504550050451141055415040551500555050454514401451050451151411411540000554410055054410505510410055055454101005051444454051401400445551540515054054414541450050451054411515545415454541554515415555515514555555555551455515455555515555504455555515555555554155555555554455555451550455555554554155415455555554554555410515115555515555451554555515555515555454555554555550511554455550555515445055554555515555514155515555515554555411555550555551555555515555555515555515555554551555545555155455555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065206 * 1000000 ≤ n → n < 52065207 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065206000000 52065205991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065206 <= b) (hhi : b < 52065207) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065206 52065207 RSData.cov b hb hlo hhi
